module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TopComb.Trisp.CWComplex

/-!
# Skeleta of simplicial sets and of their realizations

Let `X` be a simplicial set. The `CW` complex `|X|` has one cell for every nondegenerate simplex.
Its skeleton of dimension `< d` consists of the points of the simplices of dimension `< d`
(`TopComb.mem_skeletonLT_realization`). Hence a map of simplicial sets induces a cellular map
(`TopComb.mapsTo_skeletonLT_realization`), and the unit `X ⟶ Sing |X|` restricts to a map from the
skeleton of `X` to the singular simplicial set of the skeleton of `|X|`
(`TopComb.skeletonToSingular`). The restrictions for two consecutive skeleta form a map of pairs
of simplicial sets (`TopComb.skeletonPairToSingular`), which is natural in `X`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology SSet Metric Set TauCeti

open scoped Simplicial

namespace TopComb

variable {X Y Z : SSet.{u}}

/-- The points of the simplices of dimension `< d` lie in the skeleton of dimension `< d`, also if
the simplex is degenerate. -/
theorem toTopObjMk_mem_skeletonLT {m d : ℕ} (hm : m < d) (x : X _⦋m⦌)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    SSet.toTopObjMk x t ∈
      (RelCWComplex.skeletonLT (univ : Set |X|) (d : ℕ∞) : Set |X|) := by
  obtain ⟨n, p, _, y, rfl⟩ := X.exists_nonDegenerate x
  have hn : n < d := (SimplexCategory.len_le_of_epi p).trans_lt hm
  rw [SSet.toTopObjMk_map]
  refine RelCWComplex.closedCell_subset_skeletonLT (C := (univ : Set |X|)) n y
    |>.trans (RelCWComplex.skeletonLT_mono (by exact_mod_cast hn)) ?_
  rw [closedCell_realization]
  exact ⟨_, rfl⟩

/-- **The skeleta of the realization**: a point belongs to the skeleton of dimension `< d` of `|X|`
if and only if it is a point of a simplex of dimension `< d`. -/
theorem mem_skeletonLT_realization {d : ℕ} {z : |X|} :
    z ∈ (RelCWComplex.skeletonLT (univ : Set |X|) (d : ℕ∞) : Set |X|) ↔
      ∃ (m : ℕ) (_ : m < d) (x : X _⦋m⦌) (t : _), SSet.toTopObjMk x t = z := by
  constructor
  · intro hz
    obtain ⟨m, hm, y, hz⟩ := CWComplex.mem_skeletonLT_iff.mp hz
    rw [openCell_realization] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact ⟨m, by exact_mod_cast hm, y.1, t, rfl⟩
  · rintro ⟨m, hm, x, t, rfl⟩
    exact toTopObjMk_mem_skeletonLT hm x t

/-- The realization of a map of simplicial sets is a cellular map. -/
theorem mapsTo_skeletonLT_realization (f : X ⟶ Y) (d : ℕ) :
    MapsTo (SSet.toTop.map f) (RelCWComplex.skeletonLT (univ : Set |X|) (d : ℕ∞) : Set |X|)
      (RelCWComplex.skeletonLT (univ : Set |Y|) (d : ℕ∞) : Set |Y|) := by
  intro z hz
  obtain ⟨m, hm, x, t, rfl⟩ := mem_skeletonLT_realization.mp hz
  rw [SSet.toTop_map_toTopObjMk]
  exact toTopObjMk_mem_skeletonLT hm _ t

/-- The simplices of the skeleton of `X` of dimension `< d` are mapped into the skeleton of the
realization. -/
theorem toTopObjMk_mem_skeletonLT_of_mem {d n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ (X.skeleton d).obj (op ⦋n⦌)) (t : StdSimplex ℝ (Fin (n + 1))) :
    SSet.toTopObjMk x t ∈
      (RelCWComplex.skeletonLT (univ : Set |X|) (d : ℕ∞) : Set |X|) := by
  obtain ⟨m, p, _, y, rfl⟩ := X.exists_nonDegenerate x
  have hy : y.1 ∈ (X.skeleton d).obj (op ⦋m⦌) := by
    obtain ⟨⟨i⟩⟩ := isSplitEpi_of_epi p
    have h := (X.skeleton d).map i.section_.op hx
    rwa [Set.mem_preimage, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, i.id,
      op_id, X.map_id, ConcreteCategory.id_apply] at h
  rw [SSet.toTopObjMk_map]
  exact toTopObjMk_mem_skeletonLT ((X.mem_skeleton_obj_iff_of_nonDegenerate y d).mp hy) y.1 _

variable (X) in
/-- The unit `X ⟶ Sing |X|`, restricted to the skeleton of dimension `< d`. -/
def skeletonToSingular (d : ℕ) :
    (X.skeleton d : SSet) ⟶ TopCat.toSSet.obj (skeletonObj (univ : Set |X|) d) where
  app n := ↾fun x => (TopCat.toSSetObjEquiv _ n).symm
    ⟨fun t => ⟨SSet.toTopObjMk (n := n.unop.len) x.1 t, toTopObjMk_mem_skeletonLT_of_mem x.2 t⟩,
      (SSet.continuous_toTopObjMk _).subtype_mk _⟩
  naturality m n f := by
    ext x
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t
    exact SSet.toTopObjMk_map (m := n.unop.len) (n := m.unop.len) f.unop x.1 t

/-- The values of the singular simplices given by `TopComb.skeletonToSingular`. -/
theorem toSSetObjEquiv_skeletonToSingular {d n : ℕ} (x : (X.skeleton d : SSet) _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    (TopCat.toSSetObjEquiv _ _ ((skeletonToSingular X d).app _ x) t).1 =
      SSet.toTopObjMk x.1 t := rfl

/-- After the inclusion into `|X|`, the map `TopComb.skeletonToSingular` is the unit. -/
theorem skeletonToSingular_comp (d : ℕ) :
    skeletonToSingular X d ≫ TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal (RelCWComplex.skeletonLT (univ : Set |X|)
        (d : ℕ∞) : Set |X|))) = (X.skeleton d).ι ≫ sSetTopAdj.unit.app X := by
  ext n x
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext t
  exact SSet.toTopObjMk_def (n := n.unop.len) x.1 t

/-! ### Pairs of consecutive skeleta -/

variable (X) in
/-- The pair of the skeleta of dimension `< d + 1` and `< d` of a simplicial set. -/
abbrev simplicialSkeletonPair (d : ℕ) : SSetPair.{u} :=
  SSetPair.of (Subcomplex.homOfLE (X.skeleton.monotone d.le_succ))

variable (X) in
/-- The unit `X ⟶ Sing |X|` as a map from the pair of the skeleta of dimension `< d + 1` and `< d`
of `X` to the singular pair of the skeleta of `|X|`. -/
def skeletonPairToSingular (d : ℕ) : simplicialSkeletonPair X d ⟶
    TopPair.toSSetPair.obj (skeletonPair (univ : Set |X|) d) :=
  SSetPair.homMk (skeletonToSingular X d) (skeletonToSingular X (d + 1)) rfl

/-- Maps of simplicial sets respect the skeleta. -/
theorem map_mem_skeleton (f : X ⟶ Y) {d n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ (X.skeleton d).obj (op ⦋n⦌)) : f.app _ x ∈ (Y.skeleton d).obj (op ⦋n⦌) := by
  have h : X.skeleton d ≤ (Y.skeleton d).preimage f := by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro m y hy
    exact Y.mem_skeleton _ ((X.mem_skeleton_obj_iff_of_nonDegenerate y d).mp hy)
  exact h _ hx

/-- The map of skeleta induced by a map of simplicial sets. -/
def simplicialSkeletonMap (f : X ⟶ Y) (d : ℕ) : (X.skeleton d : SSet) ⟶ Y.skeleton d :=
  Subcomplex.lift ((X.skeleton d).ι ≫ f) (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    exact map_mem_skeleton f x.2)

/-- The map of pairs of consecutive skeleta induced by a map of simplicial sets. -/
def simplicialSkeletonPairMap (f : X ⟶ Y) (d : ℕ) :
    simplicialSkeletonPair X d ⟶ simplicialSkeletonPair Y d :=
  SSetPair.homMk (simplicialSkeletonMap f d) (simplicialSkeletonMap f (d + 1)) rfl

/-- The restriction of the realization of a map of simplicial sets to the skeleta. -/
def realizationSkeletonMap (f : X ⟶ Y) (d : ℕ) :
    skeletonObj (univ : Set |X|) d ⟶ skeletonObj (univ : Set |Y|) d :=
  TopCat.ofHom ⟨(mapsTo_skeletonLT_realization f d).restrict,
    (SSet.toTop.map f).hom.continuous.restrict (mapsTo_skeletonLT_realization f d)⟩

/-- The map of pairs of consecutive skeleta induced by the realization of a map of simplicial
sets. -/
def realizationSkeletonPairMap (f : X ⟶ Y) (d : ℕ) :
    skeletonPair (univ : Set |X|) d ⟶ skeletonPair (univ : Set |Y|) d :=
  TopPair.ofHom (realizationSkeletonMap f (d + 1)) (realizationSkeletonMap f d) rfl

/-- The comparison of skeleta is natural. -/
theorem skeletonToSingular_naturality (f : X ⟶ Y) (d : ℕ) :
    simplicialSkeletonMap f d ≫ skeletonToSingular Y d =
      skeletonToSingular X d ≫ TopCat.toSSet.map (realizationSkeletonMap f d) := by
  ext n x
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext t
  exact (SSet.toTop_map_toTopObjMk (n := n.unop.len) f x.1 t).symm

/-- The comparison of pairs of skeleta is natural. -/
theorem skeletonPairToSingular_naturality (f : X ⟶ Y) (d : ℕ) :
    simplicialSkeletonPairMap f d ≫ skeletonPairToSingular Y d =
      skeletonPairToSingular X d ≫
        TopPair.toSSetPair.map (realizationSkeletonPairMap f d) := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · exact skeletonToSingular_naturality f d
  · exact skeletonToSingular_naturality f (d + 1)

end TopComb
