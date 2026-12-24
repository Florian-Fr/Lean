module

public import TopComb.SerreSecondPage.RelativeSimplices
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Topology.LocalAtTarget

/-!
# Singular chains modulo two subspaces

For subsets `Z` and `S` of a space `W` let `TopComb.unionPair W Z S` be the pair of simplicial sets
that consists of the singular simplices of `W` and those contained in `Z` or in `S`. Its relative
chain complex is the quotient of the singular chains of `W` by the sum of those of `Z` and `S`.

* `TopComb.unionPairMap`: the functoriality; `TopComb.unionPairHomotopy`: homotopies;
* `TopComb.quasiIso_unionPair_ofSubset`: for `S = ∅` these are the relative chains of `(W, Z)`;
* `TopComb.unionPairSplitting`: the split sequences for embeddings with image in `Z` or in `S`;
* `TopComb.quasiIso_unionPairMap_of_excisive`: excision.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TopCat MonoidalCategory

universe w

namespace TopComb

variable {W W' W'' : TopCat.{w}} {Z S : Set W} {Z' S' : Set W'} {Z'' S'' : Set W''}

variable (W Z S) in
/-- The pair of the singular simplices of `W` and of those contained in `Z` or in `S`. -/
def unionPair : SSetPair.{w} :=
  (W.smallSingularSubcomplex fun b : Bool ↦ cond b Z S).pair

theorem mem_range_unionPair_iff {n : ℕ} (x : (unionPair W Z S).right _⦋n⦌) :
    x ∈ range ((unionPair W Z S).hom.app (op ⦋n⦌)) ↔
      range (W.toSSetObjEquiv _ x) ⊆ Z ∨ range (W.toSSetObjEquiv _ x) ⊆ S := by
  have h : x ∈ range ((unionPair W Z S).hom.app (op ⦋n⦌)) ↔
      x ∈ (W.smallSingularSubcomplex fun b : Bool ↦ cond b Z S).obj (op ⦋n⦌) :=
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [h]
  refine (TopCat.mem_smallSingularSubcomplex_iff W _ x).trans ?_
  rw [Bool.exists_bool]
  exact or_comm

/-- The map of pairs of simplicial sets of a map `W ⟶ W'` that respects the two subsets. -/
def unionPairMap (f : W ⟶ W') (hZ : MapsTo f Z Z') (hS : MapsTo f S S') :
    unionPair W Z S ⟶ unionPair W' Z' S' :=
  SSetPair.homMk (TopCat.smallSingularSubcomplexMap _ _ f id
    (Bool.forall_bool.2 ⟨hS, hZ⟩)) (toSSet.map f)
    (TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _)

theorem unionPairMap_right (f : W ⟶ W') (hZ : MapsTo f Z Z') (hS : MapsTo f S S') :
    (unionPairMap f hZ hS).right = toSSet.map f := rfl

theorem range_toSSet_map {n : ℕ} (f : W ⟶ W') (x : (toSSet.obj W) _⦋n⦌) :
    range (W'.toSSetObjEquiv _ ((toSSet.map f).app _ x)) = f '' range (W.toSSetObjEquiv _ x) := by
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, range_comp]

theorem map_mem_range_unionPair_iff {n : ℕ} (f : W ⟶ W') (x : (unionPair W Z S).right _⦋n⦌) :
    (toSSet.map f).app (op ⦋n⦌) x ∈ range ((unionPair W' Z' S').hom.app (op ⦋n⦌)) ↔
      f '' range (W.toSSetObjEquiv _ x) ⊆ Z' ∨ f '' range (W.toSSetObjEquiv _ x) ⊆ S' := by
  refine (mem_range_unionPair_iff _).trans ?_
  exact Iff.of_eq (congrArg (fun U ↦ U ⊆ Z' ∨ U ⊆ S') (range_toSSet_map f x))

theorem unionPair_hom_ext {P : SSetPair.{w}} {f g : P ⟶ unionPair W Z S}
    (h : f.right = g.right) : f = g := by
  refine MorphismProperty.Arrow.Hom.ext ?_ h
  rw [← cancel_mono (unionPair W Z S).hom]
  exact f.w.trans ((congrArg (P.hom ≫ ·) h).trans g.w.symm)

theorem unionPairMap_id : unionPairMap (𝟙 W) (mapsTo_id Z) (mapsTo_id S) = 𝟙 _ :=
  unionPair_hom_ext (toSSet.map_id W)

theorem unionPairMap_comp (f : W ⟶ W') (hZ : MapsTo f Z Z') (hS : MapsTo f S S') (g : W' ⟶ W'')
    (hZ' : MapsTo g Z' Z'') (hS' : MapsTo g S' S'') :
    unionPairMap (f ≫ g) (hZ'.comp hZ) (hS'.comp hS) =
      unionPairMap f hZ hS ≫ unionPairMap g hZ' hS' :=
  unionPair_hom_ext (toSSet.map_comp f g)

/-! ### Homotopies -/

/-- The simplicial homotopy of a homotopy respects the simplices contained in two subsets, if the
homotopy respects the subsets. -/
theorem range_unionPair_homotopy_le {f g : W ⟶ W'} (H : TopCat.Homotopy f g)
    (hZ : ∀ t, ∀ x ∈ Z, H (t, x) ∈ Z') (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S') :
    SSet.Subcomplex.range (((W.smallSingularSubcomplex fun b : Bool ↦ cond b Z S).ι ▷ Δ[1]) ≫
      H.toSSet.h) ≤ W'.smallSingularSubcomplex fun b : Bool ↦ cond b Z' S' := by
  rintro n _ ⟨⟨σ, α⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, range (W.toSSetObjEquiv n σ.1) ⊆ cond b Z S :=
    (TopCat.mem_smallSingularSubcomplex_iff W _ σ.1).1 σ.2
  refine (TopCat.mem_smallSingularSubcomplex_iff W' _ _).2 ⟨b, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h : ∀ p : SimplexCategory.toTop.obj n.unop, TauCeti.TopCat.simplexMap
      ((((W.smallSingularSubcomplex fun b : Bool ↦ cond b Z S).ι ▷ Δ[1]) ≫ H.toSSet.h).app n
        (σ, α)) p = H (TopCat.I.homeomorph (TauCeti.TopCat.simplexMap
          (SSet.stdSimplex.toSSetObjI.app _ α) p), TauCeti.TopCat.simplexMap σ.1 p) := fun p ↦
    congrArg (ConcreteCategory.hom H.h) (TauCeti.TopCat.simplexMap_μ_apply σ.1
      (SSet.stdSimplex.toSSetObjI.app _ α) p)
  have h₁ := h (ULift.up z)
  have h₂ : TauCeti.TopCat.simplexMap σ.1 (ULift.up z) ∈ cond b Z S := hb ⟨z, rfl⟩
  refine (congrArg (· ∈ cond b Z' S') h₁).mpr ?_
  cases b
  · exact hS _ _ h₂
  · exact hZ _ _ h₂

/-- A homotopy that respects the two subsets induces a homotopy of the maps of the subcomplexes. -/
def smallSubcomplexHomotopy {f g : W ⟶ W'} (H : TopCat.Homotopy f g)
    (hZ : ∀ t, ∀ x ∈ Z, H (t, x) ∈ Z') (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S')
    (hf : ∀ b, MapsTo f (cond b Z S) (cond b Z' S'))
    (hg : ∀ b, MapsTo g (cond b Z S) (cond b Z' S')) :
    SSet.Homotopy
      (W.smallSingularSubcomplexMap (fun b ↦ cond b Z S) (fun b ↦ cond b Z' S') f id hf)
      (W.smallSingularSubcomplexMap (fun b ↦ cond b Z S) (fun b ↦ cond b Z' S') g id hg) where
  h := SSet.Subcomplex.lift _ (range_unionPair_homotopy_le H hZ hS)
  h₀ := by
    rw [← cancel_mono (W'.smallSingularSubcomplex _).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.ι₀_comp_assoc, H.toSSet.h₀]
    exact (TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _).symm
  h₁ := by
    rw [← cancel_mono (W'.smallSingularSubcomplex _).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.ι₁_comp_assoc, H.toSSet.h₁]
    exact (TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _).symm
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- A homotopy that respects the two subsets induces a homotopy of maps of pairs of simplicial
sets. -/
def unionPairHomotopy {f g : W ⟶ W'} (H : TopCat.Homotopy f g)
    (hZ : ∀ t, ∀ x ∈ Z, H (t, x) ∈ Z') (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S')
    (hf : MapsTo f Z Z') (hf' : MapsTo f S S') (hg : MapsTo g Z Z') (hg' : MapsTo g S S') :
    SSetPair.Homotopy (unionPairMap f hf hf') (unionPairMap g hg hg') where
  left := smallSubcomplexHomotopy H hZ hS (Bool.forall_bool.2 ⟨hf', hf⟩)
    (Bool.forall_bool.2 ⟨hg', hg⟩)
  right := H.toSSet
  w := (SSet.Subcomplex.lift_ι _ (range_unionPair_homotopy_le H hZ hS)).symm

/-! ### Comparison with the relative chains of a topological pair -/

/-- The map from the singular simplices of `(W, T)` for a subset `T` of `Z` or of `S`. -/
def ofSubsetToUnionPair (T : Set W) (b : Bool) (h : T ⊆ cond b Z S) :
    TopPair.toSSetPair.obj (TopPair.ofSubset T) ⟶ unionPair W Z S :=
  SSetPair.homMk (TopCat.toSmallSingularSubcomplex (fun b : Bool ↦ cond b Z S) (i := b) h) (𝟙 _)
    ((TopCat.toSmallSingularSubcomplex_ι (fun b : Bool ↦ cond b Z S) (i := b) h).trans
      (Category.comp_id _).symm)

theorem ofSubsetToUnionPair_naturality {T : Set W} {T' : Set W'} (b : Bool) (h : T ⊆ cond b Z S)
    (h' : T' ⊆ cond b Z' S') (f : W ⟶ W') (hZ : MapsTo f Z Z') (hS : MapsTo f S S')
    (hT : MapsTo f T T') :
    TopPair.toSSetPair.map (TopPair.ofSubsetMap f hT) ≫ ofSubsetToUnionPair T' b h' =
      ofSubsetToUnionPair T b h ≫ unionPairMap f hZ hS :=
  unionPair_hom_ext (((congrArg (· ≫ 𝟙 (toSSet.obj W'))
    (congrArg toSSet.map (TopPair.ofSubsetMap_fst f hT))).trans
      (Category.comp_id (toSSet.map f))).trans (Category.id_comp _).symm)

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- **Comparison with the relative chains of a topological pair.** If `T` is one of the subsets `Z`
and `S` and contains the other one, the chains modulo `Z` and `S` are the relative chains of
`(W, T)`. -/
theorem isIso_ofSubsetToUnionPair (T : Set W) (b : Bool) (h : T ⊆ cond b Z S) (hZ : Z ⊆ T)
    (hS : S ⊆ T) : IsIso (SSetPair.chainComplexMap (ofSubsetToUnionPair T b h) R) := by
  have hmem (n : ℕ) (x : (toSSet.obj W) _⦋n⦌) :
      x ∈ range ((TopPair.toSSetPair.obj (TopPair.ofSubset T)).hom.app (op ⦋n⦌)) ↔
        x ∈ range ((unionPair W Z S).hom.app (op ⦋n⦌)) := by
    refine Iff.trans ?_ (mem_range_unionPair_iff (Z := Z) (S := S) x).symm
    refine ((TopPair.ofSubset T).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ x).trans
      ?_
    rw [TopPair.range_ofSubset_map]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (·.trans hZ) (·.trans hS)⟩
    cases b
    · exact .inr (hx.trans h)
    · exact .inl (hx.trans h)
  exact SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv _ R
    (fun n ↦ Equiv.subtypeEquivRight fun x ↦ not_congr (hmem n x)) fun n x ↦ rfl

/-! ### Split sequences -/

section Splitting

variable (f : W ⟶ W') (hf : IsEmbedding f) {Z₁ S₁ : Set W'} (hZ : MapsTo f Z Z₁)
  (hS : MapsTo f S S₁) (hZ₁ : Z₁ ⊆ Z') (hS₁ : S₁ ⊆ S')

/-- The map of pairs of the identity for larger subsets. -/
abbrev unionPairIncl : unionPair W' Z₁ S₁ ⟶ unionPair W' Z' S' :=
  unionPairMap (𝟙 W') hZ₁ hS₁

theorem unionPairIncl_app {n : ℕ} (y : (unionPair W' Z₁ S₁).right _⦋n⦌) :
    (unionPairIncl hZ₁ hS₁ (Z' := Z') (S' := S')).right.app (op ⦋n⦌) y = y := by
  change (toSSet.map (𝟙 W')).app (op ⦋n⦌) y = y
  rw [toSSet.map_id]
  rfl

theorem unionPair_comp_eq_zero (h : range f ⊆ Z' ∨ range f ⊆ S') :
    SSetPair.chainComplexMap (unionPairMap f hZ hS) R ≫
      SSetPair.chainComplexMap (unionPairIncl hZ₁ hS₁) R = 0 := by
  refine chainComplexMap_comp_eq_zero _ _ fun n x ↦ ?_
  rw [unionPairIncl_app]
  refine (map_mem_range_unionPair_iff f x).2 ?_
  exact h.imp (image_subset_range _ _).trans (image_subset_range _ _).trans

include hf in
/-- **The split sequences of the chains modulo two subsets.** Let `f : W ⟶ W'` be an embedding with
image in `Z'` or in `S'`, and let `Z₁ ⊆ Z'` and `S₁ ⊆ S'` be subsets with the preimages `Z` and `S`.
Assume that `Z'` is `Z₁` or contained in the image of `f`, and similarly for `S'`. Then the sequence
of the chains of `(W; Z, S)`, `(W'; Z₁, S₁)` and `(W'; Z', S')` splits in every degree. -/
theorem nonempty_unionPairSplitting (n : ℕ)
    (w : (SSetPair.chainComplexMap (unionPairMap f hZ hS) R).f n ≫
      (SSetPair.chainComplexMap (unionPairIncl hZ₁ hS₁) R).f n = 0)
    (h : range f ⊆ Z' ∨ range f ⊆ S') (hZ' : ∀ x, f x ∈ Z₁ → x ∈ Z) (hS' : ∀ x, f x ∈ S₁ → x ∈ S)
    (hZr : Z' ⊆ Z₁ ∨ Z' ⊆ range f) (hSr : S' ⊆ S₁ ∨ S' ⊆ range f) :
    Nonempty (ShortComplex.mk _ _ w).Splitting := by
  have hid := unionPairIncl_app hZ₁ hS₁ (n := n)
  refine ⟨chainComplexMapSplitting _ _ n w ?_ ?_ (fun x hx ↦ ?_) (fun x ↦ ?_) fun y hy ↦ ?_⟩
  · intro σ τ hστ
    refine (W.toSSetObjEquiv _).injective (ContinuousMap.ext fun t ↦ hf.injective ?_)
    exact DFunLike.congr_fun (congrArg (W'.toSSetObjEquiv _) hστ) t
  · exact ⟨fun x y hxy ↦ (hid x).symm.trans (hxy.trans (hid y)), fun y ↦ ⟨y, hid y⟩⟩
  · have hx := (map_mem_range_unionPair_iff f x).1 hx
    refine (mem_range_unionPair_iff _).2 ?_
    rw [image_subset_iff, image_subset_iff] at hx
    exact hx.imp (fun hx _ ht ↦ hZ' _ (hx ht)) (fun hx _ ht ↦ hS' _ (hx ht))
  · rw [hid]
    refine (map_mem_range_unionPair_iff f x).2 ?_
    exact h.imp (image_subset_range _ _).trans (image_subset_range _ _).trans
  · rw [hid] at hy
    have hy := (mem_range_unionPair_iff _).1 hy
    have hr (hy : range (W'.toSSetObjEquiv _ y) ⊆ range f) :
        y ∈ range ((toSSet.map f).app (op ⦋n⦌)) :=
      (hf.isInducing.mem_range_toSSet_map_app_iff _ y).2 hy
    rcases hy with hy | hy
    · exact hZr.imp (fun h ↦ (mem_range_unionPair_iff _).2 (.inl (hy.trans h)))
        fun h ↦ hr (hy.trans h)
    · exact hSr.imp (fun h ↦ (mem_range_unionPair_iff _).2 (.inr (hy.trans h)))
        fun h ↦ hr (hy.trans h)

end Splitting

/-! ### Excision -/

section Excision

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (f : W ⟶ W') (hf : IsEmbedding f)

/-- For the empty subset `Z` the maps on the chains are those of topological pairs. -/
theorem quasiIso_unionPairMap_of_empty (hS : MapsTo f S S')
    (h : ∀ n, IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hS) R n)) :
    QuasiIso (SSetPair.chainComplexMap
      (unionPairMap f (mapsTo_empty f (∅ : Set W')) hS) R) := by
  have h₁ := isIso_ofSubsetToUnionPair (Z := ∅) (S := S) R S false subset_rfl (empty_subset S)
    subset_rfl
  have h₂ := isIso_ofSubsetToUnionPair (Z := ∅) (S := S') R S' false subset_rfl (empty_subset S')
    subset_rfl
  have h₃ : QuasiIso (SSetPair.chainComplexMap
      (TopPair.toSSetPair.map (TopPair.ofSubsetMap f hS)) R) :=
    ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (h n)⟩
  let c := ofSubsetToUnionPair (Z := ∅) (S := S) S false subset_rfl
  let c' := ofSubsetToUnionPair (Z := ∅) (S := S') S' false subset_rfl
  let e := unionPairMap f (mapsTo_empty f (∅ : Set W')) hS
  have h₄ : SSetPair.chainComplexMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap f hS)) R ≫
      SSetPair.chainComplexMap c' R = SSetPair.chainComplexMap c R ≫ SSetPair.chainComplexMap e R :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg (fun φ ↦ SSetPair.chainComplexMap φ R)
      (ofSubsetToUnionPair_naturality (Z := ∅) (Z' := ∅) false subset_rfl subset_rfl f
        (mapsTo_empty f _) hS hS)).trans (Functor.map_comp _ _ _))
  have h₁' : IsIso (SSetPair.chainComplexMap c R) := h₁
  have h₂' : IsIso (SSetPair.chainComplexMap c' R) := h₂
  have h₅ : QuasiIso (SSetPair.chainComplexMap c R ≫ SSetPair.chainComplexMap e R) :=
    h₄ ▸ inferInstance
  exact quasiIso_of_comp_left (SSetPair.chainComplexMap c R) (SSetPair.chainComplexMap e R)

variable {U V : Set W'} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUS : U ⊆ S')
  (hVf : V ⊆ range f)

include hf hU hV hUV hUS hVf in
/-- Excision for the empty subset `Z`. -/
theorem quasiIso_unionPairMap_preimage_empty :
    QuasiIso (SSetPair.chainComplexMap (unionPairMap (S := f ⁻¹' S') f
      (mapsTo_empty f (∅ : Set W')) (mapsTo_preimage f S')) R) := by
  refine quasiIso_unionPairMap_of_empty R f (mapsTo_preimage f S') fun n ↦ ?_
  refine TopPair.isIso_singularHomologyMap_of_open_cover R _ (by rwa [TopPair.ofSubsetMap_fst])
    (fun x hx ↦ ?_) (fun b : Bool ↦ cond b U V) (fun b ↦ by cases b <;> assumption)
    (Set.union_eq_iUnion.symm.trans hUV) (Bool.forall_bool.2 ⟨.inr ?_, .inl ?_⟩) n
  · rw [TopPair.range_ofSubset_map, TopPair.ofSubsetMap_fst] at hx
    rw [TopPair.range_ofSubset_map]
    exact hx
  · rwa [TopPair.ofSubsetMap_fst]
  · rwa [TopPair.range_ofSubset_map]

include hf hU hV hUV hUS hVf in
/-- **Excision for the chains modulo two subsets.** If `W'` is covered by an open subset of `S'` and
an open subset of the image of the embedding `f`, then `f` induces a quasi-isomorphism on the chains
modulo `Z'` and `S'` and their preimages. -/
theorem quasiIso_unionPairMap_of_excisive :
    QuasiIso (SSetPair.chainComplexMap (unionPairMap (Z := f ⁻¹' Z') (S := f ⁻¹' S') f
      (mapsTo_preimage f Z') (mapsTo_preimage f S')) R) := by
  let i : TopCat.of (f ⁻¹' Z') ⟶ W := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let i' : TopCat.of Z' ⟶ W' := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let f₁ : TopCat.of (f ⁻¹' Z') ⟶ TopCat.of Z' :=
    TopCat.ofHom ⟨Z'.restrictPreimage f, f.hom.continuous.restrictPreimage⟩
  let seq {X : TopCat.{w}} (T Q : Set X) := ShortComplex.mk _ _ (unionPair_comp_eq_zero R
    (Z := ∅) (S := Subtype.val ⁻¹' Q) (Z₁ := ∅) (S₁ := Q) (Z' := T) (S' := Q)
    (TopCat.ofHom ⟨(Subtype.val : T → X), continuous_subtype_val⟩) (mapsTo_empty _ _)
    (mapsTo_preimage _ Q) (empty_subset T) subset_rfl (.inl (by
      rintro _ ⟨x, rfl⟩
      exact x.2)))
  have hseq {X : TopCat.{w}} (T Q : Set X) : (seq T Q).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      (nonempty_unionPairSplitting R (TopCat.ofHom ⟨(Subtype.val : T → X), continuous_subtype_val⟩)
        IsEmbedding.subtypeVal (mapsTo_empty _ _) (mapsTo_preimage _ Q) (empty_subset T) subset_rfl
        n _ (.inl (by
          rintro _ ⟨x, rfl⟩
          exact x.2)) (fun _ h ↦ h) (fun _ h ↦ h) (.inr (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩))
        (.inl subset_rfl)).some.shortExact
  let φ : seq (f ⁻¹' Z') (f ⁻¹' S') ⟶ seq Z' S' :=
    { τ₁ := SSetPair.chainComplexMap (unionPairMap f₁ (mapsTo_empty _ _) fun _ h ↦ h) R
      τ₂ := SSetPair.chainComplexMap (unionPairMap f (mapsTo_empty _ _) fun _ h ↦ h) R
      τ₃ := SSetPair.chainComplexMap (unionPairMap f (mapsTo_preimage f Z') fun _ h ↦ h) R
      comm₁₂ := by
        dsimp only [seq]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun φ ↦ SSetPair.chainComplexMap φ R) (unionPair_hom_ext rfl)
      comm₂₃ := by
        dsimp only [seq]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun φ ↦ SSetPair.chainComplexMap φ R) (unionPair_hom_ext rfl) }
  have h₁ : QuasiIso φ.τ₁ := by
    refine quasiIso_unionPairMap_preimage_empty (S' := Subtype.val ⁻¹' S') R f₁
      (hf.restrictPreimage Z') (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) ?_ (preimage_mono hUS) ?_
    · rw [← preimage_union, hUV, preimage_univ]
    · intro x hx
      obtain ⟨y, hy⟩ := hVf hx
      exact ⟨⟨y, by rw [mem_preimage, hy]; exact x.2⟩, Subtype.ext hy⟩
  have h₂ : QuasiIso φ.τ₂ :=
    quasiIso_unionPairMap_preimage_empty R f hf hU hV hUV hUS hVf
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ (hseq _ _) (hseq _ _) h₁ h₂

end Excision

end TopComb
