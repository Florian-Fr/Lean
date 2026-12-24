module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TopComb.GCW.Discrete
public import TopComb.GCW.OpenCell
public import TopComb.GCW.Topology

/-!
# Relative `G`-complexes of discrete groups as classical CW complexes

For a discrete group `G`, an equivariant cell `G/H × Dⁿ` is the disjoint union of the ordinary
cells `gH × Dⁿ`, one for each coset `gH`. A relative `G`-complex `(C, D)`
(`TopComb.RelGCWComplex`, T. tom Dieck, *Transformation Groups*, II(1.3)) is therefore a classical
relative CW complex in the sense of Mathlib (`Topology.RelCWComplex C D`) whose `n`-cells are the
pairs `(j, gH_j)` of an `n`-cell `j` of the chosen presentation and a coset of its isotropy group
(`TopComb.RelGCWComplex.toRelCWComplex`), with the characteristic map
`x ↦ g • φ_j x` of the cell `(j, gH_j)` (`TopComb.GCellAttachment.ordMap`). The skeleta of the
classical structure are those of `K` (`TopComb.RelGCWComplex.coe_skeletonLT_toRelCWComplex`),
and every translation permutes the classical cells, carrying characteristic maps to
characteristic maps (`TopComb.RelGCWComplex.smul_ordMap`).

This is the bridge to the cellular homology of classical CW complexes (TauCeti's
`TauCeti.cellularChainComplex`), used for the equivariant cellular chains of tom Dieck II(3.1).

* The inverse of a characteristic map on the open ball is the `Dⁿ`-coordinate of
  `TopComb.GCellAttachment.openCellCoord`, continuous on the open cell.
* Closure finiteness: a compact subset of `C` meets only finitely many ordinary open cells
  (`TopComb.RelGCWComplex.exists_finset_ordCell_of_isCompact`), by the argument of II(1.6)(iv)
  (`TopComb.RelGCWComplex.exists_finset_of_isCompact`) for ordinary instead of equivariant cells:
  a set meeting each ordinary open cell in at most one point and missing `D` has only closed
  subsets, since for a discrete group closedness in `G × Dⁿ` is tested on the slices `{g} × Dⁿ`.

For an arbitrary topological group `G`, the orbit pair of a relative `G`-complex is a relative
complex for the trivial group (`TopComb.RelGCWComplex.toOrbitSpace`), hence a relative CW complex
if the orbit space is Hausdorff (`TopComb.RelGCWComplex.exists_orbitRelCW`; tom Dieck II(1.17),
Exercise 2).
-/

@[expose] public section

noncomputable section

open Set Topology Metric MulAction

namespace TopComb

universe u w

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} G A B n)

/-- The ordinary cells of an equivariant cell attachment of a discrete group: pairs `(j, gH_j)`
of a cell and a coset of its isotropy group. -/
abbrev OrdCell : Type u := Σ j : c.ι, G ⧸ c.isotropy j

open scoped Classical in
/-- The characteristic map `x ↦ g • φ_j x` of the ordinary cell `(j, gH_j)`, extended by a
constant outside the closed unit ball. -/
def ordMap (i : c.OrdCell) (x : Fin n → ℝ) : X :=
  if hx : x ∈ closedBall (0 : Fin n → ℝ) 1 then c.cellQuotMap i.1 (i.2, ⟨x, hx⟩)
  else c.cellQuotMap i.1 (i.2, CubeDisk.center n)

theorem ordMap_of_mem (i : c.OrdCell) {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    c.ordMap i x = c.cellQuotMap i.1 (i.2, ⟨x, hx⟩) := by
  simp [ordMap, hx]

theorem ordMap_of_notMem (i : c.OrdCell) {x : Fin n → ℝ}
    (hx : x ∉ closedBall (0 : Fin n → ℝ) 1) :
    c.ordMap i x = c.cellQuotMap i.1 (i.2, CubeDisk.center n) := by
  simp [ordMap, hx]

theorem ordMap_coe (i : c.OrdCell) (x : CubeDisk n) :
    c.ordMap i x = c.cellQuotMap i.1 (i.2, x) :=
  c.ordMap_of_mem i x.2

theorem ordMap_mk (j : c.ι) (g : G) (x : CubeDisk n) :
    c.ordMap ⟨j, (g : G ⧸ c.isotropy j)⟩ x = g • c.charMap j x :=
  c.ordMap_coe _ x

theorem ordMap_mem (i : c.OrdCell) (x : Fin n → ℝ) : c.ordMap i x ∈ B := by
  by_cases hx : x ∈ closedBall (0 : Fin n → ℝ) 1
  · rw [c.ordMap_of_mem i hx]
    exact c.cellQuotMap_mem _ _
  · rw [c.ordMap_of_notMem i hx]
    exact c.cellQuotMap_mem _ _

theorem continuousOn_ordMap [IsTopologicalGroup G] [ContinuousSMul G X] (i : c.OrdCell) :
    ContinuousOn (c.ordMap i) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (closedBall (0 : Fin n → ℝ) 1).domRestrict (c.ordMap i) =
      fun x : CubeDisk n ↦ c.cellQuotMap i.1 (i.2, x) := by
    funext x
    exact c.ordMap_coe i x
  rw [this]
  exact (c.continuous_cellQuotMap i.1).comp (continuous_const.prodMk continuous_id)

theorem ordMap_mem_openCell (i : c.OrdCell) {x : Fin n → ℝ} (hx : x ∈ ball (0 : Fin n → ℝ) 1) :
    c.ordMap i x ∈ c.openCell i.1 := by
  rw [c.ordMap_of_mem i (ball_subset_closedBall hx), ← c.cellQuotMap_image_interiorPart]
  exact mem_image_of_mem _ (show ‖x‖ < 1 from mem_ball_zero_iff.1 hx)

theorem ordMap_mem_base (i : c.OrdCell) {x : Fin n → ℝ} (hx : x ∈ sphere (0 : Fin n → ℝ) 1) :
    c.ordMap i x ∈ A := by
  obtain ⟨j, q⟩ := i
  rw [c.ordMap_of_mem _ (sphere_subset_closedBall hx)]
  induction q using QuotientGroup.induction_on with
  | H g =>
    exact c.smul_mem_base g _ (c.charMap_mem_base j _ (mem_sphere_zero_iff_norm.1 hx))

theorem openCellCoord_ordMap (i : c.OrdCell) {x : Fin n → ℝ} (hx : x ∈ ball (0 : Fin n → ℝ) 1) :
    c.openCellCoord i.1 (c.ordMap i x) = (i.2, ⟨x, ball_subset_closedBall hx⟩) := by
  rw [c.ordMap_of_mem i (ball_subset_closedBall hx)]
  exact c.openCellCoord_cellQuotMap (show ‖x‖ < 1 from mem_ball_zero_iff.1 hx)

/-- The characteristic map of an ordinary cell as a partial equivalence from the open ball onto
the ordinary open cell, as in Mathlib's classical CW complexes. -/
def ordPEquiv (i : c.OrdCell) : PartialEquiv (Fin n → ℝ) X where
  toFun := c.ordMap i
  invFun y := ((c.openCellCoord i.1 y).2 : Fin n → ℝ)
  source := ball 0 1
  target := c.ordMap i '' ball 0 1
  map_source' x hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [c.openCellCoord_ordMap i hx]
    exact hx
  left_inv' x hx := by
    rw [c.openCellCoord_ordMap i hx]
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [c.openCellCoord_ordMap i hx]

theorem continuousOn_ordPEquiv_symm (hA : IsClosed A) (i : c.OrdCell) :
    ContinuousOn (c.ordPEquiv i).symm (c.ordPEquiv i).target := by
  have hsub : (c.ordPEquiv i).target ⊆ c.openCell i.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact c.ordMap_mem_openCell i hx
  exact (continuous_subtype_val.comp continuous_snd).comp_continuousOn
    ((c.continuousOn_openCellCoord hA i.1).mono hsub)

/-- Two ordinary open cells of the same attachment are disjoint unless they are equal. -/
theorem ordMap_injOn {i i' : c.OrdCell} {x x' : Fin n → ℝ} (hx : x ∈ ball (0 : Fin n → ℝ) 1)
    (hx' : x' ∈ ball (0 : Fin n → ℝ) 1) (h : c.ordMap i x = c.ordMap i' x') : i = i' ∧ x = x' := by
  obtain ⟨j, q⟩ := i
  obtain ⟨j', q'⟩ := i'
  obtain rfl : j = j' := by
    by_contra hj
    have h2 := c.ordMap_mem_openCell ⟨j', q'⟩ hx'
    rw [← h] at h2
    exact disjoint_left.1 (c.disjoint_openCell hj) (c.ordMap_mem_openCell (i := ⟨j, q⟩) hx) h2
  have := c.openCellCoord_ordMap ⟨j, q⟩ hx
  rw [h, c.openCellCoord_ordMap ⟨j, q'⟩ hx'] at this
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  exact ⟨by rw [this.1], this.2.symm⟩

/-- Translation by `g` carries the ordinary cell `(j, qH_j)` to `(j, gqH_j)`. -/
theorem smul_ordMap (g : G) (i : c.OrdCell) (x : Fin n → ℝ) :
    g • c.ordMap i x = c.ordMap ⟨i.1, g • i.2⟩ x := by
  by_cases hx : x ∈ closedBall (0 : Fin n → ℝ) 1
  · rw [c.ordMap_of_mem i hx, c.ordMap_of_mem _ hx]
    exact c.smul_cellQuotMap i.1 g _
  · rw [c.ordMap_of_notMem i hx, c.ordMap_of_notMem _ hx]
    exact c.smul_cellQuotMap i.1 g _

end GCellAttachment

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex.{u, u} G C D)

/-- The ordinary `n`-cells of a relative `G`-complex of a discrete group. -/
abbrev OrdCell (n : ℕ) : Type u := (K.cells n).OrdCell

/-- The characteristic map of an ordinary `n`-cell. -/
abbrev ordMap (n : ℕ) (i : K.OrdCell n) : (Fin n → ℝ) → X := (K.cells n).ordMap i

theorem ordMap_mem_skeletonLT (n : ℕ) (i : K.OrdCell n) (x : Fin n → ℝ) :
    K.ordMap n i x ∈ K.skeletonLT (n + 1) :=
  (K.cells n).ordMap_mem i x

/-- **Closure finiteness.** A compact subset of `C` lies in the union of `D` with finitely many
ordinary open cells. -/
theorem exists_finset_ordCell_of_isCompact [DiscreteTopology G] [ContinuousConstSMul G X]
    {S : Set X} (hS : IsCompact S) (hSC : S ⊆ C) :
    ∃ I : Finset (Σ n, K.OrdCell n),
      S ⊆ D ∪ ⋃ i ∈ I, K.ordMap i.1 i.2 '' ball 0 1 := by
  classical
  let J : Set (Σ n, K.OrdCell n) := {i | (K.ordMap i.1 i.2 '' ball 0 1 ∩ S).Nonempty}
  choose pt hpt using fun i : J ↦ i.2
  -- two points of `range pt` in the same ordinary open cell are equal
  have hcell : ∀ (i : J), pt i ∈ K.ordMap i.1.1 i.1.2 '' ball 0 1 := fun i ↦ (hpt i).1
  have hdisj : ∀ {k k' : ℕ} {a : K.OrdCell k} {a' : K.OrdCell k'} {y : X},
      y ∈ K.ordMap k a '' ball 0 1 → y ∈ K.ordMap k' a' '' ball 0 1 →
        (⟨k, a⟩ : Σ n, K.OrdCell n) = ⟨k', a'⟩ := by
    rintro k k' a a' y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    have h1 : K.ordMap k a x ∈ K.openCell k a.1 := (K.cells k).ordMap_mem_openCell a hx
    have h2 : K.ordMap k' a' x' ∈ K.openCell k' a'.1 := (K.cells k').ordMap_mem_openCell a' hx'
    rw [hxx'] at h2
    obtain rfl : k = k' := by
      by_contra hk
      exact disjoint_left.1 (K.disjoint_openCell (j := a.1) (j' := a'.1)
        (fun h ↦ hk (congrArg Sigma.fst h))) h1 h2
    rw [(K.cells k).ordMap_injOn hx hx' hxx'.symm |>.1]
  have hpt_eq : ∀ (i i' : J) {k : ℕ} {a : K.OrdCell k},
      pt i ∈ K.ordMap k a '' ball 0 1 → pt i' ∈ K.ordMap k a '' ball 0 1 → i = i' := by
    intro i i' k a hi hi'
    exact Subtype.ext ((hdisj (hcell i) hi).trans (hdisj (hcell i') hi').symm)
  have hclosed : ∀ Q ⊆ range pt, IsClosed Q := by
    intro Q hQ
    refine K.isClosed_of_inter Q (hQ.trans (range_subset_iff.2 fun i ↦ hSC (hpt i).2))
      fun k ↦ ?_
    induction k with
    | zero =>
      convert isClosed_empty
      rw [K.skeletonLT_zero, eq_empty_iff_forall_notMem]
      rintro x ⟨hxQ, hxD⟩
      obtain ⟨i, rfl⟩ := hQ hxQ
      obtain ⟨x, hx, hxe⟩ := hcell i
      have h1 : K.ordMap i.1.1 i.1.2 x ∈ K.openCell i.1.1 i.1.2.1 :=
        (K.cells _).ordMap_mem_openCell _ hx
      rw [hxe] at h1
      exact disjoint_left.1 (K.disjoint_openCell_base _ _) h1 hxD
    | succ k ih =>
      refine (K.cells k).isClosed_of _ inter_subset_right
        (by rwa [inter_assoc, inter_eq_right.2 (K.skeletonLT_subset_succ k)])
        fun j ↦ isClosed_of_isClosed_slices fun g ↦ ?_
      have hslice : {x : CubeDisk k | (g, x) ∈
          {p : G × CubeDisk k | p.1 • (K.cells k).charMap j p.2 ∈ Q ∩ K.skeletonLT (k + 1)}} =
          {x | g • (K.cells k).charMap j x ∈ Q ∩ K.skeletonLT k} ∪
            {x | ‖(x : Fin k → ℝ)‖ < 1 ∧ g • (K.cells k).charMap j x ∈ Q} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
        refine ⟨fun ⟨h1, _⟩ ↦ ?_, ?_⟩
        · rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
          · exact .inr ⟨hx, h1⟩
          · exact .inl ⟨h1, (K.cells k).smul_mem_base g _
              ((K.cells k).charMap_mem_base j x hx)⟩
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩) <;>
            exact ⟨h1, (K.cells k).smul_charMap_mem j g x⟩
      rw [hslice]
      refine (ih.preimage
        ((continuous_const_smul g).comp ((K.cells k).charMap j).continuous)).union ?_
      -- the second part has at most one point
      refine Set.Subsingleton.isClosed fun x hx x' hx' ↦ ?_
      have hb : ∀ {z : CubeDisk k}, ‖(z : Fin k → ℝ)‖ < 1 → (z : Fin k → ℝ) ∈ ball 0 1 :=
        fun hz ↦ mem_ball_zero_iff.2 hz
      have hmem : ∀ {z : CubeDisk k}, ‖(z : Fin k → ℝ)‖ < 1 →
          g • (K.cells k).charMap j z ∈
            K.ordMap k ⟨j, (g : G ⧸ (K.cells k).isotropy j)⟩ '' ball 0 1 := fun {z} hz ↦
        ⟨z, hb hz, (K.cells k).ordMap_mk j g z⟩
      obtain ⟨i, hi⟩ := hQ hx.2
      obtain ⟨i', hi'⟩ := hQ hx'.2
      have := hpt_eq i i' (by rw [hi]; exact hmem hx.1) (by rw [hi']; exact hmem hx'.1)
      subst this
      have h2 : g • (K.cells k).charMap j x = g • (K.cells k).charMap j x' := hi.symm.trans hi'
      exact (K.cells k).ordMap_injOn (i := ⟨j, (g : G ⧸ (K.cells k).isotropy j)⟩)
        (hb hx.1) (hb hx'.1) (by rw [(K.cells k).ordMap_mk, (K.cells k).ordMap_mk, h2])
        |>.2 |> Subtype.ext
  have hPc : IsCompact (range pt) :=
    hS.of_isClosed_subset (hclosed _ Subset.rfl) (range_subset_iff.2 fun i ↦ (hpt i).2)
  have : CompactSpace (range pt) := isCompact_iff_compactSpace.1 hPc
  have : DiscreteTopology (range pt) := by
    refine discreteTopology_iff_forall_isClosed.2 fun T ↦ ?_
    have : T = (↑) ⁻¹' ((↑) '' T : Set X) := (Subtype.val_injective.preimage_image T).symm
    rw [this]
    exact (hclosed _ (by rintro _ ⟨t, -, rfl⟩; exact t.2)).preimage continuous_subtype_val
  have : Finite (range pt) := finite_of_compact_of_discrete
  have hinj : Function.Injective pt := fun i i' h ↦
    hpt_eq i i' (hcell i) (by rw [← h]; exact hcell i)
  have : Finite J := Finite.of_injective (rangeFactorization pt)
    fun i i' h ↦ hinj (congrArg Subtype.val h)
  have hJ : J.Finite := toFinite J
  refine ⟨hJ.toFinset, fun x hx ↦ ?_⟩
  rcases K.mem_iff.1 (hSC hx) with h | ⟨n, j, g, z, hz, rfl⟩
  · exact .inl h
  · refine .inr (mem_biUnion (x := (⟨n, ⟨j, (g : G ⧸ K.isotropy n j)⟩⟩ : Σ n, K.OrdCell n))
      (hJ.mem_toFinset.2 ⟨_, ⟨z, mem_ball_zero_iff.2 hz, (K.cells n).ordMap_mk j g z⟩, hx⟩)
      ⟨z, mem_ball_zero_iff.2 hz, (K.cells n).ordMap_mk j g z⟩)

/-- **A relative `G`-complex of a discrete group is a classical relative CW complex**, with the
ordinary cells `(j, gH_j)` and the characteristic maps `x ↦ g • φ_j x`. -/
@[instance_reducible]
def toRelCWComplex [DiscreteTopology G] [ContinuousSMul G X] : Topology.RelCWComplex C D where
  cell n := K.OrdCell n
  map n i := (K.cells n).ordPEquiv i
  source_eq _ _ := rfl
  continuousOn n i := (K.cells n).continuousOn_ordMap i
  continuousOn_symm n i := (K.cells n).continuousOn_ordPEquiv_symm (K.isClosed_skeletonLT n) i
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, i'⟩ - hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    change K.ordMap m i' x' = K.ordMap n i x at hxx'
    have h2 : K.ordMap m i' x' ∈ K.openCell m i'.1 := (K.cells m).ordMap_mem_openCell i' hx'
    rw [hxx'] at h2
    obtain rfl : n = m := by
      by_contra hk
      exact disjoint_left.1 (K.disjoint_openCell (j := i.1) (j' := i'.1)
        (fun h ↦ hk (congrArg Sigma.fst h))) ((K.cells n).ordMap_mem_openCell i hx) h2
    exact hne (by rw [((K.cells n).ordMap_injOn hx' hx hxx').1])
  disjointBase' n i := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact disjoint_left.1 (K.disjoint_openCell_base n i.1) ((K.cells n).ordMap_mem_openCell i hx)
  mapsTo n i := by
    classical
    have hcpt : IsCompact (K.ordMap n i '' sphere 0 1) :=
      (isCompact_sphere 0 1).image_of_continuousOn
        ((K.cells n).continuousOn_ordMap i |>.mono sphere_subset_closedBall)
    have hsub : K.ordMap n i '' sphere 0 1 ⊆ K.skeletonLT n := by
      rintro _ ⟨x, hx, rfl⟩
      exact (K.cells n).ordMap_mem_base i hx
    obtain ⟨I, hI⟩ := K.exists_finset_ordCell_of_isCompact hcpt
      (hsub.trans (K.skeletonLT_subset n))
    refine ⟨fun m ↦ I.preimage (Sigma.mk m) sigma_mk_injective.injOn, fun x hx ↦ ?_⟩
    rcases hI (mem_image_of_mem _ hx) with h | h
    · exact .inl h
    · obtain ⟨⟨m, a⟩, ha, y, hy, hya⟩ := mem_iUnion₂.1 h
      refine .inr (mem_iUnion₂.2 ⟨m, ?_, mem_iUnion₂.2 ⟨a, ?_, y, ball_subset_closedBall hy, hya⟩⟩)
      · by_contra hm
        exact disjoint_left.1 (K.disjoint_openCell_skeletonLT (not_lt.1 hm) a.1)
          (hya ▸ (K.cells m).ordMap_mem_openCell a hy) (hsub (mem_image_of_mem _ hx))
      · simpa using ha
  closed' S hSC := by
    rintro ⟨hcell, hD⟩
    refine K.isClosed_of_inter S hSC fun k ↦ ?_
    induction k with
    | zero => rwa [K.skeletonLT_zero]
    | succ k ih =>
      refine (K.cells k).isClosed_of _ inter_subset_right
        (by rwa [inter_assoc, inter_eq_right.2 (K.skeletonLT_subset_succ k)])
        fun j ↦ isClosed_of_isClosed_slices fun g ↦ ?_
      let a : K.OrdCell k := ⟨j, (g : G ⧸ K.isotropy k j)⟩
      have hslice : {x : CubeDisk k | (g, x) ∈
          {p : G × CubeDisk k | p.1 • (K.cells k).charMap j p.2 ∈ S ∩ K.skeletonLT (k + 1)}} =
          (fun x : CubeDisk k ↦ K.ordMap k a x) ⁻¹' (S ∩ K.ordMap k a '' closedBall 0 1) := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
        have e : K.ordMap k a x = g • (K.cells k).charMap j x := (K.cells k).ordMap_mk j g x
        rw [e]
        exact ⟨fun h ↦ ⟨h.1, x, x.2, (K.cells k).ordMap_mk j g x⟩,
          fun h ↦ ⟨h.1, (K.cells k).smul_charMap_mem j g x⟩⟩
      rw [hslice]
      exact (hcell k a).preimage ((K.cells k).continuousOn_ordMap a |>.domRestrict)
  isClosedBase := K.isClosed_base
  union' := by
    refine Subset.antisymm (union_subset K.base_subset (iUnion₂_subset fun n i ↦ ?_)) ?_
    · rintro _ ⟨x, -, rfl⟩
      exact K.skeletonLT_subset _ ((K.cells n).ordMap_mem i x)
    · intro y hy
      rcases K.mem_iff.1 hy with h | ⟨n, j, g, z, hz, rfl⟩
      · exact .inl h
      · exact .inr (mem_iUnion₂.2 ⟨n, ⟨j, (g : G ⧸ K.isotropy n j)⟩, z, z.2,
          (K.cells n).ordMap_mk j g z⟩)

variable [DiscreteTopology G] [ContinuousSMul G X]

theorem toRelCWComplex_map (n : ℕ) (i : K.OrdCell n) (x : Fin n → ℝ) :
    letI := K.toRelCWComplex
    Topology.RelCWComplex.map (C := C) n i x = K.ordMap n i x := rfl

/-- The skeleta of the classical structure are the skeleta of `K`. -/
theorem coe_skeletonLT_toRelCWComplex [T2Space X] (n : ℕ) :
    letI := K.toRelCWComplex
    (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X) = K.skeletonLT n := by
  let := K.toRelCWComplex
  ext x
  rw [SetLike.mem_coe, Topology.RelCWComplex.mem_skeletonLT_iff]
  constructor
  · rintro (h | ⟨m, hm, i, y, hy, rfl⟩)
    · exact K.base_subset_skeletonLT n h
    · exact K.skeletonLT_mono (by exact_mod_cast hm) ((K.cells m).ordMap_mem i y)
  · intro hx
    rcases K.mem_base_or_exists_mem_openCell hx with h | ⟨m, hm, j, g, z, hz, rfl⟩
    · exact .inl h
    · exact .inr ⟨m, by exact_mod_cast hm, ⟨j, (g : G ⧸ K.isotropy m j)⟩, z,
        mem_ball_zero_iff.2 hz, (K.cells m).ordMap_mk j g z⟩

end RelGCWComplex

/-! ### Orbit spaces -/

section Orbit

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The projection onto the orbit space. -/
def toOrbit (G : Type u) [Group G] {X : Type u} [MulAction G X] : X → orbitRel.Quotient G X :=
  Quotient.mk _

omit [TopologicalSpace G] in
theorem isQuotientMap_toOrbit : IsQuotientMap (toOrbit G : X → orbitRel.Quotient G X) :=
  isQuotientMap_quotient_mk'

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem toOrbit_smul (g : G) (x : X) : toOrbit G (g • x) = toOrbit G x :=
  Quotient.sound (s := orbitRel G X) ⟨g, rfl⟩

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem toOrbit_preimage_image {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    toOrbit G ⁻¹' (toOrbit G '' S) = S := by
  ext x
  refine ⟨fun ⟨y, hy, e⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨g, rfl⟩ : ∃ g : G, g • y = x := Quotient.exact e.symm
  exact h g _ hy

omit [TopologicalSpace G] in
theorem isClosed_image_toOrbit {S : Set X} (h : ∀ g : G, ∀ x ∈ S, g • x ∈ S) (hs : IsClosed S) :
    IsClosed (toOrbit G '' S) := by
  rw [← isQuotientMap_toOrbit.isClosed_preimage, toOrbit_preimage_image h]
  exact hs

/-- The orbit space of a cell attachment: cells `G/H_j × Dⁿ` become cells `Dⁿ`, here with the
trivial action of the trivial group. -/
def GCellAttachment.toOrbitSpace {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, w} G A B n) :
    GCellAttachment.{u, u, w} PUnit.{u + 1} (toOrbit G '' A) (toOrbit G '' B) n where
  ι := c.ι
  isotropy _ := ⊤
  isClosed_isotropy _ := isClosed_univ
  charMap j := ⟨fun x ↦ toOrbit G (c.charMap j x),
    isQuotientMap_toOrbit.continuous.comp (c.charMap j).continuous⟩
  smul_charMap _ _ _ _ := rfl
  subset := image_mono c.subset
  smul_mem_base _ _ hx := hx
  smul_charMap_mem j _ x := ⟨_, c.charMap_mem j x, rfl⟩
  charMap_mem_base j x hx := ⟨_, c.charMap_mem_base j x hx, rfl⟩
  charMap_notMem_base j x hx h := by
    have h' : c.charMap j x ∈ toOrbit G ⁻¹' (toOrbit G '' A) := h
    rw [toOrbit_preimage_image c.smul_mem_base] at h'
    exact c.charMap_notMem_base j x hx h'
  injective := by
    intro j k _ _ x y hx hy e
    obtain ⟨g, hg⟩ : ∃ g : G, g • c.charMap k y = c.charMap j x :=
      Quotient.exact (show toOrbit G (c.charMap j x) = toOrbit G (c.charMap k y) from e)
    obtain ⟨hj, he, -⟩ := c.injective hx hy ((one_smul G _).trans hg.symm)
    exact ⟨hj, he, Subgroup.mem_top _⟩
  exists_eq := by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨j, g, y, hy, rfl⟩ := c.exists_eq x hx (fun ha ↦ h ⟨x, ha, rfl⟩)
    exact ⟨j, 1, y, hy, (toOrbit_smul g _).symm⟩
  isClosed_of S hs hA hcell := by
    rw [← isQuotientMap_toOrbit.isClosed_preimage]
    refine c.isClosed_of _ ?_ ?_ fun j ↦ ?_
    · have hb := preimage_mono (f := toOrbit G) hs
      rwa [toOrbit_preimage_image (fun g x hx ↦ c.smul_mem (g := g) hx)] at hb
    · have h := hA.preimage (isQuotientMap_toOrbit (G := G) (X := X)).continuous
      rwa [preimage_inter, toOrbit_preimage_image c.smul_mem_base] at h
    · have h := (hcell j).preimage (f := fun p : G × CubeDisk n ↦ ((1 : PUnit.{u + 1}), p.2))
        (continuous_const.prodMk continuous_snd)
      have h' : {p : G × CubeDisk n | toOrbit G (c.charMap j p.2) ∈ S} =
          {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ toOrbit G ⁻¹' S} := by
        ext p
        exact (congrArg (· ∈ S) (toOrbit_smul p.1 (c.charMap j p.2))).symm.to_iff
      rw [← h']
      exact h

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex.{u, u} G C D)

/-- The orbit space of a relative `G`-complex as a complex for the trivial group. -/
@[simps]
def toOrbitSpace : RelGCWComplex PUnit.{u + 1} (toOrbit G '' C) (toOrbit G '' D) where
  skeletonLT i := toOrbit G '' K.skeletonLT i
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment i := (K.cells i).toOrbitSpace.isGCellAttachment
  isClosed_base := isClosed_image_toOrbit (fun g _ h ↦ K.smul_mem_base g h) K.isClosed_base
  iUnion_skeletonLT := by rw [← image_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter S hS h := by
    rw [← isQuotientMap_toOrbit.isClosed_preimage]
    refine K.isClosed_of_inter _ ?_ fun i ↦ ?_
    · have hb := preimage_mono (f := toOrbit G) hS
      rwa [toOrbit_preimage_image (fun g x hx ↦ K.smul_mem g hx)] at hb
    · have h' := (h i).preimage (isQuotientMap_toOrbit (G := G) (X := X)).continuous
      rwa [preimage_inter, toOrbit_preimage_image (fun g x hx ↦ K.smul_mem_skeletonLT g hx)] at h'

/-- **The orbit pair of a relative `G`-complex is a relative CW complex**, with the images of the
skeleta as its skeleta (tom Dieck II(1.17), Exercise 2). -/
theorem exists_orbitRelCW [T2Space (orbitRel.Quotient G X)] :
    ∃ _ : RelCWComplex (toOrbit G '' C) (toOrbit G '' D), ∀ i : ℕ,
      (RelCWComplex.skeletonLT (toOrbit G '' C) (i : ℕ∞) : Set _) = toOrbit G '' K.skeletonLT i :=
  have : ContinuousSMul PUnit.{u + 1} (orbitRel.Quotient G X) := ⟨continuous_snd⟩
  ⟨K.toOrbitSpace.toRelCWComplex, K.toOrbitSpace.coe_skeletonLT_toRelCWComplex⟩

end RelGCWComplex

end Orbit

end TopComb
