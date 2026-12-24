module

public import TopComb.AdditiveInvariant.GComplex.Objects
public import TopComb.EquivariantRetracts.FiniteComplex

/-!
# Compact subsets of `G`-complexes lie in finite subcomplexes

Let `G` be a compact group and `X` a `G`-complex.

* `RelGCWComplex.exists_isSubcomplex_of_isCompact`: every compact subset of `X` is contained in a
  subcomplex with finitely many cells. T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
  II (1.6)(iv), p. 99, states that it meets only finitely many open cells
  (`RelGCWComplex.exists_finset_of_isCompact`); here one adds the cells which meet the boundaries of
  these cells;
* `RelGCWComplex.exists_isENR_fixedSubMulAction`: if `G` is a Lie group and `H` a subgroup, every
  compact subset of the fixed point set `X^H` is contained in a subset of `X^H` which is a Euclidean
  neighborhood retract, since finite `G`-complexes are `G`-ENRs.
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

universe u v

namespace RelGCWComplex

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C : Set X} (K : GCWComplex G C)

omit [ContinuousSMul G X] in
/-- The union of finitely many subcomplexes with finitely many cells is one. -/
private theorem isSubcomplex_finite_iUnion {ι : Type*} [Finite ι] {E : ι → Set X}
    (hE : ∀ i, K.IsSubcomplex (E i) ∅) (hf : ∀ i, {p : K.Cells | p.openCell ⊆ E i}.Finite) :
    K.IsSubcomplex (⋃ i, E i) ∅ ∧ {p : K.Cells | p.openCell ⊆ ⋃ i, E i}.Finite := by
  have h := IsSubcomplex.iUnion hE (by simp)
  rw [iUnion_empty] at h
  refine ⟨h, (Set.finite_iUnion hf).subset fun p hp ↦ ?_⟩
  obtain ⟨x, hx⟩ := Cells.openCell_nonempty p
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hp hx)
  exact mem_iUnion.2 ⟨i, (hE i).openCell_subset ⟨x, hx, hi⟩⟩

/-- The closed cells are compact, for a compact group. -/
theorem isCompact_closedCell [CompactSpace G] (n : ℕ) (j : K.cell n) :
    IsCompact (K.closedCell n j) := by
  have : CompactSpace (CubeDisk n) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact isCompact_range ((K.cells n).continuous_cellMap j)

/-- Every closed cell lies in a subcomplex with finitely many cells. -/
theorem exists_isSubcomplex_closedCell [CompactSpace G] [IsTopologicalGroup G] (n : ℕ)
    (j : K.cell n) : ∃ E : Set X, K.IsSubcomplex E ∅ ∧ K.closedCell n j ⊆ E ∧
      {p : K.Cells | p.openCell ⊆ E}.Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  -- the boundary of the cell
  have hB : IsCompact (K.closedCell n j ∩ K.skeletonLT n) :=
    (K.isCompact_closedCell n j).inter_right (K.isClosed_skeletonLT n)
  obtain ⟨I, hI⟩ := K.exists_finset_of_isCompact hB
    (inter_subset_right.trans (K.skeletonLT_subset n))
  let I' := {i : I // i.1.1 < n}
  choose F hF hcF hfF using fun i : I' ↦ ih i.1.1.1 i.2 i.1.1.2
  obtain ⟨hE, hEf⟩ := K.isSubcomplex_finite_iUnion hF hfF
  have hBE : K.closedCell n j ∩ K.skeletonLT n ⊆ ⋃ i, F i := by
    intro x hx
    rcases hI hx with h | h
    · exact h.elim
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
      have hin : i.1 < n := (K.mem_skeletonLT_of_mem_openCell hxi).1 hx.2
      exact mem_iUnion.2 ⟨⟨⟨i, hi⟩, hin⟩,
        hcF ⟨⟨i, hi⟩, hin⟩ ((K.cells i.1).openCell_subset_closedCell i.2 hxi)⟩
  have hcell : ∀ x ∈ K.closedCell n j, x ∉ K.skeletonLT n → x ∈ K.openCell n j := by
    rintro _ ⟨p, rfl⟩ hp
    rcases CubeDisk.norm_lt_one_or_eq_one p.2 with h | h
    · exact (K.cells n).smul_charMap_mem_openCell j p.1 h
    · exact absurd ((K.cells n).smul_mem_base p.1 _ ((K.cells n).charMap_mem_base j p.2 h)) hp
  have hmeet : ∀ p : K.Cells, (p.openCell ∩ ((⋃ i, F i) ∪ K.closedCell n j)).Nonempty →
      p = ⟨n, j⟩ ∨ (p.openCell ∩ ⋃ i, F i).Nonempty := by
    rintro p ⟨x, hxp, hx | hx⟩
    · exact .inr ⟨x, hxp, hx⟩
    · by_cases hxn : x ∈ K.skeletonLT n
      · exact .inr ⟨x, hxp, hBE ⟨hx, hxn⟩⟩
      · exact .inl (Cells.eq_of_mem hxp (q := ⟨n, j⟩) (hcell x hx hxn))
  refine ⟨(⋃ i, F i) ∪ K.closedCell n j, ⟨union_subset hE.subset (K.closedCell_subset n j),
    inter_empty _, isClosed_empty, ?_, fun m i hi ↦ ?_⟩, subset_union_right,
      ((finite_singleton (⟨n, j⟩ : K.Cells)).union hEf).subset fun p hp ↦ ?_⟩
  · rintro g x (hx | ⟨p, rfl⟩)
    · exact .inl (hE.smul_mem g x hx)
    · exact .inr ⟨(g * p.1, p.2), mul_smul g p.1 _⟩
  · rcases hmeet ⟨m, i⟩ hi with h | h
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := eq_of_heq h
      exact subset_union_right
    · exact (hE.closedCell_subset m i h).trans subset_union_left
  · obtain ⟨x, hx⟩ := Cells.openCell_nonempty p
    rcases hmeet p ⟨x, hx, hp hx⟩ with h | h
    · exact .inl h
    · exact .inr (hE.openCell_subset h)

/-- **A compact subset of a `G`-complex lies in a finite subcomplex**, for a compact group `G`. -/
theorem exists_isSubcomplex_of_isCompact [CompactSpace G] [IsTopologicalGroup G] {S : Set X}
    (hS : IsCompact S) (hSC : S ⊆ C) : ∃ E : Set X, K.IsSubcomplex E ∅ ∧ S ⊆ E ∧
      {p : K.Cells | p.openCell ⊆ E}.Finite := by
  obtain ⟨I, hI⟩ := K.exists_finset_of_isCompact hS hSC
  choose F hF hcF hfF using fun i : I ↦ K.exists_isSubcomplex_closedCell i.1.1 i.1.2
  obtain ⟨hE, hEf⟩ := K.isSubcomplex_finite_iUnion hF hfF
  refine ⟨_, hE, fun x hx ↦ ?_, hEf⟩
  rcases hI hx with h | h
  · exact h.elim
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hcF ⟨i, hi⟩ ((K.cells i.1).openCell_subset_closedCell i.2 hxi)⟩

/-- A subcomplex with finitely many cells is a `G`-ENR, for a compact Lie group `G`. -/
theorem IsSubcomplex.isGENR [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : GCWComplex G (univ : Set X)} {E : Set X} (hE : K.IsSubcomplex E ∅)
    (hf : {p : K.Cells | p.openCell ⊆ E}.Finite) : IsGENR G (toSubMulAction K hE) := by
  have := hG.isTopologicalGroup
  obtain ⟨e, -⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hE.toSubMulAction)
    hE.toRelGCWComplex
  obtain ⟨e', -⟩ := hE.exists_cellsEquiv
  have : Finite {p : K.Cells // p.openCell ⊆ E} := hf
  let L : GCWComplex G (univ : Set hE.toSubMulAction) :=
    (RelGCWComplex.toSubtype (S := hE.toSubMulAction) hE.toRelGCWComplex).copy rfl
      preimage_empty.symm
  have : Finite L.Cells := Finite.of_equiv _ (e.trans e').symm
  exact isGENR_of_finite hG L

/-- Let `X` be a `G`-complex for a compact Lie group `G`. Every compact subset of the fixed point
set `X^H` is contained in a subset of `X^H` which is a Euclidean neighborhood retract. -/
theorem exists_isENR_fixedSubMulAction [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (K : GCWComplex G (univ : Set X))
    (H : Subgroup G) {S : Set (fixedSubMulAction H X)} (hS : IsCompact S) :
    ∃ F : Set (fixedSubMulAction H X), S ⊆ F ∧ IsENR F := by
  have := hG.isTopologicalGroup
  obtain ⟨E, hE, hSE, hf⟩ := K.exists_isSubcomplex_of_isCompact
    (hS.image continuous_subtype_val) (subset_univ _)
  refine ⟨{x | (x : X) ∈ E}, fun x hx ↦ hSE ⟨x, hx, rfl⟩, ?_⟩
  refine ((hE.isGENR hG hf).fixedPoints H).isENR.of_homeomorph
    { toFun := fun x ↦ ⟨⟨x.1.1, fun h hh ↦ congrArg Subtype.val (x.2 h hh)⟩, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, fun h hh ↦ Subtype.ext (x.1.2 h hh)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end RelGCWComplex

end TopComb
