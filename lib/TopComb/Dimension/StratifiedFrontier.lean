module

public import TopComb.Dimension.InductiveEquality
public import TopComb.Dimension.OrbitSpace

/-!
# Small frontiers on countably many locally closed strata

In each stratum of dimension at most n, choose one piece of a decomposition into
n + 1 zero-dimensional sets. Since the strata are disjoint and locally closed,
the union of the chosen pieces is itself zero-dimensional. A frontier avoiding
that union has dimension strictly less than n in each stratum.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {K W : Set X}

/-- A closed set has arbitrarily small neighbourhoods with frontier disjoint
from any prescribed zero-dimensional subspace, even if that subspace is dense. -/
theorem exists_open_frontier_avoiding {A : Set X} (ha : HasCoveringDimLE A 0)
    (hk : IsClosed K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ Disjoint (frontier U) A := by
  let _ := metrizableSpaceMetric X
  obtain ⟨M, hm, hkm, hmw⟩ := normal_exists_closure_subset hk hw hs
  obtain ⟨L, hl, hkl, hlm⟩ := normal_exists_closure_subset hk hm hkm
  obtain ⟨P, hp, hP, hQ⟩ :=
    (hasCoveringDimLE_zero_iff_ultranormalSpace.mp ha).exists_isClopen_of_disjoint
      (isClosed_closure.preimage (continuous_subtype_val (p := fun x => x ∈ A)))
      (hm.isClosed_compl.preimage continuous_subtype_val)
      (disjoint_left.mpr fun _ hx hy => hy (hlm hx))
  have hsep : SeparatedNhds (Subtype.val '' P : Set X) (Subtype.val '' Pᶜ) := by
    refine separatedNhds_iff_disjoint.mpr (completely_normal (disjoint_left.mpr ?_)
      (disjoint_right.mpr ?_))
    · rintro _ hx ⟨a, ha', rfl⟩
      apply ha'
      rw [← hp.isClosed.closure_eq, IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      exact hx
    · rintro _ hx ⟨a, ha', rfl⟩
      suffices a ∈ Pᶜ from this ha'
      rw [← hp.isOpen.isClosed_compl.closure_eq,
        IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      exact hx
  obtain ⟨B, C, hb, hc, hpB, hqC, hbc⟩ := hsep
  let U := L ∪ (M ∩ B)
  have hu : IsOpen U := hl.union (hm.inter hb)
  have hum : U ⊆ M := union_subset (subset_closure.trans hlm) inter_subset_left
  refine ⟨U, hu, hkl.trans subset_union_left, (closure_mono hum).trans hmw, ?_⟩
  refine disjoint_left.mpr fun x hx hxa => ?_
  let a : A := ⟨x, hxa⟩
  by_cases hh : a ∈ P
  · have hxm : x ∈ M := Classical.byContradiction fun h => disjoint_left.mp hQ hh h
    exact hx.2 (hu.interior_eq.symm ▸ Or.inr ⟨hxm, hpB (mem_image_of_mem _ hh)⟩)
  · have hxc : x ∈ C := hqC (mem_image_of_mem _ (show a ∈ Pᶜ from hh))
    have hcl : closure U ⊆ closure L ∪ Cᶜ :=
      closure_minimal (union_subset_union subset_closure
        (inter_subset_right.trans (disjoint_left.mp hbc)))
        (isClosed_closure.union hc.isClosed_compl)
    exact hh (hP ((hcl hx.1).resolve_right fun h => h hxc))

variable [SeparableSpace X] {ι : Type*} [Countable ι]

/-- Simultaneous frontier bounds on disjoint locally closed subspaces. Each bound
may be zero, in which case the frontier misses that subspace altogether. -/
theorem exists_open_stratified_frontier (S : ι → Set X) (hc : ∀ i, IsLocallyClosed (S i))
    (hp : Pairwise (fun i j => Disjoint (S i) (S j))) (n : ι → ℕ)
    (hd : ∀ i, HasCoveringDimLE (S i) (n i))
    (hk : IsClosed K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧
      ∀ i, HasCoveringDimLT (frontier U ∩ S i : Set X) (n i) := by
  let _ := metrizableSpaceMetric X
  have := UniformSpace.secondCountable_of_separable X
  choose Z hZ hz using fun i =>
    (hasCoveringDimLT_iff_exists_zeroDimensional_cover (n := n i + 1)).mp (hd i)
  have hz' (i) (k) : HasCoveringDimLE (Z i k) 0 := by
    have := hz i k
    exact hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace _
  let A := ⋃ i, (Subtype.val '' Z i 0 : Set X)
  have ha : HasCoveringDimLE A 0 := by
    let F i := ((↑) : A → X) ⁻¹' S i
    refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := F)
      (fun i => (hc i).preimage continuous_subtype_val) (eq_univ_of_forall fun x => ?_)
      fun i => ?_
    · obtain ⟨i, y, _, he⟩ := mem_iUnion.mp x.2
      exact mem_iUnion.mpr ⟨i, show x.val ∈ S i from he ▸ y.2⟩
    · let f : F i → S i := fun x => ⟨x.val.val, x.2⟩
      have he : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
        (show IsEmbedding (fun x : F i => x.val.val) from
          IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      refine (he.codRestrict (Z i 0) ?_).hasCoveringDimLE (hz' i 0)
      intro x
      obtain ⟨j, y, hy, heq⟩ := mem_iUnion.mp x.val.2
      have : j = i := by
        by_contra h
        exact disjoint_left.mp (hp h) y.2 (heq.symm ▸ x.2)
      subst j
      exact (Subtype.ext heq : y = f x) ▸ hy
  obtain ⟨U, hu, hku, huw, hdis⟩ := exists_open_frontier_avoiding ha hk hw hs
  refine ⟨U, hu, hku, huw, fun i => ?_⟩
  let f : ↥(frontier U ∩ S i) → S i := inclusion inter_subset_right
  refine hasCoveringDimLT_iff_exists_zeroDimensional_cover.mpr
    ⟨fun j => f ⁻¹' Z i j.succ, eq_univ_of_forall fun x => ?_, fun j => ?_⟩
  · obtain ⟨k, hk'⟩ := mem_iUnion.mp ((hZ i).ge (mem_univ (f x)))
    cases k using Fin.cases with
    | zero =>
      exact (disjoint_left.mp hdis x.2.1 (mem_iUnion.mpr ⟨i, f x, hk', rfl⟩)).elim
    | succ j => exact mem_iUnion.mpr ⟨j, hk'⟩
  · have he : IsEmbedding f := IsEmbedding.inclusion _
    exact zeroDimensionalSpace_of_hasCoveringDimLE_zero
      ((he.restrictPreimage _).hasCoveringDimLE (hz' i j.succ))

end TopComb
