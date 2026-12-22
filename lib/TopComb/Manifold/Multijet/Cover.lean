module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Bases

/-! # Countable compact refinements of open covers -/

@[expose] public section

open Set Topology

namespace TopComb.Multijet

/-- An open set in a locally compact second countable space admits a countable compact cover
subordinate to a given open cover. Empty compact sets require no choice of a cover member. -/
theorem exists_subordinate_compact_cover {X ι : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {R : Set X} (hR : IsOpen R)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : R ⊆ ⋃ i, U i) :
    ∃ K : ℕ → Set X,
      (∀ n, IsCompact (K n) ∧ K n ⊆ R ∧ ((K n).Nonempty → ∃ i, K n ⊆ U i)) ∧
      ⋃ n, K n = R := by
  have : LocallyCompactSpace R := hR.locallyCompactSpace
  have hex (x : R) : ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ i, K ⊆ Subtype.val ⁻¹' U i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover x.2)
    obtain ⟨K, hK, hsub, hcomp⟩ := local_compact_nhds
      (((hU i).preimage continuous_subtype_val).mem_nhds hi)
    exact ⟨K, hK, hcomp, i, hsub⟩
  choose K hK hKcomp hKsub using hex
  obtain ⟨S, hSc, hSuniv⟩ := TopologicalSpace.countable_cover_nhds hK
  let P (s : Set R) := IsCompact s ∧ (s.Nonempty → ∃ i, s ⊆ Subtype.val ⁻¹' U i)
  have hP : ∃ s, P s := ⟨∅, isCompact_empty, by simp⟩
  obtain ⟨F, hF, hFuniv⟩ := (exists_seq_cover_iff_countable hP).2
    ⟨K '' S, hSc.image K, by rintro _ ⟨x, _, rfl⟩; exact ⟨hKcomp x, fun _ => hKsub x⟩,
      (sUnion_image K S).trans hSuniv⟩
  refine ⟨fun n => Subtype.val '' F n, fun n => ?_, ?_⟩
  · refine ⟨(hF n).1.image continuous_subtype_val, Subtype.coe_image_subset R _, ?_⟩
    intro hn
    obtain ⟨i, hi⟩ := (hF n).2 (image_nonempty.mp hn)
    exact ⟨i, image_subset_iff.2 hi⟩
  · rw [← image_iUnion, hFuniv, image_univ, Subtype.range_coe]

end TopComb.Multijet
