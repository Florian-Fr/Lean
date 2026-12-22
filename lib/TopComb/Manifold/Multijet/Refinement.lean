module

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The Baire property for refinements of completely metrizable topologies

The strong Whitney topology is finer than the compact-open smooth topology.
For the Baire argument, it suffices that the finer topology has a neighborhood
basis of sets closed in the coarser topology.
-/

public section

open Filter Metric Set TopologicalSpace

namespace TopComb.Multijet

/-- A refinement of a completely metrizable topology is Baire if each point has a
neighborhood basis in the finer topology consisting of sets closed in the original one. -/
theorem baireSpace_of_refinement {S : Type*} [t : TopologicalSpace S]
    [IsCompletelyMetrizableSpace S] (u : TopologicalSpace S) (hle : u ≤ t)
    (h : ∀ (x : S) (A : Set S), A ∈ @nhds S u x →
      ∃ B ⊆ A, B ∈ @nhds S u x ∧ @IsClosed S t B) : @BaireSpace S u := by
  let := @upgradeIsCompletelyMetrizable S t _
  refine ⟨fun f ho hd x => (@mem_closure_iff_nhds S u _ _).mpr fun A hA => ?_⟩
  -- Use the complete metric only to control the size of each closed neighborhood.
  let r (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  let P (n : ℕ) := {p : S × Set S // p.2 ∈ @nhds S u p.1 ∧ @IsClosed S t p.2 ∧
    p.2 ⊆ closedBall p.1 (r n)}
  have shrink (n : ℕ) (y : S) (U : Set S) (hU : U ∈ @nhds S u y) :
      ∃ p : P n, p.val.2 ⊆ U := by
    have hr : 0 < r n := by unfold r; positivity
    have hb : closedBall y (r n) ∈ @nhds S u y := nhds_mono hle (closedBall_mem_nhds y hr)
    obtain ⟨B, hsub, hB, hc⟩ := h y _ (inter_mem hU hb)
    exact ⟨⟨(y, B), hB, hc, hsub.trans inter_subset_right⟩, hsub.trans inter_subset_left⟩
  -- Meet each dense open set inside the finer interior of the preceding neighborhood.
  have step (n : ℕ) (p : P n) : ∃ q : P (n + 1), q.val.2 ⊆ p.val.2 ∩ f n := by
    obtain ⟨y, hy, hi⟩ := (hd n).inter_nhds_nonempty
      ((@interior_mem_nhds S u _ _).mpr p.property.1)
    exact shrink _ y _ (inter_mem ((@mem_interior_iff_mem_nhds S u _ _).mp hi)
      ((ho n).mem_nhds hy))
  obtain ⟨p₀, hp₀⟩ := shrink 0 x A hA
  choose nextPoint hnext using step
  let F : ∀ n, P n := Nat.rec (motive := P) p₀ nextPoint
  let c (n : ℕ) := (F n).val.1
  let B (n : ℕ) := (F n).val.2
  have hmem (n : ℕ) : c n ∈ B n := @mem_of_mem_nhds S u _ _ (F n).property.1
  have hsub (n : ℕ) : B (n + 1) ⊆ B n ∩ f n := hnext n (F n)
  have hanti : Antitone B := antitone_nat_of_succ_le fun n => (hsub n).trans inter_subset_left
  have hc : CauchySeq c := by
    refine cauchySeq_of_le_geometric_two (C := 1) fun n => ?_
    rw [dist_comm]
    exact (F n).property.2.2 (hanti (Nat.le_succ n) (hmem (n + 1)))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  -- The centers need only converge for the coarser topology.
  let _ : TopologicalSpace S := t
  have hyB (n : ℕ) : y ∈ B n := (F n).property.2.1.mem_of_tendsto hy <|
    (eventually_ge_atTop n).mono fun m hm => hanti hm (hmem m)
  exact ⟨y, hp₀ (hyB 0), mem_iInter.mpr fun n => (hsub n (hyB (n + 1))).2⟩

end TopComb.Multijet
