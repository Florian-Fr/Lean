module

public import Minkowski.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace Minkowski
open scoped Pointwise
open Metric

/-- Requiring each summand to have the origin in its interior gives the same
realizations. A common thickening is possible because there are finitely many
face sums and every one of them is compact. -/
theorem RealizableIn.with_interior {α : Type*} [Fintype α] {Δ : Set (Finset α)} {d : ℕ}
    (h : RealizableIn Δ d) : ∃ (Q : α → Set (Fin d → ℝ)) (μ : Fin d → ℝ),
      Admissible Q ∧ (∀ i, 0 ∈ interior (Q i)) ∧ mcx Q μ = Δ := by
  classical
  obtain ⟨P, μ, hp, rfl⟩ := h
  let gap (σ : Finset α) : ℝ :=
    if σ ∈ mcx P μ then infDist μ (∑ i ∈ σ, P i) else 1
  have gap_pos (σ : Finset α) : 0 < gap σ := by
    unfold gap
    split_ifs with hface
    · have hz : (0 : Fin d → ℝ) ∈ ∑ i ∈ σ, P i := by
        simpa using Set.finsetSum_mem_finsetSum σ P (fun _ => 0) (fun i _ => (hp i).2.2)
      exact ((hp.compact_sum σ).isClosed.notMem_iff_infDist_pos ⟨_, hz⟩).mp hface
    · norm_num
  let δ := Finset.univ.inf' Finset.univ_nonempty gap
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun σ _ => gap_pos σ
  let r := δ / (Fintype.card α + 1)
  have hr : 0 < r := div_pos hδ (by positivity)
  let B := closedBall (0 : Fin d → ℝ) r
  have hB : (0 : Fin d → ℝ) ∈ B := mem_closedBall_self hr.le
  have incl (i : α) : P i ⊆ P i + B := fun x hx => ⟨x, hx, 0, hB, add_zero _⟩
  refine ⟨fun i => P i + B, μ, fun i => ⟨(hp i).1.add (convex_closedBall _ _),
    (hp i).2.1.add (isCompact_closedBall _ _), incl i (hp i).2.2⟩, ?_, ?_⟩
  · intro i
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (ball_mem_nhds 0 hr)
    exact fun x hx => ⟨0, (hp i).2.2, x, ball_subset_closedBall hx, zero_add _⟩
  · ext σ
    change (μ ∉ ∑ i ∈ σ, (P i + B)) ↔ μ ∉ ∑ i ∈ σ, P i
    refine ⟨fun hμ hsum => hμ (Set.finsetSum_subset_finsetSum σ _ _ (fun i _ => incl i) hsum), ?_⟩
    intro hface hsum
    rw [Finset.sum_add_distrib] at hsum
    obtain ⟨x, hx, b, hb, heq⟩ := hsum
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hb
    have hnorm : ‖∑ i ∈ σ, g i‖ ≤ (σ.card : ℝ) * r := by
      calc
        _ ≤ ∑ i ∈ σ, ‖g i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ σ, r := Finset.sum_le_sum fun i hi => by
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hg hi
        _ = _ := by simp
    have hlt : (σ.card : ℝ) * r < δ := by
      dsimp [r]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have hc : (σ.card : ℝ) ≤ Fintype.card α := by exact_mod_cast σ.card_le_univ
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hδ.le]
    have hmin : δ ≤ infDist μ (∑ i ∈ σ, P i) := by
      have hg := Finset.inf'_le (s := Finset.univ) gap (Finset.mem_univ σ)
      simpa [gap, (show σ ∈ mcx P μ from hface)] using hg
    have hdist := infDist_le_dist_of_mem (x := μ) hx
    rw [← heq, dist_eq_norm, add_sub_cancel_left] at hdist
    rw [heq] at hdist
    exact (not_lt_of_ge (hmin.trans (hdist.trans hnorm))) hlt

end Minkowski
