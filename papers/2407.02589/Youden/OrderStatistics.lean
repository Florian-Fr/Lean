module

public import Youden.Samples
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Youden's probability in terms of consecutive order statistics -/

@[expose] public section

noncomputable section

namespace Youden

open MeasureTheory Set

/-- If no observation equals the mean, exactly `k` observations exceed it precisely
when it falls strictly between positions `k−1` and `k` of the decreasing, zero-indexed
sample. Equal observations away from the mean are allowed. -/
theorem above_card_eq_iff_between_orderStatistics {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (z : Fin n → ℝ) (hn : ∀ i, z i ≠ (∑ j, z j) / (n:ℝ)) :
    (above z).card = k ↔ (∑ j, z j) / (n:ℝ) ∈
      Ioo (z (Tuple.sortDesc z ⟨k, hkn⟩)) (z (Tuple.sortDesc z ⟨k-1, by omega⟩)) := by
  classical
  let mean := (∑ j, z j) / (n:ℝ)
  have hc : (Finset.univ.filter (fun i => mean < z (Tuple.sortDesc z i))).card = (above z).card :=
    Finset.card_equiv (Tuple.sortDesc z) (by simp [above, mean])
  have sorted (j : Fin n) : mean < z (Tuple.sortDesc z j) ↔ j.val < (above z).card := by
    rw [← hc]
    exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := j) (a := mean)
      (Tuple.antitone_sortDesc z)).symm
  let j : Fin n := ⟨k, hkn⟩
  have left : z (Tuple.sortDesc z j) < mean ↔ ¬ mean < z (Tuple.sortDesc z j) :=
    ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) (hn _)⟩
  change (above z).card = k ↔ z (Tuple.sortDesc z j) < mean ∧ mean < _
  rw [left, sorted, sorted]
  change (above z).card = k ↔ ¬k < (above z).card ∧ k-1 < (above z).card
  omega

/-- Youden's `P(n,k)` is the probability that the sample mean lies strictly
between the `k`th and `(k+1)`st largest observations. -/
theorem youden_eq_prob_between_orderStatistics {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    youden n k = gaussSamples n {z | (∑ j, z j) / (n:ℝ) ∈
      Ioo (z (Tuple.sortDesc z ⟨k, hkn⟩)) (z (Tuple.sortDesc z ⟨k-1, by omega⟩))} := by
  apply measure_congr
  filter_upwards [ae_samples_no_ties (n:=n) (by omega)] with z hz
  exact above_card_eq_iff_between_orderStatistics hk hkn z hz

end Youden
