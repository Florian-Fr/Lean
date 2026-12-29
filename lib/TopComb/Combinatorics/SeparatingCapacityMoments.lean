module

public import TopComb.Combinatorics.SeparatingCapacity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Expected numbers for separable dichotomies

Further numbers from T. M. Cover, *Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition*, IEEE Trans. Electronic Computers EC-14
(1965), 326–334, for the number `C(N, d) = TopComb.separableCount N d` of the separable dichotomies
of `N` vectors in general position in dimension `d`.

* `TopComb.tendsto_averageExtreme` (display (40)): if `N / d → β`, the average number
  `2 N C(N - 1, d - 1) / C(N, d)` of extreme vectors of a separable dichotomy, divided by `2 d`,
  tends to `min (β / 2) 1`, that is `β / 2` for `β ≤ 2` and `1` for `β ≥ 2`.
* `TopComb.separableCount_div_sub_succ` (display (21)): the probability
  `C(N, d) / 2 ^ N - C(N + 1, d) / 2 ^ (N + 1)` that a random dichotomy of a sequence of vectors is
  separable for the first `N` vectors and not for the first `N + 1` is `C(N - 1, d - 1) / 2 ^ N`.
* `TopComb.hasSum_mul_separableCount_sub` (display (22)): the expected value of this `N` is `2 d`.
* `TopComb.sum_mul_separableCount_sub_pred` (display (27)): for `N` vectors the expected value of
  the smallest dimension in which a random dichotomy is separable is `(N + 1) / 2`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace TopComb

/-- The average number of extreme vectors of a separable dichotomy of `N` vectors in general
position in dimension `d` (T. M. Cover 1965, display (39)). -/
def averageExtreme (N d : ℕ) : ℝ :=
  2 * N * separableCount (N - 1) (d - 1) / separableCount N d

theorem separableCount_pos (N : ℕ) {d : ℕ} (hd : 0 < d) : 0 < separableCount N d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  cases N with
  | zero => exact Nat.one_pos
  | succ n =>
    rw [separableCount, sum_range_succ', Nat.choose_zero_right]
    omega

/-- The average number of extreme vectors divided by `2 d`, in terms of the quotient of the numbers
of separable dichotomies in dimension `d - 1` and `d`. -/
theorem averageExtreme_div (N : ℕ) {d : ℕ} (hd : 0 < d) :
    averageExtreme N d / (2 * d) = (N : ℝ) / d *
      ((separableCount (N - 1) (d - 1) : ℝ) / separableCount (N - 1) d /
        (1 + (separableCount (N - 1) (d - 1) : ℝ) / separableCount (N - 1) d)) := by
  cases N with
  | zero => simp [averageExtreme]
  | succ n =>
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have h1 : (0 : ℝ) < separableCount n (m + 1) := by exact_mod_cast separableCount_pos n hd
    have h2 : (0 : ℝ) ≤ separableCount n m := Nat.cast_nonneg _
    have h3 : (separableCount n (m + 1) : ℝ) + separableCount n m ≠ 0 := by positivity
    rw [averageExtreme, separableCount_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast
    field_simp

/-- **The average number of extreme vectors** (T. M. Cover 1965, display (40)): if `d → ∞` and
`N / d → β`, the average number of extreme vectors of a separable dichotomy of `N` vectors in
general position in dimension `d`, divided by `2 d`, tends to `β / 2` for `β ≤ 2` and to `1` for
`β ≥ 2`. -/
theorem tendsto_averageExtreme {N : ℕ → ℕ} {β : ℝ}
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => averageExtreme (N d) d / (2 * d)) atTop (𝓝 (min (β / 2) 1)) := by
  have hN' : Tendsto (fun d => ((N d - 1 : ℕ) : ℝ) / d) atTop (𝓝 β) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (sub_zero β ▸ hN.sub h1) hN
      (fun d => ?_) fun d => ?_
    · dsimp only
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : N d ≤ N d - 1 + 1)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
  -- the limit of the quotient in `averageExtreme_div`
  have key : ∀ c : ℝ, 0 ≤ c → Tendsto (fun d => (separableCount (N d - 1) (d - 1) : ℝ) /
      separableCount (N d - 1) d) atTop (𝓝 c) → β * (c / (1 + c)) = min (β / 2) 1 →
      Tendsto (fun d => averageExtreme (N d) d / (2 * d)) atTop (𝓝 (min (β / 2) 1)) := by
    intro c hc h1 h2
    rw [← h2]
    refine (hN.mul (h1.div (h1.const_add 1) (by positivity))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact (averageExtreme_div (N d) hd).symm
  rcases le_or_gt β 2 with hβ | hβ
  · refine key 1 zero_le_one (tendsto_separableCount_pred_div_of_le_two hβ hN') ?_
    rw [min_eq_left (by linarith)]
    ring
  · have h3 : 0 < β - 1 := by linarith
    refine key (1 / (β - 1)) (by positivity)
      (tendsto_separableCount_pred_div_of_two_lt hβ hN') ?_
    rw [min_eq_right (by linarith)]
    have h4 : β ≠ 0 := by linarith
    have h5 : β - 1 ≠ 0 := h3.ne'
    have h6 : 1 + 1 / (β - 1) = β / (β - 1) := by
      field_simp
      ring
    rw [h6]
    field_simp

/-- For `β ≤ 2` the limit of `tendsto_averageExtreme` is `β / 2`. -/
theorem tendsto_averageExtreme_of_le_two {N : ℕ → ℕ} {β : ℝ} (hβ : β ≤ 2)
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => averageExtreme (N d) d / (2 * d)) atTop (𝓝 (β / 2)) := by
  have h := tendsto_averageExtreme hN
  rwa [min_eq_left (by linarith)] at h

/-- For `β ≥ 2` the limit of `tendsto_averageExtreme` is `1`. -/
theorem tendsto_averageExtreme_of_two_le {N : ℕ → ℕ} {β : ℝ} (hβ : 2 ≤ β)
    (hN : Tendsto (fun d => (N d : ℝ) / d) atTop (𝓝 β)) :
    Tendsto (fun d => averageExtreme (N d) d / (2 * d)) atTop (𝓝 1) := by
  have h := tendsto_averageExtreme hN
  rwa [min_eq_right (by linarith)] at h

/-- **The largest separable part of a random sequence** (T. M. Cover 1965, display (21)): for
`N ≥ 1` and `d ≥ 1` the fraction of the separable dichotomies of `N` vectors exceeds the fraction
for `N + 1` vectors by `C(N - 1, d - 1) / 2 ^ N`. -/
theorem separableCount_div_sub_succ {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    (separableCount N d : ℝ) / 2 ^ N - separableCount (N + 1) d / 2 ^ (N + 1) =
      (N - 1).choose (d - 1) / 2 ^ N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 : (separableCount (n + 1) (m + 1) : ℝ) =
      separableCount (n + 1) m + 2 * n.choose m := by
    rw [separableCount, separableCount, sum_range_succ, mul_add]
    push_cast
    ring
  rw [separableCount_succ (n + 1) m, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ _ (n + 1),
    Nat.cast_add]
  field_simp
  linarith

/-- For `N = 0` the difference of the fractions is `0`: one vector is separable in either class. -/
theorem separableCount_div_sub_succ_zero {d : ℕ} (hd : 0 < d) :
    (separableCount 0 d : ℝ) / 2 ^ 0 - separableCount (0 + 1) d / 2 ^ (0 + 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 : separableCount (0 + 1) (m + 1) = 2 := by
    rw [separableCount, sum_range_succ']
    simp
  rw [h1]
  simp [separableCount]

theorem hasSum_choose_div_two_pow (k : ℕ) :
    HasSum (fun n : ℕ => (n.choose k : ℝ) / 2 ^ n) 2 := by
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k (r := 1 / 2) (by norm_num)
  have h2 := h1.mul_left ((1 / 2 : ℝ) ^ k)
  have h3 : (1 / 2 : ℝ) ^ k * (1 / (1 - 1 / 2) ^ (k + 1)) = 2 := by
    have h4 : ((1 / 2 : ℝ)) ^ k ≠ 0 := by positivity
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
    field_simp
  rw [h3] at h2
  refine ((add_left_injective k).hasSum_iff fun n hn => ?_).1 (h2.congr_fun fun n => ?_)
  · have : n < k := by
      by_contra h
      exact hn ⟨n - k, by dsimp only; omega⟩
    rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_div]
  · rw [Function.comp_apply, pow_add, one_div_pow, one_div_pow]
    field_simp

/-- **The expected largest number of separable vectors is `2 d`** (T. M. Cover 1965, display (22)):
the numbers `N`, weighted with the probability that a random dichotomy of a sequence of vectors in
general position in dimension `d ≥ 1` is separable for the first `N` and not for the first `N + 1`
vectors, have the sum `2 d`. -/
theorem hasSum_mul_separableCount_sub {d : ℕ} (hd : 0 < d) :
    HasSum (fun N : ℕ => (N : ℝ) *
      ((separableCount N d : ℝ) / 2 ^ N - separableCount (N + 1) d / 2 ^ (N + 1))) (2 * d) := by
  rw [mul_comm]
  refine ((hasSum_choose_div_two_pow d).mul_left (d : ℝ)).congr_fun fun N => ?_
  cases N with
  | zero => simp [Nat.choose_eq_zero_of_lt hd]
  | succ n =>
    rw [separableCount_div_sub_succ n.succ_pos hd, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have h1 : ((n + 1 : ℕ) : ℝ) * n.choose m = (n + 1).choose (m + 1) * (m + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    rw [Nat.add_sub_cancel, ← mul_div_assoc, h1]
    ring

/-- **The expected dimension in which `N` vectors become separable** (T. M. Cover 1965, display
(27)): the dimensions `d ≤ N`, weighted with the probability that a random dichotomy of `N ≥ 1`
vectors in general position is separable in dimension `d` and not in dimension `d - 1`, have the sum
`(N + 1) / 2`. -/
theorem sum_mul_separableCount_sub_pred {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ range N, ((d + 1 : ℕ) : ℝ) *
      ((separableCount N (d + 1) : ℝ) / 2 ^ N - separableCount N d / 2 ^ N) = (N + 1) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h1 : ∀ d, (separableCount (n + 1) (d + 1) : ℝ) / 2 ^ (n + 1) -
      separableCount (n + 1) d / 2 ^ (n + 1) = n.choose d / 2 ^ n := fun d => by
    rw [separableCount, separableCount, sum_range_succ, mul_add, pow_succ]
    push_cast
    field_simp
    ring
  simp only [h1]
  -- the sum is unchanged if `d` is replaced by `n - d`
  set a := ∑ d ∈ range (n + 1), ((d + 1 : ℕ) : ℝ) * (n.choose d / 2 ^ n) with ha
  have h2 : a = ∑ d ∈ range (n + 1), ((n - d + 1 : ℕ) : ℝ) * (n.choose d / 2 ^ n) := by
    rw [ha, ← sum_range_reflect]
    refine sum_congr rfl fun d hd => ?_
    have hd := Nat.lt_succ_iff.1 (mem_range.1 hd)
    rw [Nat.add_sub_cancel, Nat.choose_symm hd]
  have h3 : a + a = n + 2 := by
    nth_rewrite 2 [h2]
    rw [ha, ← sum_add_distrib]
    have h4 : ∀ d ∈ range (n + 1), ((d + 1 : ℕ) : ℝ) * (n.choose d / 2 ^ n) +
        ((n - d + 1 : ℕ) : ℝ) * (n.choose d / 2 ^ n) = (n + 2) / 2 ^ n * n.choose d := by
      intro d hd
      have hd := Nat.lt_succ_iff.1 (mem_range.1 hd)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hd]
      push_cast
      ring
    rw [sum_congr rfl h4, ← mul_sum, SeparatingCapacity.sum_choose_cast]
    field_simp
  push_cast
  linarith

end TopComb
