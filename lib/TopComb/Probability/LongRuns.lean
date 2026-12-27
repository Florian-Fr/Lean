module

public import TopComb.Probability.BernoulliSamples
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Long runs of consecutive elements outside a random sample

A random subset `S` of `{0, …, n - 1}`, drawn by independent trials with probability `p`, misses
many consecutive elements: `TopComb.FiniteSample.HasGapOfLength n k S` says that `k` consecutive
elements of `{0, …, n - 1}` are not in `S`. In terms of coin tosses these are `k` consecutive tails.

* `bernoulliProb_not_hasGapOfLength_le`: the probability that there are no such `k` elements is at
  most `(1 - (1 - p) ^ k) ^ ⌊n / k⌋`, by disjoint blocks.
* `bernoulliProb_hasGapOfLength_le`: the probability that there are such elements is at most
  `n (1 - p) ^ k`, for `k ≥ 1`.
* For `p = 1/2`: the probability is at least `1/2` if `k 2 ^ k ≤ n`
  (`half_le_bernoulliProb_hasGapOfLength`), and less than `1/2` if `2 n < 2 ^ k`
  (`bernoulliProb_hasGapOfLength_lt_half`). So the largest `k` with probability at least `1/2` is
  `log₂ n - O(log log n)` and at most `log₂ n + 1`.
* `bernoulliProb_not_hasGapOfLength_log_le`: for `k = ⌊(log₂ n) / 2⌋` and `n ≥ 4` the probability
  that there are no such `k` elements is at most `exp (- √n / log₂ n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.5 and Exercise 6.5.1.
-/

open Finset Real

namespace TopComb.FiniteSample

variable {p : ℝ} {n k : ℕ}

/-- **A gap of length `k`**: `k` consecutive elements of `{0, …, n - 1}` are not in `S`. -/
def HasGapOfLength (n k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ i, i + k ≤ n ∧ Disjoint (Ico i (i + k)) S

/-- Disjoint blocks of length `k` are met independently. -/
theorem bernoulliProb_forall_block (p : ℝ) (k m : ℕ) :
    bernoulliProb p (range (m * k)) (fun S => ∀ j < m, ¬ Disjoint (Ico (j * k) (j * k + k)) S) =
      (1 - (1 - p) ^ k) ^ m := by
  classical
  induction m with
  | zero => simp [bernoulliProb]
  | succ m ih =>
    have hU : range ((m + 1) * k) = range (m * k) ∪ Ico (m * k) (m * k + k) := by
      ext x
      simp only [mem_range, mem_union, mem_Ico, Nat.succ_mul]
      omega
    have hD : Disjoint (range (m * k)) (Ico (m * k) (m * k + k)) := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [mem_range, mem_Ico] at hx hx'
      omega
    have hB : bernoulliProb p (Ico (m * k) (m * k + k))
        (fun T => ¬ Disjoint (Ico (m * k) (m * k + k)) T) = 1 - (1 - p) ^ k := by
      rw [bernoulliProb_not, bernoulliProb_disjoint subset_rfl, Nat.card_Ico,
        Nat.add_sub_cancel_left]
    rw [pow_succ, ← ih, ← hB, mul_comm (bernoulliProb p (range (m * k)) _), hU, bernoulliProb,
      bernoulliMean_union hD]
    refine Eq.trans (bernoulliMean_congr fun S hS => ?_) (bernoulliMean_const_mul _ _ _ _)
    rw [mul_comm (bernoulliProb _ _ _), bernoulliProb, ← bernoulliMean_const_mul]
    refine bernoulliMean_congr fun T hT => ?_
    have h1 : (∀ j < m + 1, ¬ Disjoint (Ico (j * k) (j * k + k)) (S ∪ T)) ↔
        (∀ j < m, ¬ Disjoint (Ico (j * k) (j * k + k)) S) ∧
          ¬ Disjoint (Ico (m * k) (m * k + k)) T := by
      have h2 : ∀ j < m, Disjoint (Ico (j * k) (j * k + k)) T := fun j hj => by
        refine (disjoint_of_subset_left (fun x hx => ?_) hD).mono_right hT
        have h3 : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k hj
        rw [Nat.succ_mul] at h3
        simp only [mem_range, mem_Ico] at hx ⊢
        omega
      have h4 : Disjoint (Ico (m * k) (m * k + k)) S := hD.symm.mono_right hS
      constructor
      · refine fun h => ⟨fun j hj hd => h j (by omega) (disjoint_union_right.2 ⟨hd, h2 j hj⟩),
          fun hd => h m (by omega) (disjoint_union_right.2 ⟨h4, hd⟩)⟩
      · rintro ⟨h5, h6⟩ j hj hd
        obtain ⟨h7, h8⟩ := disjoint_union_right.1 hd
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h5 j hj h7
        · exact h6 h8
    simp only [h1]
    by_cases h5 : ∀ j < m, ¬ Disjoint (Ico (j * k) (j * k + k)) S <;>
      by_cases h6 : Disjoint (Ico (m * k) (m * k + k)) T <;> simp [h5, h6]

/-- **Long gaps are likely**: the probability that no `k` consecutive elements are missed is at most
`(1 - (1 - p) ^ k) ^ ⌊n / k⌋`. -/
theorem bernoulliProb_not_hasGapOfLength_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    bernoulliProb p (range n) (fun S => ¬ HasGapOfLength n k S) ≤
      (1 - (1 - p) ^ k) ^ (n / k) := by
  classical
  have hm : n / k * k ≤ n := Nat.div_mul_le_self n k
  have hj : ∀ j < n / k, j * k + k ≤ n / k * k := fun j hj => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hj
  rw [← bernoulliProb_forall_block, bernoulliProb, bernoulliProb,
    ← bernoulliMean_of_subset (range_subset_range.2 hm)]
  · refine bernoulliProb_mono hp hp1 fun S _ h j hj' hd => h ⟨j * k, (hj j hj').trans hm, hd⟩
  · intro S _
    have h : ∀ j < n / k, (Disjoint (Ico (j * k) (j * k + k)) S ↔
        Disjoint (Ico (j * k) (j * k + k)) (S ∩ range (n / k * k))) := fun j hj' => by
      refine ⟨fun h => h.mono_right inter_subset_left, fun h => ?_⟩
      rw [disjoint_left] at h ⊢
      refine fun x hx hxS => h hx (mem_inter.2 ⟨hxS, mem_range.2 ?_⟩)
      have := hj j hj'
      have := (mem_Ico.1 hx).2
      omega
    have h' : (∀ j < n / k, ¬ Disjoint (Ico (j * k) (j * k + k)) S) ↔
        ∀ j < n / k, ¬ Disjoint (Ico (j * k) (j * k + k)) (S ∩ range (n / k * k)) :=
      forall₂_congr fun j hj' => not_congr (h j hj')
    simp only [h']
    congr

/-- **Very long gaps are unlikely**: the probability that `k ≥ 1` consecutive elements are missed is
at most `n (1 - p) ^ k`. -/
theorem bernoulliProb_hasGapOfLength_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hk : 1 ≤ k) :
    bernoulliProb p (range n) (HasGapOfLength n k) ≤ n * (1 - p) ^ k := by
  have h1 : ∀ i ∈ range (n + 1 - k), bernoulliProb p (range n)
      (fun S => Disjoint (Ico i (i + k)) S) = (1 - p) ^ k := fun i hi => by
    rw [bernoulliProb_disjoint, Nat.card_Ico, Nat.add_sub_cancel_left]
    intro x hx
    simp only [mem_range, mem_Ico] at hi hx ⊢
    omega
  calc bernoulliProb p (range n) (HasGapOfLength n k)
      ≤ bernoulliProb p (range n)
          (fun S => ∃ i ∈ range (n + 1 - k), Disjoint (Ico i (i + k)) S) :=
        bernoulliProb_mono hp hp1 fun S _ ⟨i, hi, hd⟩ => ⟨i, mem_range.2 (by omega), hd⟩
    _ ≤ ∑ i ∈ range (n + 1 - k), (1 - p) ^ k :=
        (bernoulliProb_exists_le hp hp1 _ _ _).trans (sum_congr rfl h1).le
    _ ≤ n * (1 - p) ^ k := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have h2 : ((n + 1 - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n + 1 - k ≤ n)
        have h3 : (0 : ℝ) ≤ 1 - p := by linarith
        gcongr

/-- The probability that no `k` consecutive tosses of a fair coin are tails is at most
`exp (- ⌊n / k⌋ / 2 ^ k)`. -/
theorem bernoulliProb_half_not_hasGapOfLength_le (n k : ℕ) :
    bernoulliProb (1 / 2) (range n) (fun S => ¬ HasGapOfLength n k S) ≤
      exp (-(((n / k : ℕ) : ℝ) / 2 ^ k)) := by
  refine (bernoulliProb_not_hasGapOfLength_le (by norm_num) (by norm_num) n k).trans ?_
  have h1 : (1 : ℝ) - (1 - 1 / 2) ^ k ≤ exp (-(1 / 2 ^ k)) := by
    have := add_one_le_exp (-(1 / 2 ^ k : ℝ))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div_pow]
    linarith
  have h2 : (0 : ℝ) ≤ 1 - (1 - 1 / 2) ^ k :=
    sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  refine (pow_le_pow_left₀ h2 h1 _).trans (le_of_eq ?_)
  rw [← exp_nat_mul]
  ring_nf

/-- If `k 2 ^ k ≤ n`, then `k` consecutive tails occur among `n` tosses of a fair coin with
probability at least `1/2`. -/
theorem half_le_bernoulliProb_hasGapOfLength (h : k * 2 ^ k ≤ n) :
    1 / 2 ≤ bernoulliProb (1 / 2) (range n) (HasGapOfLength n k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : bernoulliProb (1 / 2) (range n) (HasGapOfLength n 0) = 1 := by
      have h2 : ∀ S : Finset ℕ, HasGapOfLength n 0 S := fun S => ⟨0, by simp⟩
      simp [bernoulliProb, h2]
    rw [h1]
    norm_num
  · have h1 := bernoulliProb_half_not_hasGapOfLength_le n k
    rw [bernoulliProb_not] at h1
    have h2 : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) / 2 ^ k := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (Nat.le_div_iff_mul_le hk).2 (by rwa [mul_comm])
    have h3 : exp (-(((n / k : ℕ) : ℝ) / 2 ^ k)) ≤ exp (-1) := exp_le_exp.2 (by linarith)
    have h4 : exp (-1) ≤ 1 / 2 := by
      have := exp_neg_one_lt_d9
      linarith
    linarith

/-- If `k ≥ 1` and `2 n < 2 ^ k`, then `k` consecutive tails occur among `n` tosses of a fair
coin with probability less than `1/2`. -/
theorem bernoulliProb_hasGapOfLength_lt_half (hk : 1 ≤ k) (h : 2 * n < 2 ^ k) :
    bernoulliProb (1 / 2) (range n) (HasGapOfLength n k) < 1 / 2 := by
  refine (bernoulliProb_hasGapOfLength_le (by norm_num) (by norm_num) n hk).trans_lt ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div_pow, mul_one_div,
    div_lt_iff₀ (by positivity)]
  have h1 : (2 * n : ℝ) < 2 ^ k := by exact_mod_cast h
  linarith

/-- **Long gaps are very likely**: among `n ≥ 4` tosses of a fair coin there are no
`⌊(log₂ n) / 2⌋` consecutive tails with probability at most `exp (- √n / log₂ n)`. -/
theorem bernoulliProb_not_hasGapOfLength_log_le (hn : 4 ≤ n) :
    bernoulliProb (1 / 2) (range n) (fun S => ¬ HasGapOfLength n ⌊logb 2 n / 2⌋₊ S) ≤
      exp (-(√n / logb 2 n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 2 ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two hn0]
    norm_num
    exact hn
  set k := ⌊logb 2 n / 2⌋₊ with hkdef
  have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk2 : (k : ℝ) ≤ logb 2 n / 2 := Nat.floor_le (by linarith)
  have hpow : (2 : ℝ) ^ k ≤ √n := by
    refine le_sqrt_of_sq_le ?_
    rw [← pow_mul, ← rpow_natCast, ← le_logb_iff_rpow_le one_lt_two hn0]
    push_cast
    linarith
  refine (bernoulliProb_half_not_hasGapOfLength_le n k).trans (exp_le_exp.2 (neg_le_neg ?_))
  have hkn : k ≤ n := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : √(n : ℝ) ≤ n := by
      rw [sqrt_le_left hn0.le]
      nlinarith
    have h3 : ((2 ^ k : ℕ) : ℝ) ≤ n := by push_cast; exact hpow.trans h2
    have h4 : 2 ^ k ≤ n := by exact_mod_cast h3
    omega
  have hdiv : (n : ℝ) / (2 * k) ≤ (n / k : ℕ) := by
    have h1 : n < (n / k + 1) * k := by
      rw [← Nat.div_lt_iff_lt_mul hk1]
      exact Nat.lt_succ_self _
    have h2 : 1 ≤ n / k := (Nat.one_le_div_iff hk1).2 hkn
    have h3 : n ≤ n / k * (2 * k) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h3
  have hs : √(n : ℝ) * √n = n := mul_self_sqrt hn0.le
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  calc √(n : ℝ) / logb 2 n ≤ √n / (2 * k) := by gcongr; linarith
    _ = n / (2 * k) / √n := by
        rw [div_right_comm]
        congr 1
        rw [eq_div_iff hs0.ne', hs]
    _ ≤ ((n / k : ℕ) : ℝ) / 2 ^ k := by gcongr

end TopComb.FiniteSample
