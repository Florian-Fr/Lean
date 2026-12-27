module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sine weights for rank sequences

Let `r 0, r 1, …` be the ranks of the powers of a nilpotent operator `T` with `T ^ p = 0`. The
number of Jordan blocks of size `s` is `r (s - 1) - 2 r s + r (s + 1)`. A block of size `s` gets the
weight `sin (s π / p) / sin (π / p)`, which is the positive eigenvector of the path with `p - 1`
vertices.

* `sineWeight`, `weightedRank`: the weight of a block and the weight of a rank sequence;
* `weightedRank_double`: if `r' 0 = 2 r 0` and `r' (k + 1) = r k + r (k + 2)`, then the weight of
  `r'` is `2 cos (π / p)` times the weight of `r`;
* `weightedRank_le`: for `p = 2 a + 1` and a convex sequence the weight is at most
  `r 0 - r a - r (a + 1)`;
* `div_pi_le_sineWeight`: the weight of a block of size `a` is at least `p / π`.

The weights are from the proof of the rank bound in Section 3 of A. Lopez, P. Soberón,
*Asymptotically sharp bounds for the number of Tverberg partitions*, arXiv:2612.22686. The formula
for the weights in terms of ranks replaces the decomposition into Jordan blocks.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Real

/-- The weight `sin (s π / p) / sin (π / p)` of a Jordan block of size `s`. -/
noncomputable def sineWeight (p s : ℕ) : ℝ := sin (s * (π / p)) / sin (π / p)

/-- The weight of a rank sequence: the sum of the weights of the blocks, where the number of blocks
of size `s + 1` is `r s - 2 r (s + 1) + r (s + 2)`. -/
noncomputable def weightedRank (p : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * (r s - 2 * r (s + 1) + r (s + 2))

variable {p : ℕ}

theorem sin_pi_div_pos (hp : 2 ≤ p) : 0 < sin (π / p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  exact div_lt_self pi_pos (by linarith)

@[simp] theorem sineWeight_zero : sineWeight p 0 = 0 := by simp [sineWeight]

theorem sineWeight_one (hp : 2 ≤ p) : sineWeight p 1 = 1 := by
  simp [sineWeight, (sin_pi_div_pos hp).ne']

theorem sineWeight_self (hp : 2 ≤ p) : sineWeight p p = 0 := by
  have : (p : ℝ) ≠ 0 := by positivity
  simp [sineWeight, mul_div_cancel₀ _ this]

theorem sineWeight_add_two (s : ℕ) :
    sineWeight p s + sineWeight p (s + 2) = 2 * cos (π / p) * sineWeight p (s + 1) := by
  have h : sin (s * (π / p)) + sin ((s + 2 : ℕ) * (π / p)) =
      2 * cos (π / p) * sin ((s + 1 : ℕ) * (π / p)) := by
    have h1 : (s : ℝ) * (π / p) = (s + 1 : ℕ) * (π / p) - π / p := by push_cast; ring
    have h2 : ((s + 2 : ℕ) : ℝ) * (π / p) = (s + 1 : ℕ) * (π / p) + π / p := by push_cast; ring
    rw [h1, h2, sin_sub, sin_add]; ring
  rw [sineWeight, sineWeight, sineWeight, ← add_div, h, mul_div_assoc]

theorem abs_sin_nat_mul_le (x : ℝ) (s : ℕ) : |sin (s * x)| ≤ s * |sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : ((s + 1 : ℕ) : ℝ) * x = s * x + x := by push_cast; ring
    rw [h, sin_add]
    calc |sin (s * x) * cos x + cos (s * x) * sin x|
        ≤ |sin (s * x)| * |cos x| + |cos (s * x)| * |sin x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |sin (s * x)| * 1 + 1 * |sin x| := by
          gcongr <;> exact abs_cos_le_one _
      _ ≤ (s + 1 : ℕ) * |sin x| := by push_cast; linarith

theorem sineWeight_le (hp : 2 ≤ p) (s : ℕ) : sineWeight p s ≤ s := by
  have h := sin_pi_div_pos hp
  rw [sineWeight, div_le_iff₀ h]
  calc _ ≤ _ := le_abs_self _
    _ ≤ _ := abs_sin_nat_mul_le _ _
    _ = _ := by rw [abs_of_pos h]

theorem sineWeight_sub (hp : 2 ≤ p) {s : ℕ} (hs : s ≤ p) :
    sineWeight p (p - s) = sineWeight p s := by
  have h0 : (p : ℝ) ≠ 0 := by positivity
  have h : ((p - s : ℕ) : ℝ) * (π / p) = π - s * (π / p) := by
    rw [Nat.cast_sub hs, sub_mul, mul_div_cancel₀ _ h0]
  rw [sineWeight, sineWeight, h, sin_pi_sub]

/-- The weight of a block of size `a`, for `p = 2 a + 1`, is at least `p / π`. -/
theorem div_pi_le_sineWeight {a : ℕ} (ha : 1 ≤ a) :
    ((2 * a + 1 : ℕ) : ℝ) / π ≤ sineWeight (2 * a + 1) a := by
  set P : ℝ := ((2 * a + 1 : ℕ) : ℝ) with hP
  have hP3 : 3 ≤ P := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [hP]; push_cast; linarith
  have hP0 : P ≠ 0 := by positivity
  set y := π / P / 2 with hy
  have hy0 : 0 < y := by positivity
  have hyp : y < π / 2 := by
    rw [hy]; have := div_lt_self pi_pos (by linarith : (1 : ℝ) < P); linarith
  have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith, hyp⟩
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have h1 : (a : ℝ) * (π / P) = π / 2 - y := by
    have : (a : ℝ) = (P - 1) / 2 := by rw [hP]; push_cast; ring
    rw [this, hy]; field_simp
  have h2 : π / P = 2 * y := by rw [hy]; ring
  rw [sineWeight, ← hP, h1, h2, sin_pi_div_two_sub, sin_two_mul,
    div_le_div_iff₀ pi_pos (by positivity)]
  have h3 : P * sin y ≤ π / 2 := by
    calc P * sin y ≤ P * y := by gcongr; exact sin_le hy0.le
      _ = π / 2 := by rw [hy]; field_simp
  nlinarith

/-- Summation by parts for second differences. -/
theorem sum_mul_second_difference (q r : ℕ → ℝ) (h0 : q 0 = 0) (m : ℕ) :
    ∑ s ∈ Finset.range m, q (s + 1) * (r s - 2 * r (s + 1) + r (s + 2)) =
      q 1 * r 0 + ∑ s ∈ Finset.range m, (q s + q (s + 2) - 2 * q (s + 1)) * r (s + 1)
        + q m * r (m + 1) - q (m + 1) * r m := by
  induction m with
  | zero => simp [h0]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem weightedRank_eq (hp : 2 ≤ p) (r : ℕ → ℝ) (hr : r p = 0) :
    weightedRank p r =
      r 0 - (2 - 2 * cos (π / p)) *
        ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * r (s + 1) := by
  have h1 : p - 1 + 1 = p := by omega
  rw [weightedRank, sum_mul_second_difference _ _ sineWeight_zero, h1, hr, sineWeight_self hp,
    sineWeight_one hp, Finset.mul_sum]
  simp only [sineWeight_add_two]
  rw [sub_eq_add_neg (r 0), ← Finset.sum_neg_distrib]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The weight of a rank sequence is multiplied by `2 cos (π / p)` if every block is replaced by its
two neighbours. -/
theorem weightedRank_double (hp : 2 ≤ p) {r r' : ℕ → ℝ} (hr : r p = 0) (hr' : r' p = 0)
    (h0 : r' 0 = 2 * r 0) (h : ∀ k, k + 1 < p → r' (k + 1) = r k + r (k + 2)) :
    weightedRank p r' = 2 * cos (π / p) * weightedRank p r := by
  rw [weightedRank_eq hp r' hr', weightedRank_eq hp r hr, h0]
  have h1 : p - 1 + 1 = p := by omega
  have key : ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * r' (s + 1) =
      r 0 + 2 * cos (π / p) * ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * r (s + 1) := by
    have h2 := sum_mul_second_difference (sineWeight p) r sineWeight_zero (p - 1)
    rw [h1, hr, sineWeight_self hp, sineWeight_one hp] at h2
    have h3 : ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * r' (s + 1) =
        ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * (r s - 2 * r (s + 1) + r (s + 2)) +
          2 * ∑ s ∈ Finset.range (p - 1), sineWeight p (s + 1) * r (s + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [h s (by have := Finset.mem_range.1 hs; omega)]; ring
    rw [h3, h2, Finset.mul_sum, Finset.mul_sum]
    simp only [sineWeight_add_two, mul_zero, zero_mul, add_zero, sub_zero, one_mul]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [key]; ring

theorem weightedRank_add (r r' : ℕ → ℝ) :
    weightedRank p (fun k => r k + r' k) = weightedRank p r + weightedRank p r' := by
  rw [weightedRank, weightedRank, weightedRank, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- For `p = 2 a + 1` and a convex rank sequence with `r p = 0`, the weight is at most
`r 0 - r a - r (a + 1)`. -/
theorem weightedRank_le {a : ℕ} (ha : 1 ≤ a) {r : ℕ → ℝ} (hr : r (2 * a + 1) = 0)
    (hc : ∀ s, 0 ≤ r s - 2 * r (s + 1) + r (s + 2)) :
    weightedRank (2 * a + 1) r ≤ r 0 - r a - r (a + 1) := by
  have h1 : ∀ m : ℕ, ∑ s ∈ Finset.range m, ((s + 1 : ℕ) : ℝ) * (r s - 2 * r (s + 1) + r (s + 2)) =
      r 0 - (m + 1) * r m + m * r (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, ∑ s ∈ Finset.range m,
      ((a : ℝ) - s) * (r (a + s) - 2 * r (a + s + 1) + r (a + s + 2)) =
      a * r a - (a + 1) * r (a + 1) - (a - m) * r (a + m) + (a - m + 1) * r (a + m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
  have h3 : 2 * a + 1 - 1 = a + a := by omega
  rw [weightedRank, h3, Finset.sum_range_add]
  have hp : 2 ≤ 2 * a + 1 := by omega
  have e1 : ∑ s ∈ Finset.range a, sineWeight (2 * a + 1) (s + 1) *
      (r s - 2 * r (s + 1) + r (s + 2)) ≤ _ := (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (sineWeight_le hp (s + 1)) (hc s)).trans_eq (h1 a)
  have e2 : ∑ s ∈ Finset.range a, sineWeight (2 * a + 1) (a + s + 1) *
      (r (a + s) - 2 * r (a + s + 1) + r (a + s + 2)) ≤ _ := (Finset.sum_le_sum fun s hs => by
    refine mul_le_mul_of_nonneg_right ?_ (hc (a + s))
    have hs' := Finset.mem_range.1 hs
    rw [← sineWeight_sub hp (by omega)]
    refine (sineWeight_le hp _).trans_eq (?_ : _ = (a : ℝ) - s)
    rw [← Nat.cast_sub hs'.le]; congr 1; omega).trans_eq (h2 a)
  have e3 : r (a + a + 1) = 0 := by rw [← hr]; congr 1; omega
  rw [e3] at e2
  linarith

end TopComb.TverbergNumbers
