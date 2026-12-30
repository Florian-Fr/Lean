module

public import TopComb.ShatterHelly.AlgCount
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The constant in the fractional Helly theorem

The numerical part of the proof of the fractional Helly theorem with the constant `(3 e)^(d+1)`:

* `sum_le_three_pow`, the bound `∑_r t.choose r B_{r-1}(d+1-r) ≤ B 3^(d+1) t n^d / (d+1)!`,
* `fractional_of_upper`, the lower bound for `t` that follows from an upper bound of this form for
  the number of intersecting `(d + 1)`-tuples. The base `3` is replaced by an arbitrary positive
  number, since the version for manifolds uses the base `4`.
-/

@[expose] public section

open Finset Nat

namespace TopComb.ShatterHelly

variable {n d t : ℕ}

/-- The binomial theorem for `(1 + 2)^(d+1)`. -/
theorem sum_two_pow_div_factorial_le (d : ℕ) :
    ∑ r ∈ Icc 1 d, (2 : ℝ) ^ (d + 1 - r) / (r ! * (d + 1 - r)!) ≤ 3 ^ (d + 1) / (d + 1)! := by
  have h1 : (3 : ℝ) ^ (d + 1) / (d + 1)! =
      ∑ r ∈ range (d + 2), (2 : ℝ) ^ (d + 1 - r) / (r ! * (d + 1 - r)!) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, add_pow, sum_div]
    refine sum_congr rfl fun r hr => ?_
    have hr' : r ≤ d + 1 := by have := mem_range.mp hr; omega
    rw [Nat.cast_choose ℝ hr', one_pow, one_mul]
    have h2 : ((d + 1)! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => by positivity
  simp only [mem_Icc, mem_range] at *
  omega

/-- The weighted sum is at most `B (2 n)^k / k!` if the Betti numbers are at most `B`. -/
theorem weightedSum_le {b : Finset (Fin n) → ℕ → ℕ} {q k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → (b S q : ℝ) ≤ B) :
    (weightedSum b q k : ℝ) ≤ B * ((2 * n) ^ k / k !) := by
  have h1 : weightedSum b q k = ∑ a ∈ degSet n k, b (msupp a) q :=
    (sum_degSet hk fun S => b S q).symm
  rw [h1, Nat.cast_sum]
  have h2 : ∑ a ∈ degSet n k, (b (msupp a) q : ℝ) ≤ ∑ _a ∈ degSet n k, B := by
    refine sum_le_sum fun a ha => ?_
    have h3 := mem_degSet.mp ha
    refine hB _ ?_ ?_
    · by_contra h4
      rw [not_nonempty_iff_eq_empty] at h4
      have : ∑ i, a i = 0 := sum_eq_zero fun i _ => by
        by_contra h5
        have := mem_msupp.mpr h5
        simp [h4] at this
      omega
    · rw [← h3, card_eq_sum_ones]
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset (subset_univ _))
      exact Nat.one_le_iff_ne_zero.mpr (mem_msupp.mp hi)
  refine h2.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  rw [card_piAntidiag_nat, Finset.card_univ, Fintype.card_fin]
  refine (Nat.choose_le_pow_div k _).trans ?_
  gcongr
  exact_mod_cast (show n + k - 1 ≤ 2 * n by omega)

/-- **The upper bound.** For Betti numbers that are at most `B` and `t ≤ n`, the right side of the
counting inequality is at most `B 3^(d+1) t n^d / (d+1)!`. -/
theorem sum_le_three_pow {b : Finset (Fin n) → ℕ → ℕ} (hdn : d ≤ n) (htn : t ≤ n) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, S.card + q ≤ d → (b S q : ℝ) ≤ B) :
    ((∑ r ∈ Icc 1 d, t.choose r * weightedSum b (r - 1) (d + 1 - r) : ℕ) : ℝ) ≤
      B * 3 ^ (d + 1) / (d + 1)! * t * n ^ d := by
  have h1 : ∀ r ∈ Icc 1 d, ((t.choose r * weightedSum b (r - 1) (d + 1 - r) : ℕ) : ℝ) ≤
      B * t * n ^ d * (2 ^ (d + 1 - r) / (r ! * (d + 1 - r)!)) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    have h2 : (weightedSum b (r - 1) (d + 1 - r) : ℝ) ≤
        B * ((2 * n) ^ (d + 1 - r) / (d + 1 - r)!) :=
      weightedSum_le (by omega) (by omega) hB0 fun S hS hS' => hB S hS _ (by omega)
    have h3 : (t.choose r : ℝ) ≤ t * n ^ (r - 1) / r ! := by
      refine (Nat.choose_le_pow_div r t).trans ?_
      gcongr
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [_root_.pow_succ', Nat.add_sub_cancel]
      gcongr
    rw [Nat.cast_mul]
    refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq ?_
    have h4 : (n : ℝ) ^ d = n ^ (r - 1) * n ^ (d + 1 - r) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h4, _root_.mul_pow]
    field_simp
  rw [Nat.cast_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_two_pow_div_factorial_le d) (by positivity)).trans_eq ?_
  ring

/-- The bound `(n / k)^k ≤ n.choose k` for `k ≤ n`. -/
theorem pow_le_pow_mul_choose : ∀ {k n : ℕ}, k ≤ n → (n : ℝ) ^ k ≤ k ^ k * n.choose k
  | 0, n, _ => by simp
  | k + 1, 0, h => by omega
  | k + 1, n + 1, h => by
    have h1 := pow_le_pow_mul_choose (k := k) (n := n) (by omega)
    have h2 : ((n + 1 : ℕ) : ℝ) * n.choose k = (n + 1).choose (k + 1) * (k + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have h3 : (k * (n + 1 : ℕ) : ℝ) ^ k ≤ ((k + 1 : ℕ) * n) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      exact_mod_cast (show k * (n + 1) ≤ (k + 1) * n by nlinarith)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k ^ k := by positivity
      refine le_of_mul_le_mul_left ?_ hk'
      calc (k : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ (k + 1)
          = (n + 1 : ℕ) * (k * (n + 1 : ℕ) : ℝ) ^ k := by rw [_root_.mul_pow, _root_.pow_succ]; ring
        _ ≤ (n + 1 : ℕ) * ((k + 1 : ℕ) * n) ^ k := by gcongr
        _ = (n + 1 : ℕ) * (k + 1 : ℕ) ^ k * n ^ k := by rw [_root_.mul_pow]; ring
        _ ≤ (n + 1 : ℕ) * (k + 1 : ℕ) ^ k * (k ^ k * n.choose k) := by gcongr
        _ = k ^ k * (k + 1 : ℕ) ^ k * ((n + 1 : ℕ) * n.choose k) := by ring
        _ = k ^ k * ((k + 1 : ℕ) ^ (k + 1) * (n + 1).choose (k + 1)) := by
          rw [h2, _root_.pow_succ]; ring

/-- **The lower bound for the largest intersecting subfamily.** If the number `f` is at least
`α n.choose (d+1)` and at most `B c^(d+1) t n^d / (d+1)!`, then `t` is at least
`α n / (B (c e)^(d+1))`. -/
theorem fractional_of_upper (hn : d + 1 ≤ n) {B c α f : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hα : 0 ≤ α) (h1 : α * n.choose (d + 1) ≤ f)
    (h2 : f ≤ B * c ^ (d + 1) / (d + 1)! * t * n ^ d) :
    α / (B * (c * Real.exp 1) ^ (d + 1)) * n ≤ t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by positivity
  have h3 : ((d + 1 : ℕ) : ℝ) ^ (d + 1) / (d + 1)! ≤ Real.exp 1 ^ (d + 1) := by
    have := Real.pow_div_factorial_le_exp ((d + 1 : ℕ) : ℝ) (by positivity) (d + 1)
    rwa [← Real.exp_nat_mul, mul_one]
  have h4 := pow_le_pow_mul_choose hn
  have h5 : α * n ^ (d + 1) ≤
      ((d + 1 : ℕ) : ℝ) ^ (d + 1) * (B * c ^ (d + 1) / (d + 1)! * t * n ^ d) := by
    calc α * (n : ℝ) ^ (d + 1) ≤ α * (((d + 1 : ℕ) : ℝ) ^ (d + 1) * n.choose (d + 1)) := by
          gcongr
      _ = ((d + 1 : ℕ) : ℝ) ^ (d + 1) * (α * n.choose (d + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) hD.le
  have h6 : α * n ≤ ((d + 1 : ℕ) : ℝ) ^ (d + 1) / (d + 1)! * (B * c ^ (d + 1) * t) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hn0 d)
    calc α * n * (n : ℝ) ^ d = α * n ^ (d + 1) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have h7 : α * n ≤ Real.exp 1 ^ (d + 1) * (B * c ^ (d + 1) * t) := h6.trans (by gcongr)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), _root_.mul_pow]
  linarith

end TopComb.ShatterHelly
