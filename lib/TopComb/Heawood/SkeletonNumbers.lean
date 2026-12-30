module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# From bounds for joins to bounds for complete complexes

Suppose that a join of `k + 1` sets with `s ≥ 3` points forces a number `β` to be at least
`c s ^ (k + 1)`.  The complete `k`-dimensional complex with `n + 1` vertices contains such a join if
`(k + 1) s ≤ n + 1`.  The arithmetic of this reduction is collected here, with constants that
depend only on `k` and `c`:

* `TopComb.Heawood.skeleton_lower_bound`: `β ≥ c' n ^ (k + 1)` for `n ≥ 3k + 2`;
* `TopComb.Heawood.skeleton_upper_bound`: `n ≤ C (1 + β ^ (1 / (k + 1)))` for all `n`.
-/

@[expose] public section

namespace TopComb.Heawood

/-- The size `⌊(n + 1) / (k + 1)⌋` of the parts is at least `3` if `n ≥ 3k + 2`. -/
theorem three_le_div {k n : ℕ} (hn : 3 * k + 2 ≤ n) : 3 ≤ (n + 1) / (k + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 (by omega)

/-- A lower bound for joins with parts of size at least `3` gives a lower bound for complete
complexes with constant `c (2k + 2)^{-(k + 1)}`. -/
theorem skeleton_lower_bound {k n : ℕ} {c β : ℝ} (hc : 0 ≤ c) (hn : 3 * k + 2 ≤ n)
    (h : c * (((n + 1) / (k + 1) : ℕ) : ℝ) ^ (k + 1) ≤ β) :
    c / (2 * k + 2) ^ (k + 1) * (n : ℝ) ^ (k + 1) ≤ β := by
  refine le_trans ?_ h
  have hs : n ≤ (2 * k + 2) * ((n + 1) / (k + 1)) := by
    have h1 := Nat.lt_div_mul_add (a := n + 1) (Nat.succ_pos k)
    have h2 := three_le_div hn
    set s := (n + 1) / (k + 1)
    nlinarith
  have hs' : (n : ℝ) / (2 * k + 2) ≤ (((n + 1) / (k + 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (n : ℝ) ≤ (((2 * k + 2) * ((n + 1) / (k + 1)) : ℕ) : ℝ) := by exact_mod_cast hs
      _ = _ := by push_cast; ring
  calc c / (2 * k + 2) ^ (k + 1) * (n : ℝ) ^ (k + 1) = c * ((n : ℝ) / (2 * k + 2)) ^ (k + 1) := by
        rw [div_pow]; ring
    _ ≤ _ := by gcongr

/-- A lower bound `β ≥ c' n ^ (k + 1)` for `n ≥ 3k + 2` bounds all `n` in terms of `β`. -/
theorem skeleton_upper_bound {k n : ℕ} {c' β : ℝ} (hc : 0 < c') (hβ : 0 ≤ β)
    (h : 3 * k + 2 ≤ n → c' * (n : ℝ) ^ (k + 1) ≤ β) :
    (n : ℝ) ≤ max (3 * k + 2 : ℝ) ((c' ^ ((1 : ℝ) / (k + 1)))⁻¹) *
      (1 + β ^ ((1 : ℝ) / (k + 1))) := by
  have hroot : 0 ≤ β ^ ((1 : ℝ) / (k + 1)) := Real.rpow_nonneg hβ _
  have hcr : 0 < c' ^ ((1 : ℝ) / (k + 1)) := Real.rpow_pos_of_pos hc _
  have hmax : (0 : ℝ) ≤ max (3 * k + 2 : ℝ) ((c' ^ ((1 : ℝ) / (k + 1)))⁻¹) :=
    le_max_of_le_left (by positivity)
  rcases Nat.lt_or_ge n (3 * k + 2) with hn | hn
  · have : (n : ℝ) ≤ 3 * k + 2 := by exact_mod_cast hn.le
    calc (n : ℝ) ≤ max (3 * k + 2 : ℝ) ((c' ^ ((1 : ℝ) / (k + 1)))⁻¹) * 1 := by
          rw [mul_one]; exact this.trans (le_max_left _ _)
      _ ≤ _ := by gcongr; linarith
  · have h1 : (n : ℝ) ^ (k + 1) ≤ β / c' := by
      rw [le_div_iff₀ hc, mul_comm]; exact h hn
    have h2 : (n : ℝ) ≤ (β / c') ^ ((1 : ℝ) / (k + 1)) := by
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (k + 1))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Nat.cast_add, Nat.cast_one,
        mul_one_div_cancel (by positivity), Real.rpow_one] at h3
    calc (n : ℝ) ≤ (c' ^ ((1 : ℝ) / (k + 1)))⁻¹ * β ^ ((1 : ℝ) / (k + 1)) := by
          rwa [Real.div_rpow hβ hc.le, div_eq_inv_mul] at h2
      _ ≤ _ := by gcongr; exacts [le_max_right _ _, by linarith]

/-- If `r - 1 ≤ C (1 + β ^ (1 / (k + 1)))`, then `r < (2C + 2) (β + 1) ^ (1 / (k + 1))`. -/
theorem radon_number_lt {k r : ℕ} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (h : (r : ℝ) - 1 ≤ C * (1 + β ^ ((1 : ℝ) / (k + 1)))) :
    (r : ℝ) < (2 * C + 2) * (β + 1) ^ ((1 : ℝ) / (k + 1)) := by
  have h1 : (1 : ℝ) ≤ (β + 1) ^ ((1 : ℝ) / (k + 1)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have h2 : β ^ ((1 : ℝ) / (k + 1)) ≤ (β + 1) ^ ((1 : ℝ) / (k + 1)) :=
    Real.rpow_le_rpow hβ (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hC]

end TopComb.Heawood
