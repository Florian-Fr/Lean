module

public import Trapezoid.Comparison
public import Trapezoid.RegularCorollary
public import Trapezoid.RegularExamples
public import TopComb.RegularMaps.LowerBounds

@[expose] public section

/-!
# Theorem 9

Theorem 9 (Blagojević, Cohen, Crabb, Lück and Ziegler, arXiv:2004.12350, Theorem 6.16 (1)) states
`n(d,k) ≥ (d − e − 1)(k − α(k)) + e(α(k) − ε(k)) + k` for `d = 2^t + e`, `0 ≤ e < 2^t`; the
right-hand side is `theorem9Bound d k`.

* `theorem_9`: the theorem for all `d ≥ 1` and all `k`, from the theorem on the dimension of regular
  maps in the library (`TopComb.RegularMaps.le_finrank_of_isRegular`), whose proof uses
  Stiefel–Whitney classes.

Some cases also follow from the exact values and lower bounds of `regularDimension` proved in this
package, without characteristic classes:

* `theorem_9_le_three`: `k ≤ 3`, every `d ≥ 1` (the bound is `1`, `d + 1`, `d + 2` for
  `k = 1, 2, 3`, the values of `regularDimension`);
* `theorem_9_line`: `d = 1`, every `k` (the bound is `k = n(1,k)`);
* `theorem_9_four`: `k = 4` when `2^t − e ≤ ρ̄(d)`, from Corollary 11 (the bound is
  `3·2^t + e + 1`).
-/

namespace Trapezoid

open TauCeti

/-- **Theorem 9 of arXiv:2109.05985** (Blagojević, Cohen, Crabb, Lück and Ziegler,
arXiv:2004.12350, Theorem 6.16 (1)): `n(d,k) ≥ (d − e − 1)(k − α(k)) + e(α(k) − ε(k)) + k` for
`d = 2^t + e` with `0 ≤ e < 2^t`. -/
theorem theorem_9 {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : theorem9Bound d k ≤ regularDimension d k := by
  obtain ⟨f, hf⟩ := exists_at_regularDimension d k
  have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  have h2 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  rw [pow_succ] at h2
  have h := TopComb.RegularMaps.le_finrank_of_isRegular (d := d) (t := Nat.log 2 d)
    (e := d - 2 ^ Nat.log 2 d) (by simp) (by omega) (by omega) (k := k) (f := f) hf
  rw [TopComb.RegularMaps.sum_digits_two, finrank_euclideanSpace_fin] at h
  exact h

/-- **Theorem 9 of arXiv:2109.05985 for `k ≤ 3`**: `n(d,k)` is at least the bound of
Blagojević, Cohen, Crabb, Lück and Ziegler for `d ≥ 1` and `k ≤ 3`. -/
theorem theorem_9_le_three {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ 3) :
    theorem9Bound d k ≤ regularDimension d k := by
  have h1 : 1 ≤ 2 ^ Nat.log 2 d := Nat.one_le_two_pow
  have h2 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  interval_cases k
  · simp [theorem9Bound, binaryWeight]
  · have := (exists_at_regularDimension d 1).choose_spec.le_target (by omega)
    simpa [theorem9Bound, show binaryWeight 1 = 1 by decide] using this
  · rw [regularDimension_two (by omega)]
    simp only [theorem9Bound, show binaryWeight 2 = 1 by decide, Nat.reduceMod, Nat.reduceSub,
      mul_one]
    generalize 2 ^ Nat.log 2 d = P at h1 h2 ⊢
    omega
  · rw [regularDimension_three (by omega)]
    simp only [theorem9Bound, show binaryWeight 3 = 2 by decide, Nat.reduceMod, Nat.reduceSub,
      mul_one]
    generalize 2 ^ Nat.log 2 d = P at h1 h2 ⊢
    omega

/-- **Theorem 9 of arXiv:2109.05985 for `d = 1`**: the bound is `k`, the value of `n(1,k)`. -/
theorem theorem_9_line (k : ℕ) : theorem9Bound 1 k ≤ regularDimension 1 k := by
  rw [regularDimension_line]
  simp [theorem9Bound]

/-- **Theorem 9 of arXiv:2109.05985 for `k = 4` and `2^t − e ≤ ρ̄(d)`**, where `d = 2^t + e`,
`0 ≤ e < 2^t` and `ρ̄(d)` is the least power of two `≥ ρ(d)`: then the bound
`3·2^t + e + 1` of Theorem 9 is at most the bound `2d + ρ̄(d) + 1` of Corollary 11. -/
theorem theorem_9_four {d : ℕ} (hd : 1 ≤ d)
    (h : 2 ^ Nat.log 2 d - (d - 2 ^ Nat.log 2 d) ≤ ceilingRho d) :
    theorem9Bound d 4 ≤ regularDimension d 4 := by
  have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
  have h2 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  rw [pow_succ] at h2
  have hb : theorem9Bound d 4 = 3 * 2 ^ Nat.log 2 d + (d - 2 ^ Nat.log 2 d) + 1 := by
    have := theorem9Bound_four (Nat.log 2 d) (d - 2 ^ Nat.log 2 d) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  have hc := cor11_min hd
  unfold ceilingRho at h
  rw [hb]
  omega

end Trapezoid
