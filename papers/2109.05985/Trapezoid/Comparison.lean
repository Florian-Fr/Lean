module

public import Trapezoid.HurwitzBinary
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# Numerical comparisons with the bounds quoted in Section 3

Theorem 9 is a result of Blagojević, Cohen, Crabb, Lück and Ziegler; it is proved in
`Trapezoid.TheoremNine`.
Here we evaluate its stated lower bound and compare it with Corollary 11.
-/

namespace Trapezoid

open TauCeti

/-- The number of ones in the dyadic expansion of k, denoted by α(k) in Theorem 9. -/
def binaryWeight (k : ℕ) : ℕ := k.bitIndices.length

/-- The right-hand side of the quoted Theorem 9. The leading binary digit
determines the decomposition d = 2^t + e. -/
def theorem9Bound (d k : ℕ) : ℕ :=
  let e := d-2^Nat.log 2 d
  (d-e-1)*(k-binaryWeight k) + e*(binaryWeight k-k%2) + k

/-- The lower bound on the dimension of a 4-regular map from Corollary 11. -/
def regularFourBound (d : ℕ) : ℕ := 2*d+ceilingRho d+1

theorem theorem9Bound_of_decomposition (t e k : ℕ) (he : e < 2^t) :
    theorem9Bound (2^t+e) k =
      (2^t-1)*(k-binaryWeight k) + e*(binaryWeight k-k%2) + k := by
  have hlog : Nat.log 2 (2^t+e) = t := Nat.log_eq_of_pow_le_of_lt_pow
    (by omega) (by rw [pow_succ]; omega)
  simp [theorem9Bound,hlog]

/-- For k=4 the binary weight is one, so the quoted bound is 3·2^t+e+1. -/
theorem theorem9Bound_four (t e : ℕ) (he : e < 2^t) :
    theorem9Bound (2^t+e) 4 = 3*2^t + e+1 := by
  rw [theorem9Bound_of_decomposition _ _ _ he, show binaryWeight 4 = 1 by decide]
  norm_num
  have := Nat.two_pow_pos t
  omega

/-- Corollary 11 always gives at least the earlier Boltyansky–Ryzhkov–Shashkin bound. -/
theorem earlier_bound_le_regularFourBound (d : ℕ) : 2*(d+1) ≤ regularFourBound d := by
  have pos : 0 < ceilingRho d := Nat.two_pow_pos _
  unfold regularFourBound
  omega

/-- In dimensions 2^ℓ−2 (ℓ ≥ 2), both Corollary 11 and the quoted Theorem 9
give exactly 2^(ℓ+1)−1. -/
theorem comparison_two_pow_sub_two (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    regularFourBound (2^ℓ-2) = 2^(ℓ+1)-1 ∧
      theorem9Bound (2^ℓ-2) 4 = 2^(ℓ+1)-1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_comm 2 s]
  have pos := Nat.two_pow_pos s
  have p1 : 2^(s+1) = 2^s*2 := pow_succ ..
  have p2 : 2^(s+2) = 2^(s+1)*2 := pow_succ ..
  have p3 : 2^(s+2+1) = 2^(s+2)*2 := pow_succ ..
  have hr : radonHurwitz (2^(s+2)-2) = 2 := radonHurwitz_of_mod_four_eq_two (by omega)
  have hc : ceilingRho (2^(s+2)-2) = 2 := by rw [ceilingRho,hr]; decide
  have split : 2^(s+2)-2 = 2^(s+1)+(2^(s+1)-2) := by omega
  have small : 2^(s+1)-2 < 2^(s+1) := by omega
  constructor
  · rw [regularFourBound,hc]
    omega
  · rw [split,theorem9Bound_four _ _ small]
    omega

/-- The four-regular bounds agree in arbitrarily high dimensions. -/
theorem unbounded_comparison_equal (D : ℕ) :
    ∃ d > D, regularFourBound d = theorem9Bound d 4 := by
  obtain ⟨ours,theirs⟩ := comparison_two_pow_sub_two (D+3) (by omega)
  refine ⟨2^(D+3)-2,?_,ours.trans theirs.symm⟩
  have : D+3 < 2^(D+3) := Nat.lt_two_pow_self
  omega

/-- On powers of two from 32 onward the quoted bound equals Chisholm's
3d+1, and it strictly exceeds the dimension supplied by Corollary 11. -/
theorem comparison_large_two_pow (ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    theorem9Bound (2^ℓ) 4 = 3*2^ℓ+1 ∧ regularFourBound (2^ℓ) < 3*2^ℓ+1 := by
  constructor
  · simpa using theorem9Bound_four ℓ 0 (Nat.two_pow_pos ℓ)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_comm 5 s]
  have small := radonHurwitzOfVal_le_two_pow (s+1)
  have pos := Nat.two_pow_pos s
  have p1 : 2^(s+1) = 2^s*2 := pow_succ ..
  have p4 : 2^(s+4) = 2^s*16 := pow_add ..
  have p5 : 2^(s+5) = 2^s*32 := pow_add ..
  have hr : radonHurwitz (2^(s+5)) ≤ 2^(s+4) := by
    rw [radonHurwitz_two_pow, show s+5=(s+1)+4 by omega,radonHurwitzOfVal_add_four]
    omega
  have hc := ceilingRho_le_pow hr
  unfold regularFourBound
  omega

end Trapezoid
