module

public import TopComb.MixedHelly.Depth
public import TopComb.MixedHelly.Projection
public import TopComb.MixedHelly.Products
public import TopComb.MixedHelly.Parity

/-! # Helly and Radon numbers of the mixed integer space

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


/-- The embedding of the mixed space. -/
abbrev mixed (n d : ℕ) := extend (lattice d) n

/-- Theorem 1.1, (3), including both pure cases. -/
theorem helly_mixed (n d : ℕ) : helly (mixed n d) = ((n+1)*2^d : ℕ) := by
  rw [Nat.cast_mul]
  exact le_antisymm ((helly_real_left (lattice d) n).trans
    (mul_le_mul_right (helly_lattice d) _))
    ((mul_le_mul_left (helly_real_lower n) _).trans (helly_integer_right id d))

/-- Theorem 1.5, (5), including zero-dimensional factors. -/
theorem radon_mixed (n d : ℕ) :
    ((n+1)*2^d + 1 : ℕ) ≤ radon (mixed n d) ∧
      radon (mixed n d) ≤ ((n+d)*(n+1)*2^d - n - d + 2 : ℕ) := by
  constructor
  · rw [Nat.cast_add,Nat.cast_one,← helly_mixed]
    exact hellyNumber_add_one_le _
  · have h := radon_le (hellyNumber_le_iff.mp (helly_mixed n d).le)
    rw [Module.finrank_prod, Nat.mul_sub, Nat.mul_one, ← Nat.mul_assoc,Nat.sub_add_eq] at h
    simpa [R] using h

end TopComb.MixedHelly
