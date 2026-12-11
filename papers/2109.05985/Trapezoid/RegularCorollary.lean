module

public import Trapezoid.Main
public import Trapezoid.RegularObstruction
public import Trapezoid.RegularDimension

@[expose] public section

/-! # The least target dimension for 4-regular maps -/

namespace Trapezoid

open TauCeti

/-- Corollary 11 in nonexistence form. -/
theorem cor11 {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2*d + 2^Nat.clog 2 (radonHurwitz d)) :
    ¬ ∃ f : E d → E n, IsKRegular 4 f := by
  apply cor11_of_trapezoid (q := 2*d + 2^Nat.clog 2 (radonHurwitz d) - 1) hd (by omega)
  exact fun _ h f hf hi => thm3 hd h f hf hi

/-- Corollary 11 as printed. The dimension `n(d,4)` exists by the explicit polynomial
construction of regular maps. -/
theorem cor11_min {d : ℕ} (hd : 1 ≤ d) :
    2*d + 2^Nat.clog 2 (radonHurwitz d) + 1 ≤ regularDimension d 4 := by
  by_contra! h
  exact cor11 hd (by omega) (exists_at_regularDimension d 4)

end Trapezoid
