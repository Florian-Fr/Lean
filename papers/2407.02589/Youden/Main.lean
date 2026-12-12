module

public import Youden.RadonLaw
public import Youden.Samples
public import Youden.Events

@[expose] public section
namespace Youden

/-- Theorem 4, with two distinct choices of the smaller side. -/
theorem thm4 {d k : ℕ} (hk : 2*k < d+2) :
    gaussPts (d+2) d (smallSideEq d k) = 2 * youden (d+2) k := by
  rw [smallSide_law, measure_min_card hk, youden_symm (by omega) (by omega), two_mul]

/-- Theorem 4 at the midpoint `2*k = d+2`. The balanced partition is counted once. -/
theorem thm4_mid {d k : ℕ} (hk : 2*k = d+2) :
    gaussPts (d+2) d (smallSideEq d k) = youden (d+2) k := by
  rw [smallSide_law, measure_min_card_mid hk]

end Youden
