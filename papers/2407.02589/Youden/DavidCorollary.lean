module

public import Youden.Main
public import Youden.ConvexPosition
public import Youden.DavidExact

/-! # The asymptotic probability of failure of convex position

In dimension `d`, failure of convex position is the event that a singleton
forms one side of a Radon partition. Equation (6) follows from David's
one-positive asymptotic and the unequal-side case of Theorem 4.
-/

@[expose] public section

noncomputable section

namespace Youden

open MeasureTheory Filter Asymptotics Real

/-- **Corollary 6, equation (6).** The probability that `d+2` independent standard
Gaussian points in dimension `d` fail to be in convex position. -/
theorem cor6 :
    (fun d => (gaussPts (d+2) d).real {x | ¬ ConvexPosition x}) ~[atTop]
      (fun d : ℕ => 2 * √(exp d / (2 * ((d:ℝ)+2) ^ ((d:ℤ)-2) * (2*π) ^ (d+1)))) := by
  have h := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ))).mul
    (david_one_asymptotic.comp_tendsto (tendsto_add_atTop_nat 2))
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    change 2 * (youden (d+2) 1).toReal = _
    rw [not_convexPosition_eq, Measure.real, thm4 (by omega),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  · filter_upwards [eventually_ge_atTop 2] with d hd
    change 2 * davidTerm (d+2) = _
    have hz : ((d - 2 : ℕ) : ℤ) = (d:ℤ)-2 := by omega
    rw [← hz, zpow_natCast, davidTerm, show d+2-4 = d-2 by omega,
      show d+2-1 = d+1 by omega]
    simp

end Youden
