module

public import Youden.Moments
public import Youden.Quadrant
public import Youden.Samples

@[expose] public section
noncomputable section
namespace Youden
open MeasureTheory

/-- David's finite formula for four observations, by the Gaussian quadrant
probability and a second factorial moment of the number above the mean. -/
theorem david_four : (youden 4 2).toReal = 6 / Real.pi * Real.arcsin (1/3) := by
  have pair (i j : Fin 4) (hij : i ≠ j) := above_pair_probability (by decide : 3 ≤ 4) i j hij
  have h := four_from_pair (q := 1/4 - Real.arcsin (1/3)/(2*Real.pi))
    (fun i j hij => by have h := pair i j hij; norm_num [bothAbove] at h ⊢; exact h)
    (youden_zero (by decide)) (fun _ hk => youden_symm (by decide) hk)
  rw [h]
  ring

/-- David's finite formula for five observations. -/
theorem david_five : (youden 5 2).toReal = 1/4 + 5/(2*Real.pi) * Real.arcsin (1/4) := by
  have pair (i j : Fin 5) (hij : i ≠ j) := above_pair_probability (by decide : 3 ≤ 5) i j hij
  have h := five_from_pair (q := 1/4 - Real.arcsin (1/4)/(2*Real.pi))
    (fun i j hij => by have h := pair i j hij; norm_num [bothAbove] at h ⊢; exact h)
    (youden_zero (by decide)) (fun _ hk => youden_symm (by decide) hk)
  rw [h]
  ring

end Youden
