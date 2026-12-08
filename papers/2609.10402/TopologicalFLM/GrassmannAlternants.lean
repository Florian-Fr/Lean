module

public import TopologicalFLM.GrassmannPowerSum

public section
noncomputable section
namespace TopologicalFLM.Geometry.Borel
open Finset MvPolynomial TauCeti

/-- The rectangle obtained by adding `a` to each of the `b` staircase exponents
occurs with positive coefficient after `a*b` unit moves. -/
theorem rectangle_coeff_pos (a b : ℕ) :
    0 < (psum (Fin b) ℚ 1 ^ (a*b) * alternant (Fin b) ℚ (fun i => b-1-i)).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin b => b-1-i+a) := by
  simpa only [one_mul] using power_sum_rectangle_coeff_pos 1 a b (by decide)

end TopologicalFLM.Geometry.Borel
