module

public import OptimalBrouwer.Basic
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

@[expose] public section

namespace OptimalBrouwer

/-- The ordinary Brouwer theorem, specialized from the proved TauCeti theorem. -/
theorem exists_fixedPoint_ball (n : ℕ) (f : Ball n → Ball n) (hf : Continuous f) :
    ∃ x, f x = x :=
  TauCeti.brouwerFixedPoint_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (by norm_num : (0 : ℝ) ≤ 1) ⟨f, hf⟩

end OptimalBrouwer
