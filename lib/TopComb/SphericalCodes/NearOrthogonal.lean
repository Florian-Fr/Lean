module

public import TopComb.SphericalCodes.Welch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TopComb.Rips.Angular

@[expose] public section

/-!
# Nearly orthogonal codes

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/NearOrthogonal.lean` (general part).
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Rips
open Examples
variable {d : ℕ} {r : ℝ}
theorem cosθ (x y : S d) : Real.cos (θ x y) = inner ℝ x.val y.val := by
  rw [angle_formula]
  have hh : |inner ℝ x.val y.val| ≤ 1 := by simpa using abs_real_inner_le_norm x.val y.val
  exact Real.cos_arccos (abs_le.mp hh).1 (abs_le.mp hh).2

end Rips

end TopComb
