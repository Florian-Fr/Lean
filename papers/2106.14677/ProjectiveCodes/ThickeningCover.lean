module

public import ProjectiveCodes.Thickening
public import TopComb.MetricThickening.SphereCover

@[expose] public section

/-!
# Projective covers and upper bounds for sphere thickenings

Theorem 3 of arXiv:2106.14677 gives an odd sphere map from a strict cover of
projective space. The statement includes negative thickening scales, whose spaces
are empty.
-/

noncomputable section

open TopComb TopComb.Rips TopComb.Examples

namespace ProjectiveCodes

/-- Theorem 3 of arXiv:2106.14677: `n` projective balls of radius `δ` give an odd map
from `S^d_(π-2δ)` into `S^(n-1)`. -/
theorem theorem_3 {d n : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin n → RP d)
    (hx : ∀ y, ∃ j, pdist y (x j) < δ) :
    OddSphereMap (sphereInv d (Real.pi - 2 * δ)) n :=
  thickening_oddSphereMap_of_cover hδ x hx

/-- The mapping-index upper bound in Theorem 3 of arXiv:2106.14677. -/
theorem theorem_3_index {d n : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Fin n → RP d)
    (hx : ∀ y, ∃ j, pdist y (x j) < δ) :
    index (sphereInv d (Real.pi - 2 * δ)) ≤ (((n : ℝ) - 1 : ℝ) : WithTop ℝ) :=
  (theorem_3 hδ x hx).index_le

end ProjectiveCodes
