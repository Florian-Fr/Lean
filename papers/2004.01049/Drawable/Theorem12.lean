module

public import Drawable.Curvature
public import Drawable.Dissection
public import Drawable.SnakeCurve
public import Drawable.SnakeDissection
public import Drawable.SnakeJordan

/-! # The snake

Theorem 1.2 and Remark 4.3 of arXiv:2004.01049. The snake `snake` is a Jordan loop of circular
arcs of radius at least `r = 1.001` and line segments, parametrized by arc length and `C¹`. Its
interior region, open or closed, is totally `12`-dissected at `(2.964, 3.735)` with thickness
`0.793`; since `2.964 < cot (π / 12)`, Theorem 4.6 shows that it is neither drawable nor
closed-disk drawable. The unit disks on either side of the snake touch it only at the point of
tangency nearby, so it is locally drawable and locally closed-disk drawable.
-/

@[expose] public section

noncomputable section

open Set

namespace Drawable

/-- Remark 4.3 of arXiv:2004.01049: the snake has the rolling-disk property of Lemma 4.1, and
its interior region, open or closed, is locally drawable and locally closed-disk drawable. -/
theorem remark_4_3 : HasRollingDisks snake ∧
    LocallyDrawable (interiorRegion snake) ∧ LocallyDrawableLe (interiorRegion snake) ∧
      LocallyDrawable (closure (interiorRegion snake)) ∧
        LocallyDrawableLe (closure (interiorRegion snake)) := by
  have hR : HasRollingDisks snake := hasRollingDisks_of_piecewise (by norm_num [snakeRadius])
    contDiff_snake norm_deriv_snake snake_isPiecewiseArcsAndSegments
  exact ⟨hR, locallyDrawable_of_hasRollingDisks snake_isJordanLoop contDiff_snake
    norm_deriv_snake hR⟩

/-- The interior region of the snake, open or closed, is totally `12`-dissected at
`(2.964, 3.735)` with thickness `0.793`. -/
theorem totallyDissected_snake :
    TotallyDissected (interiorRegion snake) 12 2.964 3.735 0.793 ∧
      TotallyDissected (closure (interiorRegion snake)) 12 2.964 3.735 0.793 := by
  obtain ⟨σ, hσ, hside⟩ := exists_side snake_isJordanLoop contDiff_snake norm_deriv_snake
    remark_4_3.1
  exact snake_totallyDissected hσ hside isClosed_range_snake

/-- The inner radius of the dissection of the snake is below `cot (π / 12) = 2 + √3`. -/
theorem snake_lt_cot : (2.964 : ℝ) < Real.cot (Real.pi / (12 : ℕ)) := by
  rw [show ((12 : ℕ) : ℝ) = 12 by norm_num, cot_pi_div_twelve, snakeK]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- Theorem 1.2 of arXiv:2004.01049: there is a Jordan loop, `C¹` and parametrized by arc length,
made of circular arcs of radius at least `1.001` and line segments (so its curvature lies strictly
between `-1` and `1` wherever it is defined), whose interior region is neither drawable nor
closed-disk drawable, but is locally drawable and locally closed-disk drawable. The same holds
for the closed region. -/
theorem theorem_1_2 : ∃ γ : ℝ → P, IsJordanLoop γ ∧ ContDiff ℝ 1 γ ∧
    (∀ s, ‖deriv γ s‖ = 1) ∧ IsPiecewiseArcsAndSegments γ 1.001 ∧
    ¬ Drawable (interiorRegion γ) ∧ ¬ DrawableLe (interiorRegion γ) ∧
    ¬ Drawable (closure (interiorRegion γ)) ∧ ¬ DrawableLe (closure (interiorRegion γ)) ∧
    LocallyDrawable (interiorRegion γ) ∧ LocallyDrawableLe (interiorRegion γ) ∧
    LocallyDrawable (closure (interiorRegion γ)) ∧
      LocallyDrawableLe (closure (interiorRegion γ)) := by
  obtain ⟨h1, h2⟩ := totallyDissected_snake
  have hp : IsPiecewiseArcsAndSegments snake 1.001 := by
    have h := snake_isPiecewiseArcsAndSegments
    rwa [snakeRadius, show ((1001 / 1000 : ℝ)) = 1.001 by norm_num] at h
  obtain ⟨-, l1, l2, l3, l4⟩ := remark_4_3
  exact ⟨snake, snake_isJordanLoop, contDiff_snake, norm_deriv_snake, hp,
    theorem_4_6 (by decide) (by norm_num) h1 snake_lt_cot,
    theorem_4_6_le (by decide) (by norm_num) h1 snake_lt_cot,
    theorem_4_6 (by decide) (by norm_num) h2 snake_lt_cot,
    theorem_4_6_le (by decide) (by norm_num) h2 snake_lt_cot, l1, l2, l3, l4⟩

end Drawable
