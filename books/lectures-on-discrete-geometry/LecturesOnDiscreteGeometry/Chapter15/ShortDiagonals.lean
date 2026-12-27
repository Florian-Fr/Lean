module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Chapter 15: The short diagonals lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.4, p. 371.
-/

public section

namespace LecturesOnDiscreteGeometry

/-- **Lemma 15.4.2** (p. 371), the short diagonals lemma. For arbitrary points `x_1, x_2, x_3, x_4`
in a Euclidean space the sum of the squares of the two diagonals `x_1 x_3` and `x_2 x_4` is at most
the sum of the squares of the four sides. The statement holds in every real inner product space. -/
theorem lemma_15_4_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ x₃ x₄ : E) :
    dist x₁ x₃ ^ 2 + dist x₂ x₄ ^ 2 ≤
      dist x₁ x₂ ^ 2 + dist x₂ x₃ ^ 2 + dist x₃ x₄ ^ 2 + dist x₄ x₁ ^ 2 := by
  have h := sq_nonneg ‖x₁ - x₂ + x₃ - x₄‖
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right] at h ⊢
  linarith [real_inner_comm x₁ x₂, real_inner_comm x₁ x₃, real_inner_comm x₁ x₄,
    real_inner_comm x₂ x₃, real_inner_comm x₂ x₄, real_inner_comm x₃ x₄]

end LecturesOnDiscreteGeometry
