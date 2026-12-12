module

public import TopComb.Circle.TrigMoment

@[expose] public section

/-!
# The symmetric trigonometric moment curve

Lemma 2.1 of arXiv:2106.14677 (Theorem 5 of arXiv:1907.06276), from the library's
`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`. The circle `S¹ = ℝ/2πℤ` is parametrized
by angles `t ∈ ℝ`; the geodesic distance of two angles `s, t` is the angle
`θ (circlePoint s) (circlePoint t)` between the points `(cos s, sin s)` and `(cos t, sin t)`.
-/

noncomputable section
open Real TopComb TopComb.Rips TopComb.Circle

namespace ProjectiveCodes

/-- Lemma 2.1 of arXiv:2106.14677 (Theorem 5 of arXiv:1907.06276, H. Adams, J. Bush, F. Frick):
if `X ⊆ S¹` has all pairwise distances less than `2πk/(2k+1)`, the convex hull of `SM_{2k}(X)`
does not contain the origin. For `k = 1` this is Jung's theorem in the plane. -/
theorem lemma_2_1 {k : ℕ} (X : Set ℝ)
    (hX : ∀ s ∈ X, ∀ t ∈ X, θ (circlePoint s) (circlePoint t) < 2 * π * k / (2 * k + 1)) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ convexHull ℝ (symTrigMoment k '' X) :=
  zero_notMem_convexHull_symTrigMoment hX

end ProjectiveCodes
