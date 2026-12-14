module

public import HausdorffGH.Jung
public import TopComb.Riemannian.FlatTorus

/-!
# Example 7.5: the flat torus

Example 7.5 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride): the flat torus
`Tⁿ = S¹ × ⋯ × S¹` (`TopComb.FlatTorus n`, the quotient `ℝⁿ / 2π ℤⁿ` with the metric descended
from the Euclidean metric and its Riemannian distance) has sectional curvatures `0`
(`TopComb.FlatTorus.sectionalCurvature_eq_zero`), so `α(n, 0) = √((n+1)/(2n))`
(`jungAlpha_of_nonpos`), and convexity radius `ρ(Tⁿ) = π/2`
(`TopComb.FlatTorus.convexityRadius_eq`). Theorem 4 (`theorem_4`) then gives the displayed
inequality (`example_7_5`).
-/

@[expose] public section

open Metric Module TopComb Real Set
open scoped Manifold

noncomputable section

namespace HausdorffGH

/-- For `κ ≤ 0`, `α(n, κ) = √((n+1)/(2n))` (Definition 7.2). -/
theorem jungAlpha_of_nonpos (n : ℕ) {κ : ℝ} (hκ : κ ≤ 0) :
    jungAlpha n κ = √((n + 1) / (2 * n)) := by
  rw [jungAlpha, ite_eq_left hκ]

/-- **Example 7.5 of arXiv:2309.16648.** For nonempty `X, Y ⊆ Tⁿ`, `n ≥ 1`,
`d_GH(X, Y) ≥ min {√((n+1)/(2n)) d_H(X, Tⁿ) - d_H(Y, Tⁿ),
(√((n+1)/(2n)) · π/2 - 2 d_H(Y, Tⁿ)) / (2 √((n+1)/(2n)) + 2)}`. -/
theorem example_7_5 {n : ℕ} (hn : 1 ≤ n) {X Y : Set (FlatTorus n)} (hX : X.Nonempty)
    (hY : Y.Nonempty) :
    min (√((n + 1) / (2 * n)) * hausdorffDist X univ - hausdorffDist Y univ)
        ((√((n + 1) / (2 * n)) * (π / 2) - 2 * hausdorffDist Y univ) /
          (2 * √((n + 1) / (2 * n)) + 2)) ≤
      (correspondenceEGHDist X Y).toReal := by
  have h := theorem_4 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) FlatTorus.sectionalCurvatureLE_zero
    (by rwa [finrank_euclideanSpace_fin]) hX hY (τ := π / 2)
    (by rw [jungScale, ite_eq_left le_rfl, FlatTorus.convexityRadius_eq hn])
  rwa [finrank_euclideanSpace_fin, jungAlpha_of_nonpos n le_rfl] at h

end HausdorffGH
