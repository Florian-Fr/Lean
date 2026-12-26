module

public import TopComb.RiemannianMetrics.ConformalGeodesics
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chapter 6, Section 1: shortest curves of a conformal metric

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 6.1.1, p. 213.

A conformal metric given by a function `λ > 0` measures vectors by `|V| = λ(p) |V|_E`, so that
`E = G = λ²` and `F = 0` in the Euclidean coordinates. The scalar product in the formula for the
curvature is the product of the unit normal `N = (-y', x')` with the gradient of `λ`. The
differential equations (5.10) and (5.11) of Section 6.1.1 are in Section 5.2.
-/

public section

open Bundle Manifold Set TopComb.RiemannianMetrics
open scoped ContDiff Manifold

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]

/-- **Exercise 6.1.1** (p. 213): let the metric of the surface `Ω` be conformal in the coordinates
`φ` on `D`, with the factor `l = λ`, and let `γ = φ ∘ (x, y)` be a shortest curve on `[a, b]` that
is parametrized by Euclidean arc length. With `T = (x', y')` and the unit normal `N = (-y', x')`,
the Euclidean curvature `k` of `γ`, defined by `T' = k N`, satisfies `k = ⟪N, ∇λ⟫ / λ`. -/
theorem exercise_6_1_1 (hdim : Module.finrank ℝ E = 2) {φ : ℝ × ℝ → Ω} {D : Set (ℝ × ℝ)}
    {l : ℝ × ℝ → ℝ} {x y : ℝ → ℝ} {a b : ℝ} (hD : IsOpen D)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ φ D) (hl : ContDiffOn ℝ ∞ l D) (hl0 : ∀ z ∈ D, 0 < l z)
    (hE : ∀ z ∈ D, coeffE I φ z = l z ^ 2) (hF : ∀ z ∈ D, coeffF I φ z = 0)
    (hG : ∀ z ∈ D, coeffG I φ z = l z ^ 2) (hx : ContDiffOn ℝ 2 x (Ioo a b))
    (hy : ContDiffOn ℝ 2 y (Ioo a b)) (hxy : ∀ t ∈ Ioo a b, (x t, y t) ∈ D)
    (h1 : ∀ t ∈ Ioo a b, deriv x t ^ 2 + deriv y t ^ 2 = 1)
    (h : eVariationOn (fun t ↦ φ (x t, y t)) (Icc a b) ≤ edist (φ (x a, y a)) (φ (x b, y b)))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let N : EuclideanSpace ℝ (Fin 2) := !₂[-deriv y t, deriv x t]
    let gradient : EuclideanSpace ℝ (Fin 2) :=
      !₂[fderiv ℝ l (x t, y t) (1, 0), fderiv ℝ l (x t, y t) (0, 1)]
    let k : ℝ := inner ℝ N gradient / l (x t, y t)
    !₂[deriv (deriv x) t, deriv (deriv y) t] = k • N := by
  intro N gradient k
  have hk : k = (deriv x t * fderiv ℝ l (x t, y t) (0, 1) -
      deriv y t * fderiv ℝ l (x t, y t) (1, 0)) / l (x t, y t) := by
    simp only [k, N, gradient, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp
    ring
  obtain ⟨h2, h3⟩ := deriv_deriv_of_isShortest_conformal hdim hD
    (hφ.of_le ENat.LEInfty.out) (hl.of_le ENat.LEInfty.out) hl0 hE hF hG hx hy
    hxy h1 h ht
  rw [h2, h3, ← hk]
  ext i
  fin_cases i <;> simp [N]

end MetricGeometry
