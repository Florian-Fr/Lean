module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TopComb.RiemannianMetrics.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Metric coefficients of maps into Euclidean spaces

The metric that is induced by a map `φ` from a planar region into a Euclidean space has the
coefficients `E = ⟪φ_x, φ_x⟫`, `F = ⟪φ_x, φ_y⟫` and `G = ⟪φ_y, φ_y⟫`. The formula is applied to
polar coordinates of the plane and to spherical coordinates.

## Main results

* `coordMetric_vectorSpace`, `coeffs_vectorSpace`: the coefficients of a map into a Euclidean space.
* `polarMap`, `coeffs_polarMap`: polar coordinates of the plane.
* `sphericalMap`, `coeffs_sphericalMap`: polar coordinates of a sphere of radius `R`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.1.6.
-/

@[expose] public section

open Manifold Real
open scoped ContDiff Manifold

noncomputable section

namespace TopComb.RiemannianMetrics

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The metric that is induced by a map into a Euclidean space. -/
theorem coordMetric_vectorSpace (φ : F → V) (z u w : F) :
    coordMetric 𝓘(ℝ, V) φ z u w = inner ℝ (fderiv ℝ φ z u) (fderiv ℝ φ z w) := by
  have h (a : F) : (coordVector 𝓘(ℝ, V) φ z a : V) = fderiv ℝ φ z a := by
    rw [coordVector_apply, mfderiv_eq_fderiv]
    rfl
  rw [← h, ← h]
  rfl

/-- The metric coefficients of a map into a Euclidean space, from its partial derivatives `X` and
`Y`. -/
theorem coeffs_vectorSpace {φ : ℝ × ℝ → V} {z : ℝ × ℝ} {X Y : V} (hφ : DifferentiableAt ℝ φ z)
    (hX : HasDerivAt (fun x ↦ φ (x, z.2)) X z.1) (hY : HasDerivAt (fun y ↦ φ (z.1, y)) Y z.2) :
    coeffE 𝓘(ℝ, V) φ z = inner ℝ X X ∧ coeffF 𝓘(ℝ, V) φ z = inner ℝ X Y ∧
      coeffG 𝓘(ℝ, V) φ z = inner ℝ Y Y := by
  have h1 : fderiv ℝ φ z (1, 0) = X :=
    (hφ.hasFDerivAt.comp_hasDerivAt (l := φ) (f := fun x ↦ (x, z.2)) z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).unique hX
  have h2 : fderiv ℝ φ z (0, 1) = Y :=
    (hφ.hasFDerivAt.comp_hasDerivAt (l := φ) (f := fun y ↦ (z.1, y)) z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).unique hY
  simp only [coeffE, coeffF, coeffG, coordMetric_vectorSpace, h1, h2, and_self]

end General

private theorem hasDerivAt_toLp {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

/-- The derivative of a curve in the three-dimensional Euclidean space. -/
theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ !₂[f s, g s, h s]) !₂[f', g', h'] t := by
  refine hasDerivAt_toLp fun i ↦ ?_
  fin_cases i
  exacts [hf, hg, hh]

/-- The derivative of a curve in the plane. -/
theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ !₂[f s, g s]) !₂[f', g'] t := by
  refine hasDerivAt_toLp fun i ↦ ?_
  fin_cases i
  exacts [hf, hg]

/-- Polar coordinates of the plane. -/
def polarMap (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[z.1 * cos z.2, z.1 * sin z.2]

theorem contDiff_polarMap : ContDiff ℝ ∞ polarMap := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  exacts [contDiff_fst.mul (contDiff_cos.comp contDiff_snd),
    contDiff_fst.mul (contDiff_sin.comp contDiff_snd)]

/-- **The Euclidean metric in polar coordinates**: `E = 1`, `F = 0`, `G = r²`. -/
theorem coeffs_polarMap (r ρ : ℝ) :
    coeffE 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap (r, ρ) = 1 ∧
      coeffF 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap (r, ρ) = 0 ∧
      coeffG 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap (r, ρ) = r ^ 2 := by
  have h := coeffs_vectorSpace (z := (r, ρ)) (contDiff_polarMap.differentiable (by simp) (r, ρ))
    (hasDerivAt_vec2 ((hasDerivAt_id r).mul_const (cos ρ)) ((hasDerivAt_id r).mul_const (sin ρ)))
    (hasDerivAt_vec2 ((hasDerivAt_cos ρ).const_mul r) ((hasDerivAt_sin ρ).const_mul r))
  rw [h.1, h.2.1, h.2.2]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  refine ⟨?_, ?_, ?_⟩
  · linear_combination sin_sq_add_cos_sq ρ
  · ring
  · linear_combination r ^ 2 * sin_sq_add_cos_sq ρ

/-- Polar coordinates `(x, ρ)` of the sphere of radius `R`, where `x` is the distance from the north
pole along the meridians. -/
def sphericalMap (R : ℝ) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R * sin (z.1 / R) * cos z.2, R * sin (z.1 / R) * sin z.2, R * cos (z.1 / R)]

theorem contDiff_sphericalMap (R : ℝ) : ContDiff ℝ ∞ (sphericalMap R) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ R * sin (z.1 / R) :=
    contDiff_const.mul (contDiff_sin.comp (contDiff_fst.div_const R))
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  exacts [h1.mul (contDiff_cos.comp contDiff_snd), h1.mul (contDiff_sin.comp contDiff_snd),
    contDiff_const.mul (contDiff_cos.comp (contDiff_fst.div_const R))]

theorem norm_sphericalMap {R : ℝ} (hR : 0 ≤ R) (z : ℝ × ℝ) : ‖sphericalMap R z‖ = R := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_iff_mul_self_eq (by positivity) hR]
  simp only [sphericalMap, Fin.sum_univ_three, norm_eq_abs, sq_abs]
  simp
  linear_combination R ^ 2 * sin (z.1 / R) ^ 2 * sin_sq_add_cos_sq z.2 +
    R ^ 2 * sin_sq_add_cos_sq (z.1 / R)

/-- **The metric of a sphere in polar coordinates**: `E = 1`, `F = 0`, `G = R² sin² (x / R)`. -/
theorem coeffs_sphericalMap {R : ℝ} (hR : R ≠ 0) (x ρ : ℝ) :
    coeffE 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sphericalMap R) (x, ρ) = 1 ∧
      coeffF 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sphericalMap R) (x, ρ) = 0 ∧
      coeffG 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sphericalMap R) (x, ρ) =
        R ^ 2 * sin (x / R) ^ 2 := by
  have h1 : HasDerivAt (fun x ↦ R * sin (x / R)) (cos (x / R)) x := by
    refine (((hasDerivAt_id' x).div_const R).sin.const_mul R).congr_deriv ?_
    field_simp
  have h2 : HasDerivAt (fun x ↦ R * cos (x / R)) (-sin (x / R)) x := by
    refine (((hasDerivAt_id' x).div_const R).cos.const_mul R).congr_deriv ?_
    field_simp
  have h := coeffs_vectorSpace (z := (x, ρ))
    ((contDiff_sphericalMap R).differentiable (by simp) (x, ρ))
    (hasDerivAt_vec3 (h1.mul_const (cos ρ)) (h1.mul_const (sin ρ)) h2)
    (hasDerivAt_vec3 ((hasDerivAt_cos ρ).const_mul (R * sin (x / R)))
      ((hasDerivAt_sin ρ).const_mul (R * sin (x / R))) (hasDerivAt_const ρ (R * cos (x / R))))
  rw [h.1, h.2.1, h.2.2]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp
  refine ⟨?_, ?_, ?_⟩
  · linear_combination cos (x / R) ^ 2 * sin_sq_add_cos_sq ρ + sin_sq_add_cos_sq (x / R)
  · ring
  · linear_combination R ^ 2 * sin (x / R) ^ 2 * sin_sq_add_cos_sq ρ

end TopComb.RiemannianMetrics
