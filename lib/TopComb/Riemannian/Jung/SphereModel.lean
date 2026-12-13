module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The orthographic model map of the sphere

For `κ > 0` let `S` be the sphere of curvature `κ` (radius `1/√κ`) and identify a tangent space
`V` of `S` at a point `o` with the vectors `v` of `S` by `exp_o`. Orthogonal projection of `S` to
the tangent plane at `o` is, in these coordinates,

`ψ(v) = (sin(√κ ‖v‖) / (√κ ‖v‖)) • v`.

Its differential at `v ≠ 0`, with `r = ‖v‖`, `h = sin(√κ r)/(√κ r)` and `z = p + q` split into a
part `p` along `v` and `q ⟂ v`, is `dψ_v z = cos(√κ r) • p + h • q`, so

`‖dψ_v z‖² ≤ ‖p‖² + h² ‖q‖²`,

the lower bound for `‖d(exp_c)_v z‖²` given by Rauch's comparison theorem under sectional
curvature `≤ κ` (`TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp`). On a sphere of radius `r`
about `o` the map `ψ` is the homothety of ratio `h`, so the hinge comparison through `ψ` gives the
chord form of Dekster's Jung theorem for `κ > 0`.

## Main results

* `TopComb.Jung.orthoMap`: the map `ψ`.
* `TopComb.Jung.exists_hasFDerivAt_orthoMap`: its differential and the norm bound.
-/

@[expose] public section

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace TopComb.Jung

/-- The ratio `sin(√κ r) / (√κ r)`. -/
def sincRatio (κ r : ℝ) : ℝ := sin (√κ * r) / (√κ * r)

/-- The orthographic map `ψ(v) = (sin(√κ ‖v‖) / (√κ ‖v‖)) • v`. -/
def orthoMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (κ : ℝ) (v : V) : V :=
  sincRatio κ ‖v‖ • v

theorem hasDerivAt_sincRatio {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    HasDerivAt (sincRatio κ) ((cos (√κ * r) - sincRatio κ r) / r) r := by
  have hs : 0 < √κ := sqrt_pos.2 hκ
  have h1 : HasDerivAt (fun x ↦ sin (√κ * x)) (cos (√κ * r) * (√κ * 1)) r :=
    ((hasDerivAt_id r).const_mul √κ).sin
  have h2 : HasDerivAt (fun x ↦ √κ * x) (√κ * 1) r := (hasDerivAt_id r).const_mul √κ
  have h := h1.div h2 (by positivity)
  have he : sincRatio κ = fun x ↦ sin (√κ * x) / (√κ * x) := rfl
  rw [he]
  convert h using 1
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem hasFDerivAt_norm_of_ne_zero {v : V} (hv : v ≠ 0) :
    HasFDerivAt (fun x : V ↦ ‖x‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (by positivity)
  simp only [sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext z
  simp
  field_simp

/-- **The differential of the orthographic map.** At `v ≠ 0`, `ψ` has a derivative `D` with
`‖D z‖² ≤ ⟪z, v⟫² / ‖v‖² + h² ‖z - (⟪z, v⟫ / ‖v‖²) • v‖²`, where `h = sin(√κ ‖v‖)/(√κ ‖v‖)`. -/
theorem exists_hasFDerivAt_orthoMap {κ : ℝ} (hκ : 0 < κ) {v : V} (hv : v ≠ 0) :
    ∃ D : V →L[ℝ] V, HasFDerivAt (orthoMap κ) D v ∧ ∀ z, ‖D z‖ ^ 2 ≤
      ⟪z, v⟫ ^ 2 / ‖v‖ ^ 2 + sincRatio κ ‖v‖ ^ 2 * ‖z - (⟪z, v⟫ / ‖v‖ ^ 2) • v‖ ^ 2 := by
  set r := ‖v‖
  have hr : 0 < r := norm_pos_iff.2 hv
  have hg := (hasDerivAt_sincRatio hκ hr).comp_hasFDerivAt v (hasFDerivAt_norm_of_ne_zero hv)
  have hψ : HasFDerivAt (orthoMap κ) _ v := hg.smul (hasFDerivAt_id v)
  set h := sincRatio κ r
  set D : V →L[ℝ] V := h • ContinuousLinearMap.id ℝ V +
    ((cos (√κ * r) - h) / r * r⁻¹) • (innerSL ℝ v).smulRight v
  refine ⟨D, hψ.congr_fderiv ?_, fun z ↦ ?_⟩
  · ext z
    simp [D, h, r, smul_smul]
    rfl
  set α := ⟪z, v⟫
  set p : V := (α / r ^ 2) • v
  have hDz : D z = h • (z - p) + cos (√κ * r) • p := by
    simp only [D, p, α]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_comm z v, smul_smul]
    have : (cos (√κ * r) - h) / r * r⁻¹ * ⟪z, v⟫ =
        h * (⟪z, v⟫ / r ^ 2) * (-1) + cos (√κ * r) * (⟪z, v⟫ / r ^ 2) := by
      field_simp; ring
    rw [this]
    module
  have hpq : ⟪z - p, p⟫ = 0 := by
    simp only [p, inner_sub_left, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
      conj_trivial, α]
    rw [real_inner_comm v z]
    field_simp
    ring
  have hp : ‖p‖ ^ 2 = α ^ 2 / r ^ 2 := by
    simp only [p, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    rfl
  rw [hDz, norm_add_sq_real, inner_smul_left, inner_smul_right, hpq, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hp]
  simp only [conj_trivial, mul_zero, add_zero]
  have hc : cos (√κ * r) ^ 2 ≤ 1 := cos_sq_le_one _
  have : 0 ≤ α ^ 2 / r ^ 2 := by positivity
  nlinarith

/-- On the sphere `‖v‖ = r` the orthographic map is the homothety of ratio `sin(√κ r)/(√κ r)`. -/
theorem orthoMap_sub_orthoMap {κ : ℝ} {u v : V} {r : ℝ} (hu : ‖u‖ = r) (hv : ‖v‖ = r) :
    orthoMap κ u - orthoMap κ v = sincRatio κ r • (u - v) := by
  simp only [orthoMap, hu, hv, smul_sub]

end TopComb.Jung
