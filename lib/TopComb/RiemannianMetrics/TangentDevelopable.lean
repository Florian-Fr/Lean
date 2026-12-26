module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tangent developable surfaces are flat

Let `γ` be a curve with unit speed in a Euclidean space whose curvature does not vanish at `u₀`. The
surface `φ(u, v) = γ(u) + v γ'(u)` that is swept out by the tangent lines is flat near every point
`(u₀, v₀)` with `v₀ ≠ 0`: the corresponding map for a plane curve with the same curvature induces the
same metric and is a diffeomorphism onto a planar region.

## Main results

* `exists_planar_coordinates_of_tangent_developable`: the diffeomorphism onto a planar region.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 5.1.10.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace TopComb.RiemannianMetrics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar product of two tangent vectors `a T + b N` for vectors `T`, `N` with `|T| = 1`,
`⟪T, N⟫ = 0` and `|N| = k`. -/
private theorem inner_smul_add_smul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {T N : W} {k : ℝ} (hT : ‖T‖ = 1) (hTN : (inner ℝ T N : ℝ) = 0) (hN : ‖N‖ = k) (a b c d : ℝ) :
    (inner ℝ (a • T + b • N) (c • T + d • N) : ℝ) = a * c + b * d * k ^ 2 := by
  have h1 : (inner ℝ N T : ℝ) = 0 := by rw [real_inner_comm, hTN]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hTN, h1,
    real_inner_self_eq_norm_sq, hT, hN]
  ring

/-- The derivative of `(u, v) ↦ α(u) + v β(u)`. -/
private theorem hasFDerivAt_add_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α β : ℝ → W} {α' β' : W} {z : ℝ × ℝ} (hα : HasDerivAt α α' z.1) (hβ : HasDerivAt β β' z.1) :
    ∃ L : ℝ × ℝ →L[ℝ] W, HasFDerivAt (fun w : ℝ × ℝ ↦ α w.1 + w.2 • β w.1) L z ∧
      ∀ a : ℝ × ℝ, L a = a.1 • α' + a.2 • β z.1 + (z.2 * a.1) • β' := by
  have h1 := hα.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h2 := hβ.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  refine ⟨_, h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul h2), fun a ↦ ?_⟩
  simp [smul_smul]
  module

/-- **Tangent developable surfaces are flat.** Let `γ` be a smooth curve with unit speed and
`γ''(u₀) ≠ 0`, let `φ(u, v) = γ(u) + v γ'(u)` and let `v₀ ≠ 0`. Then there is a diffeomorphism `e` of
a neighbourhood of `(u₀, v₀)` onto an open set of the plane that preserves the scalar products of
tangent vectors, where the metric of the source is the one induced by `φ`. -/
theorem exists_planar_coordinates_of_tangent_developable {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ)
    (h1 : ∀ u, ‖deriv γ u‖ = 1) {u₀ v₀ : ℝ} (hu : deriv (deriv γ) u₀ ≠ 0) (hv : v₀ ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ, (u₀, v₀) ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ z ∈ e.source,
        Function.Injective (fderiv ℝ (fun w : ℝ × ℝ ↦ γ w.1 + w.2 • deriv γ w.1) z) ∧
        ∀ a b : ℝ × ℝ, (inner ℝ (fderiv ℝ e z a) (fderiv ℝ e z b) : ℝ) =
          inner ℝ (fderiv ℝ (fun w : ℝ × ℝ ↦ γ w.1 + w.2 • deriv γ w.1) z a)
            (fderiv ℝ (fun w : ℝ × ℝ ↦ γ w.1 + w.2 • deriv γ w.1) z b) := by
  have hγ1 : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hγ2 : ContDiff ℝ ∞ (deriv (deriv γ)) := (contDiff_infty_iff_deriv.1 hγ1).2
  have hd1 (u : ℝ) : HasDerivAt γ (deriv γ u) u := (hγ.differentiable (by simp) u).hasDerivAt
  have hd2 (u : ℝ) : HasDerivAt (deriv γ) (deriv (deriv γ) u) u :=
    (hγ1.differentiable (by simp) u).hasDerivAt
  have horth (u : ℝ) : (inner ℝ (deriv γ u) (deriv (deriv γ) u) : ℝ) = 0 := by
    have h2 := (hd2 u).norm_sq
    simp only [h1, one_pow] at h2
    linarith [h2.unique (hasDerivAt_const u (1 : ℝ))]
  -- the plane curve with the same curvature
  set k : ℝ → ℝ := fun u ↦ ‖deriv (deriv γ) u‖ with hk
  have hkc : Continuous k := hγ2.continuous.norm
  set θ : ℝ → ℝ := fun u ↦ ∫ s in u₀..u, k s with hθ
  have hθ' (u : ℝ) : HasDerivAt θ (k u) u :=
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
  set τ : ℝ → ℂ := fun u ↦ Complex.exp (θ u * Complex.I) with hτ
  have hτ' (u : ℝ) : HasDerivAt τ (k u • (Complex.I * τ u)) u := by
    convert ((hθ' u).ofReal_comp.mul_const Complex.I).cexp using 1
    simp only [hτ, Complex.real_smul]
    ring
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun u ↦ (hτ' u).continuousAt
  set σ : ℝ → ℂ := fun u ↦ ∫ s in u₀..u, τ s with hσ
  have hσ' (u : ℝ) : HasDerivAt σ (τ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hτc.intervalIntegrable _ _)
      (hτc.stronglyMeasurableAtFilter _ _) hτc.continuousAt
  have hτn (u : ℝ) : ‖τ u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let φ : ℝ × ℝ → V := fun w ↦ γ w.1 + w.2 • deriv γ w.1
  let f : ℝ × ℝ → ℂ := fun w ↦ σ w.1 + w.2 • τ w.1
  -- the set of regular points
  let Ω : Set (ℝ × ℝ) := {z | deriv (deriv γ) z.1 ≠ 0 ∧ z.2 ≠ 0}
  have hΩ : IsOpen Ω :=
    (isOpen_ne_fun (hγ2.continuous.comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hmetric {z : ℝ × ℝ} : ∃ (A : ℝ × ℝ →L[ℝ] V) (B : ℝ × ℝ →L[ℝ] ℂ), HasFDerivAt φ A z ∧
      HasFDerivAt f B z ∧ (∀ a b, (inner ℝ (B a) (B b) : ℝ) = inner ℝ (A a) (A b)) ∧
      ∀ a, (inner ℝ (A a) (A a) : ℝ) =
        (a.1 + a.2) ^ 2 + (z.2 * a.1 * ‖deriv (deriv γ) z.1‖) ^ 2 := by
    obtain ⟨A, hA, hA'⟩ := hasFDerivAt_add_smul (hd1 z.1) (hd2 z.1)
    obtain ⟨B, hB, hB'⟩ := hasFDerivAt_add_smul (hσ' z.1) (hτ' z.1)
    have eA (a b : ℝ × ℝ) : (inner ℝ (A a) (A b) : ℝ) = (a.1 + a.2) * (b.1 + b.2) +
        z.2 * a.1 * (z.2 * b.1) * k z.1 ^ 2 := by
      rw [hA', hA', ← add_smul, ← add_smul,
        inner_smul_add_smul (h1 _) (horth _) (k := k z.1) rfl]
    refine ⟨A, B, hA, hB, fun a b ↦ ?_, fun a ↦ by rw [eA]; ring⟩
    rw [eA, hB', hB', ← add_smul, ← add_smul]
    refine inner_smul_add_smul (hτn _) ?_ ?_ _ _ _ _
    · rw [Complex.inner]
      simp
      ring
    · rw [norm_smul, norm_mul, hτn, Complex.norm_I, mul_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
  have hf : ContDiffOn ℝ ∞ f Ω := by
    have hJ : IsOpen {u : ℝ | deriv (deriv γ) u ≠ 0} :=
      isOpen_ne_fun hγ2.continuous continuous_const
    have h2 : ContDiffOn ℝ ∞ θ {u : ℝ | deriv (deriv γ) u ≠ 0} := by
      refine (contDiffOn_infty_iff_deriv_of_isOpen hJ).2
        ⟨fun u _ ↦ (hθ' u).differentiableAt.differentiableWithinAt, ?_⟩
      rw [funext fun u ↦ (hθ' u).deriv]
      exact hγ2.contDiffOn.norm ℝ fun u hu ↦ hu
    have h3 : ContDiffOn ℝ ∞ τ {u : ℝ | deriv (deriv γ) u ≠ 0} :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn h2).mul contDiffOn_const).cexp
    have h4 : ContDiffOn ℝ ∞ σ {u : ℝ | deriv (deriv γ) u ≠ 0} := by
      refine (contDiffOn_infty_iff_deriv_of_isOpen hJ).2
        ⟨fun u _ ↦ (hσ' u).differentiableAt.differentiableWithinAt, ?_⟩
      rwa [funext fun u ↦ (hσ' u).deriv]
    have hm : MapsTo Prod.fst Ω {u : ℝ | deriv (deriv γ) u ≠ 0} := fun z hz ↦ hz.1
    exact (h4.comp contDiff_fst.contDiffOn hm).add
      (contDiff_snd.contDiffOn.smul (h3.comp contDiff_fst.contDiffOn hm))
  have hinj {z : ℝ × ℝ} (hz : z ∈ Ω) {A : ℝ × ℝ →L[ℝ] V} (hA : ∀ a, (inner ℝ (A a) (A a) : ℝ) =
      (a.1 + a.2) ^ 2 + (z.2 * a.1 * ‖deriv (deriv γ) z.1‖) ^ 2) {a : ℝ × ℝ}
      (ha : A a = 0) : a = 0 := by
    have h2 := hA a
    rw [ha, inner_zero_left] at h2
    obtain ⟨h4, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h2.symm
    have h5 : a.1 = 0 := by simpa [hz.1, hz.2] using h3
    have h6 : a.1 + a.2 = 0 := by simpa using h4
    exact Prod.ext h5 (by simpa [h5] using h6)
  -- the derivative of the map to the plane is invertible at regular points
  have hequiv {z : ℝ × ℝ} (hz : z ∈ Ω) : ∃ B : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt f (B : ℝ × ℝ →L[ℝ] ℂ) z := by
    obtain ⟨A, B, hA, hB, hAB, hA'⟩ := hmetric (z := z)
    have hB0 : Function.Injective B := (injective_iff_map_eq_zero B).2 fun a ha ↦
      hinj hz hA' (inner_self_eq_zero.1 ((hAB a a).symm.trans (by rw [ha, inner_zero_left])))
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hB0
      (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex])).toContinuousLinearEquiv, ?_⟩
    exact hB.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hz₀ : (u₀, v₀) ∈ Ω := ⟨hu, hv⟩
  obtain ⟨B₀, hB₀⟩ := hequiv hz₀
  have hstrict := (hf.contDiffAt (hΩ.mem_nhds hz₀)).hasStrictFDerivAt hB₀ (by simp)
  let e := (hstrict.toOpenPartialHomeomorph f).restrOpen Ω hΩ
  have hes {z : ℝ × ℝ} (hz : z ∈ e.source) : z ∈ Ω := hz.2
  refine ⟨e, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hz₀⟩, hf.mono fun z hz ↦ hes hz,
    fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · have h2 := hes (e.map_target hy)
    obtain ⟨B, hB⟩ := hequiv h2
    exact (e.contDiffAt_symm hy hB (hf.contDiffAt (hΩ.mem_nhds h2))).contDiffWithinAt
  · obtain ⟨A, B, hA, hB, hAB, hA'⟩ := hmetric (z := z)
    have h2 : fderiv ℝ φ z = A := hA.fderiv
    have h3 : fderiv ℝ e z = B := hB.fderiv
    change Function.Injective (fderiv ℝ φ z) ∧ ∀ a b, (inner ℝ (fderiv ℝ e z a)
      (fderiv ℝ e z b) : ℝ) = inner ℝ (fderiv ℝ φ z a) (fderiv ℝ φ z b)
    rw [h2, h3]
    exact ⟨(injective_iff_map_eq_zero A).2 fun a ha ↦ hinj (hes hz) hA' ha, hAB⟩

end TopComb.RiemannianMetrics
