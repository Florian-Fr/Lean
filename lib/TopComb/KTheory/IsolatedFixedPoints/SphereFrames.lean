module

public import TopComb.KTheory.IsolatedFixedPoints.StableFrames
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The stable frame of a product of two spheres

The radial projection `(a, b) ↦ (a / ‖a‖, b / ‖b‖)` and the linear maps
`(a, b) ↦ ⟨x, a⟩ + i ⟨y, b⟩` give a stable frame of `Sⁿ × Sᵐ` in the sense of
`TopComb.StableFrame` (`TopComb.sphereProdFrame`).
-/

@[expose] public section

noncomputable section

open Topology Manifold Metric Module
open scoped ContDiff InnerProductSpace

namespace TopComb

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {n m : ℕ}
  [Fact (finrank ℝ E = n + 1)] [Fact (finrank ℝ E' = m + 1)]

/-- A map to the unit sphere is smooth at a point if it is smooth there as a map to the Euclidean
space. -/
theorem contMDiffAt_sphere_of_coe {B H M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace H] {I : ModelWithCorners ℝ B H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → sphere (0 : E) 1} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ (f y : E)) x) : ContMDiffAt I (𝓡 n) ∞ f x := by
  rw [contMDiffAt_iff_target]
  refine ⟨IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton
    n (ne_zero_of_mem_unit_sphere (-f x))).repr
  have h1 : ContDiffAt ℝ ∞ (stereoToFun (-f x : E)) (f x : E) := by
    refine (contDiffOn_stereoToFun.contDiffAt (IsOpen.mem_nhds ?_ ?_)).of_le le_top
    · exact isOpen_ne_fun ((innerSL ℝ (-f x : E)).continuous) continuous_const
    · change ⟪(-f x : E), f x⟫_ℝ ≠ 1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
  exact ContMDiffAt.comp (g := U ∘ stereoToFun (-f x : E)) x
    (U.contDiff.contDiffAt.comp _ h1).contMDiffAt hf

/-- The radial projection to the unit sphere, extended by a constant. -/
def radialProj (e : sphere (0 : E) 1) (a : E) : sphere (0 : E) 1 :=
  open Classical in if h : a = 0 then e else ⟨‖a‖⁻¹ • a, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem coe_radialProj (e : sphere (0 : E) 1) {a : E} (h : a ≠ 0) :
    (radialProj e a : E) = ‖a‖⁻¹ • a := by
  rw [radialProj, dite_eq_right h]

theorem radialProj_coe (e x : sphere (0 : E) 1) : radialProj e x = x := by
  refine Subtype.ext ?_
  rw [coe_radialProj e (ne_zero_of_mem_unit_sphere x), norm_eq_of_mem_sphere, inv_one, one_smul]

theorem contMDiffAt_radialProj (e : sphere (0 : E) 1) {a : E} (h : a ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ (radialProj e) a := by
  refine contMDiffAt_sphere_of_coe ?_
  have h1 : ContDiffAt ℝ ∞ (fun a : E ↦ ‖a‖⁻¹ • a) a :=
    ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul contDiffAt_id
  refine h1.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with b hb
  exact coe_radialProj e hb

/-- A vector orthogonal to `x` in the kernel of the derivative of the radial projection at `x` is
zero. -/
theorem eq_zero_of_mfderiv_radialProj (e x : sphere (0 : E) 1) {v : E}
    (h : (mfderiv 𝓘(ℝ, E) (𝓡 n) (radialProj e) (x : E) v : EuclideanSpace ℝ (Fin n)) = 0)
    (hx : ⟪(x : E), v⟫_ℝ = 0) : v = 0 := by
  have h0 := ne_zero_of_mem_unit_sphere x
  have h1 := ((contMDiff_coe_sphere (n := n) (m := 1)).mdifferentiable one_ne_zero
    (radialProj e (x : E))).hasMFDerivAt.comp (x : E)
      ((contMDiffAt_radialProj e h0).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : DifferentiableAt ℝ (fun a ↦ (radialProj e a : E)) (x : E) :=
    mdifferentiableAt_iff_differentiableAt.1 h1.mdifferentiableAt
  have h3 : fderiv ℝ (fun a ↦ (radialProj e a : E)) (x : E) v = 0 := by
    have h4 := h1.mfderiv
    rw [mfderiv_eq_fderiv] at h4
    refine (DFunLike.congr_fun h4 v).trans ?_
    exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, E) (fun y : sphere (0 : E) 1 ↦ (y : E))
      (radialProj e (x : E)) : EuclideanSpace ℝ (Fin n) →L[ℝ] E) h).trans (map_zero _)
  have h4 := (((contDiffAt_norm ℝ h0).differentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)).hasFDerivAt.smul
    h2.hasFDerivAt)
  have h5 : (fun a : E ↦ a) =ᶠ[𝓝 (x : E)] fun a ↦ ‖a‖ • (radialProj e a : E) := by
    filter_upwards [isOpen_ne.mem_nhds h0] with b hb
    rw [coe_radialProj e hb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hb), one_smul]
  have h6 := DFunLike.congr_fun ((h4.congr_of_eventuallyEq h5).unique (hasFDerivAt_id (x : E))) v
  have h7 : v = (fderiv ℝ (fun a : E ↦ ‖a‖) (x : E) v) • (x : E) := by
    refine h6.symm.trans ?_
    change ‖(x : E)‖ • fderiv ℝ (fun a ↦ (radialProj e a : E)) (x : E) v +
      (fderiv ℝ (fun a : E ↦ ‖a‖) (x : E) v) • (radialProj e x : E) = _
    rw [h3, smul_zero, zero_add, radialProj_coe]
  rw [h7, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
    mul_one] at hx
  rw [h7, hx, zero_smul]

/-- **The stable frame of a product of two spheres.** -/
def sphereProdFrame (e : sphere (0 : E) 1) (e' : sphere (0 : E') 1) :
    StableFrame (M := sphere (0 : E) 1 × sphere (0 : E') 1) ((𝓡 n).prod (𝓡 m)) (E × E') where
  W := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}
  π := Prod.map (radialProj e) (radialProj e')
  s p := (p.1, p.2)
  κ p := Complex.ofRealCLM.comp ((innerSL ℝ (p.1 : E)).comp (.fst ℝ E E')) +
    (Complex.I • Complex.ofRealCLM).comp ((innerSL ℝ (p.2 : E')).comp (.snd ℝ E E'))
  isOpen := (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  contMDiffOn p hp := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((contMDiffAt_radialProj e hp.1).prodMap
      (contMDiffAt_radialProj e' hp.2)).contMDiffWithinAt
  continuous_s := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  s_mem p := ⟨ne_zero_of_mem_unit_sphere p.1, ne_zero_of_mem_unit_sphere p.2⟩
  π_s p := Prod.ext (radialProj_coe e p.1) (radialProj_coe e' p.2)
  continuous_κ := by fun_prop
  injective p v h h' := by
    have h1 : ((⟪(p.1 : E), v.1⟫_ℝ : ℝ) : ℂ) + Complex.I * ((⟪(p.2 : E'), v.2⟫_ℝ : ℝ) : ℂ) = 0 := h'
    have h2 : ⟪(p.1 : E), v.1⟫_ℝ = 0 := by simpa using congrArg Complex.re h1
    have h3 : ⟪(p.2 : E'), v.2⟫_ℝ = 0 := by simpa using congrArg Complex.im h1
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMap
      ((contMDiffAt_radialProj e (ne_zero_of_mem_unit_sphere p.1)).mdifferentiableAt (by simp))
      ((contMDiffAt_radialProj e' (ne_zero_of_mem_unit_sphere p.2)).mdifferentiableAt
        (by simp))] at h
    exact Prod.ext (eq_zero_of_mfderiv_radialProj e p.1 (congrArg Prod.fst h) h2)
      (eq_zero_of_mfderiv_radialProj e' p.2 (congrArg Prod.snd h) h3)
  finrank_eq := by
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
    have : FiniteDimensional ℝ E' := .of_fact_finrank_eq_succ m
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      (Fact.out : finrank ℝ E = n + 1), (Fact.out : finrank ℝ E' = m + 1)]
    omega

end TopComb
