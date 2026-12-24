module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Division of a smooth function by a parameter

Let `q(t, p)` be a smooth function of a real number `t` and of a point `p` of a manifold `P`, with
values in a Banach space, and let `q(0, p) = 0`. Then `q(t, p) / t`, with the value `∂q/∂t (0, p)`
at `t = 0`, is a smooth function: near `t = 0` it is the integral
`∫₀¹ (∂q/∂t)(s t, p) ds` (Hadamard's lemma). This is the form of Taylor's theorem that is used for
the uniqueness of tubular neighbourhoods (G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972, p. 310).

* `TopComb.divideByParameter q`: the function `q(t, p) / t`;
* `TopComb.contMDiffAt_divideByParameter`: it is smooth at the points `(0, p)`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Manifold

open scoped Topology ContDiff Manifold

namespace TopComb

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- **Division by the parameter.** The function `q(t, p) / t` of `t ∈ ℝ` and `p ∈ P`, with the
value `∂q/∂t (0, p)` at `t = 0`. -/
def divideByParameter (q : ℝ × P → F) (z : ℝ × P) : F :=
  if z.1 = 0 then deriv (fun t ↦ q (t, z.2)) 0 else z.1⁻¹ • q z

omit [TopologicalSpace P] in
/-- For `t ≠ 0` the value is `q(t, p) / t`. -/
theorem divideByParameter_of_ne (q : ℝ × P → F) {z : ℝ × P} (hz : z.1 ≠ 0) :
    divideByParameter q z = z.1⁻¹ • q z :=
  ite_eq_right hz

omit [TopologicalSpace P] in
/-- For `t = 0` the value is the derivative of `q` in the direction of the parameter. -/
theorem divideByParameter_zero (q : ℝ × P → F) (p : P) :
    divideByParameter q (0, p) = deriv (fun t ↦ q (t, p)) 0 :=
  ite_eq_left rfl

/-- The derivative in the direction of the parameter of a smooth function is smooth. -/
theorem contMDiffAt_deriv_parameter [IsManifold IP ∞ P] {q : ℝ × P → F} {z₀ : ℝ × P}
    (hq : ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) ∞ q z₀) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) ∞
      (fun z : ℝ × P ↦ deriv (fun t ↦ q (t, z.2)) z.1) z₀ := by
  have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞
      (uncurry fun (z : ℝ × P) (t : ℝ) ↦ q (t, z.2)) (z₀, z₀.1) := by
    have h2 : ContMDiff ((𝓘(ℝ, ℝ).prod IP).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod IP) ∞
        (fun w : (ℝ × P) × ℝ ↦ (w.2, w.1.2)) :=
      contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
    exact ContMDiffAt.comp (z₀, z₀.1) hq (h2 _)
  have h3 := ContMDiffAt.mfderiv (m := ∞) (x₀ := z₀) (fun (z : ℝ × P) (t : ℝ) ↦ q (t, z.2))
    Prod.fst h1 contMDiffAt_fst (by simp)
  erw [inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F))] at h3
  have h4 := h3.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  refine h4.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  change _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun t ↦ q (t, z.2)) z.1 (1 : ℝ)
  rw [mfderiv_eq_fderiv]
  rfl

/-- **Division of a smooth function by a parameter.** Let `q(t, p)` be smooth near `(0, p₀)` and
let `q(0, p) = 0` for `p` near `p₀`. Then `q(t, p) / t`, with the value `∂q/∂t (0, p)` at `t = 0`,
is smooth at `(0, p₀)`. -/
theorem contMDiffAt_divideByParameter [CompleteSpace F] [IP.Boundaryless] [IsManifold IP ∞ P]
    {q : ℝ × P → F} {p₀ : P}
    (hq : ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) ∞ q (0, p₀))
    (h0 : ∀ᶠ p in 𝓝 p₀, q (0, p) = 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) ∞ (divideByParameter q) (0, p₀) := by
  set D : ℝ × P → F := fun z ↦ deriv (fun t ↦ q (t, z.2)) z.1
  have hD : ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) ∞ D (0, p₀) := contMDiffAt_deriv_parameter hq
  -- The average of the derivative over the segment is smooth.
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) ∞
      (fun z : ℝ × P ↦ ∫ s : unitInterval, D ((s : ℝ) * z.1, z.2)) (0, p₀) := by
    refine TauCeti.contMDiffAt_parametric_integral (n := ⊤) (J := 𝓡∂ 1)
      (f := fun (z : ℝ × P) (s : unitInterval) ↦ D ((s : ℝ) * z.1, z.2)) fun s ↦ ?_
    have h2 : ContMDiff ((𝓘(ℝ, ℝ).prod IP).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod IP) ∞
        (fun w : (ℝ × P) × unitInterval ↦ ((w.2 : ℝ) * w.1.1, w.1.2)) :=
      ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).mul
        (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst)
    refine ContMDiffAt.comp ((0, p₀), s) (g := D)
      (f := fun w : (ℝ × P) × unitInterval ↦ ((w.2 : ℝ) * w.1.1, w.1.2)) ?_ (h2 _)
    simpa using hD
  refine ContMDiffAt.congr_of_eventuallyEq h1 ?_
  -- A product neighbourhood on which `q` and its derivative are regular.
  have h3 : ∀ᶠ z in 𝓝 ((0 : ℝ), p₀), ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) 1 q z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have h4 : ∀ᶠ z in 𝓝 ((0 : ℝ), p₀), ContMDiffAt (𝓘(ℝ, ℝ).prod IP) 𝓘(ℝ, F) 1 D z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hD.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h3.and h4)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε) (inter_mem hV h0)]
  rintro ⟨t, p⟩ ⟨ht, hpV, hp0⟩
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (s * t, p) ∈ U ×ˢ V := fun s hs ↦ by
    refine ⟨hεU ?_, hpV⟩
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg t) hs.2).trans_lt ht
  have hint : ∫ s : unitInterval, D ((s : ℝ) * t, p) = ∫ s in (0 : ℝ)..1, D (s * t, p) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact (integral_subtype_comap measurableSet_Icc fun s : ℝ ↦ D (s * t, p))
  change divideByParameter q (t, p) = ∫ s : unitInterval, D ((s : ℝ) * t, p)
  rw [hint]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    exact divideByParameter_zero q p
  · rw [divideByParameter_of_ne q (show (t, p).1 ≠ 0 from ht0)]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ q (s * t, p)) (t • D (s * t, p)) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have h5 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (fun τ : ℝ ↦ q (τ, p)) (s * t) :=
        ContMDiffAt.comp (s * t) (f := fun τ : ℝ ↦ (τ, p)) (hUV (hseg s hs)).1
          (contMDiffAt_id.prodMk contMDiffAt_const)
      have h6 := (h5.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have h7 : HasDerivAt (fun s : ℝ ↦ s * t) t s := by
        simpa using (hasDerivAt_id s).mul_const t
      exact HasDerivAt.scomp s h6 h7
    have hcont : ContinuousOn (fun s ↦ t • D (s * t, p)) (uIcc (0 : ℝ) 1) := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have h5 : ContinuousAt (fun s : ℝ ↦ D (s * t, p)) s :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (s * t, p)) (hUV (hseg s hs)).2.continuousAt
          (by fun_prop)
      exact (h5.const_smul t).continuousWithinAt
    have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul] at h8
    have h9 : q (0 * t, p) = 0 := by rw [zero_mul]; exact hp0
    rw [h9, sub_zero, one_mul] at h8
    rw [← h8, smul_smul, inv_mul_cancel₀ ht0, one_smul]

end TopComb
