module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
public import TopComb.FermiCoordinates.EquidistantFamilies
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TopComb.CurvatureComparison.Sturm
import TopComb.RiemannianMetrics.ConstantCurvature

/-!
# The geodesic curvature along an equidistant family

The equation `k_ε = k² + K` for the geodesic curvature of the curves of an equidistant family has
the following consequences.

* `IsEquidistantFamily.familyCurvature_le_of_curvature_le`,
  `IsEquidistantFamily.familyCurvature_le_of_curvature_le'`: **comparison**. Let two families have
  the same geodesic curvature at `ε = 0`, and let the Gaussian curvature along the first be at
  least that along the second. Then the geodesic curvature of the first family is larger for
  `ε ≥ 0` and smaller for `ε ≤ 0`.
* `IsEquidistantFamily.sqrt_coeffG_eq`, `IsEquidistantFamily.familyCurvature_eq_div`: on a surface
  of constant curvature `κ` the speed is `g(ε) = g(0) (C(ε) - k(0) S(ε))` with the functions
  `S = curvatureSine κ` and `C = curvatureCosine κ`, and the geodesic curvature is
  `(k(0) C + κ S) / (C - k(0) S)`.
* `familyCurvature_geodesicCircle`: the circles of radius `r` in a surface of constant curvature `κ`
  have the geodesic curvature `-C(r) / S(r)` with respect to the outward normal; for `κ = -1` it
  tends to `-1` (`tendsto_familyCurvature_geodesicCircle`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.4.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.FermiCoordinates

/-- **The scalar equation of Jacobi with constant coefficient**: if `g' = -k g` and
`(-k g)' = -κ g` on an interval that contains `0`, then `g = g(0) (C - k(0) S)` and
`k g = g(0) (k(0) C + κ S)`. -/
theorem eq_curvatureCosine_sub_mul_curvatureSine {g k : ℝ → ℝ} {κ e : ℝ}
    (hg : ∀ s ∈ uIcc 0 e, HasDerivAt g (-(k s * g s)) s)
    (hk : ∀ s ∈ uIcc 0 e, HasDerivAt (fun s ↦ -(k s * g s)) (-(κ * g s)) s) :
    g e = g 0 * (curvatureCosine κ e - k 0 * curvatureSine κ e) ∧
      k e * g e = g 0 * (k 0 * curvatureCosine κ e + κ * curvatureSine κ e) := by
  have hconst {F : ℝ → ℝ} (hF : ∀ s ∈ uIcc 0 e, HasDerivAt F 0 s) : F e = F 0 := by
    have h1 := (convex_uIcc 0 e).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs ↦ (hF s hs).hasDerivWithinAt) (by simp) left_mem_uIcc right_mem_uIcc
    rw [zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have h1 := hconst (F := fun s ↦ g s * curvatureCosine κ s - -(k s * g s) * curvatureSine κ s)
    fun s hs ↦ (((hg s hs).mul (hasDerivAt_curvatureCosine κ s)).sub
      ((hk s hs).mul (hasDerivAt_curvatureSine κ s))).congr_deriv (by ring)
  have h2 := hconst (F := fun s ↦
    -(k s * g s) * curvatureCosine κ s + κ * (g s * curvatureSine κ s))
    fun s hs ↦ (((hk s hs).mul (hasDerivAt_curvatureCosine κ s)).add
      (((hg s hs).mul (hasDerivAt_curvatureSine κ s)).const_mul κ)).congr_deriv (by ring)
  simp only [curvatureCosine_zero_right, curvatureSine_zero_right, mul_one, mul_zero, sub_zero,
    add_zero] at h1 h2
  have h3 := curvatureCosine_sq_add_mul_curvatureSine_sq κ e
  constructor
  · linear_combination curvatureCosine κ e * h1 + curvatureSine κ e * h2 - g e * h3
  · linear_combination κ * curvatureSine κ e * h1 - curvatureCosine κ e * h2 - k e * g e * h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {φ : ℝ × ℝ → M} {D : Set (ℝ × ℝ)}

namespace IsEquidistantFamily

section Constant

variable [T2Space M] (h : IsEquidistantFamily I φ D) (hdim : Module.finrank ℝ E = 2) {κ e t : ℝ}
  (hD : ∀ s ∈ uIcc 0 e, (s, t) ∈ D ∧ coeffG I φ (s, t) ≠ 0)
  (hκ : ∀ s ∈ uIcc 0 e, (leviCivitaConnection I M).HasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection I) (φ (s, t)) κ)
include h hdim hD hκ

private theorem constant_aux :
    √(coeffG I φ (e, t)) = √(coeffG I φ (0, t)) *
        (curvatureCosine κ e - familyCurvature I φ (0, t) * curvatureSine κ e) ∧
      familyCurvature I φ (e, t) * √(coeffG I φ (e, t)) = √(coeffG I φ (0, t)) *
        (familyCurvature I φ (0, t) * curvatureCosine κ e + κ * curvatureSine κ e) :=
  eq_curvatureCosine_sub_mul_curvatureSine (g := fun s ↦ √(coeffG I φ (s, t)))
    (k := fun s ↦ familyCurvature I φ (s, t))
    (fun s hs ↦ h.hasDerivAt_sqrt_coeffG (z := (s, t)) (hD s hs).1 (hD s hs).2)
    fun s hs ↦ h.hasDerivAt_deriv_sqrt_coeffG (z := (s, t)) (hD s hs).1 hdim (hD s hs).2 (hκ s hs)

/-- **The speed of the equidistant curves in constant curvature**:
`g(ε) = g(0) (C(ε) - k(0) S(ε))`. -/
theorem sqrt_coeffG_eq : √(coeffG I φ (e, t)) = √(coeffG I φ (0, t)) *
    (curvatureCosine κ e - familyCurvature I φ (0, t) * curvatureSine κ e) :=
  (h.constant_aux hdim hD hκ).1

/-- **The geodesic curvature of the equidistant curves in constant curvature**:
`k(ε) = (k(0) C(ε) + κ S(ε)) / (C(ε) - k(0) S(ε))`. -/
theorem familyCurvature_eq_div : familyCurvature I φ (e, t) =
    (familyCurvature I φ (0, t) * curvatureCosine κ e + κ * curvatureSine κ e) /
      (curvatureCosine κ e - familyCurvature I φ (0, t) * curvatureSine κ e) := by
  obtain ⟨h1, h2⟩ := h.constant_aux hdim hD hκ
  have h3 : 0 < √(coeffG I φ (e, t)) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (coeffG_nonneg φ _) (hD e right_mem_uIcc).2.symm)
  have h4 : curvatureCosine κ e - familyCurvature I φ (0, t) * curvatureSine κ e ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h1
    exact h3.ne' h1
  have h5 : √(coeffG I φ (0, t)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h1
    exact h3.ne' h1
  rw [eq_div_iff h4]
  refine mul_left_cancel₀ h5 ?_
  rw [← h2, h1]
  ring

end Constant

section Comparison

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : M' ↦ TangentSpace J x)]
  [T2Space M] [T2Space M']
  {ψ : ℝ × ℝ → M'} {D' : Set (ℝ × ℝ)}
  (h : IsEquidistantFamily I φ D) (h' : IsEquidistantFamily J ψ D')
  (hdim : Module.finrank ℝ E = 2) (hdim' : Module.finrank ℝ E' = 2) {K K' : ℝ → ℝ} {e t : ℝ}
  (hD : ∀ s ∈ uIcc 0 e, (s, t) ∈ D ∧ coeffG I φ (s, t) ≠ 0)
  (hD' : ∀ s ∈ uIcc 0 e, (s, t) ∈ D' ∧ coeffG J ψ (s, t) ≠ 0)
  (hK : ∀ s ∈ uIcc 0 e, (leviCivitaConnection I M).HasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection I) (φ (s, t)) (K s))
  (hK' : ∀ s ∈ uIcc 0 e, (leviCivitaConnection J M').HasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection J) (ψ (s, t)) (K' s))
  (hle : ∀ s ∈ uIcc 0 e, K' s ≤ K s)
include h h' hdim hdim' hD hD' hK hK' hle

/-- **Comparison of the geodesic curvatures of two equidistant families**, in the direction in which
the curves move: if `K ≥ K'` along the two lines and `k ≥ k'` at `ε = 0`, then `k ≥ k'` for
`ε ≥ 0`. -/
theorem familyCurvature_le_of_curvature_le (he : 0 ≤ e)
    (h0 : familyCurvature J ψ (0, t) ≤ familyCurvature I φ (0, t)) :
    familyCurvature J ψ (e, t) ≤ familyCurvature I φ (e, t) := by
  rw [uIcc_of_le he] at *
  have h1 (s : ℝ) (hs : s ∈ Icc 0 e) :=
    h.hasDerivAt_familyCurvature (z := (s, t)) (hD s hs).1 hdim (hD s hs).2 (hK s hs)
  have h2 (s : ℝ) (hs : s ∈ Icc 0 e) :=
    h'.hasDerivAt_familyCurvature (z := (s, t)) (hD' s hs).1 hdim' (hD' s hs).2 (hK' s hs)
  exact CurvatureComparison.riccati_le_of_le_left
    (fun s hs ↦ (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (h2 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ h1 s (Ioo_subset_Icc_self hs)) (fun s hs ↦ h2 s (Ioo_subset_Icc_self hs))
    (fun s _ ↦ le_rfl) (fun s _ ↦ le_rfl) (fun s hs ↦ hle s (Ioo_subset_Icc_self hs)) h0 e
    ⟨he, le_rfl⟩

/-- **Comparison of the geodesic curvatures of two equidistant families**, against the direction in
which the curves move: if `K ≥ K'` along the two lines and `k ≤ k'` at `ε = 0`, then `k ≤ k'` for
`ε ≤ 0`. -/
theorem familyCurvature_le_of_curvature_le' (he : e ≤ 0)
    (h0 : familyCurvature I φ (0, t) ≤ familyCurvature J ψ (0, t)) :
    familyCurvature I φ (e, t) ≤ familyCurvature J ψ (e, t) := by
  rw [uIcc_of_ge he] at *
  have h1 (s : ℝ) (hs : s ∈ Icc e 0) :=
    h.hasDerivAt_familyCurvature (z := (s, t)) (hD s hs).1 hdim (hD s hs).2 (hK s hs)
  have h2 (s : ℝ) (hs : s ∈ Icc e 0) :=
    h'.hasDerivAt_familyCurvature (z := (s, t)) (hD' s hs).1 hdim' (hD' s hs).2 (hK' s hs)
  exact CurvatureComparison.riccati_le_of_le_right
    (fun s hs ↦ (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (h2 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ h1 s (Ioo_subset_Icc_self hs)) (fun s hs ↦ h2 s (Ioo_subset_Icc_self hs))
    (fun s _ ↦ le_rfl) (fun s _ ↦ le_rfl) (fun s hs ↦ hle s (Ioo_subset_Icc_self hs)) h0 e
    ⟨le_rfl, he⟩

end Comparison

end IsEquidistantFamily

/-! ### Circles -/

section Circles

variable [T2Space M] [I.Boundaryless] {p : M} (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) {r t κ : ℝ}

/-- **The circles about a point form an equidistant family**; the parameter `ε` is the radius. -/
theorem isEquidistantFamily_geodesicCircle :
    IsEquidistantFamily I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2)
      {z : ℝ × ℝ | z.1 • b (circleMap 0 1 z.2) ∈ expDomain I M p} where
  isOpen := isOpen_setOf_smul_mem_expDomain b
  contMDiffOn := contMDiffOn_geodesicCircle_prod b
  coeffE_eq _ hz := coeffE_geodesicCircle b hz
  coeffF_eq _ hz := coeffF_geodesicCircle b hz

/-- **The geodesic curvature of a circle in constant curvature** `κ` with respect to the outward
normal is `-C(r) / S(r)`: this is `-1 / r` in the plane, `-cot r` on the unit sphere and `-coth r`
in the hyperbolic plane. -/
theorem familyCurvature_geodesicCircle
    (hκ : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) κ)
    (h : r • b (circleMap 0 1 t) ∈ expDomain I M p) (hr : curvatureSine κ r ≠ 0) :
    familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t) =
      -curvatureCotangent κ r := by
  have hF := isEquidistantFamily_geodesicCircle b
  have hG : ∀ᶠ e in 𝓝 r, coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (e, t) =
      curvatureSine κ e ^ 2 := by
    have hc : ContinuousAt (fun e : ℝ ↦ (e, t)) r := by fun_prop
    filter_upwards [hc.eventually (hF.eventually_mem h)] with e he
    exact coeffG_geodesicCircle_eq_curvatureSine_sq b hκ he
  have h1 := (hF.hasDerivAt_coeffG (z := (r, t)) h).unique
    (((hasDerivAt_curvatureSine κ r).pow 2).congr_of_eventuallyEq hG)
  rw [hF.familyCurvature_eq h, h1, coeffG_geodesicCircle_eq_curvatureSine_sq b hκ h,
    curvatureCotangent_def]
  field_simp
  ring

/-- **Large circles in the hyperbolic plane**: the function `-coth` tends to `-1`. -/
theorem tendsto_neg_curvatureCotangent :
    Tendsto (fun r ↦ -curvatureCotangent (-1) r) atTop (𝓝 (-1)) := by
  have h1 := (Real.tendsto_tanh_atTop.inv₀ one_ne_zero).neg
  rw [inv_one] at h1
  refine h1.congr fun r ↦ ?_
  rw [curvatureCotangent_of_neg (by norm_num), Real.tanh_eq_sinh_div_cosh, inv_div]
  simp

/-- **Circles near the opposite point of the unit sphere**: the function `-cot` tends to `∞` for
`r → π`. -/
theorem tendsto_neg_curvatureCotangent_one :
    Tendsto (fun r ↦ -curvatureCotangent 1 r) (𝓝[<] Real.pi) atTop := by
  have h1 : Tendsto (fun r ↦ -Real.cos r) (𝓝[<] Real.pi) (𝓝 1) := by
    have h2 := (Real.continuous_cos.tendsto Real.pi).neg
    rw [Real.cos_pi, neg_neg] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 := Real.continuous_sin.tendsto Real.pi
      rw [Real.sin_pi] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with r hr using Real.sin_pos_of_mem_Ioo hr
  refine (h1.pos_mul_atTop one_pos h3.inv_tendsto_nhdsGT_zero).congr fun r ↦ ?_
  rw [curvatureCotangent_def, curvatureSine_of_pos one_pos, curvatureCosine_of_pos one_pos,
    Real.sqrt_one, one_mul, div_one, Pi.inv_apply]
  ring

/-- **Large circles in curvature `-1`**: if the exponential map is defined on the whole tangent
plane, then the geodesic curvature of the circle of radius `r` with respect to the outward normal
tends to `-1` for `r → ∞`. -/
theorem tendsto_familyCurvature_geodesicCircle
    (hκ : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1)) (h : expDomain I M p = univ) (t : ℝ) :
    Tendsto (fun r ↦ familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t)) atTop
      (𝓝 (-1)) := by
  refine tendsto_neg_curvatureCotangent.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (familyCurvature_geodesicCircle b hκ (h ▸ mem_univ _)
    (curvatureSine_pos hr fun h ↦ by norm_num at h).ne').symm

end Circles

end TopComb.FermiCoordinates
