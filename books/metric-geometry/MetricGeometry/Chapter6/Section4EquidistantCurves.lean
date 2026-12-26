module

public import TopComb.FermiCoordinates.Overview
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Euclidean
import TopComb.RiemannianMetrics.FirstVariation

/-!
# Chapter 6, Section 4: equidistant variations

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.4.1, pp. 230–233:
6.4.4–6.4.11.

Let `γ₀` be a regular curve on a surface with the unit normal field `N`. The equidistant curves are
`γ_ε(t) = exp (ε N(t))`. They are treated here through two properties of the family `γ_ε`: the
variation field `V = ∂γ/∂ε` has length one and is orthogonal to the velocity `T = ∂γ/∂t`; this is
`TopComb.FermiCoordinates.IsEquidistantFamily`, and `equidistant_iff` and `equidistant_exp` compare
the two descriptions. The geodesic curvature `k_g` of `γ_ε` is taken with respect to `V`, so that it
is positive if the curve turns to the side to which the family moves.

In the notation of this file `T(γ, ε, t)`, `V(γ, ε, t)` and `k(γ, ε, t)` are the two fields and the
geodesic curvature of `γ_ε` at the parameter `t`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.FermiCoordinates TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

local notation "T(" γ ", " ε ", " t ")" => curveVelocity I (γ ε) t
local notation "V(" γ ", " ε ", " t ")" => curveVelocity I (fun q ↦ γ q t) ε
local notation "k(" γ ", " ε ", " t ")" =>
  geodesicCurvature (I := I) (γ ε) (fun s ↦ curveVelocity I (fun q ↦ γ q s) ε) t

section Surface

variable {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]
  {γ : ℝ → ℝ → Ω} {D : Set (ℝ × ℝ)} {ε t : ℝ}

local notation "∇" => leviCivitaConnection I Ω

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Ω]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] in
/-- **Equidistant families** (p. 230): the variation field `V` is a unit field orthogonal to the
curves. -/
theorem equidistant_iff (hD : IsOpen D)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ γ z.1 z.2) D) :
    IsEquidistantFamily I (fun z : ℝ × ℝ ↦ γ z.1 z.2) D ↔
      ∀ ε t, (ε, t) ∈ D → ‖V(γ, ε, t)‖ = 1 ∧ inner ℝ V(γ, ε, t) T(γ, ε, t) = (0 : ℝ) :=
  isEquidistantFamily_iff hD hγ

/-- **The equidistant variation of a curve** (p. 230): if `N` is a unit normal field of `γ₀`, then
`γ_ε(t) = exp (ε N(t))` is an equidistant family that starts with `γ₀` and `V = N`. The domain
consists of the parameters where the exponential map is defined. -/
theorem equidistant_exp [I.Boundaryless] [T2Space Ω] {γ₀ : ℝ → Ω}
    {N : ∀ t, TangentSpace I (γ₀ t)} {S : Set ℝ} (hS : IsOpen S)
    (hN : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ₀ t) (N t)) S)
    (h1 : ∀ t ∈ S, ‖N t‖ = 1) (h2 : ∀ t ∈ S, inner ℝ (N t) (curveVelocity I γ₀ t) = (0 : ℝ)) :
    IsEquidistantFamily I (fun z : ℝ × ℝ ↦ riemannianExp I Ω (γ₀ z.2) (z.1 • N z.2))
        {z | z.2 ∈ S ∧ z.1 • N z.2 ∈ expDomain I Ω (γ₀ z.2)} ∧
      ∀ t, riemannianExp I Ω (γ₀ t) ((0 : ℝ) • N t) = γ₀ t :=
  ⟨by
    have h := isEquidistantFamily_exponentialVariation hS hN h1 h2
    simp only [exponentialVariation_apply] at h
    exact h, fun t ↦ by rw [zero_smul, riemannianExp_zero]⟩

section Length

/-- **Exercise 6.4.5** (p. 231): let the variation field of a family of curves `γ_ε` be `f N`, where
`N` is a normal field of `γ₀`, and let `γ₀` be parametrized by arc length on `[a, b]`. Then the
derivative of the length at `ε = 0` is `-∫ f k_g dt`. -/
theorem exercise_6_4_5 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {N : ∀ t, TangentSpace I (γ 0 t)}
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ γ z.1 z.2) (0, t))
    (h1 : ∀ t ∈ Icc a b, ‖T(γ, 0, t)‖ = 1) (hV : ∀ t ∈ Icc a b, V(γ, 0, t) = f t • N t)
    (hN : ∀ t ∈ Icc a b, inner ℝ (N t) T(γ, 0, t) = (0 : ℝ)) :
    HasDerivAt (fun ε ↦ (pathELength I (γ ε) a b).toReal)
      (-∫ t in a..b, f t * geodesicCurvature (I := I) (γ 0) N t) 0 := by
  have h2 (t : ℝ) (ht : t ∈ Icc a b) : variationField I γ t = f t • N t :=
    (variationField_apply _ _).trans (hV t ht)
  have h3 := hasDerivAt_toReal_pathELength_of_inner_eq_zero hab hγ (fun t ht ↦
    norm_ne_zero_iff.1 (by rw [h1 t ht]; exact one_ne_zero)) fun t ht ↦ by
      rw [h2 t (Ioo_subset_Icc_self ht), real_inner_smul_left, hN t (Ioo_subset_Icc_self ht),
        mul_zero]
  refine h3.congr_deriv (congrArg Neg.neg (intervalIntegral.integral_congr fun t ht ↦ ?_))
  rw [uIcc_of_le hab] at ht
  simp only [h2 t ht, h1 t ht, div_one]
  rw [geodesicCurvature_eq_inner_of_norm_curveVelocity_eq_one _ (h1 t ht), real_inner_smul_left,
    real_inner_comm]

/-- **The first variation of length for an equidistant variation** (p. 231): the derivative of the
length at `ε = 0` is `-∫ k_g dt`, if `γ₀` is parametrized by arc length. -/
theorem firstVariation_equidistant (hF : IsEquidistantFamily I (fun z : ℝ × ℝ ↦ γ z.1 z.2) D)
    {a b : ℝ} (hab : a ≤ b) (hD : ∀ t ∈ Icc a b, (0, t) ∈ D)
    (h1 : ∀ t ∈ Icc a b, ‖T(γ, 0, t)‖ = 1) :
    HasDerivAt (fun ε ↦ (pathELength I (γ ε) a b).toReal) (-∫ t in a..b, k(γ, 0, t)) 0 := by
  have h2 := exercise_6_4_5 (f := fun _ ↦ 1) (N := fun t ↦ V(γ, 0, t)) hab
    (fun t ht ↦ (hF.contMDiffAt (hD t ht)).of_le (by simp)) h1 (fun t _ ↦ (one_smul _ _).symm)
    fun t ht ↦ ((equidistant_iff hF.isOpen hF.contMDiffOn).1 hF 0 t (hD t ht)).2
  simpa only [one_mul] using h2

end Length

section Curvature

variable (hF : IsEquidistantFamily I (fun z : ℝ × ℝ ↦ γ z.1 z.2) D) (hz : (ε, t) ∈ D)
include hF hz

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Ω]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] in
private theorem fields_eq : V(γ, ε, t) = coordVector I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) (1, 0) ∧
    T(γ, ε, t) = coordVector I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) (0, 1) :=
  ⟨curveVelocity_fst (hF.mdifferentiableAt hz), curveVelocity_snd (hF.mdifferentiableAt hz)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Ω]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] in
private theorem coeffG_eq : coeffG I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) = ‖T(γ, ε, t)‖ ^ 2 := by
  rw [(fields_eq hF hz).2, coeffG, coordMetric_self]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Ω]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] in
private theorem coeffG_ne_zero (hT : T(γ, ε, t) ≠ 0) :
    coeffG I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) ≠ 0 := by
  rw [coeffG_eq hF hz]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 hT)

private theorem familyCurvature_eq_k :
    familyCurvature I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) = k(γ, ε, t) := by
  have h1 := hF.inner_acceleration_eq hz
  rw [hF.familyCurvature_eq hz, geodesicCurvature_def, ← coeffG_eq hF hz]
  refine Eq.trans ?_ (congrArg (· / _) ((congrArg (fun a : TangentSpace I (γ ε t) ↦
    (inner ℝ (acceleration ∇ (γ ε) t) a : ℝ)) (fields_eq hF hz).1).trans h1).symm)
  ring

private theorem nabla_eq :
    alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t =
        coordNabla I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) (0, 1) (1, 0) ∧
      alongCurve ∇ (γ ε) (fun s ↦ T(γ, ε, s)) t =
        coordNabla I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) (0, 1) (0, 1) ∧
      alongCurve ∇ (fun q ↦ γ q t) (fun q ↦ V(γ, q, t)) ε =
        coordNabla I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) (1, 0) (1, 0) ∧
      alongCurve ∇ (fun q ↦ γ q t) (fun q ↦ T(γ, q, t)) ε =
        coordNabla I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) (1, 0) (0, 1) := by
  have hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, t) :=
    (hF.contMDiffAt hz).of_le (by simp)
  have hc : HasDerivAt (fun s : ℝ ↦ (ε, s)) ((0, 1) : ℝ × ℝ) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hd : HasDerivAt (fun q : ℝ ↦ (q, t)) ((1, 0) : ℝ × ℝ) ε :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h1 := hc.continuousAt.eventually (hF.eventually_mem hz)
  have h2 := hd.continuousAt.eventually (hF.eventually_mem hz)
  have h3 := alongCurve_coordVector (c := fun s : ℝ ↦ (ε, s)) hφ hc.differentiableAt
  have h4 := alongCurve_coordVector (c := fun q : ℝ ↦ (q, t)) hφ hd.differentiableAt
  rw [hc.deriv] at h3
  rw [hd.deriv] at h4
  exact ⟨(alongCurve_congr _ _ _ (h1.mono fun s hs ↦ (fields_eq hF hs).1)).trans (h3 _),
    (alongCurve_congr _ _ _ (h1.mono fun s hs ↦ (fields_eq hF hs).2)).trans (h3 _),
    (alongCurve_congr _ _ _ (h2.mono fun s hs ↦ (fields_eq hF hs).1)).trans (h4 _),
    (alongCurve_congr _ _ _ (h2.mono fun s hs ↦ (fields_eq hF hs).2)).trans (h4 _)⟩

variable (hdim : Module.finrank ℝ E = 2) (hT : curveVelocity I (γ ε) t ≠ 0)
include hdim hT

/-- **Lemma 6.4.6 (i)** (p. 231): `⟪∇_T V, V⟫ = ⟪∇_V V, V⟫ = 0`. -/
theorem lemma_6_4_6_i :
    inner ℝ (alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t) V(γ, ε, t) = (0 : ℝ) ∧
      inner ℝ (alongCurve ∇ (fun q ↦ γ q t) (fun q ↦ V(γ, q, t)) ε) V(γ, ε, t) = (0 : ℝ) := by
  have hG := coeffG_ne_zero hF hz hT
  obtain ⟨h1, -, h2, -⟩ := nabla_eq hF hz
  rw [h1, h2, (fields_eq hF hz).1, coordNabla_comm ((hF.contMDiffAt hz).of_le (by simp)),
    hF.coordNabla_fst_snd hz hdim hG, hF.coordNabla_fst_fst hz hdim hG, inner_zero_left]
  refine ⟨?_, rfl⟩
  rw [real_inner_smul_left, real_inner_comm]
  exact mul_eq_zero_of_right _ (hF.coeffF_eq _ hz)

/-- **Lemma 6.4.6 (ii)** (p. 231): `∇_V V = 0`, the curves `ε ↦ γ_ε(t)` are geodesics. -/
theorem lemma_6_4_6_ii : alongCurve ∇ (fun q ↦ γ q t) (fun q ↦ V(γ, q, t)) ε = 0 :=
  (nabla_eq hF hz).2.2.1.trans (hF.coordNabla_fst_fst hz hdim (coeffG_ne_zero hF hz hT))

/-- The derivative of the normal field: `∇_T V = ∇_V T = -k_g T` (p. 232). -/
theorem nabla_normal_equidistant :
    alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t = -k(γ, ε, t) • T(γ, ε, t) ∧
      alongCurve ∇ (fun q ↦ γ q t) (fun q ↦ T(γ, q, t)) ε = -k(γ, ε, t) • T(γ, ε, t) := by
  have hG := coeffG_ne_zero hF hz hT
  obtain ⟨h1, -, -, h2⟩ := nabla_eq hF hz
  rw [h1, h2, (fields_eq hF hz).2, coordNabla_comm ((hF.contMDiffAt hz).of_le (by simp)),
    hF.coordNabla_fst_snd hz hdim hG, familyCurvature_eq_k hF hz]
  exact ⟨rfl, rfl⟩

/-- **Lemma 6.4.6 (iii)** (p. 231): `⟪∇_T ∇_V T, V⟫ = -⟪∇_T V, ∇_T V⟫`. -/
theorem lemma_6_4_6_iii :
    inner ℝ (alongCurve ∇ (γ ε)
        (fun s ↦ alongCurve ∇ (fun q ↦ γ q s) (fun q ↦ T(γ, q, s)) ε) t) V(γ, ε, t) =
      -(inner ℝ (alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t)
        (alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t) : ℝ) := by
  have hG := coeffG_ne_zero hF hz hT
  have hc : ContinuousAt (fun s : ℝ ↦ (ε, s)) t := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 t, alongCurve ∇ (fun q ↦ γ q s) (fun q ↦ T(γ, q, s)) ε =
      coordNabla I (fun z : ℝ × ℝ ↦ γ z.1 z.2) (ε, s) (1, 0) (0, 1) :=
    (hc.eventually (hF.eventually_mem hz)).mono fun s hs ↦ (nabla_eq hF hs).2.2.2
  rw [alongCurve_congr _ _ _ h1, (fields_eq hF hz).1,
    (nabla_normal_equidistant hF hz hdim hT).1]
  refine (hF.inner_alongCurve_coordNabla hz hdim hG).trans ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    familyCurvature_eq_k hF hz, coeffG_eq hF hz]
  ring

/-- **Lemma 6.4.6 (iv)** (p. 232): `⟪∇_T V, ∇_T V⟫ = ⟪∇_T T, ∇_T T⟫ = k_g²` for the curves of the
family that are parametrized by arc length, in particular for `γ₀`. -/
theorem lemma_6_4_6_iv (h1 : ∀ᶠ s in 𝓝 t, ‖T(γ, ε, s)‖ = 1) :
    inner ℝ (alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t)
        (alongCurve ∇ (γ ε) (fun s ↦ V(γ, ε, s)) t) = k(γ, ε, t) ^ 2 ∧
      inner ℝ (alongCurve ∇ (γ ε) (fun s ↦ T(γ, ε, s)) t)
        (alongCurve ∇ (γ ε) (fun s ↦ T(γ, ε, s)) t) = k(γ, ε, t) ^ 2 := by
  have hV := (equidistant_iff hF.isOpen hF.contMDiffOn).1 hF ε t hz
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (γ ε) t :=
    ((hF.contMDiffAt hz).of_le (by simp)).comp t
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have h2 := acceleration_eq_geodesicCurvature_smul (I := I) (γ := γ ε)
    (n := fun s ↦ V(γ, ε, s)) hdim hc h1 hV.1 hV.2
  rw [acceleration_def] at h2
  rw [(nabla_normal_equidistant hF hz hdim hT).1]
  constructor
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h1.self_of_nhds]
    ring
  · refine (congrArg (fun a : TangentSpace I (γ ε t) ↦ (inner ℝ a a : ℝ)) h2).trans ?_
    rw [real_inner_self_eq_norm_sq, norm_smul, hV.1, mul_one, Real.norm_eq_abs, sq_abs]

variable [T2Space Ω] {K : ℝ}
  (hK : (leviCivitaConnection I Ω).HasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection I) (γ ε t) K)
include hK

/-- **Lemma 6.4.7** (p. 233), the evolution of the geodesic curvature: `dk_g/dε = k_g² + K`,
where `k_g` is the geodesic curvature of the curve `γ_ε` and `K` is the Gaussian curvature of the
surface. -/
theorem lemma_6_4_7 : HasDerivAt (fun q ↦ k(γ, q, t)) (k(γ, ε, t) ^ 2 + K) ε := by
  have hc : ContinuousAt (fun q : ℝ ↦ (q, t)) ε := by fun_prop
  have h1 := hF.hasDerivAt_familyCurvature hz hdim (coeffG_ne_zero hF hz hT) hK
  rw [familyCurvature_eq_k hF hz] at h1
  exact h1.congr_of_eventuallyEq ((hc.eventually (hF.eventually_mem hz)).mono fun q hq ↦
    (familyCurvature_eq_k hF hq).symm)

/-- **Lemma 6.4.7, the normal component of the acceleration** (p. 233): the function
`⟪∇_T T, V⟫`, where `T` is the velocity in the parameter `t`, has the derivative
`(-k_g² + K) |T|²`. At `γ₀` with `|T| = 1` this is `-k_g² + K`. It differs from the derivative of
the geodesic curvature `⟪∇_T T, V⟫ / |T|²`, as the curves `γ_ε` for `ε ≠ 0` are in general not
parametrized by arc length. -/
theorem lemma_6_4_7_normal_component :
    HasDerivAt (fun q ↦ (inner ℝ (alongCurve ∇ (γ q) (fun s ↦ T(γ, q, s)) t) V(γ, q, t) : ℝ))
      ((-k(γ, ε, t) ^ 2 + K) * ‖T(γ, ε, t)‖ ^ 2) ε := by
  have hc : ContinuousAt (fun q : ℝ ↦ (q, t)) ε := by fun_prop
  have h1 := hF.hasDerivAt_inner_acceleration hz hdim (coeffG_ne_zero hF hz hT) hK
  rw [familyCurvature_eq_k hF hz, coeffG_eq hF hz] at h1
  refine (h1.congr_of_eventuallyEq ((hc.eventually (hF.eventually_mem hz)).mono fun q hq ↦
    ?_)).congr_deriv (by ring)
  simp only [acceleration_def, (fields_eq hF hq).1]

end Curvature

end Surface

section Distance

variable {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]
  {γ : ℝ → ℝ → Ω} {D : Set (ℝ × ℝ)}
  (hF : IsEquidistantFamily I (fun z : ℝ × ℝ ↦ γ z.1 z.2) D) (hdim : Module.finrank ℝ E = 2)
include hF hdim

/-- **Exercise 6.4.4** (p. 231): for small `ε` the point `γ_ε(t)` is at the distance `|ε|` from the
curve `γ₀`. Here `γ₀` is regular and injective on a compact set `S` of parameters. -/
theorem exercise_6_4_4 {S : Set ℝ} (hS : IsCompact S) (hD : ∀ t ∈ S, (0, t) ∈ D)
    (hT : ∀ t ∈ S, T(γ, 0, t) ≠ 0) (hinj : InjOn (γ 0) S) :
    ∀ᶠ ε in 𝓝 0, ∀ t ∈ S, Metric.infDist (γ ε t) (γ 0 '' S) = |ε| :=
  hF.eventually_infDist_eq hdim hS hD (fun t ht ↦ coeffG_ne_zero hF (hD t ht) (hT t ht)) hinj

/-- **Exercise 6.4.4 for simple closed curves** (p. 231): the curves `γ_ε` have the period `L` and
`γ₀` is regular and injective on `[0, L)`. -/
theorem exercise_6_4_4_closed {L : ℝ} (hL : 0 < L) (hper : ∀ ε, Function.Periodic (γ ε) L)
    (hD : ∀ t ∈ Icc 0 L, (0, t) ∈ D) (hT : ∀ t ∈ Icc 0 L, T(γ, 0, t) ≠ 0)
    (hinj : InjOn (γ 0) (Ico 0 L)) :
    ∀ᶠ ε in 𝓝 0, ∀ t, Metric.infDist (γ ε t) (range (γ 0)) = |ε| :=
  hF.eventually_infDist_eq_of_periodic hdim hL (fun ε t ↦ hper ε t) hD
    (fun t ht ↦ coeffG_ne_zero hF (hD t ht) (hT t ht)) hinj

/-- **Exercise 6.4.4, local form** (p. 231): every regular parameter `t₀` of `γ₀` has a
neighbourhood such that for small `ε` the distance from `γ_ε(t)` to this part of `γ₀` is `|ε|`. -/
theorem exercise_6_4_4_local {t₀ : ℝ} (hD : (0, t₀) ∈ D) (hT : T(γ, 0, t₀) ≠ 0) :
    ∃ δ > 0, ∀ ε, |ε| < δ → ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      Metric.infDist (γ ε t) (γ 0 '' Icc (t₀ - δ) (t₀ + δ)) = |ε| := by
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (hF.eventually_abs_le_dist hD hdim (coeffG_ne_zero hF hD hT))
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hF.eventually_mem hD)
  refine ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂), fun ε hε t ht ↦ ?_⟩
  set δ := min r₁ r₂ / 2
  have hδ1 : δ < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hδ2 : δ < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  have hI (s : ℝ) (hs : s ∈ Icc (t₀ - δ) (t₀ + δ)) : |s - t₀| ≤ δ :=
    abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine le_antisymm ?_ ((Metric.le_infDist ⟨_, mem_image_of_mem _ ht⟩).2 ?_)
  · refine (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ht)).trans ?_
    have h3 := hF.dist_le (e := ε) (e' := 0) (t := t) fun s hs ↦ h2 _ ?_
    · rwa [sub_zero] at h3
    · have h4 : |s| ≤ |ε| := by simpa using abs_sub_right_of_mem_uIcc hs
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (h4.trans_lt (hε.trans hδ2)) ((hI t ht).trans_lt hδ2)
  · rintro _ ⟨s, hs, rfl⟩
    refine h1 (ε, t, s) ?_
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero]
    exact max_lt (hε.trans hδ1) (max_lt ((hI t ht).trans_lt hδ1) ((hI s hs).trans_lt hδ1))

end Distance

section Comparison

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]
  {Ω' : Type*} [TopologicalSpace Ω'] [T2Space Ω'] [ChartedSpace H Ω'] [IsManifold I ∞ Ω']
  [RiemannianBundle (fun x : Ω' ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω' ↦ TangentSpace I x)]

/-- **Exercise 6.4.10** (p. 233): let `γ_ε` and `σ_ε` be equidistant families on two surfaces such
that `γ₀` and `σ₀` have the same geodesic curvature at `t` and `K(γ_s(t)) ≥ K(σ_s(t))` for `s`
between `0` and `ε`. Then `k_g(γ_ε) ≥ k_g(σ_ε)` for `ε ≥ 0` and `k_g(γ_ε) ≤ k_g(σ_ε)` for `ε ≤ 0`,
where the curvatures are taken with respect to the variation fields. -/
theorem exercise_6_4_10 (hdim : Module.finrank ℝ E = 2) {γ : ℝ → ℝ → Ω} {σ : ℝ → ℝ → Ω'}
    {D D' : Set (ℝ × ℝ)} (hγ : IsEquidistantFamily I (fun z : ℝ × ℝ ↦ γ z.1 z.2) D)
    (hσ : IsEquidistantFamily I (fun z : ℝ × ℝ ↦ σ z.1 z.2) D') {ε t : ℝ} {K K' : ℝ → ℝ}
    (hD : ∀ s ∈ uIcc 0 ε, (s, t) ∈ D ∧ T(γ, s, t) ≠ 0)
    (hD' : ∀ s ∈ uIcc 0 ε, (s, t) ∈ D' ∧ T(σ, s, t) ≠ 0)
    (hK : ∀ s ∈ uIcc 0 ε, (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (γ s t) (K s))
    (hK' : ∀ s ∈ uIcc 0 ε, (leviCivitaConnection I Ω').HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (σ s t) (K' s))
    (hle : ∀ s ∈ uIcc 0 ε, K' s ≤ K s) (h0 : k(γ, 0, t) = k(σ, 0, t)) :
    (0 ≤ ε → k(σ, ε, t) ≤ k(γ, ε, t)) ∧ (ε ≤ 0 → k(γ, ε, t) ≤ k(σ, ε, t)) := by
  have h1 (s : ℝ) (hs : s ∈ uIcc 0 ε) := familyCurvature_eq_k hγ (hD s hs).1
  have h2 (s : ℝ) (hs : s ∈ uIcc 0 ε) := familyCurvature_eq_k hσ (hD' s hs).1
  have h3 (s : ℝ) (hs : s ∈ uIcc 0 ε) :=
    And.intro (hD s hs).1 (coeffG_ne_zero hγ (hD s hs).1 (hD s hs).2)
  have h4 (s : ℝ) (hs : s ∈ uIcc 0 ε) :=
    And.intro (hD' s hs).1 (coeffG_ne_zero hσ (hD' s hs).1 (hD' s hs).2)
  rw [← h1 0 left_mem_uIcc, ← h2 0 left_mem_uIcc] at h0
  rw [← h1 ε right_mem_uIcc, ← h2 ε right_mem_uIcc]
  exact ⟨fun he ↦ hγ.familyCurvature_le_of_curvature_le hσ hdim hdim h3 h4 hK hK' hle he h0.ge,
    fun he ↦ hγ.familyCurvature_le_of_curvature_le' hσ hdim hdim h3 h4 hK hK' hle he h0.le⟩

end Comparison

section Examples

/-- **Exercise 6.4.8** (p. 233): the equidistant curves of a circle of radius `R` in the plane that
moves towards its centre are the circles of radius `R - ε`. They have the geodesic curvature
`1 / (R - ε)`, which tends to infinity for `ε → R`. -/
theorem exercise_6_4_8 (c : ℂ) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (∀ ε, circleMap c R t + ε • -circleMap 0 1 t = circleMap c (R - ε) t) ∧
      (∀ ε, familyCurvature 𝓘(ℝ, ℂ)
        (fun z : ℝ × ℝ ↦ circleMap c R z.2 + z.1 • -circleMap 0 1 z.2) (ε, t) = 1 / (R - ε)) ∧
      Tendsto (fun ε ↦ familyCurvature 𝓘(ℝ, ℂ)
        (fun z : ℝ × ℝ ↦ circleMap c R z.2 + z.1 • -circleMap 0 1 z.2) (ε, t)) (𝓝[<] R) atTop := by
  refine ⟨fun ε ↦ ?_, fun ε ↦ familyCurvature_circleMap c hR ε t,
    tendsto_familyCurvature_circleMap c hR t⟩
  simp only [circleMap, Complex.real_smul]
  push_cast
  ring

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [I.Boundaryless]
  {p : Ω} (b : ℂ →ₗᵢ[ℝ] TangentSpace I p)

local notation "∇" => leviCivitaConnection I Ω

/-- **Exercise 6.4.9, the hyperbolic plane** (p. 233): on a surface of curvature `-1` the circles
about a point `p` form an equidistant family, which moves outwards. The circle of radius `r` has the
geodesic curvature `-coth r` with respect to the outward normal, and this tends to `-1` for
`r → ∞`. -/
theorem exercise_6_4_9_hyperbolic (hK : (∇).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1)) (hexp : expDomain I Ω p = univ) (t : ℝ) :
    (∀ r > 0, familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t) =
        -(Real.cosh r / Real.sinh r)) ∧
      Tendsto (fun r ↦ familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t)) atTop
        (𝓝 (-1)) := by
  refine ⟨fun r hr ↦ ?_, tendsto_familyCurvature_geodesicCircle b hK hexp t⟩
  have h1 : curvatureSine (-1) r = Real.sinh r := by
    rw [curvatureSine_of_neg (by norm_num)]; simp
  rw [familyCurvature_geodesicCircle b hK (by rw [hexp]; exact mem_univ _)
    (by rw [h1]; exact (Real.sinh_pos_iff.2 hr).ne'), curvatureCotangent_def, h1,
    curvatureCosine_of_neg (by norm_num)]
  simp

/-- **Exercise 6.4.9, the sphere** (p. 233): on a surface of curvature `1` the circle of radius
`r < π` about a point has the geodesic curvature `-cot r` with respect to the outward normal. It
vanishes for `r = π / 2` and tends to infinity for `r → π`. -/
theorem exercise_6_4_9_sphere (hK : (∇).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1) (hexp : expDomain I Ω p = univ) (t : ℝ) :
    (∀ r ∈ Ioo 0 Real.pi, familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t) =
        -(Real.cos r / Real.sin r)) ∧
      Tendsto (fun r ↦ familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t))
        (𝓝[<] Real.pi) atTop := by
  have h2 (r : ℝ) (hr : r ∈ Ioo 0 Real.pi) :
      familyCurvature I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, t) =
        -curvatureCotangent 1 r := by
    refine familyCurvature_geodesicCircle b hK (by rw [hexp]; exact mem_univ _) ?_
    rw [curvatureSine_of_pos one_pos]
    simpa using (Real.sin_pos_of_mem_Ioo hr).ne'
  refine ⟨fun r hr ↦ ?_, tendsto_neg_curvatureCotangent_one.congr' ?_⟩
  · rw [h2 r hr, curvatureCotangent_def, curvatureSine_of_pos one_pos,
      curvatureCosine_of_pos one_pos]
    simp
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with r hr using (h2 r hr).symm

/-- **Exercise 6.4.11** (p. 233): let `γ` be a regular curve in the plane with the unit normal field
`N`. The point `x` is a focal point of `γ` at the parameter `t`, i.e. a singular point of an
equidistant curve `γ + ε N`, if and only if `k_g(t) ≠ 0` and `x = γ(t) + (1 / k_g(t)) N(t)`. For
`ε → 1 / k_g(t)` the absolute value of the geodesic curvature of the equidistant curves at `t` tends
to infinity. -/
theorem exercise_6_4_11 {γ N : ℝ → EuclideanSpace ℝ (Fin 2)} {S : Set ℝ}
    (h : IsCurveWithNormal γ N S) {t : ℝ} (ht : t ∈ S) :
    (∀ x, (∃ ε : ℝ, x = γ t + ε • N t ∧ deriv (fun s ↦ γ s + ε • N s) t = 0) ↔
        geodesicCurvature (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) γ N t ≠ 0 ∧
          x = γ t + (1 / geodesicCurvature (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) γ N t) • N t) ∧
      (geodesicCurvature (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) γ N t ≠ 0 →
        Tendsto (fun ε ↦ |familyCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (ε, t)|)
          (𝓝[≠] (1 / geodesicCurvature (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) γ N t)) atTop) :=
  ⟨fun _ ↦ h.exists_deriv_equidistant_eq_zero_iff finrank_euclideanSpace_fin ht,
    h.tendsto_abs_familyCurvature finrank_euclideanSpace_fin ht⟩

end Examples

end MetricGeometry
