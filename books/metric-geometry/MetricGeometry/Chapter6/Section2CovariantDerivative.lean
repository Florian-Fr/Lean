module

public import TopComb.RiemannianMetrics.CommutingFields
public import TopComb.RiemannianMetrics.ConstantCurvature
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chapter 6, Section 2: covariant differentiation

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.2, pp. 214–221.

The properties (1)–(6) of pp. 215–216 are
`TopComb.RiemannianMetrics.IsCovariantDifferentiation`, for an operation `D` on the smooth vector
fields along curves and an operation `nabla` on smooth vector fields. Two vector fields commute if
near every point they are the images of the coordinate fields of the plane under a smooth map `φ`
(`TopComb.RiemannianMetrics.CommuteAlong`). The covariant derivative of a Riemannian manifold is
the one of the Levi-Civita connection.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics VectorField
open scoped ContDiff Manifold Topology

namespace MetricGeometry

section Commuting

variable {Ω : Set (ℝ × ℝ)} {v₁ v₂ w₁ w₂ : ℝ × ℝ → ℝ}

private theorem fderiv_prodMk_apply {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (x y : ℝ) :
    fderiv ℝ (fun z ↦ (a z, b z)) p (x, y) =
      (x * fderiv ℝ a p (1, 0) + y * fderiv ℝ a p (0, 1),
        x * fderiv ℝ b p (1, 0) + y * fderiv ℝ b p (0, 1)) := by
  have h : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
  rw [ha.fderiv_prodMk hb, h, map_add, map_smul, map_smul]
  simp only [ContinuousLinearMap.prod_apply, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]

private theorem lieBracket_eq_zero_iff_components {p : ℝ × ℝ} (h1 : DifferentiableAt ℝ v₁ p)
    (h2 : DifferentiableAt ℝ v₂ p) (h3 : DifferentiableAt ℝ w₁ p) (h4 : DifferentiableAt ℝ w₂ p) :
    lieBracket ℝ (fun z ↦ (v₁ z, v₂ z)) (fun z ↦ (w₁ z, w₂ z)) p = 0 ↔
      v₁ p * fderiv ℝ w₁ p (1, 0) + v₂ p * fderiv ℝ w₁ p (0, 1) =
          w₁ p * fderiv ℝ v₁ p (1, 0) + w₂ p * fderiv ℝ v₁ p (0, 1) ∧
        v₁ p * fderiv ℝ w₂ p (1, 0) + v₂ p * fderiv ℝ w₂ p (0, 1) =
          w₁ p * fderiv ℝ v₂ p (1, 0) + w₂ p * fderiv ℝ v₂ p (0, 1) := by
  rw [lieBracket_eq]
  simp only [fderiv_prodMk_apply h1 h2, fderiv_prodMk_apply h3 h4, sub_eq_zero, Prod.mk.injEq]

/-- **Exercise 6.2.1** (p. 216): commuting vector fields `V`, `W` commute as differential
operators, `V W f = W V f`. The fields and the function are defined near a point of a vector space
of any finite dimension. -/
theorem exercise_6_2_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V W : E → E}
    {φ : ℝ × ℝ → E} {q : ℝ × ℝ} (h : CommuteAlong 𝓘(ℝ, E) V W φ q)
    (hV : DifferentiableAt ℝ V (φ q)) (hW : DifferentiableAt ℝ W (φ q)) {f : E → ℝ}
    (hf : ContDiffAt ℝ 2 f (φ q)) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x (W x)) (φ q) (V (φ q)) =
      fderiv ℝ (fun x ↦ fderiv ℝ f x (V x)) (φ q) (W (φ q)) := by
  have := fderiv_fderiv_apply_sub hf hV hW
  rwa [h.lieBracket_eq_zero hV hW, map_zero, sub_eq_zero] at this

/-- **The alternative definition of commuting vector fields** (p. 216): smooth fields on an open set
commute if and only if `V W f = W V f` for every smooth function `f`. -/
theorem commuting_iff_forall_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) {V W : E → E} (hV : ContDiffOn ℝ ∞ V Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) :
    (∀ p ∈ Ω, ∃ φ : ℝ × ℝ → E, φ (0, 0) = p ∧ CommuteAlong 𝓘(ℝ, E) V W φ (0, 0)) ↔
      ∀ p ∈ Ω, ∀ f : E → ℝ, ContDiff ℝ ∞ f →
        fderiv ℝ (fun x ↦ fderiv ℝ f x (W x)) p (V p) =
          fderiv ℝ (fun x ↦ fderiv ℝ f x (V x)) p (W p) := by
  have hV' (p) (hp : p ∈ Ω) : ContDiffAt ℝ ∞ V p := hV.contDiffAt (hΩ.mem_nhds hp)
  have hW' (p) (hp : p ∈ Ω) : ContDiffAt ℝ ∞ W p := hW.contDiffAt (hΩ.mem_nhds hp)
  have hb (p) (hp : p ∈ Ω) := lieBracket_eq_zero_iff_forall_fderiv
    ((hV' p hp).differentiableAt (by simp)) ((hW' p hp).differentiableAt (by simp))
  constructor
  · rintro h p hp
    obtain ⟨φ, rfl, hφ⟩ := h p hp
    exact (hb _ hp).1 (hφ.lieBracket_eq_zero ((hV' _ hp).differentiableAt (by simp))
      ((hW' _ hp).differentiableAt (by simp)))
  · intro h p hp
    exact exists_commuteAlong ((hΩ.eventually_mem hp).mono hV') ((hΩ.eventually_mem hp).mono hW')
      ((hΩ.eventually_mem hp).mono fun x hx ↦ (hb x hx).2 (h x hx))

/-- **Exercise 6.2.2** (p. 216): the vector fields `V = (v₁, v₂)` and `W = (w₁, w₂)` on an open set
of the plane commute if and only if
`v₁ ∂w₁/∂x + v₂ ∂w₁/∂y = w₁ ∂v₁/∂x + w₂ ∂v₁/∂y` and the same holds for `w₂`, `v₂`. -/
theorem exercise_6_2_2 (hΩ : IsOpen Ω) (h1 : ContDiffOn ℝ ∞ v₁ Ω) (h2 : ContDiffOn ℝ ∞ v₂ Ω)
    (h3 : ContDiffOn ℝ ∞ w₁ Ω) (h4 : ContDiffOn ℝ ∞ w₂ Ω) :
    (∀ p ∈ Ω, ∃ φ : ℝ × ℝ → ℝ × ℝ, φ (0, 0) = p ∧
      CommuteAlong 𝓘(ℝ, ℝ × ℝ) (fun z ↦ (v₁ z, v₂ z)) (fun z ↦ (w₁ z, w₂ z)) φ (0, 0)) ↔
    ∀ p ∈ Ω,
      v₁ p * fderiv ℝ w₁ p (1, 0) + v₂ p * fderiv ℝ w₁ p (0, 1) =
          w₁ p * fderiv ℝ v₁ p (1, 0) + w₂ p * fderiv ℝ v₁ p (0, 1) ∧
        v₁ p * fderiv ℝ w₂ p (1, 0) + v₂ p * fderiv ℝ w₂ p (0, 1) =
          w₁ p * fderiv ℝ v₂ p (1, 0) + w₂ p * fderiv ℝ v₂ p (0, 1) := by
  have hd {a : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a Ω) (p) (hp : p ∈ Ω) : DifferentiableAt ℝ a p :=
    (ha.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  refine (commuting_iff_forall_fderiv hΩ (h1.prodMk h2) (h3.prodMk h4)).trans
    (forall₂_congr fun p hp ↦ ?_)
  rw [← lieBracket_eq_zero_iff_components (hd h1 p hp) (hd h2 p hp) (hd h3 p hp) (hd h4 p hp)]
  exact (lieBracket_eq_zero_iff_forall_fderiv ((hd h1 p hp).prodMk (hd h2 p hp))
    ((hd h3 p hp).prodMk (hd h4 p hp))).symm

/-- The component-wise derivative `D_V W` of a field `W = (w₁, w₂)` on the plane in the direction
`(a, b)` at the point `p` (p. 216). -/
@[expose] noncomputable def componentwiseDerivative (w₁ w₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b : ℝ) :
    ℝ × ℝ :=
  (a * fderiv ℝ w₁ p (1, 0) + b * fderiv ℝ w₁ p (0, 1),
    a * fderiv ℝ w₂ p (1, 0) + b * fderiv ℝ w₂ p (0, 1))

/-- **Exercise 6.2.3** (p. 216): for commuting vector fields on the plane `D_V W = D_W V`. -/
theorem exercise_6_2_3 {φ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} (h : CommuteAlong 𝓘(ℝ, ℝ × ℝ)
      (fun z ↦ (v₁ z, v₂ z)) (fun z ↦ (w₁ z, w₂ z)) φ q)
    (h1 : DifferentiableAt ℝ v₁ (φ q)) (h2 : DifferentiableAt ℝ v₂ (φ q))
    (h3 : DifferentiableAt ℝ w₁ (φ q)) (h4 : DifferentiableAt ℝ w₂ (φ q)) :
    componentwiseDerivative w₁ w₂ (φ q) (v₁ (φ q)) (v₂ (φ q)) =
      componentwiseDerivative v₁ v₂ (φ q) (w₁ (φ q)) (w₂ (φ q)) :=
  Prod.ext_iff.2 ((lieBracket_eq_zero_iff_components h1 h2 h3 h4).1
    (h.lieBracket_eq_zero (h1.prodMk h2) (h3.prodMk h4)))

end Commuting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]

variable (I Ω) in
/-- **Lemma 6.2.4** (p. 216), the Levi-Civita lemma: there are operations `D/dt` and `∇` with the
properties (1)–(6), and they are uniquely determined on smooth fields. -/
theorem lemma_6_2_4 [I.Boundaryless] :
    ∃ (D : ∀ γ : ℝ → Ω, (∀ t, TangentSpace I (γ t)) → ∀ t, TangentSpace I (γ t))
      (nabla : ∀ p : Ω, TangentSpace I p → (∀ x : Ω, TangentSpace I x) → TangentSpace I p),
      IsCovariantDifferentiation I D nabla ∧
      ∀ D' nabla', IsCovariantDifferentiation I D' nabla' →
        (∀ (γ : ℝ → Ω) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ), SmoothAlongAt I γ V t →
          D' γ V t = D γ V t) ∧
        ∀ (p : Ω) (T : TangentSpace I p) (W : ∀ x : Ω, TangentSpace I x), SmoothFieldAt I W p →
          nabla' p T W = nabla p T W :=
  ⟨_, _, isCovariantDifferentiation_leviCivitaConnection I Ω, fun _ _ h ↦
    ⟨fun _ _ _ hV ↦ h.along_eq (isCovariantDifferentiation_leviCivitaConnection I Ω) hV,
      fun _ T _ hW ↦ h.nabla_eq (isCovariantDifferentiation_leviCivitaConnection I Ω) T hW⟩⟩

section Polar

variable {φ : ℝ × ℝ → Ω} {r ρ a b : ℝ → ℝ} {t : ℝ}

/-- **Exercise 6.2.5, spheres** (p. 217): in coordinates with the coefficients (5.8) of the polar
coordinates of the sphere of radius `R`, namely `E = 1`, `F = 0`, `G = R² sin² (r / R)`, the
covariant derivative of `a X + b Y` along the curve `(r(t), ρ(t))` is
`(a' - R sin (r / R) cos (r / R) ρ' b) X + (b' + cot (r / R) / R (r' b + ρ' a)) Y`. -/
theorem exercise_6_2_5_sphere (hdim : Module.finrank ℝ E = 2) {R : ℝ} (hR : 0 < R)
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (r t, ρ t))
    (hE : ∀ᶠ w in 𝓝 (r t, ρ t), coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 (r t, ρ t), coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 (r t, ρ t), coeffG I φ w = R ^ 2 * Real.sin (w.1 / R) ^ 2)
    (h0 : Real.sin (r t / R) ≠ 0) (hr : DifferentiableAt ℝ r t) (hρ : DifferentiableAt ℝ ρ t)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    alongCurve (leviCivitaConnection I Ω) (fun s ↦ φ (r s, ρ s)) (fun s ↦
      a s • coordVector I φ (r s, ρ s) (1, 0) + b s • coordVector I φ (r s, ρ s) (0, 1)) t =
      (deriv a t - R * Real.sin (r t / R) * Real.cos (r t / R) * (deriv ρ t * b t)) •
          coordVector I φ (r t, ρ t) (1, 0) +
        (deriv b t + Real.cos (r t / R) / (R * Real.sin (r t / R)) *
          (deriv r t * b t + deriv ρ t * a t)) • coordVector I φ (r t, ρ t) (0, 1) := by
  have hg : HasDerivAt (fun x ↦ R * Real.sin (x / R)) (Real.cos (r t / R)) (r t) := by
    refine ((((hasDerivAt_id (r t)).div_const R).sin).const_mul R).congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hc := hr.hasDerivAt.prodMk hρ.hasDerivAt
  have hG' : ∀ᶠ w in 𝓝 (r t, ρ t), coeffG I φ w = (R * Real.sin (w.1 / R)) ^ 2 :=
    hG.mono fun w hw ↦ by rw [hw, mul_pow]
  have := alongCurve_smul_coordVector_add_of_coeffG_eq_sq hdim (c := fun s ↦ (r s, ρ s)) hφ
    ((injective_coordVector_iff hE.self_of_nhds hF.self_of_nhds).2 (by
      rw [hG'.self_of_nhds]; exact pow_ne_zero 2 (mul_ne_zero hR.ne' h0)))
    hE hF hG' hg hc.differentiableAt ha hb
  rwa [hc.deriv] at this

/-- **Exercise 6.2.5, hyperbolic planes** (p. 217): in coordinates with the coefficients (5.9) of
the polar coordinates of the hyperbolic plane of curvature `k < 0`, namely `E = 1`, `F = 0`,
`G = sinh² (√-k r) / (-k)`, the covariant derivative of `a X + b Y` along the curve `(r(t), ρ(t))`
is `(a' - sinh (√-k r) cosh (√-k r) / √-k ρ' b) X + (b' + √-k coth (√-k r) (r' b + ρ' a)) Y`. -/
theorem exercise_6_2_5_hyperbolic (hdim : Module.finrank ℝ E = 2) {k : ℝ} (hk : k < 0)
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (r t, ρ t))
    (hE : ∀ᶠ w in 𝓝 (r t, ρ t), coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 (r t, ρ t), coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 (r t, ρ t), coeffG I φ w = Real.sinh (√(-k) * w.1) ^ 2 / (-k))
    (h0 : r t ≠ 0) (hr : DifferentiableAt ℝ r t) (hρ : DifferentiableAt ℝ ρ t)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    alongCurve (leviCivitaConnection I Ω) (fun s ↦ φ (r s, ρ s)) (fun s ↦
      a s • coordVector I φ (r s, ρ s) (1, 0) + b s • coordVector I φ (r s, ρ s) (0, 1)) t =
      (deriv a t - Real.sinh (√(-k) * r t) / √(-k) * Real.cosh (√(-k) * r t) *
          (deriv ρ t * b t)) • coordVector I φ (r t, ρ t) (1, 0) +
        (deriv b t + Real.cosh (√(-k) * r t) / (Real.sinh (√(-k) * r t) / √(-k)) *
          (deriv r t * b t + deriv ρ t * a t)) • coordVector I φ (r t, ρ t) (0, 1) := by
  have hs : 0 < √(-k) := Real.sqrt_pos.2 (neg_pos.2 hk)
  have hg : HasDerivAt (fun x ↦ Real.sinh (√(-k) * x) / √(-k)) (Real.cosh (√(-k) * r t)) (r t) := by
    have := (((hasDerivAt_id (r t)).const_mul √(-k)).sinh).div_const √(-k)
    simpa [hs.ne'] using this
  have hc := hr.hasDerivAt.prodMk hρ.hasDerivAt
  have hG' : ∀ᶠ w in 𝓝 (r t, ρ t), coeffG I φ w = (Real.sinh (√(-k) * w.1) / √(-k)) ^ 2 :=
    hG.mono fun w hw ↦ by rw [hw, div_pow, Real.sq_sqrt (neg_pos.2 hk).le]
  have := alongCurve_smul_coordVector_add_of_coeffG_eq_sq hdim (c := fun s ↦ (r s, ρ s)) hφ
    ((injective_coordVector_iff hE.self_of_nhds hF.self_of_nhds).2 (by
      rw [hG'.self_of_nhds]
      exact pow_ne_zero 2 (div_ne_zero (Real.sinh_eq_zero.not.2 (mul_ne_zero hs.ne' h0)) hs.ne')))
    hE hF hG' hg hc.differentiableAt ha hb
  rwa [hc.deriv] at this

/-- **Exercise 6.2.5, the plane** (p. 217): the component-wise derivative of the field `a X + b Y`
along the curve with the polar coordinates `(r(t), ρ(t))`, where `X = (cos ρ, sin ρ)` and
`Y = (-r sin ρ, r cos ρ)`, is `(a' - r ρ' b) X + (b' + (r' b + ρ' a) / r) Y`. -/
theorem exercise_6_2_5_plane (h0 : r t ≠ 0) (hr : DifferentiableAt ℝ r t)
    (hρ : DifferentiableAt ℝ ρ t) (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    HasDerivAt (fun s ↦ a s • ((Real.cos (ρ s), Real.sin (ρ s)) : ℝ × ℝ) +
        b s • (-(r s * Real.sin (ρ s)), r s * Real.cos (ρ s)))
      ((deriv a t - r t * (deriv ρ t * b t)) • (Real.cos (ρ t), Real.sin (ρ t)) +
        (deriv b t + 1 / r t * (deriv r t * b t + deriv ρ t * a t)) •
          (-(r t * Real.sin (ρ t)), r t * Real.cos (ρ t))) t := by
  have hs := hρ.hasDerivAt.sin
  have hc := hρ.hasDerivAt.cos
  have hr' := hr.hasDerivAt
  refine ((ha.hasDerivAt.smul (hc.prodMk hs)).add
    (hb.hasDerivAt.smul ((hr'.mul hs).neg.prodMk (hr'.mul hc)))).congr_deriv ?_
  ext <;> simp <;> field_simp <;> ring

/-- **Exercise 6.2.5, polar coordinates** (p. 217) on a surface of constant curvature `k`: with
`S_k(r) = sin (√k r) / √k`, `r` or `sinh (√-k r) / √-k` and `C_k = S_k'`, the covariant derivative
of the field `a X + b Y` along the curve with the polar coordinates `(r(t), ρ(t))` about a point
`p` is `(a' - S_k C_k ρ' b) X + (b' + (C_k / S_k) (r' b + ρ' a)) Y`. -/
theorem exercise_6_2_5_polar [T2Space Ω] [I.Boundaryless] (hdim : Module.finrank ℝ E = 2) {k : ℝ}
    (hk : (leviCivitaConnection I Ω).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k) {p : Ω} (e : ℂ →ₗᵢ[ℝ] TangentSpace I p)
    (hdom : r t • e (circleMap 0 1 (ρ t)) ∈ expDomain I Ω p) (h0 : curvatureSine k (r t) ≠ 0)
    (hr : DifferentiableAt ℝ r t) (hρ : DifferentiableAt ℝ ρ t)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    alongCurve (leviCivitaConnection I Ω) (fun s ↦ geodesicCircle e (r s) (ρ s)) (fun s ↦
      a s • coordVector I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) (r s, ρ s) (1, 0) +
        b s • coordVector I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) (r s, ρ s) (0, 1)) t =
      (deriv a t - curvatureSine k (r t) * curvatureCosine k (r t) * (deriv ρ t * b t)) •
          coordVector I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) (r t, ρ t) (1, 0) +
        (deriv b t + curvatureCosine k (r t) / curvatureSine k (r t) *
          (deriv r t * b t + deriv ρ t * a t)) •
          coordVector I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) (r t, ρ t) (0, 1) := by
  have ho := (isOpen_setOf_smul_mem_expDomain (I := I) e).mem_nhds
    (show (r t, ρ t) ∈ {z : ℝ × ℝ | z.1 • e (circleMap 0 1 z.2) ∈ expDomain I Ω p} from hdom)
  have hE : ∀ᶠ w in 𝓝 (r t, ρ t),
      coeffE I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) w = 1 :=
    mem_of_superset ho fun w hw ↦ coeffE_geodesicCircle e hw
  have hF : ∀ᶠ w in 𝓝 (r t, ρ t),
      coeffF I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) w = 0 :=
    mem_of_superset ho fun w hw ↦ coeffF_geodesicCircle e hw
  have hG : ∀ᶠ w in 𝓝 (r t, ρ t),
      coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle e z.1 z.2) w = curvatureSine k w.1 ^ 2 :=
    mem_of_superset ho fun w hw ↦ coeffG_geodesicCircle_eq_curvatureSine_sq e hk hw
  have hc := hr.hasDerivAt.prodMk hρ.hasDerivAt
  have := alongCurve_smul_coordVector_add_of_coeffG_eq_sq hdim (c := fun s ↦ (r s, ρ s))
    (((contMDiffOn_geodesicCircle_prod e).contMDiffAt ho).of_le (by simp))
    ((injective_coordVector_iff hE.self_of_nhds hF.self_of_nhds).2 (by
      rw [hG.self_of_nhds]; exact pow_ne_zero 2 h0))
    hE hF hG (hasDerivAt_curvatureSine k (r t)) hc.differentiableAt ha hb
  rwa [hc.deriv] at this

end Polar

end MetricGeometry
