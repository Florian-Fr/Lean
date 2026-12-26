module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TopComb.RiemannianMetrics.DistanceDerivative
public import TopComb.RiemannianMetrics.FirstVariation
public import TopComb.RiemannianMetrics.NormalCoordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Chapter 6, Section 3: geodesics and the first variation of length

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.3.1–6.3.2, pp. 221–224.

The covariant derivative along a curve is `alongCurve` for the Levi-Civita connection
(`lemma_6_2_4`). A family of curves `γ_ε` is a map `F` of two real parameters with `F ε = γ_ε`; its
variation field `V` is `variationField I F`, and `T` is the velocity of `F 0`. The length of a
curve is the integral of its speed, `pathELength`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Geodesics

variable {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]

/-- **The first variation formula** (6.7) (p. 221): if `γ = F 0` is parametrized by arc length, then
`L'(0) = ⟪V, T⟫ |ᵇₐ - ∫ ⟪V, D/dt T⟫ dt`. -/
theorem first_variation_formula {F : ℝ → ℝ → Ω} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hT : ∀ t ∈ Icc a b, ‖curveVelocity I (F 0) t‖ = 1) :
    HasDerivAt (fun ε ↦ (pathELength I (F ε) a b).toReal)
      (inner ℝ (variationField I F b) (curveVelocity I (F 0) b) -
        inner ℝ (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ t in a..b, inner ℝ (variationField I F t)
          (alongCurve (leviCivitaConnection I Ω) (F 0) (curveVelocity I (F 0)) t)) 0 := by
  have := hasDerivAt_toReal_pathELength_of_norm_curveVelocity_eq_one (I := I) hab hF hT
  simpa only [acceleration_def] using this

/-- **Definition 6.3.1** (p. 222): a curve on an open set `J` of parameters is a geodesic if its
velocity `T` satisfies `D/dt T = 0`. The curve is of class `C²`. -/
theorem definition_6_3_1 {γ : ℝ → Ω} {J : Set ℝ} (hJ : IsOpen J) :
    IsGeodesicCurveOn I γ J ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ J ∧
      ∀ t ∈ J, alongCurve (leviCivitaConnection I Ω) γ (curveVelocity I γ) t = 0 := by
  have := isGeodesicCurveOn_iff_of_isOpen (I := I) (γ := γ) hJ
  simpa only [acceleration_def] using this

/-- **Exercise 6.3.2** (p. 222): in dimension two the definitions 5.2.1 and 6.3.1 of geodesics are
equivalent: a curve `(x(t), y(t))` in the domain of a coordinate system `φ` satisfies `D/dt T = 0`
if and only if it satisfies the equations (5.10) and (5.11), which are written out in
`definition_5_2_1`. -/
theorem exercise_6_3_2 (hdim : Module.finrank ℝ E = 2) {φ : ℝ × ℝ → Ω} {x y : ℝ → ℝ} {t : ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hinj : Function.Injective (coordVector I φ (x t, y t)))
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) :
    alongCurve (leviCivitaConnection I Ω) (fun s ↦ φ (x s, y s))
        (curveVelocity I (fun s ↦ φ (x s, y s))) t = 0 ↔
      coeffE I φ (x t, y t) * deriv (deriv x) t + coeffF I φ (x t, y t) * deriv (deriv y) t =
        -(1 / 2 * deriv x t ^ 2 * fderiv ℝ (coeffE I φ) (x t, y t) (1, 0) +
          deriv x t * deriv y t * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1) +
          deriv y t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (0, 1) -
            1 / 2 * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0))) ∧
      coeffF I φ (x t, y t) * deriv (deriv x) t + coeffG I φ (x t, y t) * deriv (deriv y) t =
        -(deriv x t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (1, 0) -
            1 / 2 * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1)) +
          deriv x t * deriv y t * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0) +
          1 / 2 * deriv y t ^ 2 * fderiv ℝ (coeffG I φ) (x t, y t) (0, 1)) := by
  rw [← acceleration_def]
  exact acceleration_eq_zero_iff_geodesicEquations hdim hφ hinj hx hy

/-- **Exercise 6.3.3, constant speed** (p. 222): if `D/dt T = 0` on an open interval, then the
length of `T` is constant. -/
theorem exercise_6_3_3_speed {γ : ℝ → Ω} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Ioo a b))
    (h : ∀ t ∈ Ioo a b, alongCurve (leviCivitaConnection I Ω) γ (curveVelocity I γ) t = 0) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖curveVelocity I γ s‖ = ‖curveVelocity I γ t‖ := by
  intro s hs t ht
  have := ((definition_6_3_1 isOpen_Ioo).2 ⟨hγ, h⟩).norm_curveVelocityWithin_eq
    isPreconnected_Ioo hs ht
  rwa [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs),
    curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] at this

/-- **Exercise 6.3.3, existence and uniqueness** (p. 222): for every point `p` and every tangent
vector `V` at `p` there is a solution `γ` of `D/dt T = 0` on an open interval about `0` with
`γ 0 = p` and the initial velocity `V`, and every other solution on an open interval about `0`
agrees with it on the common part of the two intervals. -/
theorem exercise_6_3_3_existence [T2Space Ω] [I.Boundaryless] (p : Ω) (V : TangentSpace I p) :
    ∃ (γ : ℝ → Ω) (a b : ℝ), a < 0 ∧ 0 < b ∧ IsGeodesicCurveOnFrom I γ (Ioo a b) p V ∧
      ∀ (σ : ℝ → Ω) (c d : ℝ), c < 0 → 0 < d →
        IsGeodesicCurveOnFrom I σ (Ioo c d) p V → EqOn σ γ (Ioo a b ∩ Ioo c d) := by
  have h := isGeodesicCurveOnFrom_maximalGeodesic (I := I) p V
  have h0 : geodesicInterval I Ω p V ∈ 𝓝 (0 : ℝ) := isOpen_geodesicInterval.mem_nhds h.zero_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have h1 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  refine ⟨maximalGeodesic I Ω p V, -ε, ε, h1.1, h1.2,
    ⟨h.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo _ _) hball, h1, ?_⟩,
    fun σ c d _ _ hσ ↦ (hσ.eqOn_maximalGeodesic.mono inter_subset_right).symm⟩
  rw [← h.initial_eq, curveVelocityWithin_of_mem_nhds h0,
    curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h1)]

/-- **Exercise 6.3.3, the Gauss lemma** (p. 222): if the `x`-lines of a coordinate system satisfy
`D/dx X = 0` and have unit speed, and if `X` and `Y` are orthogonal for `x = 0`, then they are
orthogonal everywhere. -/
theorem exercise_6_3_3_gauss {φ : ℝ × ℝ → Ω} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 φ D)
    (hseg : ∀ z ∈ D, ∀ r ∈ uIcc 0 z.1, (r, z.2) ∈ D)
    (h1 : ∀ x y, (x, y) ∈ D → alongCurve (leviCivitaConnection I Ω) (fun x ↦ φ (x, y))
      (curveVelocity I (fun x ↦ φ (x, y))) x = 0)
    (h2 : ∀ x y, (x, y) ∈ D → ‖curveVelocity I (fun x ↦ φ (x, y)) x‖ = 1)
    (h3 : ∀ y, ((0 : ℝ), y) ∈ D → coeffF I φ (0, y) = 0) : ∀ z ∈ D, coeffF I φ z = 0 := by
  have hc (y : ℝ) : ContDiff ℝ 2 fun x : ℝ ↦ (x, y) := by fun_prop
  have h : IsNormalCoordinateSystem I φ D := by
    refine ⟨fun y ↦ ?_, h2, fun y w hy ↦ ?_⟩
    · refine (definition_6_3_1 (hD.preimage (hc y).continuous)).2
        ⟨fun x hx ↦ ?_, fun x hx ↦ h1 x y hx⟩
      exact (ContMDiffAt.comp (g := φ) x (hφ.contMDiffAt (hD.mem_nhds hx))
        (hc y).contDiffAt.contMDiffAt).contMDiffWithinAt
    · have h6 : ((0, w) : ℝ × ℝ) = w • (0, 1) := by ext <;> simp
      rw [h6, coordMetric_smul_right]
      exact mul_eq_zero_of_right _ (h3 y hy)
  exact fun z hz ↦ h.coordMetric_eq_zero hD hφ (hseg z hz) 1

/-- **Exercise 6.3.5 (1)** (p. 223): the curvature vector `S = D/ds T` of a curve with respect to
arc length is `(∇_T T)^N / ⟪T, T⟫` in an arbitrary parametrization, where `(∇_T T)^N` is the
component of `∇_T T` orthogonal to `T`. The curve is `σ ∘ s`, where `σ` is parametrized by arc
length and `s` is a change of the parameter. -/
theorem exercise_6_3_5_1 {σ : ℝ → Ω} {s : ℝ → ℝ} {t : ℝ} (hs : ContDiffAt ℝ 2 s t)
    (hs' : deriv s t ≠ 0) (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 σ (s t))
    (h1 : ∀ᶠ r in 𝓝 (s t), ‖curveVelocity I σ r‖ = 1) :
    alongCurve (leviCivitaConnection I Ω) σ (curveVelocity I σ) (s t) =
      (‖curveVelocity I (σ ∘ s) t‖ ^ 2)⁻¹ •
        (alongCurve (leviCivitaConnection I Ω) (σ ∘ s) (curveVelocity I (σ ∘ s)) t -
          (inner ℝ (alongCurve (leviCivitaConnection I Ω) (σ ∘ s) (curveVelocity I (σ ∘ s)) t)
            (curveVelocity I (σ ∘ s) t) / ‖curveVelocity I (σ ∘ s) t‖ ^ 2) •
              curveVelocity I (σ ∘ s) t) := by
  simpa only [acceleration_def] using acceleration_eq_of_comp hs hs' hσ h1

/-- **Exercise 6.3.5 (2)** (p. 223): if the variation field `V` is orthogonal to `T`, then the first
variation of length is `-∫ ⟪V, ∇_T T⟫ / √⟪T, T⟫ dt`, in an arbitrary regular parametrization. The
sign is the one of the formula (6.10). -/
theorem exercise_6_3_5_2 {F : ℝ → ℝ → Ω} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hT : ∀ t ∈ Icc a b, curveVelocity I (F 0) t ≠ 0)
    (hV : ∀ t ∈ Ioo a b, inner ℝ (variationField I F t) (curveVelocity I (F 0) t) = (0 : ℝ)) :
    HasDerivAt (fun ε ↦ (pathELength I (F ε) a b).toReal)
      (-∫ t in a..b, inner ℝ (variationField I F t)
          (alongCurve (leviCivitaConnection I Ω) (F 0) (curveVelocity I (F 0)) t) /
        √(inner ℝ (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) 0 := by
  simpa only [acceleration_def, ← norm_eq_sqrt_real_inner] using
    hasDerivAt_toReal_pathELength_of_inner_eq_zero hab hF hT hV

end Geodesics

section Distance

variable {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω] [I.Boundaryless]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]

/-- **The derivative of the distance to a moving point** (p. 223). A point `σ(τ)` has the velocity
`V` at the time `τ`, when it is at `γ b`, where `γ` is a geodesic with unit speed that starts at
`p = γ a` and whose length is less than the injectivity radius at `p`. Then the distance `ρ` from
`p` to `σ` has the derivative `ρ' = ⟪V, T⟫`, where `T` is the velocity of `γ` at `γ b`; this is the
negative of `|V|` times the cosine of the angle between `V` and the direction `-T` towards `p`. -/
theorem derivative_distance {γ σ : ℝ → Ω} {a b c d τ : ℝ} (hγ : IsGeodesicCurveOn I γ (Ioo c d))
    (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d) (hab : a < b) (h1 : ‖curveVelocity I γ a‖ = 1)
    (hr : ENNReal.ofReal (b - a) < injectivityRadius I Ω (γ a))
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ τ) (hστ : σ τ = γ b) {V : TangentSpace I (γ b)}
    (hV : (curveVelocity I σ τ : E) = V) :
    HasDerivAt (fun s ↦ dist (γ a) (σ s)) (inner ℝ V (curveVelocity I γ b)) τ ∧
      inner ℝ V (curveVelocity I γ b) =
        -(‖V‖ * Real.cos (InnerProductGeometry.angle V (-curveVelocity I γ b))) := by
  refine ⟨hasDerivAt_dist_comp hγ ha hb hab h1 hr hσ hστ hV, ?_⟩
  have h2 : ‖curveVelocity I γ b‖ = 1 := by
    have := hγ.norm_curveVelocityWithin_eq isPreconnected_Ioo hb ha
    rwa [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hb),
      curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha), h1] at this
  have h3 := InnerProductGeometry.cos_angle_mul_norm_mul_norm V (curveVelocity I γ b)
  rw [InnerProductGeometry.angle_neg_right, Real.cos_pi_sub, ← h3, h2]
  ring

/-- **Exercise 6.3.4** (p. 223): let `σ t₀` be a point of a smooth curve `σ` that is closest to `p`,
and let `γ` be a shortest path of positive length from `p = γ a` to `σ t₀ = γ b`. Then `γ` is
orthogonal to `σ`. The curve `σ` need not be closed. -/
theorem exercise_6_3_4 {γ σ : ℝ → Ω} {a b t₀ : ℝ} (hγ : IsShortestOn γ (Icc a b)) (hab : a < b)
    (hσ : MDifferentiable 𝓘(ℝ, ℝ) I σ) (hσt : σ t₀ = γ b)
    (hmin : ∀ t, dist (γ a) (σ t₀) ≤ dist (γ a) (σ t)) {V : TangentSpace I (γ b)}
    (hV : (curveVelocity I σ t₀ : E) = V) :
    inner ℝ V (curveVelocityWithin I γ (Icc a b) b) = (0 : ℝ) :=
  inner_curveVelocity_eq_zero_of_isLocalMin hγ hab (hσ t₀) hσt hV (Eventually.of_forall hmin)

end Distance

end MetricGeometry
