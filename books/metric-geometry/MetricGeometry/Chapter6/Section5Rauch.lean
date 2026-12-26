module

public import TopComb.CurvatureComparison.PolarMap
public import TopComb.CurvatureComparison.Rauch

/-!
# Chapter 6, Section 5: the comparison theorem of Rauch and the map `σ`

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.5, pp. 237–239.

A region with a Riemannian metric is a Riemannian manifold `Ω`; completeness is not assumed. The
Gaussian curvature of a surface at `x` is the number `K` with
`(leviCivitaConnection I Ω).HasSectionalCurvatureAt _ x K`. Covariant derivatives along a geodesic
on `[0, T]` are taken within this interval (`alongCurveWithin`), and Jacobi fields are
`TauCeti.Manifold.IsJacobiFieldOn`.

The map `σ = exp_p ∘ I ∘ exp_q⁻¹` of Subsection 6.5.2 is `TopComb.CurvatureComparison.polarMap`. It
preserves the distance to the centre (`dist_polarMap`), its differential at the centre is the linear
isometry `I` (`mfderiv_polarMap_self`), and it is a bijection of the balls of radius `r`
(`bijOn_polarMap`).

The theorem of Rauch for manifolds of every dimension is `TopComb.CurvatureComparison.rauch`, and
`TopComb.CurvatureComparison.norm_le_curvatureSine_mul_of_le_sectionalCurvature` is the case of
curvature bounded below by a constant.
-/

public section

open Bundle CovariantDerivative Set TauCeti TauCeti.Manifold TopComb.CurvatureComparison
open scoped ContDiff InnerProductSpace Manifold Real

noncomputable section

namespace MetricGeometry

section Rauch

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {Ω₀ : Type*} [TopologicalSpace Ω₀] [ChartedSpace H₀ Ω₀] [T2Space Ω₀] [IsManifold I₀ ∞ Ω₀]
  [RiemannianBundle (fun x : Ω₀ ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x : Ω₀ ↦ TangentSpace I₀ x)]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {Ω₁ : Type*} [TopologicalSpace Ω₁] [ChartedSpace H₁ Ω₁] [T2Space Ω₁] [IsManifold I₁ ∞ Ω₁]
  [RiemannianBundle (fun x : Ω₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : Ω₁ ↦ TangentSpace I₁ x)]

/-- **Theorem 6.5.1** (p. 237), the comparison theorem of Rauch: let `γ₁`, `γ₀` be geodesics of unit
speed on `[0, T]` in the surfaces `Ω₁`, `Ω₀`, and let `Y₁`, `Y₀` be Jacobi fields along them, normal
to the geodesics, with `Y₁ 0 = Y₀ 0 = 0` and `|D Y₁ (0)| = |D Y₀ (0)| = 1`. If `Y₁` has no zero in
`(0, T]` and the Gaussian curvatures along the geodesics satisfy `K₀ t ≤ K₁ t`, then
`|Y₁ t| ≤ |Y₀ t|` for `0 ≤ t ≤ T`. A field is normal if it is orthogonal to the velocity on
`[0, T]`. The dimension of `Ω₀` is not used. -/
theorem theorem_6_5_1 (hdim : Module.finrank ℝ E₁ = 2) {T : ℝ} (hT : 0 < T)
    {γ₀ : ℝ → Ω₀} {γ₁ : ℝ → Ω₁} {Y₀ : ∀ t, TangentSpace I₀ (γ₀ t)}
    {Y₁ : ∀ t, TangentSpace I₁ (γ₁ t)}
    (hY₀ : IsJacobiFieldOn I₀ γ₀ Y₀ (Icc 0 T)) (hY₁ : IsJacobiFieldOn I₁ γ₁ Y₁ (Icc 0 T))
    (hγ₀ : ‖curveVelocityWithin I₀ γ₀ (Icc 0 T) 0‖ = 1)
    (hγ₁ : ‖curveVelocityWithin I₁ γ₁ (Icc 0 T) 0‖ = 1)
    (hn₀ : ∀ t ∈ Icc 0 T, ⟪Y₀ t, curveVelocityWithin I₀ γ₀ (Icc 0 T) t⟫_ℝ = 0)
    (hn₁ : ∀ t ∈ Icc 0 T, ⟪Y₁ t, curveVelocityWithin I₁ γ₁ (Icc 0 T) t⟫_ℝ = 0)
    (h₀ : Y₀ 0 = 0) (h₁ : Y₁ 0 = 0)
    (hD₀ : ‖alongCurveWithin (leviCivitaConnection I₀ Ω₀) γ₀ Y₀ (Icc 0 T) 0‖ = 1)
    (hD₁ : ‖alongCurveWithin (leviCivitaConnection I₁ Ω₁) γ₁ Y₁ (Icc 0 T) 0‖ = 1)
    (hne : ∀ t ∈ Ioc 0 T, Y₁ t ≠ 0) {K₀ K₁ : ℝ → ℝ}
    (hK₀ : ∀ t ∈ Icc 0 T, (leviCivitaConnection I₀ Ω₀).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I₀) (γ₀ t) (K₀ t))
    (hK₁ : ∀ t ∈ Icc 0 T, (leviCivitaConnection I₁ Ω₁).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I₁) (γ₁ t) (K₁ t))
    (hK : ∀ t ∈ Icc 0 T, K₀ t ≤ K₁ t) : ∀ t ∈ Icc 0 T, ‖Y₁ t‖ ≤ ‖Y₀ t‖ :=
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  rauch_surface hdim hY₀ hY₁ hγ₀ hγ₁ h₀ h₁
    ((hY₀.forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_Icc h0).1 hn₀).2
    ((hY₁.forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_Icc h0).1 hn₁).2
    (hD₁.trans hD₀.symm) (fun t ht ↦ hne t (Ioo_subset_Ioc_self ht))
    (fun t ht ↦ hK₀ t (Ioo_subset_Icc_self ht)) (fun t ht ↦ hK₁ t (Ioo_subset_Icc_self ht))
    fun t ht ↦ hK t (Ioo_subset_Icc_self ht)

end Rauch

section Sigma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {Ω' : Type*} [MetricSpace Ω'] [ChartedSpace H' Ω'] [IsManifold J ∞ Ω']
  [RiemannianBundle (fun x : Ω' ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : Ω' ↦ TangentSpace J x)] [IsRiemannianManifold J Ω']

/-- **Exercise 6.5.2** (p. 238): let `Φ : T_q Ω → T_p Ω'` be a linear isometry and `R` a radius for
which `exp_q` is a diffeomorphism of the ball of radius `R` in `T_q Ω` onto its image. If the
curvatures `K(q)` and `K(p)` are equal, then `σ = exp_p ∘ Φ ∘ exp_q⁻¹` changes the distances of
points at distance at most `ρ` from `q` by at most `C ρ⁴`, for small `ρ`. The statement holds in
every dimension if all planes at `q` and at `p` have the curvature `K`; on a surface there is one
plane. -/
theorem exercise_6_5_2 {q : Ω} {p : Ω'} {K : ℝ}
    (hq : (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) q K)
    (hp : (leviCivitaConnection J Ω').HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) p K)
    (Φ : TangentSpace I q ≃ₗᵢ[ℝ] TangentSpace J p) {R : ℝ} (hR : 0 < R)
    (hU : IsNormalDomain I Ω q (Metric.ball 0 R)) :
    ∃ r > 0, ∃ C > 0, ∀ ρ ≤ r, ∀ s₁ ∈ Metric.closedBall q ρ, ∀ s₂ ∈ Metric.closedBall q ρ,
      |dist (polarMap R Φ s₁) (polarMap R Φ s₂) - dist s₁ s₂| ≤ C * ρ ^ 4 :=
  exists_abs_dist_polarMap_sub_le_of_hasSectionalCurvatureAt hq hp Φ hR hU

/-- **Exercise 6.5.3** (p. 239): the circle of radius `r` about a point `p` of a surface has length
`2 π r (1 - K(p) r² / 6 + o(r²))`. For small `r` the circle is the set of points at distance `r`
from `p`, it is the injective image of the curve `geodesicCircle b r` on `[0, 2 π)`, where `b` is an
isometry of `ℂ` onto the tangent plane at `p`, and the length of this curve differs from
`2 π r (1 - K(p) r² / 6)` by at most `C r⁴`. -/
theorem exercise_6_5_3 (hdim : Module.finrank ℝ E = 2) {p : Ω} {K : ℝ}
    (hK : (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p K) (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) :
    ∃ r₀ > 0, ∃ C > 0, ∀ r, 0 < r → r < r₀ →
      geodesicCircle b r '' Ico 0 (2 * π) = Metric.sphere p r ∧
      InjOn (geodesicCircle b r) (Ico 0 (2 * π)) ∧
      Manifold.pathELength I (geodesicCircle b r) 0 (2 * π) ≠ ⊤ ∧
      |(Manifold.pathELength I (geodesicCircle b r) 0 (2 * π)).toReal -
        2 * π * r * (1 - K * r ^ 2 / 6)| ≤ C * r ^ 4 := by
  obtain ⟨r₁, hr₁, C, hC, h⟩ := exists_abs_pathELength_geodesicCircle_sub_le hK b
  obtain ⟨r₂, hr₂, hU⟩ := exists_isNormalDomain_ball (I := I) p
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C, hC, fun r hr hrr ↦ ?_⟩
  have hsub : Metric.closedBall (0 : TangentSpace I p) r ⊆ Metric.ball 0 r₂ :=
    Metric.closedBall_subset_ball (hrr.trans_le (min_le_right _ _))
  refine ⟨image_geodesicCircle_eq_sphere hdim b hU hr hsub, ?_,
    h r hr (hrr.trans_le (min_le_left _ _))⟩
  have hinj := hU.injOn_geodesicCircle b hr.ne' 0 fun θ _ ↦ hsub (by
    rw [mem_closedBall_zero_iff, norm_smul, b.norm_map, norm_circleMap_zero, abs_one, mul_one,
      Real.norm_of_nonneg hr.le])
  rwa [zero_add] at hinj

end Sigma

end MetricGeometry
