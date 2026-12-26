module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The map between two Riemannian manifolds in geodesic polar coordinates

Let `p` and `q` be points of Riemannian manifolds `M` and `N`, and let `Φ : T_p M → T_q N` be a
linear isometry. The map

`σ = exp_q ∘ Φ ∘ exp_p⁻¹`

is defined on a normal ball at `p`. It preserves the distance to the centre, its differential at `p`
is `Φ`, and its differential at `exp_p u` takes `d(exp_p)_u w` to `d(exp_q)_{Φ u} (Φ w)`.

If `Φ` takes the curvature form `⟪R(w, v) v, w⟫` at `p` to that at `q`, then `σ` changes the
distances in the ball of radius `ρ` at `p` by at most the factor `1 + C ρ³`, hence by at most
`2 C ρ⁴`. For surfaces the hypothesis is that the Gaussian curvatures at `p` and `q` agree. This is
a comparison without a completeness assumption: a short path between two points of the ball stays in
the ball of radius `4 ρ`, and its image is compared by the expansion of the metric in normal
coordinates. If the curvature form at `p` is at most that at `q`, the upper bound for the distances
in `N` remains true.

The last part is the expansion `2 π r (1 - K r² / 6) + O(r⁴)` for the length of the circle of radius
`r` about a point of a surface with Gaussian curvature `K`.

The reference is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 6.5.

## Main results

* `polarMap`, `dist_polarMap`, `bijOn_polarMap`, `mfderiv_polarMap_self`,
  `mfderiv_polarMap_riemannianExp`.
* `exists_dist_riemannianExp_le`: the upper bound for larger curvature in `N`.
* `exists_abs_dist_riemannianExp_sub_le`, `exists_abs_dist_polarMap_sub_le`: the bound of fourth
  order for corresponding curvatures.
* `exists_abs_dist_polarMap_sub_le_of_hasSectionalCurvatureAt`: the case of equal sectional
  curvature at the two points.
* `image_geodesicCircle_eq_sphere`: the geodesic circle is the metric circle.
* `exists_abs_pathELength_geodesicCircle_sub_le`: the length of a geodesic circle.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold InnerProductSpace Real Topology

noncomputable section

namespace TopComb.CurvatureComparison

/-! ### The map -/

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : N ↦ TangentSpace J x)]
  {p : M} {q : N} {r : ℝ} {u : TangentSpace I p}

omit [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : N ↦ TangentSpace J x)] in
/-- The map `exp_q ∘ Φ ∘ exp_p⁻¹` for a linear isometry `Φ` of the tangent spaces, where `exp_p⁻¹`
is the Riemannian logarithm of the ball of radius `r`. -/
def polarMap (r : ℝ) (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) (x : M) : N :=
  riemannianExp J N q (Φ (riemannianLog I M p (Metric.ball 0 r) x))

variable (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)

omit [I.Boundaryless] [J.Boundaryless] in
theorem polarMap_riemannianExp (hp : IsNormalDomain I M p (Metric.ball 0 r)) (hu : ‖u‖ < r) :
    polarMap r Φ (riemannianExp I M p u) = riemannianExp J N q (Φ u) := by
  rw [polarMap, hp.riemannianLog_riemannianExp (mem_ball_zero_iff.2 hu)]

theorem polarMap_self (hp : IsNormalDomain I M p (Metric.ball 0 r)) : polarMap r Φ p = q := by
  rw [polarMap, hp.riemannianLog_self, map_zero, riemannianExp_zero]

/-- The map `σ = exp_q ∘ Φ ∘ exp_p⁻¹` preserves the distance to the centre. -/
theorem dist_polarMap [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    (hp : IsNormalDomain I M p (Metric.ball 0 r)) (hq : IsNormalDomain J N q (Metric.ball 0 r))
    {x : M} (hx : x ∈ Metric.ball p r) : dist q (polarMap r Φ x) = dist p x := by
  rw [← hp.image_riemannianExp_ball_eq_ball subset_rfl] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hΦ : Φ u ∈ Metric.ball (0 : TangentSpace J q) r := by
    rwa [mem_ball_zero_iff, Φ.norm_map, ← mem_ball_zero_iff]
  rw [polarMap_riemannianExp Φ hp (mem_ball_zero_iff.1 hu), dist_edist, dist_edist,
    hp.edist_riemannianExp_eq_of_mem_ball subset_rfl hu,
    hq.edist_riemannianExp_eq_of_mem_ball subset_rfl hΦ, ← ofReal_norm, ← ofReal_norm, Φ.norm_map]

omit [J.Boundaryless] in
/-- The map `σ = exp_q ∘ Φ ∘ exp_p⁻¹` is inverted by `exp_p ∘ Φ⁻¹ ∘ exp_q⁻¹`. -/
theorem polarMap_symm_polarMap [IsRiemannianManifold I M]
    (hp : IsNormalDomain I M p (Metric.ball 0 r)) (hq : IsNormalDomain J N q (Metric.ball 0 r))
    {x : M} (hx : x ∈ Metric.ball p r) : polarMap r Φ.symm (polarMap r Φ x) = x := by
  rw [← hp.image_riemannianExp_ball_eq_ball subset_rfl] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [mem_ball_zero_iff] at hu
  rw [polarMap_riemannianExp Φ hp hu, polarMap_riemannianExp Φ.symm hq (by rwa [Φ.norm_map]),
    Φ.symm_apply_apply]

/-- The map `σ = exp_q ∘ Φ ∘ exp_p⁻¹` is a bijection of the balls of radius `r`. -/
theorem bijOn_polarMap [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    (hp : IsNormalDomain I M p (Metric.ball 0 r)) (hq : IsNormalDomain J N q (Metric.ball 0 r)) :
    BijOn (polarMap r Φ) (Metric.ball p r) (Metric.ball q r) := by
  refine InvOn.bijOn (f' := polarMap r Φ.symm) ⟨fun x hx ↦ polarMap_symm_polarMap Φ hp hq hx,
    fun y hy ↦ ?_⟩ (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · simpa using polarMap_symm_polarMap Φ.symm hq hp hy
  · rw [Metric.mem_ball, dist_comm, dist_polarMap Φ hp hq hx, dist_comm]
    exact hx
  · rw [Metric.mem_ball, dist_comm, dist_polarMap Φ.symm hq hp hy, dist_comm]
    exact hy

omit [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : N ↦ TangentSpace J x)] in
private theorem hasMFDerivAt_linear (u : TangentSpace I p) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q) Φ u
      (Φ.toContinuousLinearEquiv : TangentSpace I p →L[ℝ] TangentSpace J q) :=
  hasMFDerivAt_iff_hasFDerivAt.2 Φ.toContinuousLinearEquiv.hasFDerivAt

omit [I.Boundaryless] [J.Boundaryless] in
private theorem mdifferentiableAt_polarMap (hp : IsNormalDomain I M p (Metric.ball 0 r))
    (hq : IsNormalDomain J N q (Metric.ball 0 r)) (hu : ‖u‖ < r) :
    MDifferentiableAt I J (polarMap r Φ) (riemannianExp I M p u) := by
  have hmem : u ∈ Metric.ball (0 : TangentSpace I p) r := mem_ball_zero_iff.2 hu
  have h1 : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
      (riemannianExp I M p u) := hp.mdifferentiableAt_riemannianLog (mem_image_of_mem _ hmem)
  have h2 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q) Φ
      (riemannianLog I M p (Metric.ball 0 r) (riemannianExp I M p u)) :=
    (hasMFDerivAt_linear Φ _).mdifferentiableAt
  have h3 : MDifferentiableAt 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q)
      (Φ (riemannianLog I M p (Metric.ball 0 r) (riemannianExp I M p u))) := by
    rw [hp.riemannianLog_riemannianExp hmem]
    exact (hq.isLocalDiffeomorphOn ⟨Φ u, mem_ball_zero_iff.2 (by rwa [Φ.norm_map])⟩).contMDiffAt
      |>.mdifferentiableAt (by simp)
  exact h3.comp (riemannianExp I M p u) (f := fun x ↦ Φ (riemannianLog I M p (Metric.ball 0 r) x))
    (h2.comp (riemannianExp I M p u) h1)

omit [I.Boundaryless] [J.Boundaryless] in
/-- The differential of `σ = exp_q ∘ Φ ∘ exp_p⁻¹` at `exp_p u` takes `d(exp_p)_u w` to
`d(exp_q)_{Φ u} (Φ w)`. -/
theorem mfderiv_polarMap_riemannianExp (hp : IsNormalDomain I M p (Metric.ball 0 r))
    (hq : IsNormalDomain J N q (Metric.ball 0 r)) (hu : ‖u‖ < r) (w : TangentSpace I p) :
    mfderiv I J (polarMap r Φ) (riemannianExp I M p u)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u w) =
      mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) (Φ u) (Φ w) := by
  have hmem : u ∈ Metric.ball (0 : TangentSpace I p) r := mem_ball_zero_iff.2 hu
  have h1 := (mdifferentiableAt_polarMap Φ hp hq hu).hasMFDerivAt.comp u
    ((hp.isLocalDiffeomorphOn ⟨u, hmem⟩).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hq.isLocalDiffeomorphOn ⟨Φ u, mem_ball_zero_iff.2
    (by rwa [Φ.norm_map])⟩).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
      (hasMFDerivAt_linear Φ u)
  have h3 : polarMap r Φ ∘ riemannianExp I M p =ᶠ[𝓝 u] riemannianExp J N q ∘ Φ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun v hv ↦
      polarMap_riemannianExp Φ hp (mem_ball_zero_iff.1 hv)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3)) w

/-- The differential of `σ = exp_q ∘ Φ ∘ exp_p⁻¹` at the centre is `Φ`. -/
theorem mfderiv_polarMap_self (hr : 0 < r) (hp : IsNormalDomain I M p (Metric.ball 0 r))
    (hq : IsNormalDomain J N q (Metric.ball 0 r)) (w : TangentSpace I p) :
    mfderiv I J (polarMap r Φ) p w = Φ w := by
  have h := mfderiv_polarMap_riemannianExp Φ hp hq (u := 0) (by rwa [norm_zero]) w
  rw [mfderiv_riemannianExp_apply_zero, map_zero, mfderiv_riemannianExp_apply_zero,
    riemannianExp_zero] at h
  exact h

end Map

/-! ### Comparison of distances -/

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : N ↦ TangentSpace J x)]
  {p : M} {q : N}

/-- The velocity of `exp_p ∘ c`. -/
private theorem mfderiv_riemannianExp_comp_apply {c : ℝ → TangentSpace I p} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) c t) (h : c t ∈ expDomain I M p) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ riemannianExp I M p (c s)) t 1 =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) c t 1) := by
  have h1 := (((contMDiffOn_riemannianExp (I := I) p).contMDiffAt
    ((isOpen_expDomain p).mem_nhds h)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hc.hasMFDerivAt
  exact DFunLike.congr_fun h1.mfderiv 1

/-- If `Φ` does not decrease the curvature form, then `‖d(exp_q)_{Φ u} Φ w‖` is at most
`(1 + C ‖u‖³) ‖d(exp_p)_u w‖` for small `u`. -/
private theorem exists_norm_mfderiv_le (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)
    (hR : ∀ v w : TangentSpace I p,
      ⟪(leviCivitaConnection I M).curvatureTensor p w v v, w⟫_ℝ ≤
        ⟪(leviCivitaConnection J N).curvatureTensor q (Φ w) (Φ v) (Φ v), Φ w⟫_ℝ) :
    ∃ r > 0, ∃ C > 0, ∀ u : TangentSpace I p, ‖u‖ < r → ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) (Φ u) (Φ w)‖ ≤
        (1 + C * ‖u‖ ^ 3) * ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u w‖ := by
  obtain ⟨r₁, hr₁, C₁, hC₁, -, h₁⟩ := exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) p
  obtain ⟨r₂, hr₂, C₂, hC₂, -, h₂⟩ := exists_abs_inner_mfderiv_riemannianExp_sub_le (I := J) q
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_norm_mfderiv_riemannianExp_bounds (I := I) p one_lt_two)
  refine ⟨min r₁ (min r₂ r₃), by positivity, 2 * (C₁ + C₂), by positivity, fun u hu w ↦ ?_⟩
  obtain ⟨hu1, hu2, hu3⟩ : ‖u‖ < r₁ ∧ ‖u‖ < r₂ ∧ ‖u‖ < r₃ := by simpa only [lt_min_iff] using hu
  have a₁ := h₁ u (mem_ball_zero_iff.2 hu1) w w
  have a₂ := h₂ (Φ u) (mem_ball_zero_iff.2 (by rwa [Φ.norm_map])) (Φ w) (Φ w)
  have a₃ := (h₃ u (mem_ball_zero_iff.2 hu3) w).1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at a₁ a₂
  rw [Φ.norm_map, Φ.norm_map] at a₂
  set A := ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u w‖
  set B := ‖mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J N q) (Φ u) (Φ w)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hs : 0 ≤ ‖u‖ ^ 3 := by positivity
  have h4 : ‖w‖ ^ 2 ≤ 4 * A ^ 2 := by
    have : ‖w‖ ≤ 2 * A := by linarith
    calc ‖w‖ ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = 4 * A ^ 2 := by ring
  have h5 : B ^ 2 ≤ A ^ 2 + (C₁ + C₂) * ‖u‖ ^ 3 * ‖w‖ ^ 2 := by
    have b₁ := (abs_le.1 a₁).1
    have b₂ := (abs_le.1 a₂).2
    have b₃ := hR u w
    nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h6 : (C₁ + C₂) * ‖u‖ ^ 3 * ‖w‖ ^ 2 ≤ (C₁ + C₂) * ‖u‖ ^ 3 * (4 * A ^ 2) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : 0 ≤ (2 * (C₁ + C₂) * ‖u‖ ^ 3) ^ 2 * A ^ 2 := by positivity
  nlinarith

variable [IsRiemannianManifold I M] [IsRiemannianManifold J N]

/-- **Local comparison of distances for larger curvature.** Let `Φ : T_p M → T_q N` be a linear
isometry with `⟪R(w, v) v, w⟫ ≤ ⟪R(Φ w, Φ v) Φ v, Φ w⟫` for the curvature tensors at `p` and `q`.
Then `d(exp_q Φ u, exp_q Φ v) ≤ (1 + C ρ³) d(exp_p u, exp_p v)` for vectors `u`, `v` of norm at most
`ρ`, if `ρ` is small. -/
theorem exists_dist_riemannianExp_le (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)
    (hR : ∀ v w : TangentSpace I p,
      ⟪(leviCivitaConnection I M).curvatureTensor p w v v, w⟫_ℝ ≤
        ⟪(leviCivitaConnection J N).curvatureTensor q (Φ w) (Φ v) (Φ v), Φ w⟫_ℝ) :
    ∃ r > 0, ∃ C > 0, ∀ ρ ≤ r, ∀ u v : TangentSpace I p, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      dist (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v)) ≤
        (1 + C * ρ ^ 3) * dist (riemannianExp I M p u) (riemannianExp I M p v) := by
  obtain ⟨r₁, hr₁, C, hC, h₁⟩ := exists_norm_mfderiv_le Φ hR
  obtain ⟨r₂, hr₂, hp⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₃, hr₃, hq⟩ := exists_isNormalDomain_ball (I := J) q
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace J x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  set R := min r₁ (min r₂ r₃)
  have hR0 : 0 < R := by positivity
  have hRr₁ : R ≤ r₁ := min_le_left _ _
  have hRr₂ : R ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hRr₃ : R ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  replace hp := hp.ball (Metric.ball_subset_ball hRr₂) hR0
  replace hq := hq.ball (Metric.ball_subset_ball hRr₃) hR0
  refine ⟨R / 5, by positivity, C * 64, by positivity, fun ρ hρ u v hu hv ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hu
  rcases hρ0.eq_or_lt with rfl | hρpos
  · rw [norm_le_zero_iff.1 hu, norm_le_zero_iff.1 hv, dist_self, dist_self, mul_zero]
  have hnorm : ∀ w : TangentSpace I p, ‖w‖ < R → dist p (riemannianExp I M p w) = ‖w‖ := by
    intro w hw
    rw [dist_edist, hp.edist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hw),
      toReal_eNorm]
  set x := riemannianExp I M p u
  set y := riemannianExp I M p v
  have hxy : dist x y < 3 * ρ := by
    have h1 := dist_triangle_left x y p
    rw [hnorm u (by linarith), hnorm v (by linarith)] at h1
    linarith
  set k := 1 + C * 64 * ρ ^ 3
  have hk : 0 < k := by positivity
  by_contra! hlt
  obtain ⟨L, hL1, hL2⟩ := exists_between (lt_min hxy ((lt_div_iff₀' hk).2 hlt))
  obtain ⟨hL3, hL4⟩ := lt_min_iff.1 hL2
  have hL0 : 0 ≤ L := dist_nonneg.trans hL1.le
  have hLe : Manifold.riemannianEDist I x y < ENNReal.ofReal L := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hL1)).2 hL1
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hLe
  -- The path stays in the ball of radius `4 ρ`.
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, dist p (γ t) < 4 * ρ := by
    intro t ht
    have h1 : edist x (γ t) < ENNReal.ofReal L := by
      rw [IsRiemannianManifold.out (I := I)]
      exact ((Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1).trans
          (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen
    have h2 : dist x (γ t) < L := by
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 h1
    have h3 := dist_triangle p x (γ t)
    rw [hnorm u (by linarith)] at h3
    linarith
  set c : ℝ → TangentSpace I p := fun t ↦ riemannianLog I M p (Metric.ball 0 R) (γ t)
  have himg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ riemannianExp I M p '' Metric.ball 0 R := by
    intro t ht
    exact hp.mem_image_riemannianExp_ball subset_rfl ((hin t ht).trans (by linarith))
  have hcγ : ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M p (c t) = γ t := fun t ht ↦
    riemannianExp_riemannianLog (himg t ht)
  have hcR : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < R := fun t ht ↦
    mem_ball_zero_iff.1 (riemannianLog_mem (himg t ht))
  have hcρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ≤ 4 * ρ := fun t ht ↦ by
    rw [← hnorm (c t) (hcR t ht), hcγ t ht]
    exact (hin t ht).le
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 c (Icc 0 1) :=
    (hp.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ himg
  have hc0 : c 0 = u := by
    simp only [c]
    rw [hγ0, hp.riemannianLog_riemannianExp (mem_ball_zero_iff.2 (by linarith))]
  have hc1 : c 1 = v := by
    simp only [c]
    rw [hγ1, hp.riemannianLog_riemannianExp (mem_ball_zero_iff.2 (by linarith))]
  have hΦ : ∀ t ∈ Icc (0 : ℝ) 1, Φ (c t) ∈ Metric.ball (0 : TangentSpace J q) R := fun t ht ↦
    mem_ball_zero_iff.2 (by rw [Φ.norm_map]; exact hcR t ht)
  have hΦc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace J q) 1 (fun t ↦ Φ (c t)) (Icc 0 1) :=
    Φ.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hc
  have hδ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 (fun t ↦ riemannianExp J N q (Φ (c t))) (Icc 0 1) :=
    ((contMDiffOn_riemannianExp (I := J) q).of_le (by simp)).comp hΦc
      fun t ht ↦ hq.subset_expDomain (hΦ t ht)
  have hle : Manifold.pathELength J (fun t ↦ riemannianExp J N q (Φ (c t))) 0 1 ≤
      ENNReal.ofReal k * Manifold.pathELength I γ 0 1 := by
    rw [Manifold.pathELength_congr_Ioo (γ := γ) (γ' := fun s ↦ riemannianExp I M p (c s))
        fun s hs ↦ (hcγ s (Ioo_subset_Icc_self hs)).symm,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have htI := Ioo_subset_Icc_self ht
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcd := (hc.contMDiffAt hn).mdifferentiableAt one_ne_zero
    have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace J q) (fun t ↦ Φ (c t)) t 1 =
        Φ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) c t 1) :=
      DFunLike.congr_fun ((hasMFDerivAt_linear Φ (c t)).comp t hcd.hasMFDerivAt).mfderiv 1
    rw [mfderiv_riemannianExp_comp_apply hcd (hp.subset_expDomain
        (mem_ball_zero_iff.2 (hcR t htI))),
      mfderiv_riemannianExp_comp_apply ((hΦc.contMDiffAt hn).mdifferentiableAt one_ne_zero)
        (hq.subset_expDomain (hΦ t htI)), e1, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hk.le]
    refine ENNReal.ofReal_le_ofReal ((h₁ (c t) ((hcR t htI).trans_le hRr₁) _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    have h8 : ‖c t‖ ^ 3 ≤ (4 * ρ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hcρ t htI) 3
    calc 1 + C * ‖c t‖ ^ 3 ≤ 1 + C * (4 * ρ) ^ 3 := by gcongr
      _ = k := by simp only [k]; ring
  have hfin : edist (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v)) ≤
      ENNReal.ofReal (k * L) := by
    rw [IsRiemannianManifold.out (I := J), ENNReal.ofReal_mul hk.le]
    exact ((Manifold.riemannianEDist_le_pathELength hδ (by rw [hc0]) (by rw [hc1])
      zero_le_one).trans hle).trans (by gcongr)
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  rw [lt_div_iff₀' hk] at hL4
  exact hfin.not_gt hL4

/-- **Distances of corresponding points for equal curvature at the centres.** Let
`Φ : T_p M → T_q N` be a linear isometry that takes the curvature form at `p` to that at `q`. Then
the distances of `exp_p u`, `exp_p v` and of `exp_q Φ u`, `exp_q Φ v` differ by at most `C ρ⁴` for
vectors `u`, `v` of norm at most `ρ`, if `ρ` is small. -/
theorem exists_abs_dist_riemannianExp_sub_le (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)
    (hR : ∀ v w : TangentSpace I p,
      ⟪(leviCivitaConnection I M).curvatureTensor p w v v, w⟫_ℝ =
        ⟪(leviCivitaConnection J N).curvatureTensor q (Φ w) (Φ v) (Φ v), Φ w⟫_ℝ) :
    ∃ r > 0, ∃ C > 0, ∀ ρ ≤ r, ∀ u v : TangentSpace I p, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      |dist (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v)) -
        dist (riemannianExp I M p u) (riemannianExp I M p v)| ≤ C * ρ ^ 4 := by
  obtain ⟨r₁, hr₁, C₁, hC₁, h₁⟩ := exists_dist_riemannianExp_le Φ fun v w ↦ (hR v w).le
  obtain ⟨r₂, hr₂, C₂, hC₂, h₂⟩ := exists_dist_riemannianExp_le Φ.symm fun v w ↦ by
    have h := hR (Φ.symm v) (Φ.symm w)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at h
    exact h.ge
  obtain ⟨r₃, hr₃, hp⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₄, hr₄, hq⟩ := exists_isNormalDomain_ball (I := J) q
  refine ⟨min (min r₁ r₂) (min r₃ r₄ / 2), by positivity, 2 * (C₁ + C₂), by positivity,
    fun ρ hρ u v hu hv ↦ ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ : (ρ ≤ r₁ ∧ ρ ≤ r₂) ∧ ρ ≤ min r₃ r₄ / 2 := by
    simpa only [le_min_iff] using hρ
  have hρ0 : 0 ≤ ρ := (norm_nonneg u).trans hu
  have hr0 : 0 < min r₃ r₄ := by positivity
  have hρ4 : ρ < r₃ := by linarith [min_le_left r₃ r₄]
  have hρ5 : ρ < r₄ := by linarith [min_le_right r₃ r₄]
  have a₁ := h₁ ρ hρ1 u v hu hv
  have a₂ := h₂ ρ hρ2 (Φ u) (Φ v) (by rwa [Φ.norm_map]) (by rwa [Φ.norm_map])
  rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at a₂
  have hd : ∀ w : TangentSpace I p, ‖w‖ ≤ ρ → dist p (riemannianExp I M p w) = ‖w‖ := by
    intro w hw
    rw [dist_edist, hp.edist_riemannianExp_eq_of_mem_ball subset_rfl
      (mem_ball_zero_iff.2 (by linarith)), toReal_eNorm]
  have hd' : ∀ w : TangentSpace J q, ‖w‖ ≤ ρ → dist q (riemannianExp J N q w) = ‖w‖ := by
    intro w hw
    rw [dist_edist, hq.edist_riemannianExp_eq_of_mem_ball subset_rfl
      (mem_ball_zero_iff.2 (by linarith)), toReal_eNorm]
  have b₁ := dist_triangle_left (riemannianExp I M p u) (riemannianExp I M p v) p
  rw [hd u hu, hd v hv] at b₁
  have b₂ := dist_triangle_left (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v)) q
  rw [hd' _ (by rwa [Φ.norm_map]), hd' _ (by rwa [Φ.norm_map]), Φ.norm_map, Φ.norm_map] at b₂
  set d := dist (riemannianExp I M p u) (riemannianExp I M p v)
  set d' := dist (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v))
  have c₁ : C₁ * ρ ^ 3 * d ≤ C₁ * ρ ^ 3 * (2 * ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have c₂ : C₂ * ρ ^ 3 * d' ≤ C₂ * ρ ^ 3 * (2 * ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have c₃ : 0 ≤ C₁ * ρ ^ 4 := by positivity
  have c₄ : 0 ≤ C₂ * ρ ^ 4 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **The map `exp_q ∘ Φ ∘ exp_p⁻¹` changes distances in fourth order** if `Φ` takes the curvature
form at `p` to that at `q`: for `ρ ≤ r` and points `x`, `y` at distance at most `ρ` from `p`, the
distances of `x`, `y` and of their images differ by at most `C ρ⁴`. -/
theorem exists_abs_dist_polarMap_sub_le (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)
    (hR : ∀ v w : TangentSpace I p,
      ⟪(leviCivitaConnection I M).curvatureTensor p w v v, w⟫_ℝ =
        ⟪(leviCivitaConnection J N).curvatureTensor q (Φ w) (Φ v) (Φ v), Φ w⟫_ℝ) {R : ℝ}
    (hR0 : 0 < R) (hp : IsNormalDomain I M p (Metric.ball 0 R)) :
    ∃ r > 0, ∃ C > 0, ∀ ρ ≤ r, ∀ x ∈ Metric.closedBall p ρ, ∀ y ∈ Metric.closedBall p ρ,
      |dist (polarMap R Φ x) (polarMap R Φ y) - dist x y| ≤ C * ρ ^ 4 := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_abs_dist_riemannianExp_sub_le Φ hR
  refine ⟨min r (R / 2), by positivity, C, hC, fun ρ hρ x hx y hy ↦ ?_⟩
  have hρR : ρ < R := by linarith [hρ.trans (min_le_right r (R / 2))]
  have hsub : Metric.closedBall (0 : TangentSpace I p) ρ ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hρR
  rw [← hp.image_riemannianExp_closedBall_eq_closedBall hsub] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [polarMap_riemannianExp Φ hp (mem_ball_zero_iff.1 (hsub hu)),
    polarMap_riemannianExp Φ hp (mem_ball_zero_iff.1 (hsub hv))]
  exact h ρ (hρ.trans (min_le_left _ _)) u v (mem_closedBall_zero_iff.1 hu)
    (mem_closedBall_zero_iff.1 hv)

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] [I.Boundaryless] [J.Boundaryless] in
/-- If all sectional curvatures at `p` and at `q` are equal to `K`, every linear isometry of the
tangent spaces takes the curvature form at `p` to that at `q`. -/
theorem inner_curvatureTensor_eq_of_hasSectionalCurvatureAt {K : ℝ}
    (hp : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p K)
    (hq : (leviCivitaConnection J N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) q K)
    (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) (v w : TangentSpace I p) :
    ⟪(leviCivitaConnection I M).curvatureTensor p w v v, w⟫_ℝ =
      ⟪(leviCivitaConnection J N).curvatureTensor q (Φ w) (Φ v) (Φ v), Φ w⟫_ℝ := by
  rw [hp.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I),
    hq.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero J),
    Φ.inner_map_map, Φ.inner_map_map, ← map_smul, ← map_smul, ← map_sub, ← map_smul,
    Φ.inner_map_map]

/-- **The map `exp_q ∘ Φ ∘ exp_p⁻¹` changes distances in fourth order** if all sectional curvatures
at `p` and at `q` are equal to `K`. For surfaces this says that the Gaussian curvatures at `p` and
`q` agree; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 6.5.2. -/
theorem exists_abs_dist_polarMap_sub_le_of_hasSectionalCurvatureAt {K : ℝ}
    (hpK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p K)
    (hqK : (leviCivitaConnection J N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) q K)
    (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q) {R : ℝ}
    (hR0 : 0 < R) (hp : IsNormalDomain I M p (Metric.ball 0 R)) :
    ∃ r > 0, ∃ C > 0, ∀ ρ ≤ r, ∀ x ∈ Metric.closedBall p ρ, ∀ y ∈ Metric.closedBall p ρ,
      |dist (polarMap R Φ x) (polarMap R Φ y) - dist x y| ≤ C * ρ ^ 4 :=
  exists_abs_dist_polarMap_sub_le Φ
    (inner_curvatureTensor_eq_of_hasSectionalCurvatureAt hpK hqK Φ) hR0 hp

end Distance

/-! ### The length of a circle -/

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The circle of radius `r` about `p` in a surface is the image of the geodesic circle, if the
closed ball of radius `r` in the tangent space lies in a normal domain. The geodesic circle is
injective on the interval `[0, 2 π)` by `TauCeti.Manifold.IsNormalDomain.injOn_geodesicCircle`. -/
theorem image_geodesicCircle_eq_sphere {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {p : M} (hdim : Module.finrank ℝ E = 2) (b : ℂ →ₗᵢ[ℝ] TangentSpace I p)
    {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U) {r : ℝ} (hr : 0 < r)
    (hrU : Metric.closedBall 0 r ⊆ U) :
    geodesicCircle b r '' Ico 0 (2 * π) = Metric.sphere p r := by
  have hdist : ∀ v : TangentSpace I p, ‖v‖ ≤ r → dist p (riemannianExp I M p v) = ‖v‖ := by
    intro v hv
    rw [dist_edist, hU.edist_riemannianExp_eq hrU (mem_closedBall_zero_iff.2 hv), toReal_eNorm]
  have hnorm : ∀ θ : ℝ, ‖r • b (circleMap 0 1 θ)‖ = r := fun θ ↦ by
    rw [norm_smul, b.norm_map, norm_circleMap_zero, abs_one, mul_one, Real.norm_of_nonneg hr.le]
  ext x
  rw [Metric.mem_sphere, dist_comm]
  constructor
  · rintro ⟨θ, -, rfl⟩
    rw [geodesicCircle_def, hdist _ (hnorm θ).le, hnorm]
  · intro hx
    have h1 : x ∈ Metric.closedBall p r := by rw [Metric.mem_closedBall, dist_comm, hx]
    rw [← hU.image_riemannianExp_closedBall_eq_closedBall hrU] at h1
    obtain ⟨v, hv, rfl⟩ := h1
    have hvr : ‖v‖ = r := by rw [← hx, hdist v (mem_closedBall_zero_iff.1 hv)]
    have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
    have hsurj : Function.Surjective b := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := b.toLinearMap) ?_).1 b.injective
      rw [Complex.finrank_real_complex]
      exact hdim.symm
    obtain ⟨z, hz⟩ := hsurj (r⁻¹ • v)
    have hz1 : ‖z‖ = 1 := by
      rw [← b.norm_map, hz, norm_smul, hvr, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_cancel₀ hr.ne']
    have hz2 : z ∈ range (circleMap 0 1) := by
      rw [range_circleMap, abs_one, mem_sphere_zero_iff_norm, hz1]
    obtain ⟨φ, rfl⟩ := hz2
    obtain ⟨θ, hθ, hφ⟩ := (periodic_circleMap 0 1).exists_mem_Ico₀ Real.two_pi_pos φ
    refine ⟨θ, hθ, ?_⟩
    rw [geodesicCircle_def, ← hφ, hz, smul_inv_smul₀ hr.ne']

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {p : M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem orthonormal_circle (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) (θ : ℝ) :
    Orthonormal ℝ ![b (circleMap 0 1 θ), b (circleMap 0 1 θ * Complex.I)] := by
  have h1 : ‖circleMap 0 1 θ‖ = 1 := by rw [norm_circleMap_zero, abs_one]
  have h2 : ⟪circleMap 0 1 θ, circleMap 0 1 θ * Complex.I⟫_ℝ = 0 := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
    ring
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [h1]
  · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- The expansion of the length element of a geodesic circle. -/
private theorem exists_abs_polarJacobian_sub_le {K : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p K) (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) :
    ∃ r₀ > 0, ∃ C > 0, ∀ r, 0 < r → r < r₀ → ∀ θ : ℝ,
      r • b (circleMap 0 1 θ) ∈ expDomain I M p ∧
      |polarJacobian p (b (circleMap 0 1 θ)) (b (circleMap 0 1 θ * Complex.I)) r -
        r * (1 - K * r ^ 2 / 6)| ≤ C * r ^ 4 := by
  obtain ⟨r₁, hr₁, C, hC, h⟩ := exists_abs_norm_sq_mfderiv_riemannianExp_sub_le (I := I) p
  refine ⟨min r₁ (min 1 (1 / (|K| + 1))), by positivity, 2 * (C + K ^ 2), by positivity,
    fun r hr hr₀ θ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ : r < r₁ ∧ r < 1 ∧ r < 1 / (|K| + 1) := by simpa only [lt_min_iff] using hr₀
  have hT := orthonormal_circle b θ
  obtain ⟨hmem, hb⟩ := h _ _ hT r (by rwa [abs_of_pos hr])
  refine ⟨hmem, ?_⟩
  rw [hK.sectionalCurvature_eq _ _ hT.linearIndependent, abs_of_pos hr,
    ← polarJacobian_eq_norm] at hb
  set j := polarJacobian p (b (circleMap 0 1 θ)) (b (circleMap 0 1 θ * Complex.I)) r
  have hj : 0 ≤ j := polarJacobian_nonneg _ _ _ _
  have hKr : |K| * r ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith
  have hKr2 : |K * r ^ 2| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc |K| * r ^ 2 = |K| * r * r := by ring
      _ ≤ 1 * 1 := mul_le_mul hKr h2.le hr.le zero_le_one
      _ = 1 := one_mul 1
  have hKr2' := abs_le.1 hKr2
  set m := r * (1 - K * r ^ 2 / 6)
  have hm : r / 2 ≤ m := by
    have : (1 : ℝ) / 2 ≤ 1 - K * r ^ 2 / 6 := by linarith
    calc r / 2 = r * (1 / 2) := by ring
      _ ≤ m := mul_le_mul_of_nonneg_left this hr.le
  have h4 : |j ^ 2 - m ^ 2| ≤ (C + K ^ 2) * r ^ 5 := by
    have e : j ^ 2 - m ^ 2 = (j ^ 2 - r ^ 2 + 1 / 3 * K * r ^ 4) - K ^ 2 * r ^ 6 / 36 := by
      simp only [m]; ring
    have h5 : K ^ 2 * r ^ 6 ≤ K ^ 2 * r ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h2.le (by norm_num)) (sq_nonneg K)
    have h6 : 0 ≤ K ^ 2 * r ^ 6 := by positivity
    have h7 := abs_le.1 hb
    rw [e, abs_le]
    constructor <;> linarith [h7.1, h7.2]
  have h5 : |j - m| * (r / 2) ≤ (C + K ^ 2) * r ^ 5 := by
    calc |j - m| * (r / 2) ≤ |j - m| * (j + m) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |j ^ 2 - m ^ 2| := by
          rw [show j ^ 2 - m ^ 2 = (j - m) * (j + m) by ring, abs_mul,
            abs_of_nonneg (show 0 ≤ j + m by linarith)]
      _ ≤ _ := h4
  have h6 : |j - m| * (r / 2) ≤ 2 * (C + K ^ 2) * r ^ 4 * (r / 2) := by
    calc _ ≤ _ := h5
      _ = _ := by ring
  exact le_of_mul_le_mul_right h6 (by positivity)

/-- **The length of a small geodesic circle.** If the sectional curvature at `p` is `K`, the circle
of radius `r` about `p` in a tangent plane has length `2 π r (1 - K r² / 6) + O(r⁴)`. For surfaces
see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 6.5.3. -/
theorem exists_abs_pathELength_geodesicCircle_sub_le {K : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) p K) (b : ℂ →ₗᵢ[ℝ] TangentSpace I p) :
    ∃ r₀ > 0, ∃ C > 0, ∀ r, 0 < r → r < r₀ →
      Manifold.pathELength I (geodesicCircle b r) 0 (2 * π) ≠ ⊤ ∧
      |(Manifold.pathELength I (geodesicCircle b r) 0 (2 * π)).toReal -
        2 * π * r * (1 - K * r ^ 2 / 6)| ≤ C * r ^ 4 := by
  obtain ⟨r₀, hr₀, C, hC, h⟩ := exists_abs_polarJacobian_sub_le hK b
  refine ⟨r₀, hr₀, C * (2 * π), by positivity, fun r hr hrr₀ ↦ ?_⟩
  have hmem : ∀ θ, r • b (circleMap 0 1 θ) ∈ expDomain I M p := fun θ ↦ (h r hr hrr₀ θ).1
  rw [pathELength_geodesicCircle b Real.two_pi_pos.le fun θ _ ↦ hmem θ]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  set j : ℝ → ℝ := fun θ ↦
    polarJacobian p (b (circleMap 0 1 θ)) (b (circleMap 0 1 θ * Complex.I)) r
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    fun θ _ ↦ polarJacobian_nonneg _ _ _ _)]
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont : Continuous j := by
    have h1 := (contMDiffOn_riemannianExp (I := I) p).continuousOn_norm_mfderiv_apply
      (by simp) (isOpen_expDomain p)
    have h2 : Continuous fun θ : ℝ ↦ ((r • b (circleMap 0 1 θ),
        r • b (circleMap 0 1 θ * Complex.I)) : TangentSpace I p × TangentSpace I p) :=
      (continuous_const.smul (b.continuous.comp (continuous_circleMap 0 1))).prodMk
        (continuous_const.smul (b.continuous.comp
          ((continuous_circleMap 0 1).mul continuous_const)))
    refine (h1.comp_continuous h2 fun θ ↦ ⟨hmem θ, mem_univ _⟩).congr fun θ ↦ ?_
    exact (polarJacobian_eq_norm _ _ _ _).symm
  have e : (∫ θ in (0 : ℝ)..2 * π, j θ) - 2 * π * r * (1 - K * r ^ 2 / 6) =
      ∫ θ in (0 : ℝ)..2 * π, (j θ - r * (1 - K * r ^ 2 / 6)) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun θ ↦ j θ - r * (1 - K * r ^ 2 / 6)) (C := C * r ^ 4)
    fun θ _ ↦ (h r hr hrr₀ θ).2
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at h3
  exact h3.trans_eq (by ring)

end Circle

end TopComb.CurvatureComparison
