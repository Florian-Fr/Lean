module

public import TopComb.FermiCoordinates.Overview
import TopComb.RiemannianMetrics.ConstantCurvature

/-!
# Chapter 6, Section 4: normal coordinates and surfaces of constant curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.4.2, pp. 234–236:
Lemma 6.4.12, Lemma 6.4.13, Exercise 6.4.14.

Lemma 6.4.12 is stated with the error term `O(max³)`; `lemma_6_4_12_order` shows that on surfaces of
curvature `1` the order three cannot be improved. The spheres and the hyperbolic plane of curvature
`k` are written as the unit sphere with the angular metric and the upper half-plane with the metric
multiplied by `1 / √|k|`; the first one is the sphere of radius `1 / √k` with its inner metric.
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.Discontinuity TopComb.FermiCoordinates TopComb.MetricConvergence
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology UpperHalfPlane

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]
  {p : Ω} {k : ℝ}

/-- **Lemma 6.4.12** (p. 235): for points `q = exp_p u` and `s = exp_p v` near `p`,
`|d(q, s) - |u - v|| ≤ C max(|u|, |v|)³`, in any dimension. -/
theorem lemma_6_4_12 (p : Ω) : ∃ r > 0, ∃ C > 0, ∀ u v : TangentSpace I p, ‖u‖ ≤ r → ‖v‖ ≤ r →
    |dist (riemannianExp I Ω p u) (riemannianExp I Ω p v) - ‖u - v‖| ≤ C * max ‖u‖ ‖v‖ ^ 3 :=
  exists_abs_dist_riemannianExp_sub_le_max_cube p

/-- **The order three in Lemma 6.4.12** (p. 235): if the curvature is `1` near `p` and `u`, `v` are
orthogonal unit vectors at `p`, then the difference `d(exp_p (t u), exp_p (t v)) - |t u - t v|` is
not `o(t³)` for `t → 0`. -/
theorem lemma_6_4_12_order (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x 1)
    {u v : TangentSpace I p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ¬ (fun t : ℝ ↦ dist (riemannianExp I Ω p (t • u)) (riemannianExp I Ω p (t • v)) -
      ‖t • u - t • v‖) =o[𝓝[>] 0] fun t ↦ t ^ 3 := by
  intro h
  obtain ⟨r, hr, h1⟩ := exists_mul_cube_le_norm_sub_sub_dist_riemannianExp hK hu hv huv
  obtain ⟨t, h2, ht⟩ := ((h.bound (c := 1 / 24) (by norm_num)).and (Ioo_mem_nhdsGT hr)).exists
  have h3 := h1 t ht
  have h4 : 0 < t ^ 3 := pow_pos ht.1 3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h4] at h2
  linarith [(abs_le.1 h2).1]

section Surface

variable (hdim : Module.finrank ℝ E = 2)
  (hK : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I Ω).HasSectionalCurvatureAt
    (isMetricCompatible_leviCivitaConnection I) x k)

omit [IsRiemannianManifold I Ω] in
/-- **The metric of constant curvature in polar coordinates** (p. 236): on a surface of constant
curvature `k` the function `√G(x, y)` in polar coordinates is `sin (√k x) / √k`, `x` and
`sinh (√(-k) x) / √(-k)` for `k > 0`, `k = 0` and `k < 0`. -/
theorem coeffG_constantCurvature (b : ℂ →ₗᵢ[ℝ] TangentSpace I p)
    (hK : (leviCivitaConnection I Ω).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k) {x y : ℝ}
    (hx : x • b (circleMap 0 1 y) ∈ expDomain I Ω p) :
    (0 < k → coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (x, y) =
        (Real.sin (√k * x) / √k) ^ 2) ∧
      (k = 0 → coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (x, y) = x ^ 2) ∧
      (k < 0 → coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (x, y) =
        (Real.sinh (√(-k) * x) / √(-k)) ^ 2) := by
  rw [coeffG_geodesicCircle_eq_curvatureSine_sq b hK hx]
  exact ⟨fun h ↦ by rw [curvatureSine_of_pos h], fun h ↦ by rw [h, curvatureSine_zero_left],
    fun h ↦ by rw [curvatureSine_of_neg h]⟩

include hdim

section Local

include hK

/-- **Lemma 6.4.13** (p. 236): if a surface has the constant curvature `k` near `p`, then small
balls about `p` are isometric to balls of the Euclidean plane for `k = 0`, of the hyperbolic plane
with the metric multiplied by `1 / √(-k)` for `k < 0`, and of the sphere of radius `1 / √k` with
its inner metric for `k > 0`. The centre `x` of the ball in the model is arbitrary. -/
theorem lemma_6_4_13 :
    (k = 0 → ∀ x : EuclideanSpace ℝ (Fin 2),
        ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r)) ∧
      (k < 0 → ∀ x : ScaledSpace (1 / √(-k)) ℍ,
        ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r)) ∧
      (0 < k → ∀ x : ScaledSpace (1 / √k) (AngSphere (EuclideanSpace ℝ (Fin 3))),
        ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball x r)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun hk x ↦ ?_, fun hk x ↦ exists_isometryEquiv_ball_upperHalfPlane hk hdim hK x,
    fun hk x ↦ exists_isometryEquiv_ball_sphere hk hK (by rw [finrank_euclideanSpace_fin, hdim]) x⟩
  subst hk
  exact exists_isometryEquiv_ball_euclidean hK (by rw [finrank_euclideanSpace_fin, hdim]) x

end Local

/-- **Exercise 6.4.14** (p. 236): a surface of constant curvature `k > 0` or `k < 0` is locally
isometric to the sphere of radius `1 / √k` or to the hyperbolic plane with the metric multiplied by
`1 / √(-k)`: every point has an open neighbourhood that is isometric to an open subset. -/
theorem exercise_6_4_14 (hK : (leviCivitaConnection I Ω).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k) :
    (0 < k → ∀ p : Ω, ∃ U ∈ 𝓝 p,
        ∃ V : Set (ScaledSpace (1 / √k) (AngSphere (EuclideanSpace ℝ (Fin 3)))),
          IsOpen V ∧ Nonempty (U ≃ᵢ V)) ∧
      (k < 0 → ∀ p : Ω, ∃ U ∈ 𝓝 p, ∃ V : Set (ScaledSpace (1 / √(-k)) ℍ),
        IsOpen V ∧ Nonempty (U ≃ᵢ V)) := by
  have h1 (p : Ω) := lemma_6_4_13 (p := p) hdim (Eventually.of_forall
    ((leviCivitaConnection I Ω).hasConstantSectionalCurvature_iff _ _ |>.1 hK))
  constructor
  · intro hk p
    have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; norm_num)
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
    obtain ⟨r, hr, h2⟩ := (h1 p).2.2 hk (toScaled _ (AngSphere.normalize v hv))
    exact ⟨ball p r, ball_mem_nhds p hr, _, isOpen_ball, h2 r le_rfl⟩
  · intro hk p
    obtain ⟨r, hr, h2⟩ := (h1 p).2.1 hk (toScaled _ UpperHalfPlane.I)
    exact ⟨ball p r, ball_mem_nhds p hr, _, isOpen_ball, h2 r le_rfl⟩

end Surface

/-- **Lemma 6.4.13 in any dimension** (p. 236): if two Riemannian manifolds of the same dimension
have the same constant sectional curvature near `p` and `q`, then small balls about `p` and `q` are
isometric. -/
theorem lemma_6_4_13_manifolds [Nontrivial E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {Ω' : Type*} [MetricSpace Ω']
    [ChartedSpace H' Ω'] [IsManifold J ∞ Ω'] [RiemannianBundle (fun x : Ω' ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ E' (fun x : Ω' ↦ TangentSpace J x)]
    [IsRiemannianManifold J Ω'] {q : Ω'} (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hp : ∀ᶠ x in 𝓝 p, (leviCivitaConnection I Ω).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x k)
    (hq : ∀ᶠ x in 𝓝 q, (leviCivitaConnection J Ω').HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) x k) :
    ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (ball p r ≃ᵢ ball q r) :=
  exists_isometryEquiv_ball_ball hdim hp hq

end MetricGeometry
