module

public import TopComb.CurvatureComparison.PolarMap
public import TopComb.RiemannianCurvature.ModelDistance
public import TopComb.RiemannianCurvature.PointwiseRauch
import TopComb.RiemannianCurvature.CurvatureBounds

/-!
# Maps that preserve geodesic polar coordinates

Let `M` and `N` be Riemannian manifolds, `Φ : T_p M → T_q N` a linear isometry, and
`σ = exp_q ∘ Φ ∘ exp_p⁻¹` (`TopComb.CurvatureComparison.polarMap`). If the sectional curvatures of
`M` near `p` are at most `κ` and those of `N` near `q` are at least `κ`, then `σ` does not increase
the distances of points near `p`. If the inequalities for the curvatures are reversed, `σ` does not
decrease the distances. For a manifold `N` of constant curvature `κ` this is the comparison theorem
of Cartan, Alexandrov and Toponogov for small triangles (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Theorem 6.5.4), and for constant curvature `κ` in both manifolds `σ` is
an isometry of small balls.

If `exp_p` and `exp_q` are diffeomorphisms on the balls of radius `R`, the inequalities hold on the
ball of radius `R / 2`.

## Main results

* `modelDist_map`: the distance of the model space is invariant under linear isometries.
* `dist_riemannianExp_eq_modelDist`: distances in a normal ball of constant curvature `κ`.
* `dist_polarMap_le`, `le_dist_polarMap`: the inequalities on the ball of radius `R / 2`.
* `exists_forall_dist_polarMap_le`, `exists_forall_le_dist_polarMap`: the inequalities on a small
  ball if the curvatures are bounded near the centres.
-/

public section

open Bundle CovariantDerivative Filter InnerProductGeometry Metric Set TauCeti TauCeti.Manifold
open TopComb.CurvatureComparison
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace TopComb.RiemannianCurvature

/-- The distance of the model space is invariant under linear isometries. -/
theorem modelDist_map {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : ℝ) (Φ : V →ₗᵢ[ℝ] W) (u v : V) :
    modelDist κ (Φ u) (Φ v) = modelDist κ u v := by
  rw [modelDist, modelDist, Φ.norm_map, Φ.norm_map, Φ.angle_map]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : N ↦ TangentSpace J x)] [IsRiemannianManifold J N]
  {p : M} {q : N} {κ R : ℝ}

/-- **Distances in constant curvature.** If the sectional curvatures at all points of a normal ball
of radius `R` about `p` are equal to `κ`, and `R ≤ π / √κ` for `κ > 0`, then for `‖u‖ + ‖v‖ < R` the
distance of `exp_p u` and `exp_p v` is the distance in the model space of curvature `κ`. -/
theorem dist_riemannianExp_eq_modelDist (hU : IsNormalDomain I M p (ball 0 R))
    (hR : √κ * R ≤ Real.pi) (hK : ∀ x ∈ ball p R, SectionalCurvatureLEAt I M κ x)
    (hK' : ∀ x ∈ ball p R, SectionalCurvatureGEAt I M κ x) {u v : TangentSpace I p}
    (huv : ‖u‖ + ‖v‖ < R) :
    dist (riemannianExp I M p u) (riemannianExp I M p v) = modelDist κ u v :=
  le_antisymm (dist_riemannianExp_le_modelDist_of_forall hU hR hK' huv)
    (modelDist_le_dist_riemannianExp_of_forall hU hR hK huv)

/-- Two normal balls of the radius `R`: if the curvatures are at most `κ` in the first ball and at
least `κ` in the second ball, then the distances in the second ball are not larger. -/
theorem dist_riemannianExp_map_le (hp : IsNormalDomain I M p (ball 0 R))
    (hq : IsNormalDomain J N q (ball 0 R)) (hR : √κ * R ≤ Real.pi)
    (hM : ∀ x ∈ ball p R, SectionalCurvatureLEAt I M κ x)
    (hN : ∀ y ∈ ball q R, SectionalCurvatureGEAt J N κ y)
    (Φ : TangentSpace I p →ₗᵢ[ℝ] TangentSpace J q) {u v : TangentSpace I p}
    (huv : ‖u‖ + ‖v‖ < R) :
    dist (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v)) ≤
      dist (riemannianExp I M p u) (riemannianExp I M p v) :=
  ((dist_riemannianExp_le_modelDist_of_forall hq hR hN
    (by rwa [Φ.norm_map, Φ.norm_map])).trans_eq (modelDist_map κ Φ u v)).trans
    (modelDist_le_dist_riemannianExp_of_forall hp hR hM huv)

/-- Two normal balls of the radius `R`: if the curvatures are at least `κ` in the first ball and at
most `κ` in the second ball, then the distances in the second ball are not smaller. -/
theorem le_dist_riemannianExp_map (hp : IsNormalDomain I M p (ball 0 R))
    (hq : IsNormalDomain J N q (ball 0 R)) (hR : √κ * R ≤ Real.pi)
    (hM : ∀ x ∈ ball p R, SectionalCurvatureGEAt I M κ x)
    (hN : ∀ y ∈ ball q R, SectionalCurvatureLEAt J N κ y)
    (Φ : TangentSpace I p →ₗᵢ[ℝ] TangentSpace J q) {u v : TangentSpace I p}
    (huv : ‖u‖ + ‖v‖ < R) :
    dist (riemannianExp I M p u) (riemannianExp I M p v) ≤
      dist (riemannianExp J N q (Φ u)) (riemannianExp J N q (Φ v)) :=
  ((dist_riemannianExp_le_modelDist_of_forall hp hR hM huv).trans_eq
    (modelDist_map κ Φ u v).symm).trans (modelDist_le_dist_riemannianExp_of_forall hq hR hN
      (by rwa [Φ.norm_map, Φ.norm_map]))

variable (Φ : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J q)

/-- **The map `σ` does not increase distances** on the ball of radius `R / 2` if the curvatures are
at most `κ` in the ball of radius `R` about `p` and at least `κ` in the ball of radius `R` about
`q`. -/
theorem dist_polarMap_le (hp : IsNormalDomain I M p (ball 0 R))
    (hq : IsNormalDomain J N q (ball 0 R)) (hR : √κ * R ≤ Real.pi)
    (hM : ∀ x ∈ ball p R, SectionalCurvatureLEAt I M κ x)
    (hN : ∀ y ∈ ball q R, SectionalCurvatureGEAt J N κ y) {x y : M} (hx : x ∈ ball p (R / 2))
    (hy : y ∈ ball p (R / 2)) : dist (polarMap R Φ x) (polarMap R Φ y) ≤ dist x y := by
  rw [mem_ball, dist_comm] at hx hy
  have hR0 : 0 ≤ R := by linarith [dist_nonneg (x := p) (y := x)]
  obtain ⟨u, hu, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp (hx.trans_le (by linarith))
  obtain ⟨v, hv, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp (hy.trans_le (by linarith))
  rw [polarMap_riemannianExp Φ hp (by linarith), polarMap_riemannianExp Φ hp (by linarith)]
  exact dist_riemannianExp_map_le hp hq hR hM hN Φ.toLinearIsometry (by linarith)

/-- **The map `σ` does not decrease distances** on the ball of radius `R / 2` if the curvatures are
at least `κ` in the ball of radius `R` about `p` and at most `κ` in the ball of radius `R` about
`q`. -/
theorem le_dist_polarMap (hp : IsNormalDomain I M p (ball 0 R))
    (hq : IsNormalDomain J N q (ball 0 R)) (hR : √κ * R ≤ Real.pi)
    (hM : ∀ x ∈ ball p R, SectionalCurvatureGEAt I M κ x)
    (hN : ∀ y ∈ ball q R, SectionalCurvatureLEAt J N κ y) {x y : M} (hx : x ∈ ball p (R / 2))
    (hy : y ∈ ball p (R / 2)) : dist x y ≤ dist (polarMap R Φ x) (polarMap R Φ y) := by
  rw [mem_ball, dist_comm] at hx hy
  have hR0 : 0 ≤ R := by linarith [dist_nonneg (x := p) (y := x)]
  obtain ⟨u, hu, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp (hx.trans_le (by linarith))
  obtain ⟨v, hv, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp (hy.trans_le (by linarith))
  rw [polarMap_riemannianExp Φ hp (by linarith), polarMap_riemannianExp Φ hp (by linarith)]
  exact le_dist_riemannianExp_map hp hq hR hM hN Φ.toLinearIsometry (by linarith)

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N] in
/-- A common small radius for two points. -/
private theorem exists_common_radius (κ : ℝ) {P : M → Prop} {Q : N → Prop}
    (hP : ∀ᶠ x in 𝓝 p, P x) (hQ : ∀ᶠ y in 𝓝 q, Q y) (hR : 0 < R) :
    ∃ r > 0, r ≤ R ∧ √κ * r ≤ Real.pi ∧ IsNormalDomain I M p (ball 0 r) ∧
      IsNormalDomain J N q (ball 0 r) ∧ (∀ x ∈ ball p r, P x) ∧ ∀ y ∈ ball q r, Q y := by
  obtain ⟨r₁, h₁, hp⟩ := exists_isNormalDomain_ball (I := I) p
  obtain ⟨r₂, h₂, hq⟩ := exists_isNormalDomain_ball (I := J) q
  obtain ⟨r₃, h₃, hP⟩ := Metric.eventually_nhds_iff_ball.1 hP
  obtain ⟨r₄, h₄, hQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hs : 0 < √κ + 1 := by positivity
  have hpi := Real.pi_pos
  obtain ⟨r, hr, h1, h2, h3, h4, h5, h6⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ ∧ r ≤ R ∧
      r ≤ Real.pi / (√κ + 1) :=
    ⟨min r₁ (min r₂ (min r₃ (min r₄ (min R (Real.pi / (√κ + 1)))))), by positivity, by simp,
      by simp, by simp, by simp, by simp, by simp⟩
  rw [le_div_iff₀ hs] at h6
  exact ⟨r, hr, h5, by linarith,
    hp.mono (ball_subset_ball h1) isOpen_ball (mem_ball_self hr)
      ((convex_ball _ _).starConvex (mem_ball_self hr)),
    hq.mono (ball_subset_ball h2) isOpen_ball (mem_ball_self hr)
      ((convex_ball _ _).starConvex (mem_ball_self hr)),
    fun x hx ↦ hP x (ball_subset_ball h3 hx), fun y hy ↦ hQ y (ball_subset_ball h4 hy)⟩

/-- **The map `σ` does not increase the distances of points near `p`** if the sectional curvatures
near `p` are at most `κ` and those near `q` are at least `κ`. -/
theorem exists_forall_dist_polarMap_le (hR : 0 < R) (hp : IsNormalDomain I M p (ball 0 R))
    (hM : ∀ᶠ x in 𝓝 p, SectionalCurvatureLEAt I M κ x)
    (hN : ∀ᶠ y in 𝓝 q, SectionalCurvatureGEAt J N κ y) :
    ∃ ε > 0, ∀ x ∈ ball p ε, ∀ y ∈ ball p ε,
      dist (polarMap R Φ x) (polarMap R Φ y) ≤ dist x y := by
  obtain ⟨r, hr, hrR, hrκ, hp', hq', hM', hN'⟩ := exists_common_radius (I := I) (J := J) κ hM hN hR
  refine ⟨r / 2, by positivity, fun x hx y hy ↦ ?_⟩
  rw [mem_ball, dist_comm] at hx hy
  obtain ⟨u, hu, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp' (hx.trans_le (by linarith))
  obtain ⟨v, hv, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp' (hy.trans_le (by linarith))
  rw [polarMap_riemannianExp Φ hp (by linarith), polarMap_riemannianExp Φ hp (by linarith)]
  exact dist_riemannianExp_map_le hp' hq' hrκ hM' hN' Φ.toLinearIsometry (by linarith)

/-- **The map `σ` does not decrease the distances of points near `p`** if the sectional curvatures
near `p` are at least `κ` and those near `q` are at most `κ`. -/
theorem exists_forall_le_dist_polarMap (hR : 0 < R) (hp : IsNormalDomain I M p (ball 0 R))
    (hM : ∀ᶠ x in 𝓝 p, SectionalCurvatureGEAt I M κ x)
    (hN : ∀ᶠ y in 𝓝 q, SectionalCurvatureLEAt J N κ y) :
    ∃ ε > 0, ∀ x ∈ ball p ε, ∀ y ∈ ball p ε,
      dist x y ≤ dist (polarMap R Φ x) (polarMap R Φ y) := by
  obtain ⟨r, hr, hrR, hrκ, hp', hq', hM', hN'⟩ := exists_common_radius (I := I) (J := J) κ hM hN hR
  refine ⟨r / 2, by positivity, fun x hx y hy ↦ ?_⟩
  rw [mem_ball, dist_comm] at hx hy
  obtain ⟨u, hu, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp' (hx.trans_le (by linarith))
  obtain ⟨v, hv, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hp' (hy.trans_le (by linarith))
  rw [polarMap_riemannianExp Φ hp (by linarith), polarMap_riemannianExp Φ hp (by linarith)]
  exact le_dist_riemannianExp_map hp' hq' hrκ hM' hN' Φ.toLinearIsometry (by linarith)

end TopComb.RiemannianCurvature
