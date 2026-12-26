module

public import TopComb.PointedConvergence.Cones
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion

/-!
# Tangent cones of Riemannian manifolds

For every factor `c > 1` the exponential map of a Riemannian manifold `M` at a point `p` changes the
distances in a small ball of the tangent space by a factor between `c⁻¹` and `c`. So the tangent
space with the point `0` is the Gromov–Hausdorff tangent cone of `M` at `p`. It is isometric to the
Euclidean space of the dimension of `M`. The manifold need not be complete.

## Main results

* `isTangentCone_tangentSpace`: the tangent space is the tangent cone.
* `isTangentCone_euclideanSpace`: Euclidean space is the tangent cone.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.4
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set TauCeti.Manifold Topology
open scoped ContDiff NNReal

namespace TopComb.PointedConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **The tangent cone of a Riemannian manifold.** The tangent space of a Riemannian manifold `M` at
`p`, with the point `0`, is the Gromov–Hausdorff tangent cone of `M` at `p` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.4). -/
theorem isTangentCone_tangentSpace (p : M) : IsTangentCone p (0 : TangentSpace I p) := by
  refine (isTangentCone_normedSpace (0 : TangentSpace I p)).of_almost_isometry fun ε hε ↦ ?_
  -- the inverse of the exponential map satisfies the conditions
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ) ≤ 1 ∧ 2 * (δ : ℝ) ≤ ε :=
    ⟨(min (ε / 2) 1).toNNReal, by positivity,
      by rw [Real.coe_toNNReal _ (by positivity)]; exact min_le_right _ _,
      by rw [Real.coe_toNNReal _ (by positivity)]; linarith [min_le_left (ε / 2) 1]⟩
  have hδ0 : (0 : ℝ) < δ := hδ
  obtain ⟨s, hs, hn, hexp⟩ := exists_isNormalDomain_ball_dist_riemannianExp_bounds (I := I) (M := M)
    p (c := 1 + δ) (lt_add_of_pos_right 1 hδ)
  push_cast at hexp
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn.image_mem_nhds
  have hlog0 : riemannianLog I M p (ball 0 s) p = 0 := by
    simpa only [riemannianExp_zero] using hn.riemannianLog_riemannianExp (mem_ball_self hs)
  refine ⟨riemannianLog I M p (ball 0 s), min ρ (s / 2), lt_min hρ (half_pos hs), hlog0,
    fun x hx x' hx' ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hρs (closedBall_subset_closedBall (min_le_left _ _) hx)
    obtain ⟨w, hw, rfl⟩ := hρs (closedBall_subset_closedBall (min_le_left _ _) hx')
    rw [hn.riemannianLog_riemannianExp hv, hn.riemannianLog_riemannianExp hw, dist_eq_norm]
    obtain ⟨h1, h2⟩ := hexp v hv w hw
    have h3 := dist_triangle_right (riemannianExp I M p v) (riemannianExp I M p w) p
    have h4 : (0 : ℝ) ≤ dist (riemannianExp I M p v) (riemannianExp I M p w) := dist_nonneg
    refine (?_ : _ ≤ ε * dist (riemannianExp I M p v) (riemannianExp I M p w)).trans
      (mul_le_mul_of_nonneg_left h3 hε.le)
    generalize dist (riemannianExp I M p v) (riemannianExp I M p w) = d at h1 h2 h4
    generalize ‖v - w‖ = n at h1 h2
    have h5 : δ * n ≤ δ * ((1 + δ) * d) := mul_le_mul_of_nonneg_left h1 hδ0.le
    have h6 : 0 ≤ δ * d * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have h7 : 0 ≤ (ε - 2 * δ) * d := mul_nonneg (by linarith) h4
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have hv' : v ∈ ball (0 : TangentSpace I p) s :=
      closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hs)) hv
    refine ⟨riemannianExp I M p v, ?_, hn.riemannianLog_riemannianExp hv'⟩
    have h1 := (hexp v hv' 0 (mem_ball_self hs)).2
    rw [riemannianExp_zero, sub_zero] at h1
    rw [dist_zero_right]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

variable (I) in
include I in
/-- **Euclidean space is the tangent cone** of a Riemannian manifold of dimension `n` at every point
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.4). -/
theorem isTangentCone_euclideanSpace {n : ℕ} (hn : finrank ℝ E = n) (p : M) :
    IsTangentCone p (0 : EuclideanSpace ℝ (Fin n)) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have h : finrank ℝ (TangentSpace I p) = n := hn
  let e : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr h)).repr
  exact (isTangentCone_tangentSpace (I := I) p).congr_limit ⟨e.toIsometryEquiv, map_zero e⟩

end TopComb.PointedConvergence
