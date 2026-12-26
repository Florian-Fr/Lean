module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Lipschitz functions on balls of a Riemannian manifold

A function with values in a normed space whose differential has norm at most `K` on the ball of
radius `3 r` is Lipschitz with constant `K` on the concentric ball of radius `r`
(`norm_sub_le_mul_dist_of_norm_mfderiv_le`): a path between two points of the small ball that
leaves the large ball is longer than the distance of the points.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.1.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology NNReal

namespace TopComb.FermiCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- **Lipschitz functions on balls.** If the differential of `f` has norm at most `K` on the ball
of radius `3 r` about `p`, then `‖f x - f y‖ ≤ K d(x, y)` for `x`, `y` in the ball of radius
`r`. -/
theorem norm_sub_le_mul_dist_of_norm_mfderiv_le {f : M → F} {p : M} {r : ℝ} {K : ℝ≥0}
    (hf : ∀ x ∈ Metric.ball p (3 * r), ContMDiffAt I 𝓘(ℝ, F) 1 f x)
    (hK : ∀ x ∈ Metric.ball p (3 * r), ∀ v : TangentSpace I x,
      ‖mvfderiv I f x v‖ ≤ K * ‖v‖)
    {x y : M} (hx : x ∈ Metric.ball p r) (hy : y ∈ Metric.ball p r) :
    ‖f x - f y‖ ≤ K * dist x y := by
  rw [Metric.mem_ball] at hx hy
  have hxy : dist x y < 2 * r := by linarith [dist_triangle_right x y p]
  refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
  obtain ⟨L, hL1, hL2, hL3⟩ : ∃ L, dist x y < L ∧ L < 2 * r ∧ K * L ≤ s := by
    have h1 : Tendsto (fun L : ℝ ↦ K * L) (𝓝[>] dist x y) (𝓝 (K * dist x y)) :=
      ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    obtain ⟨L, h2, h3, h4⟩ := ((h1.eventually_lt_const hs).and
      ((Ioo_mem_nhdsGT hxy : Ioo (dist x y) (2 * r) ∈ 𝓝[>] dist x y))).exists
    exact ⟨L, h3, h4, h2.le⟩
  have hLe : Manifold.riemannianEDist I x y < ENNReal.ofReal L := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hL1)).2 hL1
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hLe
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball p (3 * r) := by
    intro t ht
    have h1 : edist x (γ t) < ENNReal.ofReal L := by
      rw [IsRiemannianManifold.out (I := I)]
      exact ((Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1).trans
          (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen
    have h2 : dist x (γ t) < L := by
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 h1
    rw [Metric.mem_ball]
    linarith [dist_triangle_left (γ t) p x]
  have key := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := I) (f := f) (C := K) zero_le_one
    (hγ.mdifferentiableOn one_ne_zero)
    (fun t ht ↦ ((hf _ (hin t ht)).comp_contMDiffWithinAt t (hγ t ht)))
    (fun t ht ↦ (hf _ (hin t ht)).mdifferentiableAt one_ne_zero) fun t ht ↦ by
      have h1 := hK _ (hin t ht) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h1
  rw [hγ0, hγ1] at key
  have h5 : ‖f y - f x‖ₑ ≤ ENNReal.ofReal (K * L) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg K.coe_nonneg (dist_nonneg.trans hL1.le)), norm_sub_rev] at h5
  exact h5.trans hL3

end TopComb.FermiCoordinates
