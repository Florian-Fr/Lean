module

public import TopComb.RiemannianMetrics.InjectivityRadius
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TopComb.FermiCoordinates.LocalLength

/-!
# The distortion of distances by the exponential map

Near a point `p` of a Riemannian manifold the distances of points agree with the distances of their
normal coordinates up to an error of the third order: for small tangent vectors `u`, `v` at `p`

`|d(exp_p u, exp_p v) - ‖u - v‖| ≤ C max(‖u‖, ‖v‖)³`

(`exists_abs_dist_riemannianExp_sub_le_max_cube`). The more precise estimate has the factor
`ρ² ‖u - v‖` with `ρ = max(‖u‖, ‖v‖)` in place of the cube
(`exists_abs_dist_riemannianExp_sub_le`). The reason is that the metric in normal coordinates agrees
with the metric of the tangent space up to the second order
(`exists_abs_norm_mfderiv_riemannianExp_sq_sub_le`); in particular its first derivatives vanish at
the origin.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Lemma 6.4.12.
-/

public section

open Bundle CovariantDerivative Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TopComb.FermiCoordinates

/-- A bilinear map on a finite-dimensional space is bounded. -/
private theorem exists_norm_apply_apply_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    ∃ K ≥ 0, ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖ := by
  let A : V →L[ℝ] V →L[ℝ] W := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  exact ⟨‖A‖, norm_nonneg A, A.le_opNorm₂⟩

/-- A trilinear map on a finite-dimensional space is bounded. -/
private theorem exists_norm_apply_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) :
    ∃ K ≥ 0, ∀ x y z, ‖T x y z‖ ≤ K * ‖x‖ * ‖y‖ * ‖z‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_apply_apply_le
    (T.compr₂ (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := V)).toLinearMap)
  exact ⟨K, hK, fun x y z ↦ ContinuousLinearMap.le_of_opNorm_le _ (h x y) z⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The metric in normal coordinates** differs from the metric of the tangent space by at most
`C ‖v‖²` times the metric of the tangent space. -/
theorem exists_abs_norm_mfderiv_riemannianExp_sq_sub_le (p : M) :
    ∃ r > 0, ∃ C > 0, ∀ v ∈ ball (0 : TangentSpace I p) r, ∀ w : TangentSpace I p,
      |‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 - ‖w‖ ^ 2| ≤
        C * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨r, hr, C, hC, -, h⟩ := exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) p
  obtain ⟨K, hK, hT⟩ := exists_norm_apply_le ((leviCivitaConnection I M).curvatureTensor p)
  refine ⟨min r 1, lt_min hr one_pos, C + K, by positivity, fun v hv w ↦ ?_⟩
  have hv1 : ‖v‖ ≤ 1 := (mem_ball_zero_iff.1 hv).le.trans (min_le_right _ _)
  have h1 := h v (ball_subset_ball (min_le_left _ _) hv) w w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 : |inner ℝ ((leviCivitaConnection I M).curvatureTensor p w v v) w| ≤
      K * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ K * ‖w‖ * ‖v‖ * ‖v‖ * ‖w‖ := by gcongr; exact hT w v v
      _ = _ := by ring
  have h3 : C * ‖v‖ ^ 3 * ‖w‖ * ‖w‖ ≤ C * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    have h4 : ‖v‖ ^ 3 ≤ ‖v‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg v) hv1 (by norm_num)
    calc C * ‖v‖ ^ 3 * ‖w‖ * ‖w‖ = C * ‖v‖ ^ 3 * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h5 : 0 ≤ K * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by positivity
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

variable [IsRiemannianManifold I M]

/-- **Distances in normal coordinates.** For tangent vectors `u`, `v` of norm at most `ρ`, with `ρ`
small, the distance of `exp_p u` and `exp_p v` differs from `‖u - v‖` by at most `C ρ² ‖u - v‖`. -/
theorem exists_abs_dist_riemannianExp_sub_le (p : M) :
    ∃ r > 0, ∃ C > 0, ∀ ρ ≤ r, ∀ u v : TangentSpace I p, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      |dist (riemannianExp I M p u) (riemannianExp I M p v) - ‖u - v‖| ≤
        C * ρ ^ 2 * ‖u - v‖ := by
  obtain ⟨r₁, hr₁, C, hC, hb⟩ := exists_abs_norm_mfderiv_riemannianExp_sq_sub_le (I := I) p
  obtain ⟨r₂, hr₂, hn⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  set r := min (min (r₁ / 6) (r₂ / 6)) (min 1 (1 / (72 * C)))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity))
    (lt_min one_pos (by positivity))
  refine ⟨r, hr, 72 * C, by positivity, fun ρ hρ u v hu hv ↦ ?_⟩
  have hρ1 : 6 * ρ ≤ r₁ := by
    linarith [hρ.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hρ2 : 6 * ρ ≤ r₂ := by
    linarith [hρ.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have hρ3 : ρ ≤ 1 := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : 72 * C * ρ ≤ 1 := by
    have h1 : ρ ≤ 1 / (72 * C) := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  rcases ((norm_nonneg u).trans hu).eq_or_lt with rfl | hρ0
  · rw [norm_le_zero_iff.1 hu, norm_le_zero_iff.1 hv]
    simp
  have hs2 : 72 * C * ρ ^ 2 ≤ 1 := by nlinarith
  set s := 36 * C * ρ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  -- the upper bound
  have h1 : dist (riemannianExp I M p u) (riemannianExp I M p v) ≤ (1 + s) * ‖u - v‖ := by
    have hseg : segment ℝ u v ⊆ closedBall 0 ρ := (convex_closedBall _ _).segment_subset
      (mem_closedBall_zero_iff.2 hu) (mem_closedBall_zero_iff.2 hv)
    have h2 := IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I)
      (f := riemannianExp I M p) (a := u) (b := v) (C := (1 + s) * ‖u - v‖)
      (fun z hz ↦ (contMDiffAt_riemannianExp (hn.subset_expDomain (mem_ball_zero_iff.2 (by
        linarith [mem_closedBall_zero_iff.1 (hseg hz)])))).of_le (by simp)) fun z hz ↦ by
      have h3 := mem_closedBall_zero_iff.1 (hseg hz)
      have h4 := (abs_le.1 (hb z (mem_ball_zero_iff.2 (by linarith)) (v - u))).2
      refine le_of_sq_le_sq ?_ (by positivity)
      have h5 : C * ‖z‖ ^ 2 ≤ s := by
        rw [hs]
        have : ‖z‖ ^ 2 ≤ ρ ^ 2 := by gcongr
        nlinarith
      rw [norm_sub_rev u v]
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖v - u‖),
        mul_nonneg hs0 (sq_nonneg ‖v - u‖), mul_nonneg (sq_nonneg s) (sq_nonneg ‖v - u‖)]
    rw [edist_dist] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  -- the lower bound
  have h6 : ‖u - v‖ ≤ (1 + s) * dist (riemannianExp I M p u) (riemannianExp I M p v) := by
    have hmem {q : M} (hq : q ∈ ball p (3 * (2 * ρ))) :
        ∃ z : TangentSpace I p, ‖z‖ < 6 * ρ ∧ riemannianExp I M p z = q := by
      rw [mem_ball, dist_comm] at hq
      obtain ⟨z, hz, rfl⟩ := hn.mem_image_riemannianExp_ball subset_rfl (hq.trans_le (by linarith))
      rw [hn.dist_riemannianExp_eq_of_mem_ball subset_rfl hz] at hq
      exact ⟨z, by linarith, rfl⟩
    have hz {z : TangentSpace I p} (h : ‖z‖ ≤ ρ) :
        riemannianExp I M p z ∈ ball p (2 * ρ) := by
      rw [mem_ball, dist_comm, hn.dist_riemannianExp_eq_of_mem_ball subset_rfl
        (mem_ball_zero_iff.2 (by linarith))]
      linarith
    have h7 := norm_sub_le_mul_dist_of_norm_mfderiv_le (I := I) (K := ⟨1 + s, by positivity⟩)
      (f := riemannianLog I M p (ball 0 r₂)) (p := p) (r := 2 * ρ) (fun q hq ↦ by
        obtain ⟨z, hz, rfl⟩ := hmem hq
        exact (hn.contMDiffOn_riemannianLog.contMDiffAt (hn.isOpen_image.mem_nhds
          (mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith))))).of_le (by simp))
      (fun q hq w ↦ by
        obtain ⟨z, hz, rfl⟩ := hmem hq
        have h8 : z ∈ ball (0 : TangentSpace I p) r₂ := mem_ball_zero_iff.2 (by linarith)
        set W : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p)
          (riemannianLog I M p (ball 0 r₂)) (riemannianExp I M p z) w
        have h9 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z W = w :=
          DFunLike.congr_fun (hn.mfderiv_riemannianExp_comp_mfderiv_riemannianLog h8) w
        have h10 := (abs_le.1 (hb z (mem_ball_zero_iff.2 (by linarith)) W)).1
        rw [h9] at h10
        have h11 : C * ‖z‖ ^ 2 ≤ s := by
          rw [hs]
          have : ‖z‖ ^ 2 ≤ (6 * ρ) ^ 2 := by gcongr
          nlinarith
        change ‖W‖ ≤ (1 + s) * ‖w‖
        refine le_of_sq_le_sq ?_ (by positivity)
        have h12 : (1 - s) * ‖W‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right h11 (sq_nonneg ‖W‖)]
        have h13 : 1 ≤ (1 + s) ^ 2 * (1 - s) := by nlinarith [mul_nonneg hs0 hs0]
        calc ‖W‖ ^ 2 ≤ (1 + s) ^ 2 * (1 - s) * ‖W‖ ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) h13
          _ ≤ (1 + s) ^ 2 * ‖w‖ ^ 2 := by
              rw [mul_assoc]; gcongr
          _ = _ := by ring)
      (hz hu) (hz hv)
    rwa [hn.riemannianLog_riemannianExp (mem_ball_zero_iff.2 (by linarith)),
      hn.riemannianLog_riemannianExp (mem_ball_zero_iff.2 (by linarith))] at h7
  have h14 : (1 + s) * ‖u - v‖ ≤ 2 * ‖u - v‖ := by gcongr; linarith
  have h15 : 72 * C * ρ ^ 2 * ‖u - v‖ = 2 * s * ‖u - v‖ := by rw [hs]; ring
  rw [h15, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (h1.trans h14) hs0]
  · nlinarith [mul_nonneg hs0 (norm_nonneg (u - v))]

/-- **The distortion of distances by the exponential map is of the third order.** For small tangent
vectors `u`, `v` at `p` the distance of `exp_p u` and `exp_p v` differs from `‖u - v‖` by at most
`C max(‖u‖, ‖v‖)³`. -/
theorem exists_abs_dist_riemannianExp_sub_le_max_cube (p : M) :
    ∃ r > 0, ∃ C > 0, ∀ u v : TangentSpace I p, ‖u‖ ≤ r → ‖v‖ ≤ r →
      |dist (riemannianExp I M p u) (riemannianExp I M p v) - ‖u - v‖| ≤
        C * max ‖u‖ ‖v‖ ^ 3 := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_abs_dist_riemannianExp_sub_le (I := I) p
  refine ⟨r, hr, 2 * C, by positivity, fun u v hu hv ↦ ?_⟩
  refine (h _ (max_le hu hv) u v (le_max_left _ _) (le_max_right _ _)).trans ?_
  have h1 : ‖u - v‖ ≤ 2 * max ‖u‖ ‖v‖ := by
    linarith [norm_sub_le u v, le_max_left ‖u‖ ‖v‖, le_max_right ‖u‖ ‖v‖]
  calc C * max ‖u‖ ‖v‖ ^ 2 * ‖u - v‖ ≤ C * max ‖u‖ ‖v‖ ^ 2 * (2 * max ‖u‖ ‖v‖) := by gcongr
    _ = _ := by ring

end TopComb.FermiCoordinates
