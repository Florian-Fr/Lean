module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TopComb.RiemannianMetrics.LocalMinimality
import TauCeti.Analysis.Normed.Affine.Isometry.StrictConvex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TopComb.MetricAngles.Curves
import TopComb.MetricAngles.EuclideanCurves
import TopComb.RiemannianMetrics.AnglesOfCurves

/-!
# Distance-preserving maps of Riemannian manifolds are smooth

A map between Riemannian manifolds that preserves the Riemannian distances is smooth and preserves
the scalar products of tangent vectors. None of the two manifolds is assumed to be complete; for a
complete target this is the theorem of Myers and Steenrod in
`TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth`. Shortest radial geodesics are mapped to
shortest radial geodesics, and the metric angles between them are preserved, so the map is linear in
normal coordinates.

## Main results

* `exists_linearIsometry_apply_riemannianExp_of_isometry`: `f (exp_p v) = exp_{f p} (L v)` for a
  linear isometry `L` and all short `v`.
* `contMDiff_of_isometry`, `inner_mfderiv_of_isometry`: smoothness and preservation of the metric.
* `riemannianIsometryOfIsometryEquiv`: the Riemannian isometry of a distance-preserving bijection.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Remark 5.1.5.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open InnerProductGeometry (angle)
open TopComb.LengthSpaces
open scoped ContDiff Manifold Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  {f : M → N}

/-- The angle between the radial geodesics in the directions `v` and `w`. -/
private theorem hasAngle_riemannianExp_smul (p : M) {v w : TangentSpace I p} (hv : v ≠ 0)
    (hw : w ≠ 0) : HasAngle (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t : ℝ ↦ riemannianExp I M p (t • w)) (angle v w) := by
  have h (u : TangentSpace I p) : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have h' (u : TangentSpace I p) : Tendsto (fun t : ℝ ↦ t • u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h u).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact (hasAngle_riemannianExp_comp_iff (zero_smul ℝ v) (zero_smul ℝ w) (h' v) (h' w)).2
    (TopComb.MetricAngles.hasAngle_of_hasDerivWithinAt (by simp) hv hw (h v).hasDerivWithinAt
      (h w).hasDerivWithinAt)

/-- **A distance-preserving map is a linear isometry in normal coordinates.** -/
theorem exists_linearIsometry_apply_riemannianExp_of_isometry (hf : Isometry f) (p : M) :
    ∃ ρ > 0, IsNormalDomain I M p (ball 0 ρ) ∧
      ∃ L : TangentSpace I p →ₗᵢ[ℝ] TangentSpace J (f p),
        ∀ v ∈ ball (0 : TangentSpace I p) ρ,
          f (riemannianExp I M p v) = riemannianExp J N (f p) (L v) := by
  obtain ⟨r₁, hr₁, hn₁⟩ := exists_isNormalDomain_ball (I := J) (M := N) (f p)
  obtain ⟨r₂, hr₂, hn₂⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hρ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hd (v : TangentSpace I p) (hv : ‖v‖ < min r₁ r₂) : dist p (riemannianExp I M p v) = ‖v‖ :=
    hn₂.dist_riemannianExp_eq_of_mem_ball Subset.rfl
      (mem_ball_zero_iff.2 (hv.trans_le (min_le_right _ _)))
  -- the map in normal coordinates
  have hex (v : TangentSpace I p) (hv : ‖v‖ < min r₁ r₂) : ∃ w : TangentSpace J (f p),
      ‖w‖ < r₁ ∧ riemannianExp J N (f p) w = f (riemannianExp I M p v) := by
    obtain ⟨w, hw, hw'⟩ := hn₁.mem_image_riemannianExp_ball (q := f (riemannianExp I M p v))
      Subset.rfl (by rw [hf.dist_eq, hd v hv]; exact hv.trans_le (min_le_left _ _))
    exact ⟨w, mem_ball_zero_iff.1 hw, hw'⟩
  choose! A hA hAexp using hex
  have hnorm (v : TangentSpace I p) (hv : ‖v‖ < min r₁ r₂) : ‖A v‖ = ‖v‖ := by
    rw [← hn₁.dist_riemannianExp_eq_of_mem_ball Subset.rfl (mem_ball_zero_iff.2 (hA v hv)),
      hAexp v hv, hf.dist_eq, hd v hv]
  -- it maps rays to rays
  have hray (v : TangentSpace I p) (hv : ‖v‖ < min r₁ r₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      f (riemannianExp I M p (t • v)) = riemannianExp J N (f p) (t • A v) := by
    have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    have htv' : ‖t • v‖ < min r₁ r₂ :=
      htv ▸ (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    have h1 : dist (riemannianExp I M p (t • v)) (riemannianExp I M p v) ≤ (1 - t) * ‖v‖ := by
      have := dist_riemannianExp_smul_riemannianExp_smul (hd v hv).ge ht
        (right_mem_Icc.2 zero_le_one)
      rw [one_smul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at this
      exact this.le
    rcases eq_or_ne v 0 with rfl | hv0
    · have : A 0 = 0 := norm_eq_zero.1 (by rw [hnorm 0 hv, norm_zero])
      simp [this]
    have h2 := eq_riemannianExp_of_dist_add_dist_le hn₁ (hA v hv)
      (x := f (riemannianExp I M p (t • v))) (by
        rw [hAexp v hv, hf.dist_eq, hf.dist_eq, hd _ htv', hnorm v hv, htv]
        linarith)
    rwa [hf.dist_eq, hd _ htv', hnorm v hv, htv, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hv0)]
      at h2
  -- it preserves the scalar products, since the metric angles are preserved
  have hinner (v : TangentSpace I p) (hv : ‖v‖ < min r₁ r₂) (w : TangentSpace I p)
      (hw : ‖w‖ < min r₁ r₂) : (inner ℝ (A v) (A w) : ℝ) = inner ℝ v w := by
    have h0 {u : TangentSpace I p} (hu : ‖u‖ < min r₁ r₂) : A u = 0 ↔ u = 0 := by
      rw [← norm_eq_zero, hnorm u hu, norm_eq_zero]
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [(h0 hv).2 rfl, inner_zero_left, inner_zero_left]
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [(h0 hw).2 rfl, inner_zero_right, inner_zero_right]
    have h1 := hasAngle_riemannianExp_smul (I := I) p hv0 hw0
    have h2 := hasAngle_riemannianExp_smul (I := J) (f p) (mt (h0 hv).1 hv0) (mt (h0 hw).1 hw0)
    have hev (u : TangentSpace I p) (hu : ‖u‖ < min r₁ r₂) :
        (fun t : ℝ ↦ f (riemannianExp I M p (t • u))) =ᶠ[𝓝[≥] 0]
          fun t : ℝ ↦ riemannianExp J N (f p) (t • A u) := by
      filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht using hray u hu ht
    have h3 : HasAngle (fun t : ℝ ↦ f (riemannianExp I M p (t • v)))
        (fun t : ℝ ↦ f (riemannianExp I M p (t • w))) (angle v w) :=
      (TopComb.MetricAngles.hasAngle_isometry_iff hf).2 h1
    have h4 : angle (A v) (A w) = angle v w := h2.unique
      ((TopComb.MetricAngles.hasAngle_congr ((hev v hv).self_of_nhdsWithin self_mem_Ici)
        ((hev v hv).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
        ((hev w hw).self_of_nhdsWithin self_mem_Ici)
        ((hev w hw).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))).1 h3)
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, h4, hnorm v hv, hnorm w hw,
      InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometry_eqOn_ball (A := A) hρ
    (norm_eq_zero.1 (by rw [hnorm 0 (by simpa using hρ), norm_zero])) fun v hv w hw ↦ by
      rw [mem_ball_zero_iff] at hv hw
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sub_sq_real, norm_sub_sq_real, hinner v hv w hw, hnorm v hv, hnorm w hw]
  exact ⟨min r₁ r₂, hρ, hn₂.ball (ball_subset_ball (min_le_right _ _)) hρ, L,
    fun v hv ↦ by rw [← hL hv, hAexp v (mem_ball_zero_iff.1 hv)]⟩

/-- **A distance-preserving map of Riemannian manifolds is smooth.** The manifolds need not be
complete. -/
theorem contMDiff_of_isometry (hf : Isometry f) : ContMDiff I J ∞ f := by
  intro p
  obtain ⟨ρ, -, hn, L, hL⟩ :=
    exists_linearIsometry_apply_riemannianExp_of_isometry (I := I) (J := J) hf p
  -- Near `p` the map is `exp_{f p} ∘ L ∘ log_p`.
  have heq : f =ᶠ[𝓝 p] riemannianExp J N (f p) ∘ L ∘ riemannianLog I M p (ball 0 ρ) := by
    filter_upwards [hn.image_mem_nhds] with q hq
    obtain ⟨v, hv, rfl⟩ := hq
    simp only [Function.comp_apply, hn.riemannianLog_riemannianExp hv, hL v hv]
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace J (f p)) J ∞ (riemannianExp J N (f p))
      (L (riemannianLog I M p (ball 0 ρ) p)) := by
    rw [hn.riemannianLog_self, map_zero]
    exact contMDiffAt_riemannianExp (zero_mem_expDomain _)
  exact (hexp.comp p (L.toContinuousLinearMap.contMDiff.contMDiffAt.comp p
    (hn.contMDiffOn_riemannianLog.contMDiffAt hn.image_mem_nhds))).congr_of_eventuallyEq heq

omit [IsRiemannianManifold I M] in
/-- The differential of the exponential map at a vector that vanishes is the identity. -/
private theorem mfderiv_riemannianExp_of_eq_zero {p : M} {a : TangentSpace I p} (ha : a = 0)
    (z : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) a z = z := by
  subst ha
  exact mfderiv_riemannianExp_apply_zero p z

/-- **A distance-preserving map of Riemannian manifolds preserves the metric**: its differential
preserves the scalar products of tangent vectors. The manifolds need not be complete. -/
theorem inner_mfderiv_of_isometry (hf : Isometry f) (p : M) (v w : TangentSpace I p) :
    inner ℝ (mfderiv I J f p v) (mfderiv I J f p w) = inner ℝ v w := by
  obtain ⟨ρ, hρ, -, L, hL⟩ :=
    exists_linearIsometry_apply_riemannianExp_of_isometry (I := I) (J := J) hf p
  have hmf (u : TangentSpace I p) : mfderiv I J f p u = L u := by
    have h1 : HasMFDerivAt I J f (riemannianExp I M p 0) (mfderiv I J f (riemannianExp I M p 0)) :=
      ((contMDiff_of_isometry (I := I) (J := J) hf _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((contMDiffAt_riemannianExp (I := I) (M := M)
      (zero_mem_expDomain p)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, TangentSpace J (f p)) J (riemannianExp J N (f p)) (L 0)
        (mfderiv 𝓘(ℝ, TangentSpace J (f p)) J (riemannianExp J N (f p)) (L 0)) := by
      refine ((contMDiffAt_riemannianExp ?_).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [map_zero]
      exact zero_mem_expDomain (f p)
    have hu : mfderiv I J f (riemannianExp I M p 0)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 u) =
        mfderiv 𝓘(ℝ, TangentSpace J (f p)) J (riemannianExp J N (f p)) (L 0) (L u) :=
      congr($(hasMFDerivAt_unique (h1.comp 0 h2)
        ((h3.comp 0 (L.toContinuousLinearMap.hasMFDerivAt (x := 0))).congr_of_eventuallyEq_abuse
          (eventually_of_mem (ball_mem_nhds 0 hρ) hL))) u)
    have hf0 (y : M) (hy : y = p) (z : TangentSpace I p) :
        mfderiv I J f y z = mfderiv I J f p z := by
      subst hy
      rfl
    rwa [mfderiv_riemannianExp_apply_zero, mfderiv_riemannianExp_of_eq_zero (map_zero L),
      hf0 _ (riemannianExp_zero p)] at hu
  rw [hmf, hmf, L.inner_map_map]

variable (I J) in
/-- A distance-preserving bijection of Riemannian manifolds as a Riemannian isometry. The manifolds
need not be complete. -/
@[expose]
def riemannianIsometryOfIsometryEquiv (e : M ≃ᵢ N) : RiemannianIsometry I J M N where
  toEquiv := e.toEquiv
  contMDiff_toFun := contMDiff_of_isometry e.isometry
  contMDiff_invFun := contMDiff_of_isometry e.symm.isometry
  inner_mfderiv' := inner_mfderiv_of_isometry e.isometry

@[simp]
theorem coe_riemannianIsometryOfIsometryEquiv (e : M ≃ᵢ N) :
    ⇑(riemannianIsometryOfIsometryEquiv I J e) = e := rfl

end TopComb.RiemannianMetrics
