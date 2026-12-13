module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TopComb.Riemannian.Jung.Euclidean

/-!
# The first variation of the distance and the circumcenter condition

Let `M` be a Riemannian manifold with everywhere defined exponential map at `c`, let `a = exp_c v`
and let `w ∈ T_c M` with `⟪w, v⟫ > 0`. Moving `c` in the direction `w` decreases the distance
to `a` below `‖v‖`:

`d(exp_c(s w), a) < ‖v‖` for all small `s > 0`.

This is the one-sided first variation formula `d(exp_c(s w), a) ≤ ‖v‖ - s ⟪w, v⟫ / ‖v‖ + o(s)`,
proved here elementarily: go from `exp_c(s w)` to `exp_c(s λ v)` (with `λ` large) along the image
of a segment, on which `exp_c` is almost an isometry for small `s`, then along the geodesic
`t ↦ exp_c(t v)` to `a`.

At a circumcenter `c` of a finite set `A`, so that `max_{a ∈ A} d(a, c)` is minimal, this gives
the **circumcenter condition**: the minimizing initial vectors `v` of the geodesics from `c` to the
farthest points of `A` have `0` in their convex hull. Otherwise a vector `w` with `⟪w, v⟫ > 0` for
all of them (`TopComb.Jung.exists_forall_inner_pos_of_zero_notMem_convexHull`) moves `c` closer to
all farthest points at once. This is step 2 of the proof of Theorem 7.1 of arXiv:2309.16648.

## Main results

* `TopComb.Jung.eventually_dist_riemannianExp_smul_lt`: the first variation inequality.
* `TopComb.Jung.zero_mem_convexHull_of_isCircumcenter`: the circumcenter condition.
-/

@[expose] public section

open Bundle Set Metric Filter
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace TopComb.Jung

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Along the geodesic `t ↦ exp_c(t v)`, the distance from `exp_c(t v)` to `exp_c v` is at most
`(1 - t) ‖v‖` for `t ≤ 1`. -/
theorem dist_riemannianExp_smul_le {c : M} (hexp : expDomain I M c = univ)
    (v : TangentSpace I c) {t : ℝ} (ht : t ≤ 1) :
    dist (riemannianExp I M c (t • v)) (riemannianExp I M c v) ≤ (1 - t) * ‖v‖ := by
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace I c) I ∞ (riemannianExp I M c) := by
    rw [← contMDiffOn_univ, ← hexp]; exact contMDiffOn_riemannianExp c
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun τ : ℝ ↦ riemannianExp I M c (τ • v)) :=
    hsmooth.comp (contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const))
  have hint (τ : ℝ) : τ ∈ geodesicInterval I M c v := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp]; trivial
  have hcurve : (fun τ : ℝ ↦ riemannianExp I M c (τ • v)) = maximalGeodesic I M c v :=
    funext fun τ ↦ riemannianExp_smul c v τ
  have hlen : Manifold.pathELength I (fun τ : ℝ ↦ riemannianExp I M c (τ • v)) t 1 =
      ‖v‖ₑ * ENNReal.ofReal (1 - t) := by
    rw [hcurve]; exact pathELength_maximalGeodesic (hint t) (hint 1)
  have h := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I
    (hγ.contMDiffOn.of_le (by simp)) (x := riemannianExp I M c (t • v))
    (y := riemannianExp I M c v) rfl (by simp only [one_smul]) ht
    (by rw [hlen]; exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
  rw [hlen, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 ht), toReal_eNorm] at h
  linarith

/-- **The first variation inequality.** If `⟪w, v⟫ > 0`, then for all small `s > 0` the point
`exp_c(s w)` is closer than `‖v‖` to `exp_c v`. -/
theorem eventually_dist_riemannianExp_smul_lt {c : M} (hexp : expDomain I M c = univ)
    {v w : TangentSpace I c} (hwv : 0 < ⟪w, v⟫_ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M c (s • w)) (riemannianExp I M c v) < ‖v‖ := by
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace I c) I ∞ (riemannianExp I M c) := by
    rw [← contMDiffOn_univ, ← hexp]; exact contMDiffOn_riemannianExp c
  have hv0 : v ≠ 0 := by rintro rfl; simp at hwv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- `z = w - λ v` with `‖z‖ < λ ‖v‖`
  set lam : ℝ := ‖w‖ ^ 2 / ⟪w, v⟫_ℝ + 1
  have hlam : 0 < lam := by positivity
  set z := w - lam • v
  have hz : ‖z‖ < lam * ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = ‖w‖ ^ 2 - 2 * lam * ⟪w, v⟫_ℝ + lam ^ 2 * ‖v‖ ^ 2 := by
      simp only [z]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le]; ring
    have h2 : 2 * lam * ⟪w, v⟫_ℝ = 2 * ‖w‖ ^ 2 + 2 * ⟪w, v⟫_ℝ := by
      simp only [lam]; field_simp
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [h1, mul_pow]; nlinarith [sq_nonneg ‖w‖]
  set q := lam * ‖v‖ - ‖z‖
  have hq : 0 < q := sub_pos.2 hz
  -- `‖d(exp_c)_u z‖ < ‖z‖ + q / 2` near `u = 0`
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hcont : ContinuousAt (fun u ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I c) I
      (riemannianExp I M c) u z‖) 0 :=
    ((contMDiffOn_riemannianExp c).continuousOn_norm_mfderiv (by simp) (isOpen_expDomain c)
      z).continuousAt ((isOpen_expDomain c).mem_nhds (zero_mem_expDomain c))
  have hval : ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) 0 z‖ = ‖z‖ := by
    have h := mfderiv_riemannianExp_apply_zero (I := I) (M := M) c z
    rw [h, riemannianExp_zero]
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (gt_mem_nhds (show ‖mfderiv 𝓘(ℝ, TangentSpace I c) I
      (riemannianExp I M c) 0 z‖ < ‖z‖ + q / 2 by rw [hval]; linarith)))
  set s₀ := min (δ / (‖w‖ + lam * ‖v‖ + 1)) (1 / lam)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  have hs0 : 0 < s := hs.1
  have hsδ : s * (‖w‖ + lam * ‖v‖ + 1) < δ :=
    (lt_div_iff₀ (by positivity)).1 (hs.2.trans_le (min_le_left _ _))
  have hslam : s * lam ≤ 1 := by
    have := hs.2.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hlam] at this
  -- the first leg, from `exp_c(s w)` to `exp_c(s λ v)`
  have hleg1 : dist (riemannianExp I M c (s • w)) (riemannianExp I M c ((s * lam) • v)) ≤
      s * (‖z‖ + q / 2) := by
    rw [← edist_le_ofReal (by positivity)]
    refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (fun u _ ↦ (hsmooth u).of_le (by simp)) fun u hu ↦ ?_
    have hdiff : (s * lam) • v - s • w = -(s • z) := by
      simp only [z, smul_sub, smul_smul]; abel
    have hun : ‖u‖ < δ := by
      obtain ⟨θ₁, θ₂, h₁, h₂, h12, rfl⟩ := hu
      calc ‖θ₁ • s • w + θ₂ • (s * lam) • v‖ ≤ θ₁ * (s * ‖w‖) + θ₂ * (s * lam * ‖v‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
              simp only [norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂,
                Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg (mul_pos hs0 hlam).le] <;> ring_nf
                <;> exact le_rfl
        _ ≤ s * (‖w‖ + lam * ‖v‖ + 1) := by
            have := mul_le_of_le_one_left (by positivity : 0 ≤ s * ‖w‖)
              (show θ₁ ≤ 1 by linarith)
            have := mul_le_of_le_one_left (by positivity : 0 ≤ s * lam * ‖v‖)
              (show θ₂ ≤ 1 by linarith)
            nlinarith
        _ < δ := hsδ
    have hb := hδu (show dist u 0 < δ by rwa [dist_zero_right])
    rw [hdiff]
    let L : TangentSpace I c →L[ℝ] TangentSpace I (riemannianExp I M c u) :=
      mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) u
    change ‖L (-(s • z))‖ ≤ _
    rw [map_neg, map_smul, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left hb.le hs0.le
  have hleg2 := dist_riemannianExp_smul_le hexp v hslam
  calc dist (riemannianExp I M c (s • w)) (riemannianExp I M c v)
      ≤ dist (riemannianExp I M c (s • w)) (riemannianExp I M c ((s * lam) • v)) +
        dist (riemannianExp I M c ((s * lam) • v)) (riemannianExp I M c v) := dist_triangle _ _ _
    _ ≤ s * (‖z‖ + q / 2) + (1 - s * lam) * ‖v‖ := add_le_add hleg1 hleg2
    _ < ‖v‖ := by simp only [q] at *; nlinarith


/-- **The circumcenter condition.** Let `c` be a circumcenter of a finite nonempty set `A` in a
Riemannian manifold whose exponential map at `c` is everywhere defined. Then `0` lies in the convex
hull of the initial vectors `v` of minimizing geodesics from `c` to the farthest points of `A`. -/
theorem zero_mem_convexHull_of_isCircumcenter {A : Set M} (hA : A.Finite) (hne : A.Nonempty)
    {c : M} (hc : IsCircumcenter A c) (hexp : expDomain I M c = univ) :
    (0 : TangentSpace I c) ∈ convexHull ℝ {v : TangentSpace I c |
      riemannianExp I M c v ∈ A ∧ dist (riemannianExp I M c v) c = radiusAt A c ∧
        ‖v‖ = radiusAt A c} := by
  set R := radiusAt A c
  have hcont : Continuous (riemannianExp I M c) := by
    rw [← continuousOn_univ, ← hexp]; exact continuousOn_riemannianExp c
  rcases (radiusAt_nonneg A c).eq_or_lt with hR | hR
  · -- `R = 0`: then `A = {c}` and `0` itself is a minimizing vector
    obtain ⟨a, ha⟩ := hne
    have hac : a = c := dist_le_zero.1 (hR ▸ dist_le_radiusAt hA.isBounded ha c)
    refine subset_convexHull ℝ _ ⟨?_, ?_, ?_⟩ <;> simp [R, riemannianExp_zero, ← hR, hac ▸ ha]
  by_contra h0
  set S := {v : TangentSpace I c |
      riemannianExp I M c v ∈ A ∧ dist (riemannianExp I M c v) c = R ∧ ‖v‖ = R}
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (hA.isClosed.preimage hcont).inter ((isClosed_eq ?_ continuous_const).inter
        (isClosed_eq continuous_norm continuous_const))
      exact hcont.dist continuous_const
    · exact (Metric.isBounded_closedBall (x := (0 : TangentSpace I c)) (r := R)).subset
        fun v hv ↦ by simp [hv.2.2]
  obtain ⟨w, hw⟩ := exists_forall_inner_pos_of_zero_notMem_convexHull hSc h0
  have hev : ∀ a ∈ A, ∀ᶠ s in 𝓝[>] (0 : ℝ), dist a (riemannianExp I M c (s • w)) < R := by
    intro a ha
    rcases (dist_le_radiusAt hA.isBounded ha c).lt_or_eq with hlt | heq
    · have hc' : Continuous fun s : ℝ ↦ dist a (riemannianExp I M c (s • w)) :=
        continuous_const.dist (hcont.comp (continuous_id.smul continuous_const))
      have := hc'.tendsto 0
      simp only [zero_smul, riemannianExp_zero] at this
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds hlt))
    · obtain ⟨v, hva, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp a
      have hvS : v ∈ S := ⟨hva ▸ ha, by rw [hva, heq], by rw [hvn, dist_comm, heq]⟩
      filter_upwards [eventually_dist_riemannianExp_smul_lt hexp (hw v hvS)] with s hs
      rw [dist_comm, ← hva]; exact hs.trans_eq hvS.2.2
  obtain ⟨s, hs⟩ := ((Filter.eventually_all_finite hA).2 hev).exists
  exact (radiusAt_lt hA.isCompact hR hs).not_ge (hc.radiusAt_le _)

end TopComb.Jung
