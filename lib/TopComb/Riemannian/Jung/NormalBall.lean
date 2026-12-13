module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Normal balls from unique minimizers and nonsingular exponential maps

Let `M` be a Riemannian manifold whose exponential map at `c` is defined on all of `T_c M`. Suppose
that for `‖v‖ < s`
* the differential `d(exp_c)_v` is injective (no conjugate points), and
* every point at distance `< s` from `c` is reached by a unique *minimizing* vector, that is a
  unique `v` with `exp_c v = x` and `‖v‖ = d(c, x)`.

Then the tangent ball `B(0, s)` is a normal domain at `c` (`TauCeti.Manifold.IsNormalDomain`):
`exp_c` maps it diffeomorphically onto the metric ball `B(c, s)`.

The proof: the map `L` sending a point of `B(c, s)` to its minimizing vector is continuous, since
its graph is closed and its values stay in a compact ball. For `‖v‖ < s`, the parameters
`t ∈ [0, 1]` with `L(exp_c(t v)) = t v` form a closed set containing `0`; it is open to the right
because `exp_c` is injective near `t v` (inverse function theorem), and both `L(exp_c(t' v))` and
`t' v` are near `t v` for `t'` near `t`. Hence `L(exp_c v) = v`, so every vector of `B(0, s)` is
minimizing, and `exp_c` is injective on `B(0, s)` by uniqueness of minimizers.

This is how geodesic convexity of balls (which gives unique minimizers, see
`TopComb.GeodesicallyConvex`) and an upper curvature bound (which excludes conjugate points, see
`TopComb.Jung.injective_mfderiv_riemannianExp`) combine in the proof of Theorem 7.1 of
arXiv:2309.16648.

## Main results

* `TopComb.Jung.isNormalDomain_ball_of_unique`: the normal-ball criterion.
-/

@[expose] public section

open Bundle Set Metric Filter Function
open scoped ContDiff Manifold Topology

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

theorem eq_of_mapClusterPt_of_tendsto {α X : Type*} [TopologicalSpace X] [T2Space X]
    {F : Filter α} {f : α → X} {z w : X} (h : MapClusterPt z F f) (hf : Tendsto f F (𝓝 w)) :
    z = w := by
  by_contra hne
  exact (show ClusterPt z (map f F) from h).neBot.ne
    ((disjoint_nhds_nhds.2 hne).mono_right hf).eq_bot

/-- **The normal-ball criterion.** If `exp_c` is defined everywhere, its differential is injective
on `B(0, s)`, and points at distance `< s` from `c` have unique minimizing vectors, then `B(0, s)`
is a normal domain at `c`. -/
theorem isNormalDomain_ball_of_unique {c : M} {s : ℝ} (hs : 0 < s)
    (hexp : expDomain I M c = univ)
    (huniq : ∀ v w : TangentSpace I c, riemannianExp I M c v = riemannianExp I M c w →
      ‖v‖ = dist c (riemannianExp I M c v) → ‖w‖ = dist c (riemannianExp I M c w) →
      ‖v‖ < s → v = w)
    (hinj : ∀ v : TangentSpace I c, ‖v‖ < s →
      Injective (mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) v)) :
    IsNormalDomain I M c (ball 0 s) := by
  -- local diffeomorphism
  have hloc : ∀ v : TangentSpace I c, ‖v‖ < s →
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I c) I ∞ (riemannianExp I M c) v := fun v hv ↦
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_riemannianExp c)
      (isOpen_expDomain c) (by rw [hexp]; trivial) BoundarylessManifold.isInteriorPoint (by simp)
      (hinj v hv) rfl
  -- the minimizing vector `L x`
  have hex (x : M) := exists_riemannianExp_eq_and_norm_eq_dist hexp x
  let L : M → TangentSpace I c := fun x ↦ (hex x).choose
  have hLexp (x : M) : riemannianExp I M c (L x) = x := (hex x).choose_spec.1
  have hLnorm (x : M) : ‖L x‖ = dist c x := (hex x).choose_spec.2
  have hLuniq {x : M} (hx : dist c x < s) {v : TangentSpace I c} (hv1 : riemannianExp I M c v = x)
      (hv2 : ‖v‖ = dist c x) : L x = v :=
    huniq _ _ ((hLexp x).trans hv1.symm) (by rw [hLexp, hLnorm]) (by rw [hv1, hv2])
      (by rw [hLnorm]; exact hx)
  have hcont : Continuous (riemannianExp I M c) := by
    rw [← continuousOn_univ, ← hexp]; exact continuousOn_riemannianExp c
  -- `L` is continuous on `B(c, s)`
  have hLcont : ContinuousOn L (ball c s) := by
    intro x hx
    rw [mem_ball, dist_comm] at hx
    obtain ⟨s', hs'x, hs's⟩ := exists_between hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (isCompact_closedBall (0 : TangentSpace I c) s').tendsto_nhds_of_unique_mapClusterPt
      ?_ fun y _ hy ↦ ?_
    · filter_upwards [ball_mem_nhds x (sub_pos.2 hs'x)] with x' hx'
      rw [mem_closedBall, dist_zero_right, hLnorm]
      calc dist c x' ≤ dist c x + dist x x' := dist_triangle _ _ _
        _ ≤ s' := by rw [mem_ball, dist_comm] at hx'; linarith
    · -- a cluster point `y` of `L` at `x` is a minimizing vector of `x`
      have h1 : MapClusterPt (riemannianExp I M c y) (𝓝 x) (riemannianExp I M c ∘ L) :=
        hy.tendsto_comp (hcont.tendsto y)
      have h2 : MapClusterPt ‖y‖ (𝓝 x) (norm ∘ L) := hy.tendsto_comp (continuous_norm.tendsto y)
      have hc1 : riemannianExp I M c ∘ L = id := funext hLexp
      have hc2 : (norm ∘ L : M → ℝ) = fun x' ↦ dist c x' := funext hLnorm
      rw [hc1] at h1
      rw [hc2] at h2
      have e1 : riemannianExp I M c y = x := eq_of_mapClusterPt_of_tendsto h1 tendsto_id
      have e2 : ‖y‖ = dist c x :=
        eq_of_mapClusterPt_of_tendsto h2 ((continuous_const.dist continuous_id).tendsto x)
      exact (hLuniq hx e1 e2).symm
  -- every vector of `B(0, s)` is minimizing
  have hmin : ∀ v : TangentSpace I c, ‖v‖ < s → L (riemannianExp I M c v) = v := by
    intro v hv
    have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : riemannianExp I M c (t • v) ∈ ball c s := by
      rw [mem_ball, dist_comm]
      refine (dist_riemannianExp_le c _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    have hcurve : Continuous fun t : ℝ ↦ riemannianExp I M c (t • v) :=
      hcont.comp (continuous_id.smul continuous_const)
    have hfcont : ContinuousOn (fun t : ℝ ↦ L (riemannianExp I M c (t • v)) - t • v)
        (Icc 0 1) :=
      (hLcont.comp hcurve.continuousOn fun t ht ↦ hball t ht).sub
        (continuous_id.smul continuous_const).continuousOn
    let S := {t : ℝ | L (riemannianExp I M c (t • v)) = t • v}
    have hS : IsClosed (S ∩ Icc 0 1) := by
      have : S ∩ Icc 0 1 = Icc 0 1 ∩ (fun t : ℝ ↦ L (riemannianExp I M c (t • v)) - t • v) ⁻¹'
          {0} := by
        ext t; simp [S, sub_eq_zero, and_comm]
      rw [this]
      exact hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h0 : (0 : ℝ) ∈ S := by
      show L (riemannianExp I M c ((0 : ℝ) • v)) = (0 : ℝ) • v
      rw [zero_smul, riemannianExp_zero]
      exact norm_eq_zero.1 (by rw [hLnorm, dist_self])
    have hstep : ∀ t ∈ S ∩ Ico 0 1, S ∈ 𝓝[>] t := by
      rintro t ⟨htS, ht0, ht1⟩
      have htv : ‖t • v‖ < s := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht1.le).trans_lt hv
      have hU := (hloc _ htv).localInverse_eventuallyEq_left
      -- both `t' • v` and `L (exp (t' • v))` tend to `t • v`
      have hlim1 : Tendsto (fun t' : ℝ ↦ t' • v) (𝓝 t) (𝓝 (t • v)) :=
        (continuous_id.smul continuous_const).tendsto t
      have hlim2 : Tendsto (fun t' : ℝ ↦ L (riemannianExp I M c (t' • v))) (𝓝[Icc 0 1] t)
          (𝓝 (t • v)) := by
        have := (hLcont.comp hcurve.continuousOn fun t ht ↦ hball t ht) t ⟨ht0, ht1.le⟩
        rw [ContinuousWithinAt, Function.comp_apply, htS] at this
        exact this
      have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[>] t := Icc_mem_nhdsGT_of_mem ⟨ht0, ht1⟩
      have hle : 𝓝[>] t ≤ 𝓝[Icc 0 1] t := nhdsWithin_le_of_mem hIcc
      filter_upwards [hlim1.mono_left nhdsWithin_le_nhds hU, hlim2.mono_left hle hU, hIcc]
        with t' h1 h2 h3
      show L (riemannianExp I M c (t' • v)) = t' • v
      have e1 := h1
      have e2 := h2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, id] at e1 e2
      rw [hLexp] at e2
      rw [← e2]
      exact e1
    have := hS.Icc_subset_of_forall_mem_nhdsWithin h0 hstep ⟨zero_le_one, le_rfl⟩
    simpa [S] using this
  refine
    { isOpen := isOpen_ball
      zero_mem := mem_ball_self hs
      starConvex := (convex_ball 0 s).starConvex (mem_ball_self hs)
      subset_expDomain := by rw [hexp]; exact subset_univ _
      injOn := fun v hv w hw hvw ↦ ?_
      isLocalDiffeomorphOn := fun v ↦ hloc v (mem_ball_zero_iff.1 v.2) }
  have hn (u : TangentSpace I c) (hu : u ∈ ball (0 : TangentSpace I c) s) :
      ‖u‖ = dist c (riemannianExp I M c u) := by
    rw [← hLnorm, hmin u (mem_ball_zero_iff.1 hu)]
  exact huniq v w hvw (hn v hv) (hn w hw) (mem_ball_zero_iff.1 hv)

end TopComb.Jung
