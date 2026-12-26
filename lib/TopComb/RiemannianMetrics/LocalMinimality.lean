module

public import TopComb.LengthSpaces.Geodesics
public import TopComb.RiemannianMetrics.InjectivityRadius
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Topology.MetricSpace.Length.Proper

/-!
# Geodesics of a Riemannian manifold are the locally shortest paths

The Riemannian geodesics with unit speed are the curves parametrized by arc length that are locally
shortest paths. A geodesic is the only shortest path as long as it stays inside a normal ball about
its initial point. The manifold is not assumed to be complete.

## Main results

* `isLocalGeodesicOn_Ioo_iff`: a curve on an open interval is a geodesic with unit speed iff it is
  locally a shortest path parametrized by arc length.
* `exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc`: **shortest paths are smooth**, up to the end
  points: a locally shortest path on a closed interval is part of a geodesic on an open interval.
* `eqOn_riemannianExp_of_isShortestOn`, `eq_riemannianExp_of_eVariationOn_le`: **uniqueness**: a
  curve from the centre `p` of a normal ball to `exp_p w` that has length at most `‖w‖` runs along
  the radial geodesic.
* `exists_isOpen_forall_isShortestOn`: every point has a neighbourhood in which any two points are
  joined by exactly one shortest path and every geodesic is a shortest path.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.2.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces
open scoped ContDiff ENNReal Manifold Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {γ σ : ℝ → M} {a b r : ℝ} {p : M}

/-- Near an interior point of its interval a shortest path is a geodesic with unit speed. -/
private theorem exists_isGeodesicCurveOn_nhds {t ε : ℝ} (hε : 0 < ε)
    (h : IsShortestOn γ (ball t ε)) :
    ∃ u : Set ℝ, IsOpen u ∧ t ∈ u ∧ IsGeodesicCurveOn I γ u ∧ ‖curveVelocity I γ t‖ = 1 := by
  have h1 : ∀ s ∈ Icc (-(ε / 2)) (ε / 2), ∀ u ∈ Icc (-(ε / 2)) (ε / 2),
      dist (γ (s + t)) (γ (u + t)) = |s - u| := by
    have hm : ∀ s ∈ Icc (-(ε / 2)) (ε / 2), s + t ∈ ball t ε := fun s hs ↦ by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    intro s hs u hu
    rw [h _ (hm s hs) _ (hm u hu)]
    congr 1; ring
  obtain ⟨v, -, hv⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I)
    (γ := fun s ↦ γ (s + t)) (half_pos hε) h1
  have hn := norm_curveVelocity_eq_one_of_dist_eq_abs (I := I) (γ := fun s ↦ γ (s + t))
    (half_pos hε) h1
  simp only [riemannianExp_smul] at hv
  obtain ⟨u, hu, huo, hu0⟩ := _root_.eventually_nhds_iff.1
    (hv.and (isOpen_geodesicInterval.mem_nhds (zero_mem_geodesicInterval (p := _) (v := v))))
  have h2 : IsGeodesicCurveOn I (fun s ↦ γ (s + t)) u :=
    ((isGeodesicCurveOnFrom_maximalGeodesic _ v).isGeodesicCurveOn.mono huo.uniqueDiffOn
      fun s hs ↦ (hu s hs).2).congr fun s hs ↦ (hu s hs).1
  have huo' : IsOpen ((fun s : ℝ ↦ 1 * s + -t) ⁻¹' u) := huo.preimage (by fun_prop)
  have h3 := h2.comp_affine 1 (-t) huo'.uniqueDiffOn fun s hs ↦ hs
  have h4 : ((fun s ↦ γ (s + t)) ∘ fun s : ℝ ↦ 1 * s + -t) = γ :=
    funext fun s ↦ congrArg γ (by ring)
  rw [h4] at h3
  refine ⟨_, huo', by simpa using hu0, h3, ?_⟩
  rw [curveVelocity_comp_add_right] at hn
  rw [zero_add] at hn
  exact hn

omit [IsRiemannianManifold I M] [I.Boundaryless] in
/-- Being a geodesic on an open set is a local property. -/
theorem isGeodesicCurveOn_of_forall_exists {s : Set ℝ} (hs : IsOpen s)
    (h : ∀ t ∈ s, ∃ u : Set ℝ, IsOpen u ∧ t ∈ u ∧ IsGeodesicCurveOn I γ u) :
    IsGeodesicCurveOn I γ s := by
  refine (isGeodesicCurveOn_iff_of_isOpen hs).2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
  obtain ⟨u, hu, htu, hγ⟩ := h t ht
  · exact (hγ.contMDiffOn.contMDiffAt (hu.mem_nhds htu)).contMDiffWithinAt
  · exact ((isGeodesicCurveOn_iff_of_isOpen hu).1 hγ).2 t htu

private theorem exists_nhds_of_isLocalGeodesicOn (h : IsLocalGeodesicOn γ (Ioo a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    ∃ u : Set ℝ, IsOpen u ∧ t ∈ u ∧ IsGeodesicCurveOn I γ u ∧ ‖curveVelocity I γ t‖ = 1 := by
  obtain ⟨ε, hε, h1⟩ := h t ht
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_Ioo.mem_nhds ht) (ball_mem_nhds t hε))
  exact exists_isGeodesicCurveOn_nhds hδ (h1.mono h2)

variable (I) in
/-- **Geodesics of a Riemannian manifold are the locally shortest paths**: a curve on an open
interval satisfies the equation of geodesics and has unit speed if and only if every parameter has
a neighbourhood on which the curve is a shortest path parametrized by arc length. -/
theorem isLocalGeodesicOn_Ioo_iff : IsLocalGeodesicOn γ (Ioo a b) ↔
    IsGeodesicCurveOn I γ (Ioo a b) ∧ ∀ t ∈ Ioo a b, ‖curveVelocity I γ t‖ = 1 := by
  refine ⟨fun h ↦ ⟨isGeodesicCurveOn_of_forall_exists isOpen_Ioo fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun h t ht ↦ ?_⟩
  · obtain ⟨u, h1, h2, h3, -⟩ := exists_nhds_of_isLocalGeodesicOn (I := I) h ht
    exact ⟨u, h1, h2, h3⟩
  · obtain ⟨-, -, -, -, h1⟩ := exists_nhds_of_isLocalGeodesicOn (I := I) h ht
    exact h1
  · obtain ⟨r, hr, W, hW, h1⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) (γ t)
    have hc : ContinuousAt γ t := h.1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (hc hW)
    refine ⟨min ε (r / 2), by positivity, fun s hs u hu ↦ ?_⟩
    have h3 := mem_ball.1 hs.2
    have h4 := mem_ball.1 hu.2
    have h5 := dist_triangle_right u s t
    have h6 : dist u s < r := by
      linarith [h3.trans_le (min_le_right _ _), h4.trans_le (min_le_right _ _)]
    rw [dist_eq_of_isGeodesicCurveOn h.1 hs.1 hu.1
      (h1 _ (h2 (mem_ball.2 (h3.trans_le (min_le_left _ _))))).1, h.2 s hs.1, mul_one, abs_sub_comm]
    rwa [h.2 s hs.1, mul_one, ← Real.dist_eq]

variable (I) in
/-- **Shortest paths are smooth.** A curve on a closed interval that is locally a shortest path
parametrized by arc length is the restriction of a geodesic with unit speed on a larger open
interval. In particular it is smooth up to the end points. -/
theorem exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc (hab : a < b)
    (h : IsLocalGeodesicOn γ (Icc a b)) : ∃ c < a, ∃ d > b, ∃ δ : ℝ → M,
      IsGeodesicCurveOn I δ (Ioo c d) ∧ EqOn δ γ (Icc a b) ∧
        ∀ t ∈ Ioo c d, ‖curveVelocity I δ t‖ = 1 := by
  obtain ⟨h1, h2⟩ := (isLocalGeodesicOn_Ioo_iff I).1 (h.mono Ioo_subset_Icc_self)
  obtain ⟨c, hc, d, hd, δ, h3, h4⟩ :=
    h1.exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab h.continuousOn
  refine ⟨c, hc, d, hd, δ, h3, h4, fun t ht ↦ ?_⟩
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hm' : (a + b) / 2 ∈ Ioo c d := ⟨hc.trans hm.1, hm.2.trans hd⟩
  have h5 := h3.norm_curveVelocityWithin_eq isPreconnected_Ioo ht hm'
  rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
    curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hm')] at h5
  have h6 : δ =ᶠ[𝓝 ((a + b) / 2)] γ :=
    mem_of_superset (isOpen_Ioo.mem_nhds hm) fun s hs ↦ h4 (Ioo_subset_Icc_self hs)
  rw [h5, h6.norm_curveVelocity_eq (I := I), h2 _ hm]

/-- A geodesic with unit speed on a closed interval is locally a shortest path. -/
theorem isLocalGeodesicOn_Icc (h : IsGeodesicCurveOn I γ (Icc a b))
    (h1 : ∀ t ∈ Icc a b, ‖curveVelocityWithin I γ (Icc a b) t‖ = 1) :
    IsLocalGeodesicOn γ (Icc a b) := by
  rcases lt_or_ge a b with hab | hab
  · obtain ⟨c, hc, d, hd, δ, h2, h3⟩ := (h.mono (uniqueDiffOn_Ioo a b)
      Ioo_subset_Icc_self).exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab h.continuousOn
    have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hsub : Icc a b ⊆ Ioo c d := fun t ht ↦ ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩
    have h4 : ‖curveVelocityWithin I δ (Ioo c d) ((a + b) / 2)‖ = 1 := by
      have hm' : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have h6 : δ =ᶠ[𝓝 ((a + b) / 2)] γ :=
        mem_of_superset (isOpen_Ioo.mem_nhds hm') fun s hs ↦ h3 (Ioo_subset_Icc_self hs)
      have h7 := h1 _ hm
      rw [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hm'.1 hm'.2)] at h7
      rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (hsub hm)),
        h6.norm_curveVelocity_eq (I := I), h7]
    have h5 : IsLocalGeodesicOn δ (Ioo c d) := (isLocalGeodesicOn_Ioo_iff I).2 ⟨h2, fun t ht ↦ by
      rw [← curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
        h2.norm_curveVelocityWithin_eq isPreconnected_Ioo ht (hsub hm), h4]⟩
    intro t ht
    obtain ⟨ε, hε, h6⟩ := h5.mono hsub t ht
    refine ⟨ε, hε, fun u hu v hv ↦ ?_⟩
    rw [← h3 hu.1, ← h3 hv.1]
    exact h6 u hu v hv
  · refine IsShortestOn.isLocalGeodesicOn fun u hu v hv ↦ ?_
    have : u = v := le_antisymm (hu.2.trans (hab.trans hv.1)) (hv.2.trans (hab.trans hu.1))
    rw [this, dist_self, sub_self, abs_zero]

/-- **Uniqueness of the shortest path in a normal ball**: a shortest path parametrized by arc length
from the centre `p` of a normal ball to a point `exp_p w` of the ball is the radial geodesic. -/
theorem eqOn_riemannianExp_of_isShortestOn (h : IsNormalDomain I M p (ball 0 r))
    {w : TangentSpace I p} (hw : ‖w‖ < r) (hσ : IsShortestOn σ (Icc 0 ‖w‖)) (h0 : σ 0 = p)
    (h1 : σ ‖w‖ = riemannianExp I M p w) {t : ℝ} (ht : t ∈ Icc 0 ‖w‖) :
    σ t = riemannianExp I M p ((t / ‖w‖) • w) := by
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw0
  · rw [← hw0, Icc_self, mem_singleton_iff] at ht
    rw [ht, h0, zero_div, zero_smul, riemannianExp_zero]
  obtain ⟨c, hc, d, hd, δ, hδ, hδσ, hn⟩ :=
    exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc I hw0 hσ.isLocalGeodesicOn
  have hp : δ 0 = p := (hδσ ⟨le_rfl, hw0.le⟩).trans h0
  subst hp
  have h0' : (0 : ℝ) ∈ Ioo c d := ⟨hc, hw0.trans hd⟩
  have key : ∀ s ∈ Icc 0 ‖w‖, riemannianExp I M (δ 0) (s • curveVelocity I δ 0) = σ s :=
    fun s hs ↦ by
      rw [← hδσ hs, ← riemannianExp_sub_smul_curveVelocity hδ h0'
        ⟨hc.trans_le hs.1, hs.2.trans_lt hd⟩, sub_zero]
  have h2 : ‖w‖ • curveVelocity I δ 0 = w := by
    refine h.injOn ?_ (mem_ball_zero_iff.2 hw) ((key _ ⟨hw0.le, le_rfl⟩).trans h1)
    rw [mem_ball_zero_iff, norm_smul, hn 0 h0', norm_norm, mul_one]
    exact hw
  rw [← key t ht]
  conv_rhs => rw [← h2, smul_smul, norm_smul, hn 0 h0', norm_norm, mul_one, div_mul_cancel₀ _ hw0.ne']

/-- A point between the centre `p` of a normal ball and a point `exp_p w` of the ball lies on the
radial geodesic. The manifold need not be complete. -/
theorem eq_riemannianExp_of_dist_add_dist_le (h : IsNormalDomain I M p (ball 0 r))
    {w : TangentSpace I p} (hw : ‖w‖ < r) {x : M}
    (hx : dist p x + dist x (riemannianExp I M p w) ≤ ‖w‖) :
    x = riemannianExp I M p ((dist p x / ‖w‖) • w) := by
  have hd : dist p (riemannianExp I M p w) = ‖w‖ :=
    h.dist_riemannianExp_eq_of_mem_ball Subset.rfl (mem_ball_zero_iff.2 hw)
  have hx' : dist p x + dist x (riemannianExp I M p w) = dist p (riemannianExp I M p w) :=
    le_antisymm (hx.trans hd.ge) (dist_triangle _ _ _)
  have : IsLengthSpace M := isLengthSpace I
  have hxr : dist p x < r := by linarith [dist_nonneg (x := x) (y := riemannianExp I M p w)]
  obtain ⟨R, hR1, hR2⟩ := exists_between hw
  -- Balls inside the normal ball are compact, so there are shortest paths from `p` to `x` and from
  -- `x` to `exp_p w`.
  have hcpt : IsCompact (closedBall p R) := h.isCompact_closedBall (closedBall_subset_ball hR2)
  obtain ⟨γ₁, hγ₁⟩ := exists_isGeodesicSegment_of_isCompact_closedBall hcpt
    (y := x) (by linarith [dist_nonneg (x := x) (y := riemannianExp I M p w)])
  obtain ⟨γ₂, hγ₂⟩ := exists_isGeodesicSegment_of_isCompact_closedBall (x := x)
    (y := riemannianExp I M p w) (R := R - dist p x)
    (hcpt.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall' (by rw [dist_comm x]; linarith))) (by linarith)
  obtain ⟨τ, hτ, s, hs, rfl⟩ := exists_isGeodesicSegment_through hγ₁ hγ₂ hx'
  have h1 := hτ.isShortestOn
  rw [hd] at h1
  rcases (norm_nonneg w).eq_or_lt with hw0 | hw0
  · have h2 : dist p (τ s) = 0 := le_antisymm
      (by linarith [dist_nonneg (x := τ s) (y := riemannianExp I M p w)]) dist_nonneg
    rw [h2, zero_div, zero_smul, riemannianExp_zero, dist_eq_zero.1 h2]
  have h3 := eqOn_riemannianExp_of_isShortestOn h hw h1 (by simp [hτ.source])
    (by simp only [div_self hw0.ne', hτ.target]) (t := s * ‖w‖)
    ⟨mul_nonneg hs.1 hw0.le, mul_le_of_le_one_left hw0.le hs.2⟩
  simp only [mul_div_cancel_right₀ _ hw0.ne'] at h3
  rw [hτ.dist_source_apply hs, hd, mul_div_cancel_right₀ _ hw0.ne']
  exact h3

private theorem dist_add_dist_le_of_eVariationOn_le {q : M} {L : ℝ}
    (hL : 0 ≤ L) (h : eVariationOn σ (Icc a b) ≤ ENNReal.ofReal L) (h1 : σ b = q)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    dist (σ a) (σ s) + dist (σ s) (σ t) + dist (σ t) q ≤ L := by
  have e1 := eVariationOn.Icc_add_Icc σ (s := univ) hs (hst.trans ht) (mem_univ _)
  have e2 := eVariationOn.Icc_add_Icc σ (s := univ) hst ht (mem_univ _)
  simp only [univ_inter] at e1 e2
  rw [← ENNReal.ofReal_le_ofReal_iff hL, ENNReal.ofReal_add (by positivity) dist_nonneg,
    ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist, ← edist_dist, add_assoc]
  refine le_trans ?_ (e1.trans_le h)
  rw [← e2, ← h1]
  exact add_le_add (eVariationOn.edist_le _ (left_mem_Icc.2 hs) (right_mem_Icc.2 hs))
    (add_le_add (eVariationOn.edist_le _ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst))
      (eVariationOn.edist_le _ (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)))

/-- **The radial geodesic is the only shortest curve in a normal ball**: a curve from the centre `p`
of a normal ball to a point `exp_p w` of the ball that has length at most `‖w‖` runs monotonically
along the radial geodesic. No regularity of the curve is assumed. -/
theorem eq_riemannianExp_of_eVariationOn_le (h : IsNormalDomain I M p (ball 0 r))
    {w : TangentSpace I p} (hw : ‖w‖ < r) (h0 : σ a = p) (h1 : σ b = riemannianExp I M p w)
    (hσ : eVariationOn σ (Icc a b) ≤ ENNReal.ofReal ‖w‖) :
    (∀ t ∈ Icc a b, σ t = riemannianExp I M p ((dist p (σ t) / ‖w‖) • w)) ∧
      MonotoneOn (fun t ↦ dist p (σ t)) (Icc a b) := by
  subst h0
  refine ⟨fun t ht ↦ eq_riemannianExp_of_dist_add_dist_le h hw ?_, fun s hs t ht hst ↦ ?_⟩
  · simpa only [dist_self, add_zero] using
      dist_add_dist_le_of_eVariationOn_le (norm_nonneg w) hσ h1 ht.1 le_rfl ht.2
  · have e1 := dist_add_dist_le_of_eVariationOn_le (norm_nonneg w) hσ h1 hs.1 hst ht.2
    have e2 := dist_triangle (σ a) (σ t) (riemannianExp I M (σ a) w)
    rw [h.dist_riemannianExp_eq_of_mem_ball Subset.rfl (mem_ball_zero_iff.2 hw)] at e2
    change dist (σ a) (σ s) ≤ dist (σ a) (σ t)
    linarith [dist_nonneg (x := σ s) (y := σ t)]

variable (I) in
include I in
/-- **Every point has a neighbourhood in which any two points are joined by exactly one shortest
path, and in which every geodesic is a shortest path.** The first part: for two points `x`, `y` of
the neighbourhood there is a shortest path from `x` to `y` parametrized by arc length, and any two
of them agree. The second part: a geodesic with unit speed on a closed interval whose image is in
the neighbourhood is a shortest path between any two of its points. -/
theorem exists_isOpen_forall_isShortestOn (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ∃ γ : ℝ → M, IsShortestOn γ (Icc 0 (dist x y)) ∧ γ 0 = x ∧
      γ (dist x y) = y ∧ ∀ σ : ℝ → M, IsShortestOn σ (Icc 0 (dist x y)) → σ 0 = x →
        σ (dist x y) = y → EqOn σ γ (Icc 0 (dist x y))) ∧
    ∀ (γ : ℝ → M) (a b : ℝ), IsLocalGeodesicOn γ (Icc a b) → MapsTo γ (Icc a b) U →
      IsShortestOn γ (Icc a b) := by
  obtain ⟨r, hr, W, hW, h1⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) p
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 hW
  set ρ := min ε (r / 4)
  have hρ : 0 < ρ := by positivity
  have hρr : 2 * ρ < r := by linarith [min_le_right ε (r / 4)]
  have hN : ∀ x ∈ ball p ρ, IsNormalDomain I M x (ball 0 r) := fun x hx ↦
    (h1 x (h2 (ball_subset_ball (min_le_left _ _) hx))).1
  have hdiam : ∀ x ∈ ball p ρ, ∀ y ∈ ball p ρ, dist x y < 2 * ρ := fun x hx y hy ↦ by
    linarith [dist_triangle_right x y p, mem_ball.1 hx, mem_ball.1 hy]
  refine ⟨ball p ρ, isOpen_ball, mem_ball_self hρ, fun x hx y hy ↦ ?_, fun γ a b hγ hU ↦ ?_⟩
  · have hy' : y ∈ riemannianExp I M x '' ball 0 r := by
      rw [(hN x hx).image_riemannianExp_ball_eq_ball Subset.rfl, mem_ball, dist_comm]
      exact (hdiam x hx y hy).trans hρr
    obtain ⟨w, hw, rfl⟩ := hy'
    have hd := (hN x hx).dist_riemannianExp_eq_of_mem_ball Subset.rfl hw
    rw [hd]
    have key : IsShortestOn (fun t ↦ maximalGeodesic I M x w (t / ‖w‖)) (Icc 0 ‖w‖) := by
      have := (isGeodesicSegment_maximalGeodesic hd.ge).isShortestOn
      rwa [hd] at this
    have key' (t : ℝ) (σ : ℝ → M) (hσ : IsShortestOn σ (Icc 0 ‖w‖)) (h3 : σ 0 = x)
        (h4 : σ ‖w‖ = riemannianExp I M x w) (ht : t ∈ Icc 0 ‖w‖) :
        σ t = maximalGeodesic I M x w (t / ‖w‖) := by
      rw [← riemannianExp_smul]
      exact eqOn_riemannianExp_of_isShortestOn (hN x hx) (mem_ball_zero_iff.1 hw) hσ h3 h4 ht
    refine ⟨_, key, by simp, ?_, fun σ hσ h3 h4 t ht ↦ key' t σ hσ h3 h4 ht⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [div_self (norm_ne_zero_iff.2 hw0), riemannianExp_def]
  · rcases lt_or_ge a b with hab | hab
    swap
    · intro u hu v hv
      have : u = v := le_antisymm (hu.2.trans (hab.trans hv.1)) (hv.2.trans (hab.trans hu.1))
      rw [this, dist_self, sub_self, abs_zero]
    obtain ⟨c, hc, d, hd, δ, hδ, hδγ, hn⟩ :=
      exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc I hab hγ
    have hsub : ∀ t ∈ Icc a b, t ∈ Ioo c d := fun t ht ↦ ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩
    have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| < r → dist (γ s) (γ t) = |s - t| :=
      fun s hs t ht hst ↦ by
        have hn' := hn s (hsub s hs)
        have := dist_eq_of_isGeodesicCurveOn hδ (hsub s hs) (hsub t ht)
          (hN _ (hδγ hs ▸ hU hs)) (by rwa [hn', mul_one])
        rwa [hn', mul_one, hδγ hs, hδγ ht, abs_sub_comm] at this
    -- A geodesic that stays in the neighbourhood is short.
    have hlen : b - a < 2 * ρ := by
      by_contra! hle
      have h3 : a + 2 * ρ ∈ Icc a b := ⟨by linarith, by linarith⟩
      have h4 : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have h5 : |a + 2 * ρ - a| = 2 * ρ := by rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      have h6 := key a h4 _ h3 (h5.trans_lt hρr)
      rw [abs_sub_comm, h5] at h6
      exact (hdiam _ (hU h4) _ (hU h3)).ne h6
    intro s hs t ht
    refine key s hs t ht ((abs_sub_lt_iff.2 ⟨?_, ?_⟩).trans hρr) <;>
      linarith [hs.1, hs.2, ht.1, ht.2]

end TopComb.RiemannianMetrics
