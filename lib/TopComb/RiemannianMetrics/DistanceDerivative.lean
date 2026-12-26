module

public import TopComb.RiemannianMetrics.LocalMinimality
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TopComb.RiemannianMetrics.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic

/-!
# The derivative of the distance from a point

Inside a normal ball about `p` the distance from `p` is differentiable away from `p`, and its
gradient at `x` is the velocity `T` at `x` of the shortest path from `p` to `x`. Hence the distance
from `p` to a point that moves with velocity `V` changes at the rate `⟪V, T⟫`: the first variation
formula for the shortest paths from `p` to the moving point.

## Main results

* `hasMFDerivAt_dist_riemannianExp`, `hasMFDerivAt_dist_of_isGeodesicCurveOn`: the gradient of the
  distance.
* `hasDerivAt_dist_comp`: the derivative of the distance to a moving point.
* `inner_curveVelocity_eq_zero_of_isLocalMin`: a shortest path from `p` to a point of a curve that is
  closest to `p` is orthogonal to the curve.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.3.2.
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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
private theorem hasMFDerivAt_norm_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : M → V} {x : M} {f' : TangentSpace I x →L[ℝ] V} (hf : HasMFDerivAt I 𝓘(ℝ, V) f x f')
    (h0 : f x ≠ 0) : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x ↦ ‖f x‖) x
      ((‖f x‖⁻¹ • innerSL ℝ (f x)).comp f') := by
  have h2 : HasFDerivAt (fun v : V ↦ ‖v‖) (‖f x‖⁻¹ • innerSL ℝ (f x)) (f x) := by
    have h3 := (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h3
    refine h3.congr_fderiv ?_
    ext v
    simp
    field_simp
  exact h2.hasMFDerivAt.comp x hf

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
private theorem hasMFDerivAt_innerSL_congr {f : M → ℝ} {x y : M} (h : x = y) {T : TangentSpace I x}
    {T' : TangentSpace I y} (hT : (T : E) = T') (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f x (innerSL ℝ T)) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) f y (innerSL ℝ T') := by
  subst h
  have hT : T = T' := hT
  rwa [← hT]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
private theorem hasDerivAt_comp_innerSL {f : M → ℝ} {x : M} {t : ℝ} {T V : TangentSpace I x}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t) (hσt : σ t = x) (hV : (curveVelocity I σ t : E) = V)
    (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f x (innerSL ℝ T)) :
    HasDerivAt (fun s ↦ f (σ s)) (inner ℝ V T) t := by
  subst hσt
  have hV : curveVelocity I σ t = V := hV
  have h2 := hasDerivAt_comp_curve hf.mdifferentiableAt (hasMFDerivAt_curveVelocity hσ)
  refine HasDerivAt.congr_deriv (f := fun s ↦ f (σ s)) h2 ?_
  rw [mvfderiv_apply_eq_mfderiv_apply, hf.mfderiv, hV, real_inner_comm]
  rfl

/-- **The derivative of the distance from the centre of a normal ball** at the point `exp_p w`. -/
theorem hasMFDerivAt_dist_riemannianExp (h : IsNormalDomain I M p (ball 0 r))
    {w : TangentSpace I p} (hw : ‖w‖ < r) (h0 : w ≠ 0) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x ↦ dist p x) (riemannianExp I M p w)
      (innerSL ℝ
        (‖w‖⁻¹ • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w w)) := by
  have hwb : w ∈ ball (0 : TangentSpace I p) r := mem_ball_zero_iff.2 hw
  have hq : riemannianExp I M p w ∈ riemannianExp I M p '' ball 0 r := mem_image_of_mem _ hwb
  have hlog : riemannianLog I M p (ball 0 r) (riemannianExp I M p w) = w :=
    h.riemannianLog_riemannianExp hwb
  have h1 := (h.mdifferentiableAt_riemannianLog hq).hasMFDerivAt
  have h4 := hasMFDerivAt_norm_comp h1 (by rwa [hlog])
  have h5 : (fun x ↦ dist p x) =ᶠ[𝓝 (riemannianExp I M p w)]
      fun x ↦ ‖riemannianLog I M p (ball 0 r) x‖ := by
    have : ball p r ∈ 𝓝 (riemannianExp I M p w) := isOpen_ball.mem_nhds (by
      rw [← h.image_riemannianExp_ball_eq_ball subset_rfl]; exact hq)
    filter_upwards [this] with x hx
    exact h.dist_eq_norm_riemannianLog_of_mem_ball subset_rfl hx
  refine (h4.congr_of_eventuallyEq h5).congr_mfderiv ?_
  rw [hlog]
  ext V
  set L := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 r))
    (riemannianExp I M p w)
  have h6 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w (L V) = V :=
    DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hwb) V
  have h7 := inner_mfderiv_riemannianExp_radial (I := I) (M := M) (p := p) (v := w)
    (w := (L V : TangentSpace I p)) (h.subset_expDomain hwb)
  rw [h6] at h7
  change ‖w‖⁻¹ * inner ℝ w (L V) = inner ℝ (‖w‖⁻¹ • _) V
  rw [real_inner_smul_left, h7]

/-- **The gradient of the distance from a point** is the velocity of the shortest path. The curve
`γ` is a geodesic with unit speed, and its length from `γ a` to `γ b` is less than the injectivity
radius at `γ a`. -/
theorem hasMFDerivAt_dist_of_isGeodesicCurveOn {c d : ℝ} (hγ : IsGeodesicCurveOn I γ (Ioo c d))
    (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d) (hab : a < b) (h1 : ‖curveVelocity I γ a‖ = 1)
    (hr : ENNReal.ofReal (b - a) < injectivityRadius I M (γ a)) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x ↦ dist (γ a) x) (γ b) (innerSL ℝ (curveVelocity I γ b)) := by
  obtain ⟨r, hN, hbr⟩ := lt_injectivityRadius_iff.1 hr
  have hab' : 0 < b - a := sub_pos.2 hab
  have hbr : b - a < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hab'.le).1 hbr
  set v := curveVelocity I γ a with hv
  have hw : ‖(b - a) • v‖ = b - a := by
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg hab'.le]
  have hw0 : (b - a) • v ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact hab'.ne')
  have hexp : riemannianExp I M (γ a) ((b - a) • v) = γ b :=
    riemannianExp_sub_smul_curveVelocity hγ ha hb
  refine hasMFDerivAt_innerSL_congr hexp ?_
    (hasMFDerivAt_dist_riemannianExp hN (by rwa [hw]) hw0)
  have h2 : curveVelocity I (riemannianExp I M (γ a) ∘ fun u : ℝ ↦ (u - a) • v) b =
      mfderiv 𝓘(ℝ, TangentSpace I (γ a)) I (riemannianExp I M (γ a)) ((b - a) • v) v :=
    curveVelocity_riemannianExp_comp (by simpa using ((hasDerivAt_id b).sub_const a).smul_const v)
      (hN.subset_expDomain (mem_ball_zero_iff.2 (by rwa [hw])))
  have h3 : γ =ᶠ[𝓝 b] riemannianExp I M (γ a) ∘ fun u : ℝ ↦ (u - a) • v := by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with u hu
    exact (riemannianExp_sub_smul_curveVelocity hγ ha hu).symm
  refine Eq.trans ?_ (h3.curveVelocity_eq.trans h2).symm
  rw [hw]
  have h4 := map_smul (mfderiv 𝓘(ℝ, TangentSpace I (γ a)) I (riemannianExp I M (γ a))
    ((b - a) • v)) (b - a)⁻¹ ((b - a) • v)
  refine h4.symm.trans ?_
  have h5 : (b - a)⁻¹ • ((b - a) • v) = v := inv_smul_smul₀ hab'.ne' v
  exact congrArg _ h5

/-- **The derivative of the distance to a moving point.** The point `σ s` has the velocity `V` at
the time `t`, when it is at `γ b`; the curve `γ` is a geodesic with unit speed whose length from
`γ a` to `γ b` is less than the injectivity radius at `γ a`. -/
theorem hasDerivAt_dist_comp {c d t : ℝ} (hγ : IsGeodesicCurveOn I γ (Ioo c d))
    (ha : a ∈ Ioo c d) (hb : b ∈ Ioo c d) (hab : a < b) (h1 : ‖curveVelocity I γ a‖ = 1)
    (hr : ENNReal.ofReal (b - a) < injectivityRadius I M (γ a))
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t) (hσt : σ t = γ b) {V : TangentSpace I (γ b)}
    (hV : (curveVelocity I σ t : E) = V) :
    HasDerivAt (fun s ↦ dist (γ a) (σ s)) (inner ℝ V (curveVelocity I γ b)) t :=
  hasDerivAt_comp_innerSL hσ hσt hV (hasMFDerivAt_dist_of_isGeodesicCurveOn hγ ha hb hab h1 hr)

/-- **A shortest path to the closest point of a curve is orthogonal to the curve.** The curve `γ` is
a shortest path parametrized by arc length, and `γ b = σ t` is a point of `σ` that is locally
closest to `γ a`. The manifold is not assumed to be complete, and the length of `γ` is
arbitrary. -/
theorem inner_curveVelocity_eq_zero_of_isLocalMin {t : ℝ} (hγ : IsShortestOn γ (Icc a b))
    (hab : a < b) (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t) (hσt : σ t = γ b)
    {V : TangentSpace I (γ b)} (hV : (curveVelocity I σ t : E) = V)
    (hmin : IsLocalMin (fun s ↦ dist (γ a) (σ s)) t) :
    inner ℝ V (curveVelocityWithin I γ (Icc a b) b) = (0 : ℝ) := by
  obtain ⟨c, hc, d, hd, δ, hδ, hδγ, hn⟩ :=
    exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc I hab hγ.isLocalGeodesicOn
  have hbm : b ∈ Ioo c d := ⟨hc.trans hab, hd⟩
  have hδc : ContinuousAt δ b :=
    (hδ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hbm)).continuousAt
  obtain ⟨r, hr, U, hU, hbU, hrU⟩ :=
    exists_pos_forall_le_injectivityRadius (I := I) (isCompact_singleton (x := δ b))
  -- a parameter `a' < b` close to `b`
  obtain ⟨a', ⟨ha', ha'b⟩, ha'U, ha'r⟩ : ∃ a' ∈ Ioo a b, δ a' ∈ U ∧ b - a' < r := by
    have h1 : ∀ᶠ s in 𝓝[<] b, δ s ∈ U :=
      (hδc.tendsto.eventually (hU.mem_nhds (hbU rfl))).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[<] b, b - r < s :=
      (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h3, h4, h5⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hab)).and
      (h1.and h2)).exists
    exact ⟨s, h3, h4, by linarith⟩
  have ha'm : a' ∈ Ioo c d := ⟨hc.trans ha', ha'b.trans hd⟩
  have ea : δ a = γ a := hδγ ⟨le_rfl, hab.le⟩
  have eb : δ b = γ b := hδγ ⟨hab.le, le_rfl⟩
  have ea' : δ a' = γ a' := hδγ ⟨ha'.le, ha'b.le⟩
  have hvel : (curveVelocityWithin I γ (Icc a b) b : E) = curveVelocity I δ b := by
    have hu : UniqueDiffWithinAt ℝ (Icc a b) b := uniqueDiffOn_Icc hab b ⟨hab.le, le_rfl⟩
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_subset (subset_univ (Icc a b)) hu
      ((hδ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hbm)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt, curveVelocityWithin_apply, curveVelocityWithin_apply]
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1)
      (mfderivWithin_congr (fun x hx ↦ (hδγ hx).symm) eb.symm)
  have key := hasDerivAt_dist_comp (V := (V : TangentSpace I (δ b))) hδ ha'm hbm ha'b (hn a' ha'm)
    (((ENNReal.ofReal_lt_ofReal_iff hr).2 ha'r).trans_le (hrU _ ha'U)) hσ (hσt.trans eb.symm) hV
  have hmin' : IsLocalMin (fun s ↦ dist (δ a') (σ s)) t := by
    filter_upwards [hmin] with s hs
    have d1 : dist (γ a) (γ a') = a' - a := by
      rw [hγ _ ⟨le_rfl, hab.le⟩ _ ⟨ha'.le, ha'b.le⟩, abs_sub_comm, abs_of_pos (sub_pos.2 ha')]
    have d2 : dist (γ a) (γ b) = b - a := by
      rw [hγ _ ⟨le_rfl, hab.le⟩ _ ⟨hab.le, le_rfl⟩, abs_sub_comm, abs_of_pos (sub_pos.2 hab)]
    have d3 : dist (γ a') (γ b) = b - a' := by
      rw [hγ _ ⟨ha'.le, ha'b.le⟩ _ ⟨hab.le, le_rfl⟩, abs_sub_comm, abs_of_pos (sub_pos.2 ha'b)]
    have d4 := dist_triangle (γ a) (γ a') (σ s)
    rw [ea', hσt, d3]
    rw [hσt, d2] at hs
    linarith
  exact (inner_congr_point eb.symm rfl hvel).trans (hmin'.hasDerivAt_eq_zero key)

end TopComb.RiemannianMetrics
