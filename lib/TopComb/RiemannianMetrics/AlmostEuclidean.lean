module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TopComb.MetricCoverings.ArcwiseIsometries
public import TopComb.RiemannianMetrics.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TopComb.MetricCurves.FinslerLength
import TopComb.RiemannianMetrics.AnglesOfCurves

/-!
# A Riemannian metric is almost Euclidean near a point

Let `φ` be a coordinate system of a Riemannian manifold, defined near the point `z` of a normed
space of coordinates, and let `A` be its derivative at `z`. The norm `‖A v‖` is the Euclidean
norm on the coordinates that is given by the metric coefficients at `z`. Near `z`, the Riemannian
length of a tangent vector with the coordinates `v` and the Riemannian distance of two points with
the coordinates `x` and `y` differ from `‖A v‖` and `‖A (x - y)‖` by arbitrarily small factors.

## Main results

* `eventually_abs_norm_coordVector_sub_le`: the comparison of the lengths of tangent vectors.
* `eventually_abs_dist_sub_norm_coordVector_le`: the comparison of the distances.
* `isArcwiseIsometry_of_norm_mvfderiv_eq`: a map into a Euclidean space whose differential preserves
  the lengths of tangent vectors preserves the length of every continuous curve.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.1.5.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.MetricCoverings
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An injective linear map on a finite-dimensional space is bounded from below. -/
private theorem exists_norm_le_mul_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : F →ₗ[ℝ] V} (hA : Function.Injective A) : ∃ K > 0, ∀ v, ‖v‖ ≤ K * ‖A v‖ := by
  obtain ⟨K, hK, h⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  exact ⟨K, hK, fun v ↦ by simpa using h.le_mul_norm_sub v 0⟩

/-- Pointwise continuity of a family of linear maps on a finite-dimensional space is locally
uniform. -/
private theorem eventually_forall_norm_sub_le {W X : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [TopologicalSpace X] {L : X → F →L[ℝ] W} {z : X}
    (h : ∀ u, ContinuousAt (fun w ↦ L w u) z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 z, ∀ u, ‖L w u - L z u‖ ≤ δ * ‖u‖ := by
  filter_upwards [Metric.continuousAt_iff'.1 (continuousAt_clm_apply.2 h) δ hδ] with w hw u
  rw [← sub_apply]
  exact (L w - L z).le_of_opNorm_le (by rw [← dist_eq_norm]; exact hw.le) u

section Vectors

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {φ : F → M} {z : F}

omit [FiniteDimensional ℝ E] in
/-- **The lengths of tangent vectors near a point** of a nondegenerate coordinate system are close
to the Euclidean lengths that are given by the metric coefficients at this point. -/
theorem eventually_abs_norm_coordVector_sub_le (hφ : ContMDiffAt 𝓘(ℝ, F) I 1 φ z)
    (hinj : Function.Injective (coordVector I φ z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ v, |‖coordVector I φ w v‖ - ‖coordVector I φ z v‖| ≤
      ε * ‖coordVector I φ z v‖ := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_le_mul_norm hinj
  -- the metric coefficients as a continuous family of bilinear forms
  let l (w u : F) : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := coordMetric I φ w u
      map_add' := fun _ _ ↦ coordMetric_add_right
      map_smul' := fun a _ ↦ coordMetric_smul_right a }
  let B (w : F) : F →L[ℝ] (F →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    { toFun := l w
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ coordMetric_add_left
      map_smul' := fun a _ ↦ ContinuousLinearMap.ext fun _ ↦ coordMetric_smul_left a }
  have hB (u : F) : ContinuousAt (fun w ↦ B w u) z := continuousAt_clm_apply.2 fun v ↦
    (contDiffAt_coordMetric (n := 0) (by simpa using hφ) u v).continuousAt
  filter_upwards [eventually_forall_norm_sub_le hB (δ := ε / K ^ 2) (by positivity)] with w hw v
  have h1 : |‖coordVector I φ w v‖ ^ 2 - ‖coordVector I φ z v‖ ^ 2| ≤
      ε * ‖coordVector I φ z v‖ ^ 2 := by
    rw [← coordMetric_self, ← coordMetric_self]
    calc |coordMetric I φ w v v - coordMetric I φ z v v| = ‖(B w v - B z v) v‖ := by
          rw [sub_apply]; rfl
      _ ≤ ε / K ^ 2 * ‖v‖ * ‖v‖ := (B w v - B z v).le_of_opNorm_le (hw v) v
      _ ≤ ε / K ^ 2 * (K * ‖coordVector I φ z v‖) * (K * ‖coordVector I φ z v‖) := by
          gcongr
          · exact hKv v
          · exact hKv v
      _ = ε * coordMetric I φ z v v := by rw [coordMetric_self]; field_simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos : 0 < ‖coordVector I φ z v‖ :=
    norm_pos_iff.2 fun h ↦ hv (hinj (h.trans (map_zero _).symm))
  have h2 := norm_nonneg (coordVector I φ w v)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)] at h1
  have h3 : ‖coordVector I φ z v‖ * |‖coordVector I φ w v‖ - ‖coordVector I φ z v‖| ≤
      ‖coordVector I φ z v‖ * (ε * ‖coordVector I φ z v‖) := by
    refine le_trans ?_ (h1.trans_eq (by ring))
    gcongr
    linarith
  exact le_of_mul_le_mul_left h3 hpos

end Vectors

section Distance

variable [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ F] [IsRiemannianManifold I M] in
/-- In normal coordinates about `φ z` a map `φ` that is differentiable at `z` has the same
derivative as `φ`. -/
private theorem hasStrictFDerivAt_riemannianLog_comp {φ : F → M} {z : F}
    (hφ : ContMDiffAt 𝓘(ℝ, F) I 1 φ z) {U : Set (TangentSpace I (φ z))}
    (hU : IsNormalDomain I M (φ z) U) :
    HasStrictFDerivAt (riemannianLog I M (φ z) U ∘ φ)
      ((mfderiv 𝓘(ℝ, F) I φ z : F →L[ℝ] TangentSpace I (φ z))) z := by
  have h1 : ContDiffAt ℝ 1 (riemannianLog I M (φ z) U ∘ φ) z :=
    contMDiffAt_iff_contDiffAt.1 (((hU.contMDiffOn_riemannianLog.contMDiffAt
      hU.image_mem_nhds).of_le (by norm_num)).comp z hφ)
  have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt
  refine h1.hasStrictFDerivAt (h2.congr_fderiv ?_) one_ne_zero
  ext v
  -- compare the derivatives of the curve `t ↦ φ (z + t v)`
  have h3 : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h4 : HasDerivWithinAt ((riemannianLog I M (φ z) U ∘ φ) ∘ fun t : ℝ ↦ z + t • v)
      (mfderiv 𝓘(ℝ, F) I φ z v) univ 0 := by
    refine hU.hasDerivWithinAt_riemannianLog_comp (γ := φ ∘ fun t : ℝ ↦ z + t • v) (by simp) ?_
    have h5 (y : F) (hy : y = z) : HasMFDerivAt 𝓘(ℝ, F) I φ y (mfderiv 𝓘(ℝ, F) I φ z) := by
      subst hy
      exact (hφ.mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h6 := (h5 (z + (0 : ℝ) • v) (by simp)).comp (0 : ℝ) h3.hasFDerivAt.hasMFDerivAt
    refine h6.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext fun t : ℝ ↦ ?_)
    exact (congrArg (mfderiv 𝓘(ℝ, F) I φ z) (ContinuousLinearMap.toSpanSingleton_apply ℝ v t)).trans
      (map_smul (mfderiv 𝓘(ℝ, F) I φ z) t v)
  have h5 := HasFDerivAt.comp_hasDerivAt (l := riemannianLog I M (φ z) U ∘ φ)
    (f := fun t : ℝ ↦ z + t • v) 0 (by simpa using h2) h3
  exact h5.unique (h4.hasDerivAt univ_mem)

/-- **The Riemannian distance near a point** of a nondegenerate coordinate system is close to the
Euclidean distance of the coordinates that is given by the metric coefficients at this point. -/
theorem eventually_abs_dist_sub_norm_coordVector_le {φ : F → M} {z : F}
    (hφ : ContMDiffAt 𝓘(ℝ, F) I 1 φ z) (hinj : Function.Injective (coordVector I φ z)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q : F × F in 𝓝 (z, z), |dist (φ q.1) (φ q.2) - ‖coordVector I φ z (q.1 - q.2)‖| ≤
      ε * ‖coordVector I φ z (q.1 - q.2)‖ := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_le_mul_norm hinj
  set η := min 1 (ε / 3) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : 3 * η ≤ ε := by linarith [min_le_right 1 (ε / 3)]
  obtain ⟨r, hr, hn, hexp⟩ := exists_isNormalDomain_ball_dist_riemannianExp_bounds (I := I)
    (φ z) (c := NNReal.mk (1 + η) (by positivity))
    (by rw [← NNReal.coe_lt_coe]; simpa using hη0)
  have hc : ContinuousAt φ z := hφ.continuousAt
  have hnear := hc.eventually hn.image_mem_nhds
  have hs := (hasStrictFDerivAt_riemannianLog_comp hφ hn).isLittleO.bound
    (c := η / K) (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [hnear.prod_mk hnear, nhds_prod_eq (x := z) (y := z) ▸ hs] with q hq hq'
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := hq
  have hlog {u : TangentSpace I (φ z)} {x : F} (hu : u ∈ ball 0 r)
      (hu' : riemannianExp I M (φ z) u = φ x) :
      riemannianLog I M (φ z) (ball 0 r) (φ x) = u := by
    rw [← hu', hn.riemannianLog_riemannianExp hu]
  have h1 := hexp v hv w hw
  rw [hv', hw', NNReal.coe_mk] at h1
  have h2 : ‖v - w - coordVector I φ z (q.1 - q.2)‖ ≤ η * ‖coordVector I φ z (q.1 - q.2)‖ := by
    have h3 := hq'
    simp only [Function.comp_apply, hlog hv hv', hlog hw hw'] at h3
    refine h3.trans ?_
    calc η / K * ‖q.1 - q.2‖ ≤ η / K * (K * ‖coordVector I φ z (q.1 - q.2)‖) := by
          gcongr; exact hKv _
      _ = _ := by field_simp
  set a := ‖coordVector I φ z (q.1 - q.2)‖
  have ha : 0 ≤ a := norm_nonneg _
  have h4 : ‖v - w‖ ≤ (1 + η) * a := by
    linarith [norm_le_norm_add_norm_sub' (v - w) (coordVector I φ z (q.1 - q.2))]
  have h5 : (1 - η) * a ≤ ‖v - w‖ := by
    linarith [norm_le_norm_add_norm_sub (v - w) (coordVector I φ z (q.1 - q.2))]
  have h6 : η * η * a ≤ η * a := by nlinarith [mul_nonneg hη0.le ha]
  have h7 : 3 * η * a ≤ ε * a := by gcongr
  rw [abs_le]
  constructor
  · by_contra! hlt
    have h8 : (1 + η) * dist (φ q.1) (φ q.2) ≤ (1 + η) * (a - 3 * η * a) := by
      gcongr; linarith
    nlinarith [mul_nonneg (mul_nonneg hη0.le hη0.le) ha]
  · have h8 : (1 + η) * ‖v - w‖ ≤ (1 + η) * ((1 + η) * a) := by gcongr
    nlinarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M → V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ V] in
/-- A map into a Euclidean space whose differential does not increase the lengths of tangent vectors
does not increase distances. -/
theorem edist_le_of_norm_mvfderiv_le (hf : ContMDiff I 𝓘(ℝ, V) 1 f)
    (h : ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ ≤ ‖v‖) (x y : M) :
    edist (f x) (f y) ≤ edist x y := by
  have h1 (x : M) (v : TangentSpace I x) : ‖mvfderiv I f x v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h x v)
  have h2 := edist_le_mul_riemannianEDist hf one_ne_zero h1 x y
  rwa [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := I)] at h2

/-- Near a point, the distance of a Riemannian manifold is at most `C` times the distance of the
images under a map whose differential preserves the lengths of tangent vectors, for any `C > 1`. -/
theorem eventually_dist_le_mul_norm_sub (hf : ContMDiff I 𝓘(ℝ, V) 1 f)
    (h : ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ = ‖v‖) (p : M) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ q : M × M in 𝓝 (p, p), dist q.1 q.2 ≤ C * ‖f q.1 - f q.2‖ := by
  set η := min (1 / 2) ((C - 1) / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : 4 * η ≤ C - 1 := by linarith [min_le_right (1 / 2) ((C - 1) / 4)]
  -- the exponential map as a coordinate system at `p`
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p) 0 :=
    (contMDiffAt_riemannianExp (zero_mem_expDomain p)).of_le (by norm_num)
  have hinj : Function.Injective (coordVector I (riemannianExp I M p) 0) := fun u v huv ↦
    (mfderiv_riemannianExp_apply_zero p u).symm.trans
      (huv.trans (mfderiv_riemannianExp_apply_zero p v))
  have hfexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, V) 1 (f ∘ riemannianExp I M p) 0 :=
    (hf _).comp 0 hexp
  have hnorm (v : TangentSpace I p) : ‖coordVector 𝓘(ℝ, V) (f ∘ riemannianExp I M p) 0 v‖ =
      ‖coordVector I (riemannianExp I M p) 0 v‖ := by
    rw [coordVector_apply, mfderiv_comp (0 : TangentSpace I p)
      ((hf _).mdifferentiableAt one_ne_zero) (hexp.mdifferentiableAt one_ne_zero),
      norm_tangentSpace_vectorSpace]
    exact h _ _
  have hinj' : Function.Injective (coordVector 𝓘(ℝ, V) (f ∘ riemannianExp I M p) 0) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ hinj <| by
      rw [map_zero, ← norm_eq_zero, ← hnorm, hv, norm_zero]
  have h1 := eventually_abs_dist_sub_norm_coordVector_le hexp hinj hη0
  have h2 := eventually_abs_dist_sub_norm_coordVector_le hfexp hinj' hη0
  obtain ⟨s, hs, hsq⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  obtain ⟨r, hr, hn⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hn' := hn.ball (ball_subset_ball (min_le_left r s)) (lt_min hr hs)
  filter_upwards [prod_mem_nhds hn'.image_mem_nhds hn'.image_mem_nhds] with q hq
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := hq
  have hvw : (v, w) ∈ ball ((0 : TangentSpace I p), (0 : TangentSpace I p)) s := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right r s) hv, ball_subset_ball (min_le_right r s) hw⟩
  obtain ⟨h3, h4⟩ := hsq _ hvw
  simp only [Function.comp_apply, hv', hw', hnorm] at h3 h4
  set a := ‖coordVector I (riemannianExp I M p) 0 (v - w)‖
  have ha : 0 ≤ a := norm_nonneg _
  rw [dist_eq_norm] at h4
  have h5 := (abs_le.1 h3).2
  have h6 := (abs_le.1 h4).1
  have h7 : (1 + 4 * η) * ((1 - η) * a) ≤ C * ‖f q.1 - f q.2‖ := by
    have : (1 - η) * a ≤ ‖f q.1 - f q.2‖ := by linarith
    have h0 : 0 ≤ (1 - η) * a := mul_nonneg (by linarith) ha
    gcongr
    linarith
  nlinarith [mul_nonneg (mul_nonneg hη0.le (sub_nonneg.2 hη1)) ha]

/-- **The length of curves of an embedded surface.** Let the differential of a map `f` from a
Riemannian manifold into a Euclidean space preserve the lengths of tangent vectors. Then `f`
preserves the length of every continuous curve. Therefore the Riemannian metric is the intrinsic
metric induced by `f`. -/
theorem isArcwiseIsometry_of_norm_mvfderiv_eq (hf : ContMDiff I 𝓘(ℝ, V) 1 f)
    (h : ∀ x (v : TangentSpace I x), ‖mvfderiv I f x v‖ = ‖v‖) : IsArcwiseIsometry f := by
  intro γ a b hγ
  have hle {s : Set ℝ} : eVariationOn (f ∘ γ) s ≤ eVariationOn γ s := by
    have := TopComb.MetricCurves.eVariationOn_le_mul_of_edist_le (f := f ∘ γ) (g := γ) (I := s)
      (C := 1) fun s _ t _ ↦ by
        rw [one_mul]; exact edist_le_of_norm_mvfderiv_le hf (fun x v ↦ (h x v).le) _ _
    rwa [one_mul] at this
  refine le_antisymm hle (TopComb.MetricCurves.ENNReal_le_of_forall_one_lt fun C hC ↦ ?_)
  have hC0 : 0 ≤ C := zero_le_one.trans hC.le
  calc eVariationOn γ (Icc a b) ≤ eVariationOn (fun t ↦ C • f (γ t)) (Icc a b) := by
        refine eVariationOn_le_of_locally fun t ht ↦ ?_
        have h1 : ContinuousWithinAt γ (Icc a b) t := hγ t ht
        have h2 := eventually_dist_le_mul_norm_sub hf h (γ t) hC
        rw [nhds_prod_eq] at h2
        obtain ⟨u, hu, hu'⟩ := (Filter.eventually_prod_self_iff
          (r := fun x y : M ↦ dist x y ≤ C * ‖f x - f y‖)).1 h2
        obtain ⟨W, hW, hWu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1 hu)
        refine ⟨W, hW, fun c d hcd hac _ hdb ↦ ?_⟩
        have hmem {r : ℝ} (hr : r ∈ Icc c d) : γ r ∈ u :=
          hWu ⟨hcd hr, hac.trans hr.1, hr.2.trans hdb⟩
        have := TopComb.MetricCurves.eVariationOn_le_mul_of_edist_le (f := γ)
          (g := fun t ↦ C • f (γ t)) (I := Icc c d) (C := 1) fun r hr q hq ↦ by
            rw [one_mul, edist_dist, edist_dist]
            refine ENNReal.ofReal_le_ofReal ((hu' _ (hmem hr) _ (hmem hq)).trans_eq ?_)
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hC0]
        rwa [one_mul] at this
    _ ≤ ENNReal.ofReal C * eVariationOn (f ∘ γ) (Icc a b) := by
        refine TopComb.MetricCurves.eVariationOn_le_mul_of_edist_le fun r _ q _ ↦ ?_
        rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, dist_eq_norm,
          ← smul_sub, norm_smul, Real.norm_of_nonneg hC0, ENNReal.ofReal_mul hC0, ← dist_eq_norm]

end Distance

end TopComb.RiemannianMetrics
