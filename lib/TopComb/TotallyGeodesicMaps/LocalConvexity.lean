module

public import TopComb.MetricCones.ConvexSets
public import TopComb.RiemannianMetrics.LocalMinimality
import TopComb.LengthSpaces.Angles
import TopComb.LengthStructures.FiniteDistance
import TopComb.MetricGluing.PointwiseLipschitz
import TopComb.RiemannianMetrics.AlmostEuclidean
import TopComb.TotallyGeodesicMaps.SecondFundamentalForm
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length

/-!
# Locally convex submanifolds and geodesics

Let `f : N → M` be an embedding of Riemannian manifolds that preserves the lengths of tangent
vectors: a submanifold with the induced metric. The image of `f` is locally convex if and only if
every geodesic of the induced metric is a geodesic of the ambient manifold
(`isLocallyMetricallyConvex_range_iff`). Both conditions say that `f` preserves the distances of
nearby points (`isLocallyMetricallyConvex_range_iff_dist_eq`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Remark 3.6.8.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces TopComb.MetricCones TopComb.RiemannianMetrics TopComb.MetricGluing
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TopComb.TotallyGeodesicMaps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)] [IsRiemannianManifold I' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {f : N → M}

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)] [I.Boundaryless]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- An isometric immersion does not increase distances. -/
theorem lipschitzWith_one_of_norm_mfderiv_eq (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) : LipschitzWith 1 f :=
  IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le (hf.of_le (by norm_cast)) one_ne_zero
    fun x v ↦ by rw [h, NNReal.coe_one, one_mul]

/-- Near a point, the distance of a Riemannian manifold is at most `C` times the distance of the
images under an isometric immersion, for any `C > 1`. -/
theorem eventually_dist_le_mul_dist (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (p : N) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ q : N × N in 𝓝 (p, p), dist q.1 q.2 ≤ C * dist (f q.1) (f q.2) := by
  set η := min (1 / 2) ((C - 1) / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : 4 * η ≤ C - 1 := by linarith [min_le_right (1 / 2) ((C - 1) / 4)]
  -- the exponential map as a coordinate system at `p`
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I' p) I' 1 (riemannianExp I' N p) 0 :=
    (contMDiffAt_riemannianExp (zero_mem_expDomain p)).of_le (by norm_num)
  have hinj : Function.Injective (coordVector I' (riemannianExp I' N p) 0) := fun u v huv ↦
    (mfderiv_riemannianExp_apply_zero p u).symm.trans
      (huv.trans (mfderiv_riemannianExp_apply_zero p v))
  have hfexp : ContMDiffAt 𝓘(ℝ, TangentSpace I' p) I 1 (f ∘ riemannianExp I' N p) 0 :=
    ((hf _).of_le (by norm_cast)).comp 0 hexp
  have hnorm (v : TangentSpace I' p) : ‖coordVector I (f ∘ riemannianExp I' N p) 0 v‖ =
      ‖coordVector I' (riemannianExp I' N p) 0 v‖ := by
    rw [coordVector_apply, mfderiv_comp (0 : TangentSpace I' p)
      ((hf _).mdifferentiableAt (by simp)) (hexp.mdifferentiableAt one_ne_zero)]
    exact h _ _
  have hinj' : Function.Injective (coordVector I (f ∘ riemannianExp I' N p) 0) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ hinj <| by
      rw [map_zero, ← norm_eq_zero, ← hnorm, hv, norm_zero]
  have h1 := eventually_abs_dist_sub_norm_coordVector_le hexp hinj hη0
  have h2 := eventually_abs_dist_sub_norm_coordVector_le hfexp hinj' hη0
  obtain ⟨s, hs, hsq⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  obtain ⟨r, hr, hn⟩ := exists_isNormalDomain_ball (I := I') (M := N) p
  have hn' := hn.ball (ball_subset_ball (min_le_left r s)) (lt_min hr hs)
  filter_upwards [prod_mem_nhds hn'.image_mem_nhds hn'.image_mem_nhds] with q hq
  obtain ⟨⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := hq
  have hvw : (v, w) ∈ ball ((0 : TangentSpace I' p), (0 : TangentSpace I' p)) s := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right r s) hv, ball_subset_ball (min_le_right r s) hw⟩
  obtain ⟨h3, h4⟩ := hsq _ hvw
  simp only [Function.comp_apply, hv', hw', hnorm] at h3 h4
  set a := ‖coordVector I' (riemannianExp I' N p) 0 (v - w)‖
  have ha : 0 ≤ a := norm_nonneg _
  have h5 := (abs_le.1 h3).2
  have h6 := (abs_le.1 h4).1
  have h7 : (1 + 4 * η) * ((1 - η) * a) ≤ C * dist (f q.1) (f q.2) := by
    have : (1 - η) * a ≤ dist (f q.1) (f q.2) := by linarith
    have h0 : 0 ≤ (1 - η) * a := mul_nonneg (by linarith) ha
    gcongr
    linarith
  nlinarith [mul_nonneg (mul_nonneg hη0.le (sub_nonneg.2 hη1)) ha]

/-- **A curve in the image of an isometric embedding is at least as long as the distance of its ends
in the induced metric.** -/
theorem edist_le_eVariationOn (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f)
    {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) (hr : MapsTo γ (Icc 0 1) (range f)) {x y : N}
    (hx : γ 0 = f x) (hy : γ 1 = f y) : edist x y ≤ eVariationOn γ (Icc 0 1) := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  set L := eVariationOn γ (Icc 0 1) with hLdef
  clear_value L
  -- the bound for all `C > 1`
  have key (C : ℝ≥0) (hC : 1 < C) : edist x y ≤ C * L := by
    let g : range f → N := fun z ↦ z.2.choose
    have hg (z : range f) : f (g z) = z := z.2.choose_spec
    have hg' (z : N) (hz : f z ∈ range f) : g ⟨f z, hz⟩ = z := he.injective (hg _)
    let σ : ℝ → range f := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hr ht⟩ else ⟨f x, x, rfl⟩
    have hσ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (σ t : M) = γ t := by
      simp only [σ]; rw [dite_eq_left ht]
    have hσc : ContinuousOn σ (Icc 0 1) :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hγ.congr fun t ht ↦ hσ ht)
    have hgc : Continuous g := by
      refine he.isInducing.continuous_iff.2 ?_
      exact continuous_subtype_val.congr fun z ↦ (hg z).symm
    have h1 := edist_le_mul_eVariationOn_of_eventually (f := g) (γ := σ) (C := C)
      (zero_lt_one.trans hC).ne' zero_le_one hσc fun t _ ↦ by
        have h2 := (eventually_dist_le_mul_dist hf h (g (σ t)) (C := C) (by exact_mod_cast hC))
        have h3 : Tendsto (fun z ↦ (g (σ t), g z)) (𝓝 (σ t)) (𝓝 (g (σ t), g (σ t))) :=
          (continuous_const.prodMk hgc).continuousAt
        filter_upwards [h3.eventually h2] with z hz
        rw [hg, hg] at hz
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_le_ofReal hz).trans_eq (ENNReal.ofReal_mul C.2)
    have e0 : g (σ 0) = x := by
      refine he.injective ((hg _).trans ?_)
      rw [hσ ⟨le_rfl, zero_le_one⟩, hx]
    have e1 : g (σ 1) = y := by
      refine he.injective ((hg _).trans ?_)
      rw [hσ ⟨zero_le_one, le_rfl⟩, hy]
    rw [e0, e1] at h1
    refine h1.trans_eq (congrArg _ ?_)
    rw [hLdef]
    rw [← LengthStructures.eVariationOn_comp_isometry isometry_subtype_coe σ]
    exact eVariationOn.congr fun t ht ↦ hσ ht
  have h2 := key (1 + ε / (L.toNNReal + 1)) (by
    have : 0 < ε / (L.toNNReal + 1) := by positivity
    exact lt_add_of_pos_right _ this)
  refine h2.trans ?_
  lift L to ℝ≥0 using hfin.ne
  norm_cast
  rw [add_mul, one_mul]
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  gcongr
  exact le_self_add

/-- The image of an isometric embedding is locally convex if and only if the embedding preserves the
distances of nearby points. -/
theorem isLocallyMetricallyConvex_range_iff_dist_eq (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f) :
    IsLocallyMetricallyConvex (range f) ↔
      ∀ p, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) = dist x y := by
  have hlip := lipschitzWith_one_of_norm_mfderiv_eq hf h
  constructor
  · intro hc p
    obtain ⟨U, hU, hUc⟩ := hc (f p) (mem_range_self p)
    refine ⟨f ⁻¹' U, ?_, fun x hx y hy ↦ le_antisymm ?_ ?_⟩
    · rw [he.nhds_eq_comap p]
      obtain ⟨W, hW, hWU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
      exact ⟨W, hW, fun z hz ↦ hWU ⟨hz, mem_range_self z⟩⟩
    · simpa using hlip.dist_le_mul x y
    · obtain ⟨γ, hγ, hr, hL⟩ := hUc _ ⟨hx, mem_range_self x⟩ _ ⟨hy, mem_range_self y⟩
      have := edist_le_eVariationOn hf h he hγ.continuousOn hr hγ.source hγ.target
      rwa [hL, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this
  · rintro hd _ ⟨p, rfl⟩
    obtain ⟨U, hU, hUd⟩ := hd p
    obtain ⟨W, hW, hpW, hWs, -⟩ := exists_isOpen_forall_isShortestOn (I := I') p
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hW.mem_nhds hpW))
    have hrU' {z : N} (hz : z ∈ ball p (r / 3)) : z ∈ U ∩ W :=
      hrU (ball_subset_ball (by linarith) hz)
    refine ⟨f '' ball p (r / 3), ?_, ?_⟩
    · rw [← he.map_nhds_eq p]
      exact image_mem_map (ball_mem_nhds p (by positivity))
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩ _ ⟨⟨y, hy, rfl⟩, -⟩
    obtain ⟨σ, hσ, h0, h1, -⟩ := hWs x (hrU' hx).2 y (hrU' hy).2
    have hσU {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : σ t ∈ U := by
      refine (hrU ?_).1
      have h2 := IsShortestOn.dist_zero hσ ht
      rw [h0] at h2
      have h3 := dist_triangle_left x y p
      rw [mem_ball] at hx hy ⊢
      rw [dist_comm p x] at h3
      have h4 := dist_triangle_left (σ t) p x
      have h5 := ht.2
      linarith [dist_triangle_right x y p]
    have hs : IsShortestOn (f ∘ σ) (Icc 0 (dist x y)) := fun s hs t ht ↦
      (hUd _ (hσU hs) _ (hσU ht)).trans (hσ s hs t ht)
    have hg := hs.isGeodesicSegment dist_nonneg
    rw [Function.comp_apply, Function.comp_apply, h0, h1] at hg
    exact ⟨_, hg.isCurveJoining, fun t _ ↦ mem_range_self _,
      hg.eVariationOn_eq_edist ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one |>.trans
        (by rw [hg.source, hg.target])⟩

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] [I'.Boundaryless] [IsRiemannianManifold I' N]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)] in
/-- An immersion that preserves the lengths of tangent vectors preserves their scalar products. -/
theorem inner_mfderiv_of_norm_mfderiv_eq
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (x : N)
    (u v : TangentSpace I' x) :
    inner ℝ (mfderiv I' I f x u) (mfderiv I' I f x v) = (inner ℝ u v : ℝ) := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    h, h, h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold I' ∞ N]
  [I'.Boundaryless] [I.Boundaryless] [IsRiemannianManifold I' N] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)] in
private theorem norm_curveVelocity_comp (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) {c : ℝ → N} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I' c t) :
    ‖curveVelocity I (f ∘ c) t‖ = ‖curveVelocity I' c t‖ := by
  have h1 := curveVelocityWithin_map (s := univ) ((hf (c t)).mdifferentiableAt (by simp))
    uniqueDiffWithinAt_univ hc.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ] at h1
  exact (congrArg norm h1).trans (h _ _)

/-- An isometric immersion preserves the distances of nearby points if and only if it maps
geodesics to geodesics. -/
theorem forall_exists_dist_eq_iff (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) :
    (∀ p, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) = dist x y) ↔
      ∀ (c : ℝ → N) (s : Set ℝ), IsOpen s → IsGeodesicCurveOn I' c s →
        IsGeodesicCurveOn I (f ∘ c) s := by
  constructor
  · intro hd
    have hg := inner_mfderiv_of_norm_mfderiv_eq h
    refine (forall_secondFundamentalForm_eq_zero_iff hf hg).1 fun p ↦
      secondFundamentalForm_eq_zero_of_forall_self hf p fun u ↦ ?_
    -- it is enough to consider unit vectors
    have key (u : TangentSpace I' p) (hu : ‖u‖ = 1) : secondFundamentalForm I' I f p u u = 0 := by
      have hs := isOpen_geodesicInterval (I := I') (M := N) (p := p) (v := u)
      have hγ := isGeodesicCurveOnFrom_maximalGeodesic (I := I') p u
      set γ := maximalGeodesic I' N p u
      have h0 := hγ.zero_mem
      have hγ0 : γ 0 = p := congrArg TotalSpace.proj hγ.initial_eq
      obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hs 0 h0
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hεs
      have h1 : IsLocalGeodesicOn γ (Ioo (-ε) ε) := by
        refine (isLocalGeodesicOn_Ioo_iff I').2
          ⟨hγ.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo _ _) hεs, fun t ht ↦ ?_⟩
        rw [← curveVelocityWithin_of_mem_nhds (hs.mem_nhds (hεs ht)),
          norm_curveVelocityWithin_maximalGeodesic (hεs ht), hu]
      have h2 : ∃ δ > 0, IsLocalGeodesicOn (f ∘ γ) (Ioo (-δ) δ) := by
        obtain ⟨U, hU, hUd⟩ := hd (γ 0)
        obtain ⟨ρ, hρ, h3⟩ := h1 0 ⟨by linarith, hε⟩
        obtain ⟨τ, hτ, h4⟩ := Metric.mem_nhds_iff.1 (h1.continuousOn.continuousAt
          (Ioo_mem_nhds (by linarith) hε) hU)
        refine ⟨min ε (min ρ τ), by positivity, IsShortestOn.isLocalGeodesicOn fun s hs t ht ↦ ?_⟩
        have hmem {r : ℝ} (hr : r ∈ Ioo (-min ε (min ρ τ)) (min ε (min ρ τ))) :
            r ∈ Ioo (-ε) ε ∩ ball 0 ρ ∧ γ r ∈ U := by
          have hr' := abs_lt.2 hr
          rw [lt_min_iff, lt_min_iff] at hr'
          refine ⟨⟨abs_lt.1 hr'.1, ?_⟩, h4 ?_⟩ <;> rw [mem_ball_zero_iff, Real.norm_eq_abs]
          exacts [hr'.2.1, hr'.2.2]
        exact (hUd _ (hmem hs).2 _ (hmem ht).2).trans (h3 s (hmem hs).1 t (hmem ht).1)
      obtain ⟨δ, hδ, h2⟩ := h2
      have h3 := ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).1
        ((isLocalGeodesicOn_Ioo_iff I).1 h2).1).2 0 ⟨by linarith, hδ⟩
      obtain ⟨h4, h5⟩ := (isGeodesicCurveOn_iff_of_isOpen hs).1 hγ.isGeodesicCurveOn
      rw [acceleration_comp_of_acceleration_eq_zero hf (inner_mfderiv_of_norm_mfderiv_eq h)
        (h4.contMDiffAt (hs.mem_nhds h0)) (h5 0 h0)] at h3
      have h6 := hγ.initial_eq
      rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds h0)] at h6
      have key {a b : N} {A : TangentSpace I' a} {B : TangentSpace I' b}
          (hAB : TotalSpace.mk' E' a A = TotalSpace.mk' E' b B)
          (hA : secondFundamentalForm I' I f a A A = 0) :
          secondFundamentalForm I' I f b B B = 0 := by
        cases hAB; exact hA
      exact key h6 h3
    rcases eq_or_ne u 0 with rfl | hu
    · have := secondFundamentalForm_smul_right (I := I) (f := f) p 0 (0 : TangentSpace I' p) 0
      rwa [zero_smul, zero_smul] at this
    · have h1 := key (‖u‖⁻¹ • u) (norm_smul_inv_norm hu)
      rw [secondFundamentalForm_smul_right, secondFundamentalForm_comm hf,
        secondFundamentalForm_smul_right] at h1
      have h2 : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hu)
      exact (smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left h2)).resolve_left h2
  · intro hc p
    obtain ⟨W, hW, hpW, hWs, -⟩ := exists_isOpen_forall_isShortestOn (I := I') p
    obtain ⟨W', hW', hpW', -, hWs'⟩ := exists_isOpen_forall_isShortestOn (I := I) (f p)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hW.mem_nhds hpW)
      ((hf.continuous.continuousAt (x := p)) (hW'.mem_nhds hpW')))
    have hrU' {z : N} (hz : z ∈ ball p (r / 3)) : z ∈ W ∩ f ⁻¹' W' :=
      hrU (ball_subset_ball (by linarith) hz)
    refine ⟨ball p (r / 3), ball_mem_nhds p (by positivity), fun x hx y hy ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · rw [dist_self, dist_self]
    obtain ⟨σ, hσ, h0, h1, -⟩ := hWs x (hrU' hx).1 y (hrU' hy).1
    have hσU : MapsTo (f ∘ σ) (Icc 0 (dist x y)) W' := fun t ht ↦ by
      refine (hrU ?_).2
      have h2 := IsShortestOn.dist_zero hσ ht
      rw [h0] at h2
      rw [mem_ball] at hx hy ⊢
      have h4 := dist_triangle_left (σ t) p x
      have h5 := ht.2
      linarith [dist_triangle_right x y p]
    have hd := dist_pos.2 hxy
    obtain ⟨a, ha, b, hb, δ, hδ, hδσ, hn⟩ :=
      exists_isGeodesicCurveOn_of_isLocalGeodesicOn_Icc I' hd hσ.isLocalGeodesicOn
    have h3 : IsLocalGeodesicOn (f ∘ δ) (Ioo a b) := by
      refine (isLocalGeodesicOn_Ioo_iff I).2 ⟨hc _ _ isOpen_Ioo hδ, fun t ht ↦ ?_⟩
      rw [norm_curveVelocity_comp hf h ((hδ.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt two_ne_zero), hn t ht]
    have h4 : EqOn (f ∘ δ) (f ∘ σ) (Icc 0 (dist x y)) := fun t ht ↦ congrArg f (hδσ ht)
    have h5 := hWs' (f ∘ δ) 0 (dist x y)
      (h3.mono fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩) (hσU.congr h4.symm)
    have h6 := h5 0 ⟨le_rfl, hd.le⟩ (dist x y) ⟨hd.le, le_rfl⟩
    rwa [h4 ⟨le_rfl, hd.le⟩, h4 ⟨hd.le, le_rfl⟩, Function.comp_apply, Function.comp_apply, h0, h1,
      zero_sub, abs_neg, abs_of_pos hd] at h6

/-- **Locally convex submanifolds are the totally geodesic ones**: the image of an isometric
embedding of Riemannian manifolds is locally convex if and only if the geodesics of the induced
metric are geodesics of the ambient manifold (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 3.6.8). -/
theorem isLocallyMetricallyConvex_range_iff (hf : ContMDiff I' I ∞ f)
    (h : ∀ x (v : TangentSpace I' x), ‖mfderiv I' I f x v‖ = ‖v‖) (he : Topology.IsEmbedding f) :
    IsLocallyMetricallyConvex (range f) ↔
      ∀ (c : ℝ → N) (s : Set ℝ), IsOpen s → IsGeodesicCurveOn I' c s →
        IsGeodesicCurveOn I (f ∘ c) s :=
  (isLocallyMetricallyConvex_range_iff_dist_eq hf h he).trans (forall_exists_dist_eq_iff hf h)

end TopComb.TotallyGeodesicMaps
