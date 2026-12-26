module

public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Charts of a Riemannian manifold with Lipschitz constant near one

Let `M` be a Riemannian manifold with a continuous metric, possibly with boundary or corners, and
`p` a point of `M`. The *adapted chart* at `p` is the preferred chart at `p` followed by a linear
map that is an isometry from the tangent space at `p` to the Euclidean space of the same dimension.
For every `c > 1` there is a neighbourhood of `p` on which

* the derivative of the adapted chart changes norms at most by the factor `c`, in both directions
  (`eventually_norm_mfderiv_adaptedChart_le`, `eventually_norm_le_mfderiv_adaptedChart`);
* the adapted chart and its inverse are `c`-Lipschitz for the Riemannian distance
  (`exists_edist_adaptedChart_le`, `exists_riemannianEDist_le_edist_adaptedChart`);
* the adapted chart changes the Riemannian volume at most by the factor `c`, in both directions
  (`exists_volume_adaptedChart_image_le`).

The first two statements are Lemma 5.1.13 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), in every dimension: near a point a Riemannian metric is almost Euclidean.
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory Set Filter Module TauCeti
open scoped ENNReal NNReal Manifold Topology

noncomputable section

namespace TopComb.MetricVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A linear map from the model space to Euclidean space that is, read in the chart at `p`, an
isometry on the tangent space at `p`. -/
def adaptedEquiv (p : M) : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  (exists_equiv_map_addHaar_eq_smul_volume (I := I) p).choose

/-- The preferred chart at `p`, followed by a linear map to Euclidean space that is an isometry on
the tangent space at `p`. -/
def adaptedChart (p : M) : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  adaptedEquiv I p ∘ extChartAt I p

variable {I}

theorem adaptedChart_apply (p x : M) :
    adaptedChart I p x = adaptedEquiv I p (extChartAt I p x) := rfl

theorem exists_isometry_adaptedEquiv (p : M) :
    ∃ O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)), ∀ ξ : TangentSpace I p,
      adaptedEquiv I p
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p ξ) = O ξ :=
  (exists_equiv_map_addHaar_eq_smul_volume (I := I) p).choose_spec.1

/-- The norm of `adaptedEquiv I p` is the norm of the tangent space at `p`. -/
theorem norm_adaptedEquiv (p : M) (w : E) :
    ‖adaptedEquiv I p w‖ = ‖(trivializationAt E (TangentSpace I) p).symmL ℝ p w‖ := by
  obtain ⟨O, hO⟩ := exists_isometry_adaptedEquiv (I := I) p
  have hp : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' p
  rw [← O.norm_map, ← hO, Trivialization.continuousLinearMapAt_symmL _ hp]

theorem injOn_adaptedChart (p : M) : InjOn (adaptedChart I p) (chartAt H p).source := by
  rw [← extChartAt_source I]
  exact (adaptedEquiv I p).injective.comp_injOn (extChartAt I p).injOn

theorem continuousOn_adaptedChart (p : M) :
    ContinuousOn (adaptedChart I p) (chartAt H p).source :=
  (adaptedEquiv I p).continuous.comp_continuousOn
    ((continuousOn_extChartAt p).mono (by rw [extChartAt_source]))

/-- The adapted chart is a measurable embedding of every measurable subset of its source. -/
theorem measurableEmbedding_adaptedChart [MeasurableSpace M] [BorelSpace M] {p : M} {s : Set M}
    (hs : MeasurableSet s) (hsource : s ⊆ (chartAt H p).source) :
    MeasurableEmbedding (s.domRestrict (adaptedChart I p)) where
  injective := ((injOn_adaptedChart p).mono hsource).injective
  measurable := ((continuousOn_adaptedChart p).mono hsource).domRestrict.measurable
  measurableSet_image' t ht := by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have h : s.domRestrict (adaptedChart I p) '' t =
        adaptedEquiv I p '' (extChartAt I p '' (Subtype.val '' t)) := by
      simp only [image_image]; rfl
    have hL : MeasurableEmbedding (adaptedEquiv I p) :=
      (adaptedEquiv I p).toHomeomorph.measurableEmbedding
    rw [h, hL.measurableSet_image, measurableSet_image_extChartAt_iff p]
    · exact hs.subtype_image ht
    · rw [extChartAt_source]
      exact (Subtype.coe_image_subset _ _).trans hsource

theorem mdifferentiableAt_adaptedChart {p x : M} (hx : x ∈ (chartAt H p).source) :
    MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (adaptedChart I p) x :=
  (adaptedEquiv I p).toContinuousLinearMap.mdifferentiableAt.comp x
    (mdifferentiableAt_extChartAt hx)

/-- The derivative of the adapted chart in terms of the trivialization of the tangent bundle. -/
theorem mfderiv_adaptedChart {p x : M} (hx : x ∈ (chartAt H p).source) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (adaptedChart I p) x v =
      adaptedEquiv I p
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v) := by
  have h : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (adaptedChart I p) x =
      (adaptedEquiv I p).toContinuousLinearMap ∘L mfderiv I 𝓘(ℝ, E) (extChartAt I p) x := by
    change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E)))
      ((adaptedEquiv I p).toContinuousLinearMap ∘ extChartAt I p) x = _
    rw [mfderiv_comp x (adaptedEquiv I p).toContinuousLinearMap.mdifferentiableAt
      (mdifferentiableAt_extChartAt hx), ContinuousLinearMap.mfderiv_eq]
    rfl
  rw [h, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  rfl

/-- The norm of the derivative of the adapted chart at `p`: transport the vector to the tangent
space at `p` by the trivialization and take the norm there. -/
theorem norm_mfderiv_adaptedChart {p x : M} (hx : x ∈ (chartAt H p).source)
    (v : TangentSpace I x) :
    ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (adaptedChart I p) x v‖ =
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ p
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v)‖ := by
  rw [← norm_adaptedEquiv, norm_tangentSpace_vectorSpace]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ ‖w‖) (mfderiv_adaptedChart hx v)

section Derivative

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Near `p` the derivative of the adapted chart at `p` increases norms at most by a given factor
`c > 1`. -/
theorem eventually_norm_mfderiv_adaptedChart_le (p : M) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace I x,
      ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (adaptedChart I p) x v‖ ≤
        c * ‖v‖ := by
  filter_upwards [chart_source_mem_nhds H p,
    eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : M ↦ TangentSpace I x) p hc]
    with x hx hcx v
  rw [norm_mfderiv_adaptedChart hx]
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  exact ((T.symmL ℝ p ∘L T.continuousLinearMapAt ℝ x).le_opNorm v).trans (by gcongr)

/-- Near `p` the derivative of the adapted chart at `p` decreases norms at most by a given factor
`c > 1`. -/
theorem eventually_norm_le_mfderiv_adaptedChart (p : M) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace I x, ‖v‖ ≤
      c * ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (adaptedChart I p) x v‖ := by
  filter_upwards [chart_source_mem_nhds H p,
    eventually_norm_symmL_trivializationAt_comp_self_lt E (fun x : M ↦ TangentSpace I x) p hc]
    with x hx hcx v
  rw [norm_mfderiv_adaptedChart hx]
  set T := trivializationAt E (TangentSpace I) p
  have hp : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hx' : x ∈ T.baseSet := by simpa [T] using hx
  set w := T.symmL ℝ p (T.continuousLinearMapAt ℝ x v)
  have h : v = (T.symmL ℝ x ∘L T.continuousLinearMapAt ℝ p) w := by
    rw [ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_symmL _ hp,
      Trivialization.symmL_continuousLinearMapAt _ hx']
  rw [h]
  exact ((T.symmL ℝ x ∘L T.continuousLinearMapAt ℝ p).le_opNorm w).trans (by gcongr)

end Derivative

section Distance

theorem eNorm_le_mul_eNorm_of_norm_le {V W : Type*} [SeminormedAddGroup V] [SeminormedAddGroup W]
    {v : V} {w : W} {c : ℝ≥0} (h : ‖v‖ ≤ c * ‖w‖) : ‖v‖ₑ ≤ c * ‖w‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Near `p` the adapted chart at `p` is Lipschitz for the Riemannian distance, with any given
constant `c > 1`. -/
theorem exists_edist_adaptedChart_le [RegularSpace M] (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      edist (adaptedChart I p x) (adaptedChart I p y) ≤ c * riemannianEDist I x y := by
  have hW := inter_mem (chart_source_mem_nhds H p)
    (eventually_norm_mfderiv_adaptedChart_le (I := I) p (c := c) (by exact_mod_cast hc))
  obtain ⟨ρ, hρ, hρW⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hW
  have hρ3 : (0 : ℝ≥0∞) < ↑(ρ / 3) := by
    rw [ENNReal.coe_pos]; positivity
  refine ⟨_, eventually_riemannianEDist_lt I p hρ3, fun x hx y hy ↦ ?_⟩
  simp only [mem_ofPred_eq] at hx hy
  have hxy : riemannianEDist I x y < ↑(ρ / 3) + ↑(ρ / 3) :=
    (riemannianEDist_triangle (y := p)).trans_lt
      (ENNReal.add_lt_add (by rwa [riemannianEDist_comm]) hy)
  have key : ∀ δ, riemannianEDist I x y < δ → δ < ↑(ρ / 3) + ↑(ρ / 3) →
      edist (adaptedChart I p x) (adaptedChart I p y) ≤ c * δ := by
    intro δ hδ hδ'
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hδ
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ _ := fun s hs ↦ hρW <| by
      have h1 : riemannianEDist I x (γ s) ≤ pathELength I γ 0 s :=
        riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right hs.2)) hγ0 rfl hs.1
      have h2 : pathELength I γ 0 s < ↑(ρ / 3) + ↑(ρ / 3) :=
        ((pathELength_mono le_rfl hs.2).trans_lt hlen).trans hδ'
      calc riemannianEDist I p (γ s) ≤ riemannianEDist I p x + riemannianEDist I x (γ s) :=
            riemannianEDist_triangle
        _ < ↑(ρ / 3) + (↑(ρ / 3) + ↑(ρ / 3)) := ENNReal.add_lt_add hx (h1.trans_lt h2)
        _ = ρ := by
            norm_cast
            rw [← NNReal.coe_inj]; push_cast; ring
    have h := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := I)
      (f := adaptedChart I p) (C := c) zero_le_one
      (hγ.mdifferentiableOn one_ne_zero)
      ((adaptedEquiv I p).toContinuousLinearMap.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H p).source) hγ
          fun s hs ↦ (hmem s hs).1))
      (fun s hs ↦ mdifferentiableAt_adaptedChart (hmem s hs).1) fun s hs ↦ by
        have h3 := (hmem s hs).2 (mfderiv[Icc 0 1] γ s 1)
        rw [norm_tangentSpace_vectorSpace] at h3
        exact eNorm_le_mul_eNorm_of_norm_le (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) h3
    rw [hγ0, hγ1] at h
    rw [edist_comm, eDist_eq_eNorm_sub]
    exact h.trans (by gcongr)
  have : (𝓝[>] (riemannianEDist I x y)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hxy⟩
  have hlim : Tendsto (fun δ ↦ (c : ℝ≥0∞) * δ) (𝓝[>] (riemannianEDist I x y))
      (𝓝 (c * riemannianEDist I x y)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr (by finiteness))).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hxy] with δ hδ using key δ hδ.1 hδ.2

/-- Near `p` the inverse of the adapted chart at `p` is Lipschitz for the Riemannian distance, with
any given constant `c > 1`. -/
theorem exists_riemannianEDist_le_edist_adaptedChart (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      riemannianEDist I x y ≤ c * edist (adaptedChart I p x) (adaptedChart I p y) := by
  have hW := inter_mem (chart_source_mem_nhds H p)
    (eventually_norm_le_mfderiv_adaptedChart (I := I) p (c := c) (by exact_mod_cast hc))
  set W := (chartAt H p).source ∩ _ with hWdef
  have hsymm : (extChartAt I p).symm ⁻¹' W ∈ 𝓝[range I] (extChartAt I p p) := by
    refine nhdsWithin_le_nhds ((continuousAt_extChartAt_symm p).preimage_mem_nhds ?_)
    simpa using hW
  obtain ⟨r, hr, hrW⟩ :=
    Metric.mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin (I := I) p) hsymm)
  refine ⟨(chartAt H p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) r,
    inter_mem (chart_source_mem_nhds H p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    fun x hx y hy ↦ ?_⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I p x) (extChartAt I p y)
  set γ : ℝ → M := (extChartAt I p).symm ∘ η
  have hx' : x ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hx.1
  have hy' : y ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hy.1
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W := by
    have h1 : η '' Icc 0 1 ⊆ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W := by
      rw [ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      refine Subset.trans ?_ hrW
      exact ((convex_ball _ _).inter I.convex_range).segment_subset
        ⟨hx.2, extChartAt_target_subset_range p ((extChartAt I p).map_source hx')⟩
        ⟨hy.2, extChartAt_target_subset_range p ((extChartAt I p).map_source hy')⟩
    exact fun t ht ↦ h1 (mem_image_of_mem _ ht)
  have hηs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) :=
    (contMDiff_iff_contDiff.2 (ContinuousAffineMap.contDiff _)).contMDiffOn
  have hγs : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm p).comp hηs fun t ht ↦ (hη t ht).1
  have hγ0 : γ 0 = x := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, hx.1]
  have hγ1 : γ 1 = y := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, hy.1]
  refine (riemannianEDist_le_pathELength hγs hγ0 hγ1 zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv[Icc 0 1] γ t 1‖ₑ ≤
      c * edist (adaptedChart I p x) (adaptedChart I p y) := by
    intro t ht
    have h1 := TauCeti.Manifold.hasDerivWithinAt_comp_curve
      (mdifferentiableAt_adaptedChart (hη t ht).2.1)
      (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin
        (hγs.mdifferentiableOn one_ne_zero t ht))
    rw [TauCeti.Manifold.curveVelocityWithin_apply] at h1
    have h2 : HasDerivWithinAt (adaptedChart I p ∘ γ)
        (adaptedChart I p y - adaptedChart I p x) (Icc 0 1) t := by
      have h3 : HasDerivWithinAt (fun s : ℝ ↦ AffineMap.lineMap (adaptedChart I p x)
          (adaptedChart I p y) s) (adaptedChart I p y - adaptedChart I p x) (Icc 0 1) t :=
        AffineMap.hasDerivWithinAt_lineMap
      refine h3.congr_of_mem (fun s hs ↦ ?_) ht
      have h4 : extChartAt I p (γ s) = η s := (extChartAt I p).right_inv (hη s hs).1
      rw [Function.comp_apply, adaptedChart_apply, h4]
      simp [η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply, adaptedChart_apply]
    have h5 := (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h1 h2
    have h6 := (hη t ht).2.2 (mfderiv[Icc 0 1] γ t 1)
    rw [norm_tangentSpace_vectorSpace] at h6
    rw [edist_comm, eDist_eq_eNorm_sub, ← h5]
    exact eNorm_le_mul_eNorm_of_norm_le (W := EuclideanSpace ℝ (Fin (finrank ℝ E))) h6
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv[Icc 0 1] γ t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, c * edist (adaptedChart I p x) (adaptedChart I p y) :=
        setLIntegral_mono' measurableSet_Icc hbound
    _ = c * edist (adaptedChart I p x) (adaptedChart I p y) := by simp

end Distance

section Volume

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Near `p` the adapted chart at `p` changes the Riemannian volume at most by a given factor
`c > 1`, in both directions. -/
theorem exists_volume_adaptedChart_image_le (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ U ∈ 𝓝 p, U ⊆ (chartAt H p).source ∧ ∀ s ⊆ U, MeasurableSet s →
      volume (adaptedChart I p '' s) ≤ c * riemannianVolume I M s ∧
      riemannianVolume I M s ≤ c * volume (adaptedChart I p '' s) := by
  set ρ : M → ℝ := chartVolumeDensity (I := I) p
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hρ : 0 < ρ p := chartVolumeDensity_pos _ hp
  have hc0 : (0 : ℝ) < c := lt_trans zero_lt_one (by exact_mod_cast hc)
  have hcont : ContinuousAt ρ p := by
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    exact (contMDiffOn_chartVolumeDensity (I := I) (n := 0) p).continuousOn.continuousAt
      ((chartAt H p).open_source.mem_nhds hp)
  have hlow : ρ p / c < ρ p := div_lt_self hρ (by exact_mod_cast hc)
  have hupp : ρ p < c * ρ p := lt_mul_of_one_lt_left hρ (by exact_mod_cast hc)
  refine ⟨_, inter_mem (chart_source_mem_nhds H p)
    (hcont.eventually (Ioo_mem_nhds hlow hupp)), inter_subset_left, fun s hs hsm ↦ ?_⟩
  have hsource : s ⊆ (chartAt H p).source := hs.trans inter_subset_left
  set μ := (finBasis ℝ E).addHaar
  have himage : μ (extChartAt I p '' s) =
      (ENNReal.ofReal (ρ p))⁻¹ * volume (adaptedChart I p '' s) := by
    have h := (exists_equiv_map_addHaar_eq_smul_volume (I := I) p).choose_spec.2
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E))) ↦
      ν (adaptedChart I p '' s)) h
    have h2 : MeasurableEmbedding (adaptedEquiv I p) :=
      (adaptedEquiv I p).toHomeomorph.measurableEmbedding
    have h3 : adaptedEquiv I p ⁻¹' (adaptedChart I p '' s) = extChartAt I p '' s := by
      rw [adaptedChart, image_comp, preimage_image_eq _ (adaptedEquiv I p).injective]
    change Measure.map (adaptedEquiv I p) μ (adaptedChart I p '' s) = _ at h1
    rw [h2.map_apply, h3] at h1
    rw [h1, ← ENNReal.ofReal_inv_of_pos hρ]
    rfl
  have hvol : riemannianVolume I M s =
      ∫⁻ y in extChartAt I p '' s, ENNReal.ofReal (ρ ((extChartAt I p).symm y)) ∂μ := by
    simpa using setLIntegral_riemannianVolume_of_subset (I := I) hsource hsm fun _ ↦ 1
  have hm : MeasurableSet (extChartAt I p '' s) :=
    (measurableSet_image_extChartAt_iff p (by rwa [extChartAt_source])).2 hsm
  have hleft : ∀ x ∈ s, (extChartAt I p).symm (extChartAt I p x) = x := fun x hx ↦
    (extChartAt I p).left_inv (by rw [extChartAt_source]; exact hsource hx)
  have ha0 : ENNReal.ofReal (ρ p) ≠ 0 := by simpa using hρ
  have hcancel : ENNReal.ofReal (ρ p) * μ (extChartAt I p '' s) =
      volume (adaptedChart I p '' s) := by
    rw [himage, ← mul_assoc, ENNReal.mul_inv_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
  constructor
  · have h : ENNReal.ofReal (ρ p / c) * μ (extChartAt I p '' s) ≤ riemannianVolume I M s := by
      rw [hvol, ← setLIntegral_const]
      refine setLIntegral_mono' hm ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hleft x hx]
      exact ENNReal.ofReal_le_ofReal (hs hx).2.1.le
    calc volume (adaptedChart I p '' s)
        = c * (ENNReal.ofReal (ρ p / c) * μ (extChartAt I p '' s)) := by
          rw [← hcancel, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc0.le,
            mul_div_cancel₀ _ hc0.ne']
      _ ≤ c * riemannianVolume I M s := by gcongr
  · rw [hvol, ← hcancel, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc0.le,
      ← setLIntegral_const]
    refine setLIntegral_mono' hm ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hleft x hx]
    exact ENNReal.ofReal_le_ofReal (hs hx).2.2.le

end Volume

end TopComb.MetricVolume
