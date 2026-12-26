module

public import TopComb.MetricVolume.AreaFormula
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Volumes of images under maps with Lipschitz coordinate functions

Let `M` be a Riemannian manifold of dimension `n`, possibly with boundary or corners, and
`f : M → ℝⁿ` a map whose `i`-th coordinate function is `Kᵢ`-Lipschitz.

* `norm_mfderiv_le_of_lipschitzWith`: the derivative of a `K`-Lipschitz map at an interior point has
  norm at most `K`.
* `normDet_le_prod`: **Hadamard's inequality** for linear maps to `ℝⁿ`.
* `jacobian_le_prod`: `Jac f ≤ ∏ᵢ Kᵢ` at the interior points where `f` is differentiable.
* `volume_image_le_prod_mul`: the image of a measurable set `s` has volume at most
  `∏ᵢ Kᵢ · Vol s`.

The last two statements are Proposition 5.5.10 of D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001) and its consequence that is used for the Besikovitch inequality.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti
open scoped ENNReal NNReal Manifold Topology

namespace TopComb.MetricVolume

/-- **Hadamard's inequality**: if the `i`-th coordinate of a linear map from an `n`-dimensional
inner product space to `ℝⁿ` has norm at most `K i`, then the map multiplies volumes at most by the
product of the numbers `K i`. -/
theorem normDet_le_prod {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {n : ℕ} (hn : finrank ℝ U = n) (A : U →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {K : Fin n → ℝ} (h : ∀ i v, |A v i| ≤ K i * ‖v‖) : A.normDet ≤ ∏ i, K i := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)) := inferInstance
  let bu : OrthonormalBasis (Fin n) ℝ U := (stdOrthonormalBasis ℝ U).reindex (finCongr hn)
  let bv := EuclideanSpace.basisFun (Fin n) ℝ
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  set T := A.toMatrix bu.toBasis bv.toBasis
  have hT : ∀ i j, T i j = A (bu j) i := fun i j ↦ by simp [T, LinearMap.toMatrix_apply, bv]
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := bv.toBasis.orientation
  let r : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (T i)
  have hr : ∀ i, ‖r i‖ ≤ K i := by
    intro i
    set w : U := bu.repr.symm (r i)
    have hw : ‖w‖ = ‖r i‖ := bu.repr.symm.norm_map _
    have hA : A w i = ‖r i‖ ^ 2 := by
      have : w = ∑ j, T i j • bu j := (bu.sum_repr_symm (r i)).symm
      rw [this, _root_.map_sum, EuclideanSpace.norm_sq_eq]
      simp [r, hT, sq]
    have h1 := (le_abs_self _).trans (h i w)
    rw [hA, hw] at h1
    rcases (norm_nonneg (r i)).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using (abs_nonneg _).trans (h i (bu i))
    · nlinarith
  calc A.normDet = |T.det| := by
        rw [A.normDet_eq_norm_det_toMatrix bu bv, Real.norm_eq_abs]
    _ = |o.volumeForm r| := by
        rw [o.volumeForm_robust' bv, Basis.det_apply, ← Matrix.det_transpose T]
        congr 2
    _ ≤ ∏ i, ‖r i‖ := o.abs_volumeForm_apply_le r
    _ ≤ ∏ i, K i := by gcongr with i; exact hr i

/-- The standard Riemannian metric of an inner product space is continuous. -/
theorem isContinuousRiemannianBundle_vectorSpace (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  ⟨⟨_, (riemannianMetricVectorSpace F).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The derivative of a `K`-Lipschitz map at an interior point of a Riemannian manifold has norm at
most `K`. -/
theorem norm_mfderiv_le_of_lipschitzWith {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {K : ℝ≥0} (hf : LipschitzWith K f) {x : M} (hx : I.IsInteriorPoint x)
    (hd : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    norm (E := F) (mfderiv I 𝓘(ℝ, F) f x v) ≤ K * ‖v‖ := by
  let 𝔼 := EuclideanSpace ℝ (Fin (finrank ℝ E))
  have hrange : range I ∈ 𝓝 (extChartAt I x x) := range_mem_nhds_isInteriorPoint hx
  let L : 𝔼 →L[ℝ] E := (adaptedEquiv I x).symm.toContinuousLinearMap
  let g : 𝔼 → F := fun z ↦ f ((extChartAt I x).symm (L z))
  have hLx : L (adaptedChart I x x) = extChartAt I x x := (adaptedEquiv I x).symm_apply_apply _
  have hgf : ∀ y ∈ (chartAt H x).source, g (adaptedChart I x y) = f y := fun y hy ↦ by
    change f ((extChartAt I x).symm ((adaptedEquiv I x).symm (adaptedEquiv I x _))) = f y
    rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv]
    rwa [extChartAt_source]
  have hgd : DifferentiableAt ℝ g (adaptedChart I x x) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) :=
      (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x)).mdifferentiableAt hrange
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ (extChartAt I x).symm)
        (extChartAt I x x) := by
      refine MDifferentiableAt.comp _ ?_ h1
      rwa [extChartAt_to_inv]
    have h3 := h2.differentiableAt
    rw [← hLx] at h3
    exact h3.comp (adaptedChart I x x) L.differentiableAt
  -- the bound up to a factor close to one
  have key : ∀ c : ℝ≥0, 1 < c →
      ENNReal.ofReal (norm (E := F) (mfderiv I 𝓘(ℝ, F) f x v)) ≤
        (c : ℝ≥0∞) ^ 2 * ENNReal.ofReal (K * ‖v‖) := by
    intro c hc
    obtain ⟨U, hU, hUe⟩ := exists_riemannianEDist_le_edist_adaptedChart (I := I) x hc
    have hnhds : adaptedChart I x '' (U ∩ (chartAt H x).source) ∈ 𝓝 (adaptedChart I x x) := by
      have h1 : extChartAt I x '' (U ∩ (chartAt H x).source) ∈ 𝓝 (extChartAt I x x) :=
        extChartAt_image_nhds_mem_nhds_of_mem_interior_range (mem_extChartAt_source x)
          (mem_interior_iff_mem_nhds.2 hrange) (inter_mem hU (chart_source_mem_nhds H x))
      rw [show adaptedChart I x = adaptedEquiv I x ∘ extChartAt I x from rfl, image_comp]
      exact (adaptedEquiv I x).toHomeomorph.isOpenMap.image_mem_nhds h1
    have hL : LipschitzOnWith (K * c) g (adaptedChart I x '' (U ∩ (chartAt H x).source)) := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      rw [hgf y hy.2, hgf z hz.2, ENNReal.coe_mul, mul_assoc]
      refine (hf y z).trans ?_
      gcongr
      rw [IsRiemannianManifold.out (I := I) y]
      exact hUe y hy.1 z hz.1
    have hD : ‖fderiv ℝ g (adaptedChart I x x)‖ ≤ (K * c : ℝ≥0) :=
      hgd.hasFDerivAt.le_of_lipschitzOn hnhds hL
    have hcomp : mfderiv I 𝓘(ℝ, F) f x = mfderiv I 𝓘(ℝ, F) (g ∘ adaptedChart I x) x := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [chart_source_mem_nhds H x] with y hy using (hgf y hy).symm
    rw [mfderiv_comp x hgd.mdifferentiableAt (mdifferentiableAt_adaptedChart
      (mem_chart_source H x)), mfderiv_eq_fderiv] at hcomp
    let w : 𝔼 := mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I x) x v
    have hw : ‖w‖ ≤ c * ‖v‖ := by
      have h := (eventually_norm_mfderiv_adaptedChart_le (I := I) x
        (c := c) (by exact_mod_cast hc)).self_of_nhds v
      rwa [norm_tangentSpace_vectorSpace] at h
    have hv : mfderiv I 𝓘(ℝ, F) f x v = fderiv ℝ g (adaptedChart I x x) w :=
      congrArg (fun T ↦ T v) hcomp
    rw [hv, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow c.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖fderiv ℝ g (adaptedChart I x x) w‖ ≤ (K * c : ℝ≥0) * (c * ‖v‖) :=
          ContinuousLinearMap.le_of_opNorm_le_of_le _ hD hw
      _ = _ := by push_cast; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_of_forall_le_pow_mul key)

omit [IsManifold I 1 M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The Jacobian of a map to a Euclidean space is the determinant of its derivative as a linear map
to that space. -/
theorem jacobian_eq_normDet {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : M → F)
    (x : M) :
    haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    jacobian I 𝓘(ℝ, F) f x =
      LinearMap.normDet (V := F) (mfderiv I 𝓘(ℝ, F) f x).toLinearMap := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have h (v : TangentSpace I x) : ‖mfderiv I 𝓘(ℝ, F) f x v‖ =
      norm (E := F) (mfderiv I 𝓘(ℝ, F) f x v) := norm_tangentSpace_vectorSpace
  apply le_antisymm
  · have h1 : jacobian I 𝓘(ℝ, F) f x ≤ ((1 : ℝ≥0) : ℝ) ^ finrank ℝ (TangentSpace I x) *
        LinearMap.normDet (V := F) (mfderiv I 𝓘(ℝ, F) f x).toLinearMap :=
      normDet_le_pow_mul_normDet fun v ↦ by rw [NNReal.coe_one, one_mul]; exact (h v).le
    simpa using h1
  · have h1 : LinearMap.normDet (V := F) (mfderiv I 𝓘(ℝ, F) f x).toLinearMap ≤
        ((1 : ℝ≥0) : ℝ) ^ finrank ℝ (TangentSpace I x) * jacobian I 𝓘(ℝ, F) f x :=
      normDet_le_pow_mul_normDet fun v ↦ by rw [NNReal.coe_one, one_mul]; exact (h v).ge
    simpa using h1

/-- If the `i`-th coordinate function of `f : M → ℝⁿ`, where `n = dim M`, is `Kᵢ`-Lipschitz, then
the Jacobian of `f` is at most `∏ᵢ Kᵢ` at every interior point at which `f` is differentiable.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 5.5.10.) -/
theorem jacobian_le_prod {n : ℕ} (hn : finrank ℝ E = n) {f : M → EuclideanSpace ℝ (Fin n)}
    {K : Fin n → ℝ≥0} (hf : ∀ i, LipschitzWith (K i) fun x ↦ f x i) {x : M}
    (hx : I.IsInteriorPoint x) (hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x) :
    jacobian I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ≤ ∏ i, (K i : ℝ) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [jacobian_eq_normDet]
  refine normDet_le_prod (U := TangentSpace I x) hn
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x).toLinearMap fun i v ↦ ?_
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) P (f x) :=
    P.mdifferentiableAt
  have h := norm_mfderiv_le_of_lipschitzWith (f := P ∘ f) (hf i) hx (hP.comp x hd) v
  rw [mfderiv_comp x hP hd, ContinuousLinearMap.mfderiv_eq] at h
  exact h

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- If the `i`-th coordinate function of `f : M → ℝⁿ`, where `n = dim M`, is `Kᵢ`-Lipschitz, then
the image of a measurable set `s` has volume at most `∏ᵢ Kᵢ · Vol s`. -/
theorem volume_image_le_prod_mul {n : ℕ} (hn : finrank ℝ E = n)
    {f : M → EuclideanSpace ℝ (Fin n)} {K : Fin n → ℝ≥0}
    (hf : ∀ i, LipschitzWith (K i) fun x ↦ f x i) {s : Set M} (hs : MeasurableSet s) :
    volume (f '' s) ≤ (∏ i, (K i : ℝ≥0∞)) * riemannianVolume I M s := by
  have := isContinuousRiemannianBundle_vectorSpace (EuclideanSpace ℝ (Fin n))
  have hf' : LocallyLipschitz f := by
    have h1 : LipschitzWith (Finset.univ.sup K) fun x i ↦ f x i := fun x y ↦
      edist_pi_le_iff.2 fun i ↦ (hf i x y).trans
          (by gcongr; exact Finset.le_sup (Finset.mem_univ i))
    exact ((PiLp.lipschitzWith_toLp 2 _).comp h1).locallyLipschitz
  have h0 : ∀ᵐ x ∂riemannianVolume I M, I.IsInteriorPoint x := by
    borelize E
    have := (TauCeti.isNullSet_boundary (I := I) (M := M))
    filter_upwards [compl_mem_ae_iff.2 (isNullSet_iff_riemannianVolume_eq_zero.1 this)] with x hx
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx
  calc volume (f '' s) = μHE[finrank ℝ E] (f '' s) := by
        rw [hn, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (jacobian I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x)
          ∂riemannianVolume I M :=
        euclideanHausdorffMeasure_image_le_lintegral_jacobian hf' hs
    _ ≤ ∫⁻ _ in s, ∏ i, (K i : ℝ≥0∞) ∂riemannianVolume I M := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [h0, ae_mdifferentiableAt_of_locallyLipschitz (I := I)
          (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hf'] with x hx hd
        refine (ENNReal.ofReal_le_ofReal (jacobian_le_prod hn hf hx hd)).trans_eq ?_
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (K i).coe_nonneg]
        simp
    _ = _ := by rw [setLIntegral_const]

end Manifold

/-- If the coordinate functions of a `C¹` map `f : M → ℝⁿ`, where `n = dim M`, have differentials of
norm at most one, then `f` does not increase volumes. The distance of `M` does not enter. -/
theorem volume_image_le_of_norm_mfderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {n : ℕ} (hn : finrank ℝ E = n)
    {f : M → EuclideanSpace ℝ (Fin n)} (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 fun x ↦ f x i)
    (h : ∀ i x v, norm (E := ℝ) (mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ f x i) x v) ≤ ‖v‖)
    {s : Set M} (hs : MeasurableSet s) :
    volume (f '' s) ≤ riemannianVolume I M s := by
  let : EMetricSpace M := .ofRiemannianMetric I M
  have hL (i : Fin n) : LipschitzWith 1 fun x ↦ f x i := fun x y ↦ by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)) (f x i)]
    refine Manifold.riemannianEDist_le_mul (hf i) one_ne_zero (fun x v ↦ ?_) x y
    rw [NNReal.coe_one, one_mul, norm_tangentSpace_vectorSpace]
    exact h i x v
  simpa using volume_image_le_prod_mul (I := I) hn hL hs

end TopComb.MetricVolume
