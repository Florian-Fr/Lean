module

public import TopComb.MetricVolume.AreaFormula
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Continuously differentiable maps between Riemannian manifolds

A continuously differentiable map between Riemannian manifolds is locally Lipschitz for the
Riemannian distances (`locallyLipschitz_of_contMDiff`). So the area formula applies to it, and an
injective continuously differentiable map `f` between manifolds of the same dimension satisfies
`Vol (f s) = ∫ₛ Jac f` (`riemannianVolume_image_eq_lintegral_jacobian`).

The Jacobian at `x` is characterized by the volumes of images under the derivative
(`euclideanHausdorffMeasure_image_mfderiv`, `jacobian_eq_of_forall_image`), and it is the absolute
value of the determinant of the derivative in orthonormal bases (`jacobian_eq_abs_det`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.5.1
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.MetricVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [EMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section Jacobian

omit [FiniteDimensional ℝ F] in
/-- The derivative at `x` multiplies the volume of the dimension of the source by the Jacobian.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 5.5.2.) -/
theorem euclideanHausdorffMeasure_image_mfderiv (f : M → N) (x : M) (X : Set (TangentSpace I x)) :
    letI : MeasurableSpace (TangentSpace I x) := borel _
    letI : MeasurableSpace (TangentSpace J (f x)) := borel _
    haveI : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    haveI : BorelSpace (TangentSpace J (f x)) := ⟨rfl⟩
    (μHE[finrank ℝ E] : Measure (TangentSpace J (f x))) (mfderiv I J f x '' X) =
      ENNReal.ofReal (jacobian I J f x) * (μHE[finrank ℝ E] : Measure (TangentSpace I x)) X := by
  let : MeasurableSpace (TangentSpace I x) := borel _
  let : MeasurableSpace (TangentSpace J (f x)) := borel _
  have : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have : BorelSpace (TangentSpace J (f x)) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have h := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (mfderiv I J f x).toLinearMap X
  rwa [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h

omit [FiniteDimensional ℝ F] in
/-- The Jacobian is the only nonnegative number `r` such that the derivative multiplies the volumes
of measurable sets by `r`. -/
theorem jacobian_eq_of_forall_image (f : M → N) (x : M) {r : ℝ} (hr : 0 ≤ r)
    (h : letI : MeasurableSpace (TangentSpace I x) := borel _
      letI : MeasurableSpace (TangentSpace J (f x)) := borel _
      haveI : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      haveI : BorelSpace (TangentSpace J (f x)) := ⟨rfl⟩
      ∀ X : Set (TangentSpace I x), MeasurableSet X →
        (μHE[finrank ℝ E] : Measure (TangentSpace J (f x))) (mfderiv I J f x '' X) =
          ENNReal.ofReal r * (μHE[finrank ℝ E] : Measure (TangentSpace I x)) X) :
    r = jacobian I J f x := by
  let : MeasurableSpace (TangentSpace I x) := borel _
  have : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hvol : (μHE[finrank ℝ E] : Measure (TangentSpace I x)) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have h1 := (h (Metric.closedBall 0 1) measurableSet_closedBall).symm.trans
    (euclideanHausdorffMeasure_image_mfderiv f x (Metric.closedBall 0 1))
  rw [hvol] at h1
  have h2 := (ENNReal.mul_left_inj (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne).1 h1
  exact (ENNReal.ofReal_eq_ofReal_iff hr (jacobian_nonneg f x)).1 h2

omit [FiniteDimensional ℝ F] in
/-- In orthonormal bases of the tangent spaces the Jacobian is the absolute value of the determinant
of the derivative. -/
theorem jacobian_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι] (f : M → N) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b' : OrthonormalBasis ι ℝ (TangentSpace J (f x))) :
    jacobian I J f x =
      |((mfderiv I J f x).toLinearMap.toMatrix b.toBasis b'.toBasis).det| := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact LinearMap.normDet_eq_norm_det_toMatrix _ b b'

end Jacobian

variable [IsManifold I 1 M] [IsManifold J 1 N] [IsRiemannianManifold I M] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

include I J in
/-- A continuously differentiable map between Riemannian manifolds is locally Lipschitz. -/
theorem locallyLipschitz_of_contMDiff {f : M → N} (hf : ContMDiff I J 1 f) :
    LocallyLipschitz f := by
  intro p
  have hq : ContDiffWithinAt ℝ 1 (adaptedEquiv J (f p) ∘ (extChartAt J (f p)) ∘ f ∘
      (extChartAt I p).symm ∘ (adaptedEquiv I p).symm)
      (adaptedEquiv I p '' range I) (adaptedChart I p p) := by
    have h1 := (contMDiffAt_iff.1 (hf p)).2
    have h2 := (adaptedEquiv J (f p)).contDiff.comp_contDiffWithinAt h1
    refine ContDiffWithinAt.comp (g := adaptedEquiv J (f p) ∘ (extChartAt J (f p)) ∘ f ∘
      (extChartAt I p).symm) (t := range I) _ ?_
      (adaptedEquiv I p).symm.contDiff.contDiffWithinAt ?_
    · rwa [adaptedChart_apply, ContinuousLinearEquiv.symm_apply_apply]
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hx
  obtain ⟨K, t, ht, hL⟩ := hq.exists_lipschitzOnWith
    (I.convex_range.linear_image (adaptedEquiv I p).toLinearMap)
  obtain ⟨U, hU, h₁⟩ := exists_edist_adaptedChart_le (I := I) p one_lt_two
  obtain ⟨V, hV, h₂⟩ := exists_riemannianEDist_le_edist_adaptedChart (I := J) (f p) one_lt_two
  have ht' : adaptedChart I p ⁻¹' t ∈ 𝓝 p := by
    have h1 : Tendsto (adaptedChart I p) (𝓝 p) (𝓝[adaptedEquiv I p '' range I]
        (adaptedChart I p p)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuousOn_adaptedChart p).continuousAt
        (chart_source_mem_nhds H p)).tendsto, .of_forall fun x ↦
          mem_image_of_mem _ (by simp only [extChartAt_coe, Function.comp_apply, mem_range_self])⟩
    exact h1 ht
  refine ⟨2 * (K * 2), U ∩ (f ⁻¹' V ∩ (adaptedChart I p ⁻¹' t ∩ (chartAt H p).source)),
    inter_mem hU (inter_mem (hf.continuous.continuousAt.preimage_mem_nhds hV)
      (inter_mem ht' (chart_source_mem_nhds H p))), fun x hx y hy ↦ ?_⟩
  have hval (z : M) (hz : z ∈ (chartAt H p).source) : (adaptedEquiv J (f p) ∘
      (extChartAt J (f p)) ∘ f ∘ (extChartAt I p).symm ∘ (adaptedEquiv I p).symm)
      (adaptedChart I p z) = adaptedChart J (f p) (f z) := by
    simp only [Function.comp_apply, adaptedChart_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [(extChartAt I p).left_inv (by rwa [extChartAt_source])]
  have h := hL hx.2.2.1 hy.2.2.1
  rw [hval x hx.2.2.2, hval y hy.2.2.2] at h
  calc edist (f x) (f y) ≤ 2 * edist (adaptedChart J (f p) (f x)) (adaptedChart J (f p) (f y)) := by
        rw [IsRiemannianManifold.out (I := J) (f x)]
        exact h₂ _ hx.2.1 _ hy.2.1
    _ ≤ 2 * (K * edist (adaptedChart I p x) (adaptedChart I p y)) := by gcongr
    _ ≤ 2 * (K * (2 * edist x y)) := by
        gcongr
        rw [IsRiemannianManifold.out (I := I) x]
        exact h₁ _ hx.1 _ hy.1
    _ = _ := by push_cast; ring

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace N]

/-- The **change of variables formula** for a continuously differentiable map between Riemannian
manifolds of the same dimension that is injective on the measurable set `s`.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.5.4.) -/
theorem riemannianVolume_image_eq_lintegral_jacobian (hdim : finrank ℝ E = finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J 1 f) {s : Set M} (hs : MeasurableSet s) (hinj : InjOn f s) :
    riemannianVolume J N (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
  rw [lintegral_jacobian_eq_of_injOn (locallyLipschitz_of_contMDiff hf) hs hinj, hdim,
    riemannianVolume_eq_euclideanHausdorffMeasure J N]

end TopComb.MetricVolume
