module

public import TopComb.MetricVolume.HausdorffVolume
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The area formula for Lipschitz maps between Riemannian manifolds

Let `f : M → N` be a locally Lipschitz map between Riemannian manifolds with continuous metrics,
possibly with boundary or corners, and let `m` be the dimension of `M`. The *Jacobian* `jacobian I J
f x` of `f` at `x` is the factor by which the derivative of `f` at `x` multiplies `m`-dimensional
volume; it does not have a sign.

* `lintegral_jacobian_eq_lintegral_encard`: the **area formula**
  `∫ₛ Jac f = ∫ #(s ∩ f⁻¹ {y}) d μHE[m](y)` for measurable `s`.
* `lintegral_jacobian_eq_of_injOn`: the change of variables formula, if `f` is injective on `s`.
* `euclideanHausdorffMeasure_image_le_lintegral_jacobian`: the image of `s` has volume at most
  `∫ₛ Jac f`.
* `ae_mdifferentiableAt_of_locallyLipschitz`: **Rademacher's theorem**, for maps between manifolds.
* `normDet_le_pow_mul_normDet`: comparison of the determinants of two linear maps.

The dimension of `N` need not be that of `M`. For equal dimensions the measure `μHE[m]` on `N` is
the Riemannian volume (`riemannianVolume_eq_euclideanHausdorffMeasure`), and the statements are
Theorems 5.5.4, 5.5.7, 5.5.8 and Corollary 5.5.9 of D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001).

The proof transports the area formula of Euclidean space to the manifolds with the adapted charts,
which change volumes, distances and Jacobians by factors close to one.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti
open scoped ENNReal NNReal Manifold Topology

namespace TopComb.MetricVolume

section Linear

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- If `‖A v‖ ≤ c ‖B v‖` for all `v`, then `A` multiplies volumes at most by `c ^ dim` times the
factor of `B`. -/
theorem normDet_le_pow_mul_normDet {A : U →ₗ[ℝ] V} {B : U →ₗ[ℝ] W} {c : ℝ≥0}
    (h : ∀ v, ‖A v‖ ≤ c * ‖B v‖) : A.normDet ≤ c ^ finrank ℝ U * B.normDet := by
  borelize U V W
  have h1 := euclideanHausdorffMeasure_image_le_image (f := A) (g := B) (K := c)
    (s := Metric.ball (0 : U) 1) (fun x _ y _ ↦ by
      rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub, ← map_sub]
      exact eNorm_le_mul_eNorm_of_norm_le (h _)) (finrank ℝ U)
  rw [LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume,
    LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, ← mul_assoc,
    ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos _ _ one_pos).ne'
      measure_ball_lt_top.ne, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow c.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (LinearMap.normDet_nonneg _))).1 h1

end Linear

section Transfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ψ : X → Y} {V : Set X}
  {μ : Measure X} {ν : Measure Y} {C : ℝ≥0∞}

/-- Substitution for a measurable embedding of a measurable subset. -/
theorem setLIntegral_comp_eq_lintegral_map_comap (hV : MeasurableSet V)
    (hψ : MeasurableEmbedding (V.domRestrict ψ)) (g : Y → ℝ≥0∞) :
    ∫⁻ x in V, g (ψ x) ∂μ =
      ∫⁻ y, g y ∂((μ.comap ((↑) : V → X)).map (V.domRestrict ψ)) := by
  rw [hψ.lintegral_map, ← lintegral_subtype_comap hV]
  rfl

theorem map_comap_apply (hV : MeasurableSet V) (hψ : MeasurableEmbedding (V.domRestrict ψ))
    (T : Set Y) :
    (μ.comap ((↑) : V → X)).map (V.domRestrict ψ) T = μ (V ∩ ψ ⁻¹' T) := by
  rw [hψ.map_apply, (MeasurableEmbedding.subtype_coe hV).comap_apply]
  congr 1
  ext x
  simp [Set.domRestrict_apply, and_comm]

theorem measurableSet_inter_preimage (hV : MeasurableSet V)
    (hψ : MeasurableEmbedding (V.domRestrict ψ)) {T : Set Y} (hT : MeasurableSet T) :
    MeasurableSet (V ∩ ψ ⁻¹' T) := by
  have h := hV.subtype_image (hψ.measurable hT)
  convert h using 1
  ext x
  simp [Set.domRestrict_apply, and_comm]

/-- If `μ s ≤ C ν (ψ '' s)` for all measurable `s ⊆ V`, then the integral of a function over the
image of `V` bounds the integral over `V`. No measurability of the function is needed. -/
theorem setLIntegral_comp_le_mul (hV : MeasurableSet V)
    (hψ : MeasurableEmbedding (V.domRestrict ψ))
    (h : ∀ s ⊆ V, MeasurableSet s → μ s ≤ C * ν (ψ '' s)) (g : Y → ℝ≥0∞) :
    ∫⁻ x in V, g (ψ x) ∂μ ≤ C * ∫⁻ y in ψ '' V, g y ∂ν := by
  rw [setLIntegral_comp_eq_lintegral_map_comap hV hψ, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' (Measure.le_iff.2 fun T hT ↦ ?_) le_rfl
  rw [smul_apply, smul_eq_mul, map_comap_apply hV hψ, Measure.restrict_apply hT, inter_comm T,
    ← image_inter_preimage]
  exact h _ inter_subset_left (measurableSet_inter_preimage hV hψ hT)

/-- If `ν (ψ '' s) ≤ C μ s` for all measurable `s ⊆ V`, then the integral of a function over `V`
bounds the integral over the image of `V`. No measurability of the function is needed. -/
theorem setLIntegral_image_le_mul (hV : MeasurableSet V)
    (hψ : MeasurableEmbedding (V.domRestrict ψ))
    (h : ∀ s ⊆ V, MeasurableSet s → ν (ψ '' s) ≤ C * μ s) (g : Y → ℝ≥0∞) :
    ∫⁻ y in ψ '' V, g y ∂ν ≤ C * ∫⁻ x in V, g (ψ x) ∂μ := by
  rw [setLIntegral_comp_eq_lintegral_map_comap hV hψ, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' (Measure.le_iff.2 fun T hT ↦ ?_) le_rfl
  rw [smul_apply, smul_eq_mul, map_comap_apply hV hψ, Measure.restrict_apply hT, inter_comm T,
    ← image_inter_preimage]
  exact h _ inter_subset_left (measurableSet_inter_preimage hV hψ hT)

/-- Almost everywhere measurability is transported by an embedding that does not decrease
measures by more than a constant factor. -/
theorem aemeasurable_comp_restrict (hV : MeasurableSet V)
    (hψ : MeasurableEmbedding (V.domRestrict ψ))
    (h : ∀ s ⊆ V, MeasurableSet s → μ s ≤ C * ν (ψ '' s)) {g : Y → ℝ≥0∞} (hg : AEMeasurable g ν) :
    AEMeasurable (fun x ↦ g (ψ x)) (μ.restrict V) := by
  rw [aemeasurable_restrict_iff_comap_subtype hV]
  refine (hψ.aemeasurable_map_iff (g := g)).1 (hg.mono_ac ?_)
  refine AbsolutelyContinuous.mk fun T hT h0 ↦ ?_
  rw [map_comap_apply hV hψ]
  refine nonpos_iff_eq_zero.1
    ((h _ inter_subset_left (measurableSet_inter_preimage hV hψ hT)).trans ?_)
  rw [measure_mono_null (image_subset_iff.2 inter_subset_right) h0, mul_zero]

end Transfer

section Jacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The (nonnegative) **Jacobian** of a map between Riemannian manifolds: the factor by which the
derivative at `x` multiplies volume of the dimension of the source. It is zero where the derivative
is not injective. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 5.5.2.) -/
noncomputable def jacobian (f : M → N) (x : M) : ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  (mfderiv I J f x).toLinearMap.normDet

variable {I J}

theorem jacobian_nonneg (f : M → N) (x : M) : 0 ≤ jacobian I J f x :=
  LinearMap.normDet_nonneg _

end Jacobian

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [EMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [FiniteDimensional ℝ F]
  [IsManifold I 1 M] [IsManifold J 1 N] [IsRiemannianManifold I M] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

local notation "𝔼" => EuclideanSpace ℝ (Fin (finrank ℝ E))
local notation "𝔽" => EuclideanSpace ℝ (Fin (finrank ℝ F))

/-- Near a point a locally Lipschitz map between manifolds is, in the adapted charts, the
restriction of a Lipschitz map between Euclidean spaces. -/
theorem exists_lipschitzWith_adaptedChart_comp {f : M → N} (hf : LocallyLipschitz f) (p : M) :
    ∃ U ∈ 𝓝 p, U ⊆ (chartAt H p).source ∧ MapsTo f U (chartAt H' (f p)).source ∧
      ∃ (K : ℝ≥0) (G : 𝔼 → 𝔽), LipschitzWith K G ∧
        ∀ x ∈ U, G (adaptedChart I p x) = adaptedChart J (f p) (f x) := by
  obtain ⟨K, U₁, hU₁, h₁⟩ := hf p
  obtain ⟨U₂, hU₂, h₂⟩ := exists_riemannianEDist_le_edist_adaptedChart (I := I) p one_lt_two
  obtain ⟨V, hV, h₃⟩ := exists_edist_adaptedChart_le (I := J) (f p) one_lt_two
  set U := U₁ ∩ U₂ ∩ (f ⁻¹' (V ∩ (chartAt H' (f p)).source) ∩ (chartAt H p).source)
  have hU : U ∈ 𝓝 p := inter_mem (inter_mem hU₁ hU₂) (inter_mem
    (hf.continuous.continuousAt.preimage_mem_nhds (inter_mem hV (chart_source_mem_nhds H' _)))
    (chart_source_mem_nhds H p))
  refine ⟨U, hU, fun x hx ↦ hx.2.2, fun x hx ↦ hx.2.1.2, ?_⟩
  have : Nonempty M := ⟨p⟩
  have hinj : InjOn (adaptedChart I p) U := (injOn_adaptedChart p).mono fun x hx ↦ hx.2.2
  have hinv := hinj.leftInvOn_invFunOn
  have hL : LipschitzOnWith (2 * (K * 2))
      (adaptedChart J (f p) ∘ f ∘ Function.invFunOn (adaptedChart I p) U)
      (adaptedChart I p '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, hinv hx, hinv hy]
    calc edist (adaptedChart J (f p) (f x)) (adaptedChart J (f p) (f y))
        ≤ 2 * edist (f x) (f y) := by
          rw [IsRiemannianManifold.out (I := J) (f x)]
          exact h₃ _ hx.2.1.1 _ hy.2.1.1
      _ ≤ 2 * (K * edist x y) := by gcongr; exact h₁ hx.1.1 hy.1.1
      _ ≤ 2 * (K * (2 * edist (adaptedChart I p x) (adaptedChart I p y))) := by
          gcongr
          rw [IsRiemannianManifold.out (I := I) x]
          exact h₂ _ hx.1.2 _ hy.1.2
      _ = _ := by push_cast; ring
  obtain ⟨G, hG, hGe⟩ := hL.extend_finite_dimension
  refine ⟨_, G, hG, fun x hx ↦ ?_⟩
  rw [← hGe (mem_image_of_mem _ hx)]
  simp only [Function.comp_apply, hinv hx]

omit [IsRiemannianManifold I M] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- At a point where the Euclidean model of `f` is differentiable, `f` is differentiable, and the
Jacobians agree up to a factor close to one. -/
theorem mdifferentiableAt_and_jacobian_bounds {f : M → N} {p x : M} {U : Set M} {G : 𝔼 → 𝔽}
    {c : ℝ≥0} (hU : U ∈ 𝓝 x) (hUs : U ⊆ (chartAt H p).source)
    (hUf : MapsTo f U (chartAt H' (f p)).source)
    (hG : ∀ y ∈ U, G (adaptedChart I p y) = adaptedChart J (f p) (f y))
    (hGd : DifferentiableAt ℝ G (adaptedChart I p x))
    (h₁ : ∀ v : TangentSpace I x, ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖ ≤ c * ‖v‖)
    (h₂ : ∀ v : TangentSpace I x, ‖v‖ ≤ c * ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖)
    (h₃ : ∀ v : TangentSpace J (f x),
      ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) v‖ ≤ c * ‖v‖)
    (h₄ : ∀ v : TangentSpace J (f x),
      ‖v‖ ≤ c * ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) v‖) :
    MDifferentiableAt I J f x ∧
      jacobian I J f x ≤
        c ^ (2 * finrank ℝ E) * (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ∧
      (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ≤
        c ^ (2 * finrank ℝ E) * jacobian I J f x := by
  have hx : x ∈ U := mem_of_mem_nhds hU
  have hGm : MDifferentiableAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔽) G (adaptedChart I p x) := hGd.mdifferentiableAt
  have hψ := mdifferentiableAt_adaptedChart (I := I) (hUs hx)
  have hψ' := mdifferentiableAt_adaptedChart (I := J) (hUf hx)
  have heq : adaptedChart J (f p) ∘ f =ᶠ[𝓝 x] G ∘ adaptedChart I p := by
    filter_upwards [hU] with y hy using (hG y hy).symm
  have hcomp : MDifferentiableAt I 𝓘(ℝ, 𝔽) (adaptedChart J (f p) ∘ f) x :=
    (hGm.comp x hψ).congr_of_eventuallyEq heq
  have hfd : MDifferentiableAt I J f x := by
    have hg : MDifferentiableAt I 𝓘(ℝ, F) (extChartAt J (f p) ∘ f) x := by
      refine ((adaptedEquiv J (f p)).symm.toContinuousLinearMap.mdifferentiableAt.comp x
        hcomp).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      exact ((adaptedEquiv J (f p)).symm_apply_apply _).symm
    have hs : MDifferentiableWithinAt 𝓘(ℝ, F) J (extChartAt J (f p)).symm (range J)
        ((extChartAt J (f p) ∘ f) x) :=
      mdifferentiableWithinAt_extChartAt_symm
        ((extChartAt J (f p)).map_source (by rw [extChartAt_source]; exact hUf hx))
    have h := hs.comp x (s := univ) hg.mdifferentiableWithinAt fun y _ ↦ mem_range_self _
    rw [mdifferentiableWithinAt_univ] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    exact ((extChartAt J (f p)).left_inv (by rw [extChartAt_source]; exact hUf hy)).symm
  refine ⟨hfd, ?_⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : TangentSpace I x →L[ℝ] 𝔼 := mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x
  have hP : ∀ v, ‖P v‖ = ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖ := fun v ↦
    (norm_tangentSpace_vectorSpace (v := mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v)).symm
  set D := fderiv ℝ G (adaptedChart I p x)
  set A := mfderiv I J f x
  have hB : ∀ v, ‖D (P v)‖ = ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) (A v)‖ := by
    intro v
    have h : mfderiv I 𝓘(ℝ, 𝔽) (adaptedChart J (f p) ∘ f) x =
        mfderiv I 𝓘(ℝ, 𝔽) (G ∘ adaptedChart I p) x := heq.mfderiv_eq
    rw [mfderiv_comp x hψ' hfd, mfderiv_comp x hGm hψ, mfderiv_eq_fderiv] at h
    have h' := congrArg (fun T ↦ T v) h
    rw [norm_tangentSpace_vectorSpace]
    exact congrArg (fun w : 𝔽 ↦ ‖w‖) h'.symm
  have hm : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hBn : (D.toLinearMap ∘ₗ P.toLinearMap).normDet = D.toLinearMap.normDet *
      P.toLinearMap.normDet := LinearMap.normDet_comp_of_finrank_eq _ _ (by simp [hm])
  have hP1 : P.toLinearMap.normDet ≤ c ^ finrank ℝ E := by
    have h := normDet_le_pow_mul_normDet (A := P.toLinearMap)
      (B := (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x)) (c := c)
      fun v ↦ (hP v).trans_le (h₁ v)
    rwa [LinearMap.normDet_id, mul_one, hm] at h
  have hP2 : 1 ≤ c ^ finrank ℝ E * P.toLinearMap.normDet := by
    have h := normDet_le_pow_mul_normDet (B := P.toLinearMap)
      (A := (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x)) (c := c)
      fun v ↦ by
        change ‖v‖ ≤ c * ‖P v‖
        rw [hP]; exact h₂ v
    rwa [LinearMap.normDet_id, hm] at h
  have hA1 : jacobian I J f x ≤ c ^ finrank ℝ E * (D.toLinearMap ∘ₗ P.toLinearMap).normDet :=
    normDet_le_pow_mul_normDet (A := A.toLinearMap) fun v ↦ by
      change ‖A v‖ ≤ c * ‖D (P v)‖
      rw [hB]; exact h₄ _
  have hA2 : (D.toLinearMap ∘ₗ P.toLinearMap).normDet ≤ c ^ finrank ℝ E * jacobian I J f x :=
    normDet_le_pow_mul_normDet (B := A.toLinearMap) fun v ↦ by
      change ‖D (P v)‖ ≤ c * ‖A v‖
      rw [hB]; exact h₃ _
  have hD0 := LinearMap.normDet_nonneg D.toLinearMap
  rw [hBn] at hA1 hA2
  constructor
  · calc jacobian I J f x
        ≤ c ^ finrank ℝ E * (D.toLinearMap.normDet * P.toLinearMap.normDet) := hA1
      _ ≤ c ^ finrank ℝ E * (D.toLinearMap.normDet * c ^ finrank ℝ E) := by gcongr
      _ = c ^ (2 * finrank ℝ E) * D.toLinearMap.normDet := by ring
  · calc D.toLinearMap.normDet = D.toLinearMap.normDet * 1 := (mul_one _).symm
      _ ≤ D.toLinearMap.normDet * (c ^ finrank ℝ E * P.toLinearMap.normDet) := by gcongr
      _ = c ^ finrank ℝ E * (D.toLinearMap.normDet * P.toLinearMap.normDet) := by ring
      _ ≤ c ^ finrank ℝ E * (c ^ finrank ℝ E * jacobian I J f x) := by gcongr
      _ = c ^ (2 * finrank ℝ E) * jacobian I J f x := by ring

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [MeasurableSpace N] [BorelSpace N]

/-- The area formula near a point, up to a factor close to one. -/
theorem exists_area_bounds {f : M → N} (hf : LocallyLipschitz f) (p : M) {c : ℝ≥0} (hc : 1 < c) :
    ∃ U ∈ 𝓝 p, ∀ s ⊆ U, MeasurableSet s →
      (∀ᵐ x ∂(riemannianVolume I M).restrict s, MDifferentiableAt I J f x) ∧
      AEMeasurable (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] ∧
      ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M ≤
        (c : ℝ≥0∞) ^ (3 * finrank ℝ E + 1) *
          ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] ∧
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] ≤
        (c : ℝ≥0∞) ^ (3 * finrank ℝ E + 1) *
          ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
  set m := finrank ℝ E with hm
  have hc' : (1 : ℝ) < c := hc
  -- the neighbourhoods on which the charts are almost isometric
  obtain ⟨U₀, hU₀, hU₀s, hU₀f, K, G, hG, hGe⟩ := exists_lipschitzWith_adaptedChart_comp
    (I := I) (J := J) hf p
  obtain ⟨U₁, hU₁, hU₁s, hvol⟩ := exists_volume_adaptedChart_image_le (I := I) p hc
  obtain ⟨V₁, hV₁, hdist₁⟩ := exists_edist_adaptedChart_le (I := J) (f p) hc
  obtain ⟨V₂, hV₂, hdist₂⟩ := exists_riemannianEDist_le_edist_adaptedChart (I := J) (f p) hc
  set W : Set N := interior (V₁ ∩ V₂ ∩ (chartAt H' (f p)).source)
  have hW : W ∈ 𝓝 (f p) :=
    interior_mem_nhds.2 (inter_mem (inter_mem hV₁ hV₂) (chart_source_mem_nhds H' _))
  have hWsub : W ⊆ V₁ ∩ V₂ ∩ (chartAt H' (f p)).source := interior_subset
  have hWm : MeasurableSet W := isOpen_interior.measurableSet
  have hφ := measurableEmbedding_adaptedChart (I := J) (p := f p) hWm fun y hy ↦ (hWsub hy).2
  have hφinj : InjOn (adaptedChart J (f p)) W :=
    (injOn_adaptedChart (f p)).mono fun y hy ↦ (hWsub hy).2
  have hν₁ : ∀ s ⊆ W, MeasurableSet s →
      (μHE[m] : Measure N) s ≤ (c : ℝ≥0∞) ^ m * μHE[m] (adaptedChart J (f p) '' s) :=
    fun s hs _ ↦ euclideanHausdorffMeasure_le_of_edist_le (fun x hx y hy ↦ by
      rw [IsRiemannianManifold.out (I := J) x]
      exact hdist₂ _ (hWsub (hs hx)).1.2 _ (hWsub (hs hy)).1.2) m
  have hν₂ : ∀ s ⊆ W, MeasurableSet s →
      μHE[m] (adaptedChart J (f p) '' s) ≤ (c : ℝ≥0∞) ^ m * (μHE[m] : Measure N) s :=
    fun s hs _ ↦ by
      simpa using euclideanHausdorffMeasure_image_le_image (g := id) (s := s) (fun x hx y hy ↦ by
        rw [id, id, IsRiemannianManifold.out (I := J) x]
        exact hdist₁ _ (hWsub (hs hx)).1.1 _ (hWsub (hs hy)).1.1) m
  -- the neighbourhood of `p`
  have hderiv := (eventually_norm_mfderiv_adaptedChart_le (I := I) p hc').and
    (eventually_norm_le_mfderiv_adaptedChart (I := I) p hc')
  have hderiv' := hf.continuous.continuousAt.eventually
    ((eventually_norm_mfderiv_adaptedChart_le (I := J) (f p) hc').and
      (eventually_norm_le_mfderiv_adaptedChart (I := J) (f p) hc'))
  set U : Set M := interior (U₀ ∩ U₁ ∩ f ⁻¹' W ∩ {x | (∀ v : TangentSpace I x,
      ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖ ≤ c * ‖v‖) ∧ ∀ v : TangentSpace I x,
      ‖v‖ ≤ c * ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖} ∩
    {x | (∀ v : TangentSpace J (f x),
      ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) v‖ ≤ c * ‖v‖) ∧
      ∀ v : TangentSpace J (f x),
      ‖v‖ ≤ c * ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) v‖})
  have hU : U ∈ 𝓝 p := interior_mem_nhds.2 (inter_mem (inter_mem (inter_mem (inter_mem hU₀ hU₁)
    (hf.continuous.continuousAt.preimage_mem_nhds hW)) hderiv) hderiv')
  have hUsub := interior_subset (s := U₀ ∩ U₁ ∩ f ⁻¹' W ∩ {x | (∀ v : TangentSpace I x,
      ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖ ≤ c * ‖v‖) ∧ ∀ v : TangentSpace I x,
      ‖v‖ ≤ c * ‖mfderiv I 𝓘(ℝ, 𝔼) (adaptedChart I p) x v‖} ∩
    {x | (∀ v : TangentSpace J (f x),
      ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) v‖ ≤ c * ‖v‖) ∧
      ∀ v : TangentSpace J (f x),
      ‖v‖ ≤ c * ‖mfderiv J 𝓘(ℝ, 𝔽) (adaptedChart J (f p)) (f x) v‖})
  have hUo : IsOpen U := isOpen_interior
  have hpoint : ∀ x ∈ U, DifferentiableAt ℝ G (adaptedChart I p x) →
      MDifferentiableAt I J f x ∧
      jacobian I J f x ≤
        c ^ (2 * m) * (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ∧
      (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ≤
        c ^ (2 * m) * jacobian I J f x := fun x hx hd ↦
    mdifferentiableAt_and_jacobian_bounds (hUo.mem_nhds hx)
      (fun y hy ↦ hU₀s (hUsub hy).1.1.1.1) (fun y hy ↦ hU₀f (hUsub hy).1.1.1.1)
      (fun y hy ↦ hGe y (hUsub hy).1.1.1.1) hd
      (hUsub hx).1.2.1 (hUsub hx).1.2.2 (hUsub hx).2.1 (hUsub hx).2.2
  refine ⟨U, hU, fun s hs hsm ↦ ?_⟩
  have hsource : s ⊆ (chartAt H p).source := fun x hx ↦ hU₀s (hUsub (hs hx)).1.1.1.1
  have hψ := measurableEmbedding_adaptedChart (I := I) hsm hsource
  have hψinj : InjOn (adaptedChart I p) s := (injOn_adaptedChart p).mono hsource
  have hvol₁ : ∀ t ⊆ s, MeasurableSet t →
      riemannianVolume I M t ≤ c * volume (adaptedChart I p '' t) := fun t ht htm ↦
    (hvol t (fun x hx ↦ (hUsub (hs (ht hx))).1.1.1.2) htm).2
  have hvol₂ : ∀ t ⊆ s, MeasurableSet t →
      volume (adaptedChart I p '' t) ≤ c * riemannianVolume I M t := fun t ht htm ↦
    (hvol t (fun x hx ↦ (hUsub (hs (ht hx))).1.1.1.2) htm).1
  set T := adaptedChart I p '' s
  have hTm : MeasurableSet T := by
    have h := hψ.measurableSet_range
    rwa [Set.range_domRestrict] at h
  -- Rademacher's theorem
  have hae : ∀ᵐ x ∂(riemannianVolume I M).restrict s,
      DifferentiableAt ℝ G (adaptedChart I p x) := by
    have hbad : MeasurableSet {z | ¬ DifferentiableAt ℝ G z} :=
      (measurableSet_of_differentiableAt ℝ G).compl
    have h0 : volume {z | ¬ DifferentiableAt ℝ G z} = 0 := ae_iff.1 hG.ae_differentiableAt
    rw [ae_restrict_iff' hsm, ae_iff]
    have hset : {x | ¬ (x ∈ s → DifferentiableAt ℝ G (adaptedChart I p x))} =
        s ∩ adaptedChart I p ⁻¹' {z | ¬ DifferentiableAt ℝ G z} := by
      ext x; simp
    rw [hset]
    refine nonpos_iff_eq_zero.1
      ((hvol₁ _ inter_subset_left (measurableSet_inter_preimage hsm hψ hbad)).trans ?_)
    rw [measure_mono_null (image_subset_iff.2 inter_subset_right) h0, mul_zero]
  have haes : ∀ᵐ x ∂(riemannianVolume I M).restrict s, x ∈ s := ae_restrict_mem hsm
  -- the fibre counts
  let g : 𝔽 → ℝ≥0∞ := fun z ↦ ((T ∩ G ⁻¹' {z}).encard : ℝ≥0∞)
  have hfW : ∀ x ∈ s, f x ∈ W := fun x hx ↦ (hUsub (hs hx)).1.1.2
  have hgcount : ∀ y ∈ W, g (adaptedChart J (f p) y) = ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
    intro y hy
    have h : T ∩ G ⁻¹' {adaptedChart J (f p) y} = adaptedChart I p '' (s ∩ f ⁻¹' {y}) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        refine ⟨x, ⟨hx, hφinj (hfW x hx) hy ?_⟩, rfl⟩
        rw [← hGe x (hUsub (hs hx)).1.1.1.1]; exact hz
      · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hx, ?_⟩
        rw [mem_preimage, hGe x (hUsub (hs hx)).1.1.1.1, mem_singleton_iff, show f x = y from hxy]
    simp only [g]
    rw [h, (hψinj.mono inter_subset_left).encard_image]
  have hcount0 : ∀ y ∉ W, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = 0 := by
    intro y hy
    have : s ∩ f ⁻¹' {y} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hx, rfl⟩
      exact hy (hfW x hx)
    simp [this]
  have hgsupp : g.support ⊆ adaptedChart J (f p) '' W := by
    intro z hz
    by_contra hzW
    refine hz ?_
    have : T ∩ G ⁻¹' {z} = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨x, hx, rfl⟩, rfl⟩
      exact hzW ⟨f x, hfW x hx, (hGe x (hUsub (hs hx)).1.1.1.1).symm⟩
    simp [g, this]
  have hint : ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[m] =
      ∫⁻ y in W, g (adaptedChart J (f p) y) ∂μHE[m] := by
    rw [setLIntegral_congr_fun hWm hgcount]
    refine (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm
    by_contra h
    exact hy (hcount0 y h)
  have harea : ∫⁻ z in T, ENNReal.ofReal (fderiv ℝ G z).toLinearMap.normDet =
      ∫⁻ z, g z ∂μHE[m] := by
    have h := hG.lintegral_normDet_fderiv_eq_lintegral_encard hTm.nullMeasurableSet
    rwa [finrank_euclideanSpace_fin] at h
  have hgm : AEMeasurable g μHE[m] := by
    have h := hG.aemeasurable_tsum_fiber hTm.nullMeasurableSet (g := fun _ ↦ 1) measurable_const
    rw [finrank_euclideanSpace_fin] at h
    simpa only [ENNReal.tsum_set_one] using h
  rw [← setLIntegral_eq_of_support_subset hgsupp] at harea
  have hcoe : ∀ k : ℕ, ENNReal.ofReal ((c : ℝ) ^ k) = (c : ℝ≥0∞) ^ k := fun k ↦ by
    rw [ENNReal.ofReal_pow c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hae, haes] with x hx hxs using (hpoint x (hs hxs) hx).1
  · have h := aemeasurable_comp_restrict hWm hφ hν₁ hgm
    rw [← aemeasurable_indicator_iff hWm] at h
    refine h.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy]; exact hgcount y hy
    · rw [indicator_of_notMem hy]; exact (hcount0 y hy).symm
  · calc ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M
        ≤ ∫⁻ x in s, (c : ℝ≥0∞) ^ (2 * m) * ENNReal.ofReal
            (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ∂riemannianVolume I M := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae, haes] with x hx hxs
          rw [← hcoe, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpoint x (hs hxs) hx).2.1
      _ = (c : ℝ≥0∞) ^ (2 * m) * ∫⁻ x in s, ENNReal.ofReal
            (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ∂riemannianVolume I M :=
          lintegral_const_mul' _ _ (by finiteness)
      _ ≤ (c : ℝ≥0∞) ^ (2 * m) * (c * ((c : ℝ≥0∞) ^ m *
            ∫⁻ y in W, g (adaptedChart J (f p) y) ∂μHE[m])) := by
          gcongr
          refine (setLIntegral_comp_le_mul hsm hψ hvol₁
            fun z ↦ ENNReal.ofReal (fderiv ℝ G z).toLinearMap.normDet).trans ?_
          rw [harea]
          gcongr
          exact setLIntegral_image_le_mul hWm hφ hν₂ g
      _ = _ := by rw [hint]; ring
  · calc ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[m]
        ≤ (c : ℝ≥0∞) ^ m * ∫⁻ z in T, ENNReal.ofReal (fderiv ℝ G z).toLinearMap.normDet := by
          rw [hint, harea]
          exact setLIntegral_comp_le_mul hWm hφ hν₁ g
      _ ≤ (c : ℝ≥0∞) ^ m * (c * ∫⁻ x in s, ENNReal.ofReal
            (fderiv ℝ G (adaptedChart I p x)).toLinearMap.normDet ∂riemannianVolume I M) := by
          gcongr
          exact setLIntegral_image_le_mul hsm hψ hvol₂
            fun z ↦ ENNReal.ofReal (fderiv ℝ G z).toLinearMap.normDet
      _ ≤ (c : ℝ≥0∞) ^ m * (c * ((c : ℝ≥0∞) ^ (2 * m) *
            ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M)) := by
          refine mul_le_mul_right (mul_le_mul_right ?_ _) _
          rw [← lintegral_const_mul' _ _ (by finiteness)]
          refine lintegral_mono_ae ?_
          filter_upwards [hae, haes] with x hx hxs
          rw [← hcoe, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpoint x (hs hxs) hx).2.2
      _ = _ := by ring

/-- **Rademacher's theorem** for maps between manifolds: a locally Lipschitz map between Riemannian
manifolds is differentiable at almost every point. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 5.5.7.) -/
theorem ae_mdifferentiableAt_of_locallyLipschitz {f : M → N} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂riemannianVolume I M, MDifferentiableAt I J f x := by
  choose U hU hUs using fun p ↦ exists_area_bounds (I := I) (J := J) hf p one_lt_two
  obtain ⟨A, hAm, -, hAU, hA⟩ := exists_partition_of_mem_nhds hU
  have h : ∀ᵐ x ∂(riemannianVolume I M).restrict (⋃ n, A n), MDifferentiableAt I J f x := by
    rw [ae_restrict_iUnion_iff]
    intro n
    rcases hA n with hn | ⟨p, hp⟩
    · simp [hn]
    · exact (hUs p _ hp (hAm n)).1
  rwa [hAU, Measure.restrict_univ] at h

omit [FiniteDimensional ℝ E] [EMetricSpace M] [EMetricSpace N] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [MeasurableSpace N] [BorelSpace N] in
theorem encard_inter_fiber_eq_tsum {A : ℕ → Set M} (hAd : Pairwise (Function.onFun Disjoint A))
    (hAU : ⋃ n, A n = univ) (s : Set M) (f : M → N) (y : N) :
    ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = ∑' n, ((s ∩ A n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  simp_rw [← ENNReal.tsum_set_one]
  have h := _root_.tsum_iUnion (t := fun n ↦ s ∩ A n ∩ f ⁻¹' {y}) (f := fun _ ↦ (1 : ℝ≥0∞))
    fun i _ j _ hij ↦ (hAd hij).mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  rwa [← iUnion_inter, ← inter_iUnion, hAU, inter_univ] at h

variable (I J) in
include I J in
/-- The number of preimages in a measurable set is measurable, up to a null set, for a locally
Lipschitz map between Riemannian manifolds. -/
theorem aemeasurable_encard_fiber {f : M → N} (hf : LocallyLipschitz f) {s : Set M}
    (hs : MeasurableSet s) :
    AEMeasurable (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] := by
  choose U hU hUs using fun p ↦ exists_area_bounds (I := I) (J := J) hf p one_lt_two
  obtain ⟨A, hAm, hAd, hAU, hA⟩ := exists_partition_of_mem_nhds hU
  simp_rw [encard_inter_fiber_eq_tsum hAd hAU s f]
  refine AEMeasurable.tsum fun n ↦ ?_
  rcases hA n with h | ⟨p, hp⟩
  · simp [h]
  · exact (hUs p _ (inter_subset_right.trans hp) (hs.inter (hAm n))).2.1

omit [FiniteDimensional ℝ E] [EMetricSpace M] [EMetricSpace N] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [MeasurableSpace N] [BorelSpace N] in
theorem setOf_one_le_encard_fiber (f : M → N) (s : Set M) :
    {y | 1 ≤ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)} = f '' s := by
  ext y
  rw [mem_ofPred_eq, ← ENat.toENNReal_one, ENat.toENNReal_le, one_le_encard_iff_nonempty]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

/-- The **area formula** for a locally Lipschitz map between Riemannian manifolds: the integral of
the Jacobian over a measurable set `s` is the integral of the number of preimages in `s`, for the
Hausdorff measure of the dimension of the source. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 5.5.8.) -/
theorem lintegral_jacobian_eq_lintegral_encard {f : M → N} (hf : LocallyLipschitz f) {s : Set M}
    (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
  have key : ∀ c : ℝ≥0, 1 < c →
      ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M ≤
        (c : ℝ≥0∞) ^ (3 * finrank ℝ E + 1) *
          ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] ∧
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] ≤
        (c : ℝ≥0∞) ^ (3 * finrank ℝ E + 1) *
          ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
    intro c hc
    choose U hU hUs using fun p ↦ exists_area_bounds (I := I) (J := J) hf p hc
    obtain ⟨A, hAm, hAd, hAU, hA⟩ := exists_partition_of_mem_nhds hU
    have hn : ∀ n, AEMeasurable (fun y ↦ ((s ∩ A n ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[finrank ℝ E] ∧
        ∫⁻ x in s ∩ A n, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M ≤
          (c : ℝ≥0∞) ^ (3 * finrank ℝ E + 1) *
            ∫⁻ y, ((s ∩ A n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] ∧
        ∫⁻ y, ((s ∩ A n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] ≤
          (c : ℝ≥0∞) ^ (3 * finrank ℝ E + 1) *
            ∫⁻ x in s ∩ A n, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
      intro n
      rcases hA n with h | ⟨p, hp⟩
      · simp [h]
      · exact (hUs p _ (inter_subset_right.trans hp) (hs.inter (hAm n))).2
    have h₁ : ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M =
        ∑' n, ∫⁻ x in s ∩ A n, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
      rw [← lintegral_iUnion (fun n ↦ hs.inter (hAm n))
        (fun i j hij ↦ (hAd hij).mono inter_subset_right inter_subset_right), ← inter_iUnion, hAU,
        inter_univ]
    have h₂ : ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] =
        ∑' n, ∫⁻ y, ((s ∩ A n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
      rw [← lintegral_tsum fun n ↦ (hn n).1]
      exact lintegral_congr fun y ↦ encard_inter_fiber_eq_tsum hAd hAU s f y
    rw [h₁, h₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨tsum_le_tsum fun n ↦ (hn n).2.1, tsum_le_tsum fun n ↦ (hn n).2.2⟩
  exact le_antisymm (le_of_forall_le_pow_mul fun c hc ↦ (key c hc).1)
    (le_of_forall_le_pow_mul fun c hc ↦ (key c hc).2)

/-- The **change of variables formula**: for a locally Lipschitz map that is injective on a
measurable set `s`, the integral of the Jacobian over `s` is the volume of the image.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.5.4.) -/
theorem lintegral_jacobian_eq_of_injOn {f : M → N} (hf : LocallyLipschitz f) {s : Set M}
    (hs : MeasurableSet s) (hinj : InjOn f s) :
    ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M =
      μHE[finrank ℝ E] (f '' s) := by
  have hm := aemeasurable_encard_fiber I J hf hs
  have hnull : NullMeasurableSet (f '' s) (μHE[finrank ℝ E] : Measure N) := by
    rw [← setOf_one_le_encard_fiber]
    exact nullMeasurableSet_le aemeasurable_const hm
  rw [lintegral_jacobian_eq_lintegral_encard hf hs, ← lintegral_indicator_one₀ hnull]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ f '' s
  · obtain ⟨x, hx, rfl⟩ := hy
    have : s ∩ f ⁻¹' {f x} = {x} := by
      ext z
      exact ⟨fun hz ↦ hinj hz.1 hx hz.2, fun hz ↦ by rw [show z = x from hz]; exact ⟨hx, rfl⟩⟩
    rw [indicator_of_mem (mem_image_of_mem f hx), this]
    simp
  · have : s ∩ f ⁻¹' {y} = ∅ := by
      ext z
      exact ⟨fun hz ↦ hy ⟨z, hz.1, hz.2⟩, False.elim⟩
    rw [indicator_of_notMem hy, this]
    simp

/-- The volume of the image of a measurable set `s` under a locally Lipschitz map is at most the
integral of the Jacobian over `s`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Corollary 5.5.9.) -/
theorem euclideanHausdorffMeasure_image_le_lintegral_jacobian {f : M → N}
    (hf : LocallyLipschitz f) {s : Set M} (hs : MeasurableSet s) :
    μHE[finrank ℝ E] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
  rw [lintegral_jacobian_eq_lintegral_encard hf hs, ← setOf_one_le_encard_fiber,
    ← one_mul (μHE[_] _)]
  exact mul_meas_ge_le_lintegral₀ (aemeasurable_encard_fiber I J hf hs) 1

end Manifold

end TopComb.MetricVolume
