module

public import TopComb.MetricVolume.AffineCube
public import TopComb.MetricVolume.LipschitzImage
public import TopComb.MetricVolume.SmoothMaps
public import TopComb.MetricVolume.VolumeFunctional
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chapter 5, Section 5: Riemannian volume

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 5.5.1 and 5.5.2, pp.
193–198, and Lemma 5.5.19, p. 201: the Riemannian volume, Jacobians, the change of variable formula,
the characterization of the volume, and the volume of images under Lipschitz maps.

A Riemannian manifold is a manifold `M` with a model `I : ModelWithCorners ℝ E H`, a continuous
Riemannian metric, and the distance `IsRiemannianManifold I M` given by the lengths of curves.
Boundary and corners are allowed. The dimension is `n = finrank ℝ E`. The Riemannian volume is
`TauCeti.riemannianVolume I M`, and `μHE[n]` is the `n`-dimensional Hausdorff measure, normalized so
that it is Lebesgue measure on `ℝⁿ`. The Jacobian is `TopComb.MetricVolume.jacobian`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Module TauCeti TopComb.MetricVolume
open scoped ENNReal NNReal Manifold ContDiff Pointwise

namespace MetricGeometry

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [EMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section Volume

variable [IsManifold I 1 M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Definition 5.5.1** (p. 193): the Riemannian volume of an `n`-dimensional Riemannian manifold
is the `n`-dimensional Hausdorff measure of its distance. -/
theorem definition_5_5_1 : riemannianVolume I M = μHE[finrank ℝ E] :=
  riemannianVolume_eq_euclideanHausdorffMeasure I M

end Volume

variable {M}

omit [FiniteDimensional ℝ F] in
/-- **Definition 5.5.2** (p. 194): the Jacobian of `f` at `x` is the number `r ≥ 0` with
`μₙ(dₓf(X)) = r · μₙ(X)` for all measurable sets `X` in the tangent space at `x`. -/
theorem definition_5_5_2 (f : M → N) (x : M) (r : ℝ) :
    r = jacobian I J f x ↔ 0 ≤ r ∧
      letI : MeasurableSpace (TangentSpace I x) := borel _
      letI : MeasurableSpace (TangentSpace J (f x)) := borel _
      haveI : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      haveI : BorelSpace (TangentSpace J (f x)) := ⟨rfl⟩
      ∀ X : Set (TangentSpace I x), MeasurableSet X →
        (μHE[finrank ℝ E] : Measure (TangentSpace J (f x))) (mfderiv I J f x '' X) =
          ENNReal.ofReal r * (μHE[finrank ℝ E] : Measure (TangentSpace I x)) X := by
  refine ⟨?_, fun h ↦ jacobian_eq_of_forall_image f x h.1 h.2⟩
  rintro rfl
  exact ⟨jacobian_nonneg f x, fun X _ ↦ euclideanHausdorffMeasure_image_mfderiv f x X⟩

omit [FiniteDimensional ℝ F] in
/-- **Remark 5.5.3** (p. 194), with the sentence before it: the Jacobian is nonnegative, and it is
the absolute value of the determinant of the derivative in orthonormal bases. -/
theorem remark_5_5_3 {n : ℕ} (f : M → N) (x : M)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x))
    (b' : OrthonormalBasis (Fin n) ℝ (TangentSpace J (f x))) :
    0 ≤ jacobian I J f x ∧
      jacobian I J f x = |((mfderiv I J f x).toLinearMap.toMatrix b.toBasis b'.toBasis).det| :=
  ⟨jacobian_nonneg f x, jacobian_eq_abs_det f x b b'⟩

variable {I J}
variable [IsManifold I 1 M] [IsManifold J 1 N] [IsRiemannianManifold I M] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

/-- **Theorem 5.5.4** (p. 195, change of variable formula): for a diffeomorphism `f : M → N` and a
measurable set `Ω` in `M`, the volume of `f(Ω)` is the integral of the Jacobian over `Ω`. In
particular, the volume of `N` is the integral of the Jacobian over `M`. -/
theorem theorem_5_5_4 (hdim : finrank ℝ E = finrank ℝ F) (f : M ≃ₘ^1⟮I, J⟯ N) :
    (∀ Ω : Set M, MeasurableSet Ω → riemannianVolume J N (f '' Ω) =
      ∫⁻ x in Ω, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M) ∧
    riemannianVolume J N univ = ∫⁻ x, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
  have h (Ω : Set M) (hΩ : MeasurableSet Ω) :=
    riemannianVolume_image_eq_lintegral_jacobian hdim f.contMDiff hΩ f.injective.injOn
  refine ⟨h, ?_⟩
  have h1 := h univ .univ
  rwa [image_univ, show range f = univ from f.surjective.range_eq, Measure.restrict_univ] at h1

omit [LindelofSpace N] in
/-- **Theorem 5.5.7** (p. 196, Rademacher's theorem): a Lipschitz map between Riemannian manifolds
is differentiable at almost every point. -/
theorem theorem_5_5_7 {f : M → N} {K : ℝ≥0} (hf : LipschitzWith K f) :
    riemannianVolume I M {x | ¬ MDifferentiableAt I J f x} = 0 :=
  ae_iff.1 (ae_mdifferentiableAt_of_locallyLipschitz hf.locallyLipschitz)

/-- **Theorem 5.5.8** (p. 197): for a Lipschitz map `f : M → N` between Riemannian manifolds of the
same dimension, the integral of the Jacobian is the integral of the number of preimages. -/
theorem theorem_5_5_8 (hdim : finrank ℝ E = finrank ℝ F) {f : M → N} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    ∫⁻ x, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M =
      ∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂riemannianVolume J N := by
  have h := lintegral_jacobian_eq_lintegral_encard (I := I) (J := J) hf.locallyLipschitz .univ
  simpa only [Measure.restrict_univ, univ_inter, hdim,
    ← riemannianVolume_eq_euclideanHausdorffMeasure J N] using h

/-- **Corollary 5.5.9** (p. 197): for a Lipschitz map `f : M → N` between Riemannian manifolds of
the same dimension, the volume of the image is at most the integral of the Jacobian. If the Jacobian
is at most one almost everywhere, then the volume of the image is at most the volume of `M`. -/
theorem corollary_5_5_9 (hdim : finrank ℝ E = finrank ℝ F) {f : M → N} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    riemannianVolume J N (range f) ≤
        ∫⁻ x, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M ∧
      ((∀ᵐ x ∂riemannianVolume I M, jacobian I J f x ≤ 1) →
        riemannianVolume J N (range f) ≤ riemannianVolume I M univ) := by
  have h : riemannianVolume J N (range f) ≤
      ∫⁻ x, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M := by
    have h := euclideanHausdorffMeasure_image_le_lintegral_jacobian (I := I) (J := J)
      hf.locallyLipschitz .univ
    rwa [Measure.restrict_univ, image_univ, hdim,
      ← riemannianVolume_eq_euclideanHausdorffMeasure J N] at h
  refine ⟨h, fun h1 ↦ h.trans ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (jacobian I J f x) ∂riemannianVolume I M
      ≤ ∫⁻ _, 1 ∂riemannianVolume I M := lintegral_mono_ae <| by
        filter_upwards [h1] with x hx using ENNReal.ofReal_le_one.2 hx
    _ = _ := lintegral_one

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- **Proposition 5.5.10** (p. 197): if the `i`-th coordinate function of `f : M → ℝⁿ` has Lipschitz
constant `Kᵢ`, `1 ≤ i ≤ n = dim M`, then `Jac f ≤ ∏ᵢ Kᵢ` at every point of a manifold without
boundary at which `f` is differentiable. -/
theorem proposition_5_5_10 [BoundarylessManifold I M] {n : ℕ} (hn : finrank ℝ E = n)
    {f : M → EuclideanSpace ℝ (Fin n)} {K : Fin n → ℝ≥0}
    (hf : ∀ i, LipschitzWith (K i) fun x ↦ f x i) {x : M}
    (hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x) :
    jacobian I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ≤ ∏ i, (K i : ℝ) :=
  jacobian_le_prod hn hf BoundarylessManifold.isInteriorPoint hd

end Manifolds

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Theorem 5.5.5** (p. 196, coordinate formula): for a coordinate system `φ : U → M` on an open
set `U` in `ℝⁿ`, with metric coefficients `gᵢⱼ(x) = ⟨dₓφ(eᵢ), dₓφ(eⱼ)⟩`, the volume of `φ(Ω)` is
the integral of `√det (gᵢⱼ)` over `Ω`, for measurable `Ω` in `U`. -/
theorem theorem_5_5_5 {n : ℕ} (hn : finrank ℝ E = n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContMDiffOn (𝓡 n) I 1 φ U)
    (hinj : InjOn φ U) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hΩU : Ω ⊆ U) :
    riemannianVolume I M (φ '' Ω) = ∫⁻ x in Ω, ENNReal.ofReal √(Matrix.of fun i j ↦
      inner ℝ (mfderiv (𝓡 n) I φ x (EuclideanSpace.single i (1 : ℝ)))
        (mfderiv (𝓡 n) I φ x (EuclideanSpace.single j (1 : ℝ)))).det := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.setLIntegral_riemannianVolume_image_of_injOn
    (I := I) (by rw [finrank_euclideanSpace_fin, hn]) hΩ (hinj.mono hΩU)
    (fun x hx ↦ ((hφ x (hΩU hx)).contMDiffAt (hU.mem_nhds (hΩU hx))).mdifferentiableAt
      one_ne_zero) (fun _ ↦ 1)
  rw [setLIntegral_one, OrthonormalBasis.addHaar_eq_volume] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [mul_one, riemannianJacobian_eq_sqrt_det_gram]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

end Coordinates

section Functional

/-- **Theorem 5.5.6** (p. 196), for local volume functionals: let `V` associate with every smooth
Riemannian manifold of dimension `n` a Borel measure on it. If `V` is monotone with respect to the
metric, is Lebesgue measure on `ℝⁿ`, and is local, that is, the measure of a subset of an open
submanifold `U` of `M` is the same in `U` and in `M`, then `V` is the Riemannian volume. The
Riemannian volume has these properties. -/
theorem theorem_5_5_6 {n : ℕ} (V : ∀ M : RiemannianSpace n, Measure M) :
    (IsVolumeFunctional V ∧ IsLocalFunctional V) ↔ ∀ M, V M = M.volume := by
  refine ⟨fun h M ↦ h.1.eq_volume h.2 M, fun h ↦ ?_⟩
  obtain rfl : V = RiemannianSpace.volume := funext h
  exact ⟨RiemannianSpace.isVolumeFunctional_volume, RiemannianSpace.isLocalFunctional_volume⟩

/-- For **Theorem 5.5.6** (p. 196): in every dimension `n ≥ 1` there is a monotone functional that
is Lebesgue measure on `ℝⁿ` and is different from the Riemannian volume. Hence locality is used. -/
theorem theorem_5_5_6_locality {n : ℕ} (hn : 1 ≤ n) :
    ∃ V : ∀ M : RiemannianSpace n, Measure M, IsVolumeFunctional V ∧ ∃ M, V M ≠ M.volume :=
  exists_isVolumeFunctional_ne_volume hn

end Functional

/-- **Lemma 5.5.19** (p. 201): for the unit ball `D` of a norm on an `n`-dimensional vector space
`V` there is an affine cube `Q`, the image of `[-1, 1]ⁿ` under a linear isomorphism `ℝⁿ → V`, such
that `(1/n) Q ⊆ D ⊆ Q`. -/
theorem lemma_5_5_19 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hn : finrank ℝ V = n) :
    ∃ L : (Fin n → ℝ) ≃L[ℝ] V, (n : ℝ)⁻¹ • (L '' Icc (-1) 1) ⊆ Metric.closedBall 0 1 ∧
      Metric.closedBall 0 1 ⊆ L '' Icc (-1) 1 :=
  exists_affineCube hn

end MetricGeometry
