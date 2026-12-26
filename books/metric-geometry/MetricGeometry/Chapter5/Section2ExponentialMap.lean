module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TopComb.RiemannianMetrics.Coordinates
public import TopComb.RiemannianMetrics.InjectivityRadius
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length

/-!
# Chapter 5, Section 2: geodesics and the exponential map

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.2.1, pp. 150–152.

A region with a Riemannian metric is a Riemannian manifold `Ω` with a model `I`; a surface has a
model space `E` of dimension two. Completeness is not assumed. A coordinate system is a map
`φ : ℝ × ℝ → Ω` that is of class `C²` and has an injective differential at the points considered;
`coeffE I φ`, `coeffF I φ` and `coeffG I φ` are its metric coefficients. Geodesics are
`TauCeti.Manifold.IsGeodesicCurveOn`, and the exponential map is `TauCeti.Manifold.riemannianExp`
with the domain `TauCeti.Manifold.expDomain`.
-/

public section

open Bundle Manifold Metric Set TauCeti TauCeti.Manifold TopComb.RiemannianMetrics
open scoped ContDiff ENNReal Manifold Topology

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Coordinates

variable {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]
  {φ : ℝ × ℝ → Ω} {x y : ℝ → ℝ} {J : Set ℝ}

/-- **Definition 5.2.1** (p. 150): in coordinates the geodesics of a surface are the curves
`(x(t), y(t))` that satisfy

* `E x'' + F y'' = -(½ x'² ∂E/∂x + x' y' ∂E/∂y + y'² (∂F/∂y - ½ ∂G/∂x))`,
* `F x'' + G y'' = -(x'² (∂F/∂x - ½ ∂E/∂y) + x' y' ∂G/∂x + ½ y'² ∂G/∂y)`. -/
theorem definition_5_2_1 (hdim : Module.finrank ℝ E = 2) (hJ : IsOpen J)
    (hφ : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (x t, y t))
    (hinj : ∀ t ∈ J, Function.Injective (coordVector I φ (x t, y t)))
    (hx : ContDiffOn ℝ 2 x J) (hy : ContDiffOn ℝ 2 y J) :
    IsGeodesicCurveOn I (fun t ↦ φ (x t, y t)) J ↔ ∀ t ∈ J,
      coeffE I φ (x t, y t) * deriv (deriv x) t + coeffF I φ (x t, y t) * deriv (deriv y) t =
        -(1 / 2 * deriv x t ^ 2 * fderiv ℝ (coeffE I φ) (x t, y t) (1, 0) +
          deriv x t * deriv y t * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1) +
          deriv y t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (0, 1) -
            1 / 2 * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0))) ∧
      coeffF I φ (x t, y t) * deriv (deriv x) t + coeffG I φ (x t, y t) * deriv (deriv y) t =
        -(deriv x t ^ 2 * (fderiv ℝ (coeffF I φ) (x t, y t) (1, 0) -
            1 / 2 * fderiv ℝ (coeffE I φ) (x t, y t) (0, 1)) +
          deriv x t * deriv y t * fderiv ℝ (coeffG I φ) (x t, y t) (1, 0) +
          1 / 2 * deriv y t ^ 2 * fderiv ℝ (coeffG I φ) (x t, y t) (0, 1)) :=
  isGeodesicCurveOn_comp_iff hdim hJ hφ hinj hx hy

/-- **Exercise 5.2.3** (p. 151): if `ψ` is a change of coordinates, then a curve satisfies the
equations of geodesics in the coordinate system `φ ∘ ψ` if and only if its image under `ψ`
satisfies them in the coordinate system `φ`. -/
theorem exercise_5_2_3 (hdim : Module.finrank ℝ E = 2) {ψ : ℝ × ℝ → ℝ × ℝ} {t : ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (ψ (x t, y t)))
    (hinj : Function.Injective (coordVector I φ (ψ (x t, y t)))) (hψ : ContDiffAt ℝ 2 ψ (x t, y t))
    (hψ' : Function.Injective (fderiv ℝ ψ (x t, y t))) (hx : ContDiffAt ℝ 2 x t)
    (hy : ContDiffAt ℝ 2 y t) :
    GeodesicEquations I (φ ∘ ψ) x y t ↔
      GeodesicEquations I φ (fun r ↦ (ψ (x r, y r)).1) (fun r ↦ (ψ (x r, y r)).2) t :=
  geodesicEquations_comp_iff hdim hφ hinj hψ hψ' hx hy

end Coordinates

section Speed

variable {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]

/-- **Exercise 5.2.2** (p. 150): a geodesic is parametrized proportionally to arc length, unless it
is constant. The constant `c` is the speed. -/
theorem exercise_5_2_2 {γ : ℝ → Ω} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Ioo a b)) :
    (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, γ s = γ t) ∨ ∃ c > 0, ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t →
      eVariationOn γ (Icc s t) = ENNReal.ofReal (c * (t - s)) := by
  rcases (Ioo a b).eq_empty_or_nonempty with h | ⟨m, hm⟩
  · exact .inl (by simp [h])
  have : IsContinuousRiemannianBundle E (fun x : Ω ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have key : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → eVariationOn γ (Icc s t) =
      ENNReal.ofReal (‖curveVelocityWithin I γ (Ioo a b) m‖ * (t - s)) := fun s hs t ht _ ↦ by
    have hsub : Icc s t ⊆ Ioo a b := ordConnected_Ioo.out hs ht
    rw [eVariationOn_eq_pathELength (I := I) ((hγ.contMDiffOn.mono hsub).of_le (by norm_num)),
      hγ.pathELength_eq isPreconnected_Ioo hs ht hm, ← ofReal_norm,
      ENNReal.ofReal_mul (norm_nonneg _)]
  rcases (norm_nonneg (curveVelocityWithin I γ (Ioo a b) m)).eq_or_lt with h | h
  · simp only [← h, zero_mul, ENNReal.ofReal_zero] at key
    have h0 : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → γ s = γ t := fun s hs t ht hst ↦
      edist_eq_zero.1 (nonpos_iff_eq_zero.1 ((key s hs t ht hst).symm ▸
        eVariationOn.edist_le γ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)))
    exact .inl fun s hs t ht ↦ (le_total s t).elim (h0 s hs t ht) fun h ↦ (h0 t ht s hs h).symm
  · exact .inr ⟨_, h, key⟩

end Speed

section Exponential

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [I.Boundaryless] [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] {p : Ω}

/-- **Definition 5.2.4** (p. 151): if `W ≠ 0` and `γ` is a geodesic with `γ(0) = p` and
`γ'(0) = W / |W|` that is defined at the time `|W|`, then `exp_p W = γ |W|`. The exponential map is
defined at `W` if and only if there is such a geodesic. -/
theorem definition_5_2_4 {W : TangentSpace I p} (hW : W ≠ 0) :
    (∀ (γ : ℝ → Ω) (a b : ℝ), IsGeodesicCurveOnFrom I γ (Ioo a b) p (‖W‖⁻¹ • W) → ‖W‖ ∈ Ioo a b →
      riemannianExp I Ω p W = γ ‖W‖) ∧
    (W ∈ expDomain I Ω p ↔ ∃ (γ : ℝ → Ω) (a b : ℝ),
      IsGeodesicCurveOnFrom I γ (Ioo a b) p (‖W‖⁻¹ • W) ∧ ‖W‖ ∈ Ioo a b) := by
  have h : ‖W‖ • (‖W‖⁻¹ • W) = W := smul_inv_smul₀ (norm_ne_zero_iff.2 hW) W
  refine ⟨fun γ a b hγ hW' ↦ ?_, ?_⟩
  · rw [← hγ.eqOn_maximalGeodesic hW', ← riemannianExp_smul, h]
  · rw [← mem_geodesicInterval_iff, mem_geodesicInterval_iff_smul_mem_expDomain, h]

variable (I) in
/-- **Section 5.2.1** (p. 151): the set of all vectors at which the exponential map is defined is
open in the tangent bundle and contains the zero vectors, and the exponential map is smooth on it.
The derivative of `exp_p` at `0` is the identity, and `exp_p` is a diffeomorphism from a
neighbourhood of `0` to its image. -/
theorem definition_5_2_4_smooth (p : Ω) :
    IsOpen {z : TangentBundle I Ω | z.2 ∈ expDomain I Ω z.proj} ∧
    ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I Ω ↦ riemannianExp I Ω z.proj z.2)
      {z | z.2 ∈ expDomain I Ω z.proj} ∧
    0 ∈ expDomain I Ω p ∧
    (∀ V : TangentSpace I p,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ riemannianExp I Ω p (t • V)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V : E))) ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I Ω p) 0 :=
  ⟨isOpen_setOfPred_mem_expDomain, contMDiffOn_riemannianExp_tangentBundle, zero_mem_expDomain p,
    fun V ↦
      ((isGeodesicCurveOnFrom_maximalGeodesic p V).hasMFDerivAt_zero
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).congr_of_eventuallyEq
          (.of_forall fun t ↦ riemannianExp_smul p V t), isLocalDiffeomorphAt_riemannianExp_zero p⟩

/-- **Definition 5.2.5** (p. 152): the injectivity radius `r_p` is the maximal `r ∈ (0, ∞]` such
that `exp_p` is defined on the ball `B(r)` about `0` and is a diffeomorphism from this ball to its
image: a finite radius `r > 0` has this property if and only if `r ≤ r_p`. An injective local
diffeomorphism is a diffeomorphism to its image. -/
theorem definition_5_2_5 {r : ℝ} (hr : 0 < r) :
    0 < injectivityRadius I Ω p ∧ (ENNReal.ofReal r ≤ injectivityRadius I Ω p ↔
      ball (0 : TangentSpace I p) r ⊆ expDomain I Ω p ∧ InjOn (riemannianExp I Ω p) (ball 0 r) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I Ω p) (ball 0 r)) := by
  refine ⟨injectivityRadius_pos I Ω p, (isNormalDomain_ball_iff hr).symm.trans
    ⟨fun h ↦ ⟨h.subset_expDomain, h.injOn, h.isLocalDiffeomorphOn⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩⟩
  exact ⟨isOpen_ball, mem_ball_self hr, (convex_ball _ _).starConvex (mem_ball_self hr), h1, h2, h3⟩

/-- **Exercise 5.2.6** (p. 152): the injectivity radius is bounded below by a positive number on
every compact set. -/
theorem exercise_5_2_6 {K : Set Ω} (hK : IsCompact K) :
    0 < ⨅ p ∈ K, injectivityRadius I Ω p :=
  iInf_injectivityRadius_pos hK

end Exponential

end MetricGeometry
