module

public import TopComb.CurvatureComparison.ExponentialMap
public import TopComb.Riemannian.Jung.Rauch
public import TopComb.RiemannianCurvature.ModelDistance
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TopComb.CurvatureComparison.Rauch

/-!
# The metric in exponential coordinates under curvature bounds along a geodesic

Let `v` be a tangent vector at a point `p` of a Riemannian manifold. If the sectional curvatures at
the points `exp_p (t v)`, `0 ≤ t ≤ 1`, are at most `κ`, then the pullback of the Riemannian metric
under `exp_p` is at `v` at least the metric `modelSq κ v` of the model space of curvature `κ`. If
these curvatures are at least `κ`, it is at most the metric of the model space. The curvature is
needed only along the geodesic, so the bounds apply to open subsets of manifolds.

These are the theorems of Rauch, in the form of
`TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp` and
`TopComb.CurvatureComparison.norm_sq_mfderiv_riemannianExp_le_model`, where the curvature of the
whole manifold is bounded.

## Main definitions

* `SectionalCurvatureLEAt I M κ x`, `SectionalCurvatureGEAt I M κ x`: the sectional curvatures of
  all planes at the point `x` are at most, or at least, `κ`.

## Main results

* `modelSq_le_norm_mfderiv_riemannianExp_sq`, `norm_mfderiv_riemannianExp_sq_le_modelSq`.
-/

@[expose] public section

open Bundle CovariantDerivative Set TauCeti TauCeti.Manifold TopComb.CurvatureComparison
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TopComb.RiemannianCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The sectional curvatures of all planes at the point `x` are at most `κ`. -/
def SectionalCurvatureLEAt (κ : ℝ) (x : M) : Prop :=
  ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v ≤ κ

/-- The sectional curvatures of all planes at the point `x` are at least `κ`. -/
def SectionalCurvatureGEAt (κ : ℝ) (x : M) : Prop :=
  ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
    κ ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v

variable {I M}

theorem sectionalCurvatureLE_iff_forall {κ : ℝ} :
    SectionalCurvatureLE I M κ ↔ ∀ x, SectionalCurvatureLEAt I M κ x := Iff.rfl

theorem sectionalCurvatureGE_iff_forall {κ : ℝ} :
    SectionalCurvatureGE I M κ ↔ ∀ x, SectionalCurvatureGEAt I M κ x := Iff.rfl

variable [I.Boundaryless] {p : M} {v : TangentSpace I p} {κ : ℝ}

/-- The decomposition of the pullback metric into the radial and the angular part (the Gauss
lemma). -/
private theorem norm_mfderiv_riemannianExp_sq_eq (hv : v ∈ expDomain I M p) (hv0 : v ≠ 0)
    (w : TangentSpace I p) :
    ⟪w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v, v⟫_ℝ = 0 ∧
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 =
      ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 + ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
        (w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v)‖ ^ 2 := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set α := ⟪w, v⟫_ℝ / ‖v‖ ^ 2
  set w' := w - α • v
  have hw' : ⟪w', v⟫_ℝ = 0 := by
    simp only [w', inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, α,
      RCLike.conj_to_real]
    field_simp; ring
  refine ⟨hw', ?_⟩
  change ‖L w‖ ^ 2 = _ + ‖L w'‖ ^ 2
  have hdecomp : L w = α • L v + L w' := by
    simp only [w', map_sub, map_smul]; abel
  have hgauss : ⟪L v, L w'⟫_ℝ = 0 := by
    rw [show ⟪L v, L w'⟫_ℝ = ⟪v, w'⟫_ℝ from inner_mfderiv_riemannianExp_radial hv,
      real_inner_comm, hw']
  have hLv : ‖L v‖ = ‖v‖ := norm_mfderiv_riemannianExp_radial hv
  have h1 : ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 := by
    simp only [α]; field_simp
  rw [hdecomp, norm_add_sq_real, inner_smul_left, hgauss, norm_smul, hLv, h1,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] in
private theorem one_lt_pi_div (h : √κ * ‖v‖ < Real.pi) (h0 : 0 < κ * ‖v‖ ^ 2) :
    1 < Real.pi / √(κ * ‖v‖ ^ 2) := by
  have h1 : √(κ * ‖v‖ ^ 2) = √κ * ‖v‖ := by
    rw [Real.sqrt_mul' κ (sq_nonneg _), Real.sqrt_sq (norm_nonneg v)]
  rw [one_lt_div (Real.sqrt_pos.2 h0), h1]
  exact h

/-- The bound for vectors orthogonal to `v`, for curvature at most `κ`. -/
private theorem radialFactor_mul_norm_le (hv : v ∈ expDomain I M p) (hκ : √κ * ‖v‖ < Real.pi)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, SectionalCurvatureLEAt I M κ (riemannianExp I M p (t • v)))
    (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
    radialFactor κ v * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.1 hv)
  have hradial := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hD := hradial.alongCurveWithin_subset (hu 0 h0) hsub h0
  rw [alongCurveWithin_mfderiv_riemannianExp_zero] at hD
  have hvel : curveVelocityWithin I
      (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc (0 : ℝ) 1) 0 = v := by
    rw [curveVelocityWithin_subset hsub (hu 0 h0)
        (hradial.isGeodesicCurveOn.mdifferentiableOn 0 zero_mem_geodesicInterval),
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
        zero_mem_geodesicInterval), curveVelocity_riemannianExp_smul_zero]
  have hJ := hradial.mono hu hsub
  have hR := hJ.curvatureSine_mul_norm_alongCurveWithin_le_norm_of_sectionalCurvature_le
    zero_le_one subset_rfl
    (by
      rw [zero_smul ℝ w]
      exact (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 • v)).map_zero)
    (by rw [hD, hvel, zero_smul, riemannianExp_zero]; exact hw)
    (fun t ht u hu ↦ hK t ht u _ hu)
    (by rw [hvel]; rw [zero_smul, riemannianExp_zero, sub_zero]; exact one_lt_pi_div hκ)
  rw [hD, hvel, sub_zero, one_smul, zero_smul, riemannianExp_zero, one_smul] at hR
  exact hR

/-- The bound for vectors orthogonal to `v`, for curvature at least `κ`. -/
private theorem norm_le_radialFactor_mul (hv : v ∈ expDomain I M p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)))
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, SectionalCurvatureGEAt I M κ (riemannianExp I M p (t • v)))
    (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ radialFactor κ v * ‖w‖ := by
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.1 hv)
  have hradial := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hD := hradial.alongCurveWithin_subset (hu 0 h0) hsub h0
  rw [alongCurveWithin_mfderiv_riemannianExp_zero] at hD
  have hvel : curveVelocityWithin I
      (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc (0 : ℝ) 1) 0 = v := by
    rw [curveVelocityWithin_subset hsub (hu 0 h0)
        (hradial.isGeodesicCurveOn.mdifferentiableOn 0 zero_mem_geodesicInterval),
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
        zero_mem_geodesicInterval), curveVelocity_riemannianExp_smul_zero]
  have hJ := hradial.mono hu hsub
  have hR := norm_le_curvatureSine_mul_of_le_sectionalCurvature hJ
    (by
      rw [zero_smul ℝ w]
      exact (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 • v)).map_zero)
    (by rw [hD, hvel, zero_smul, riemannianExp_zero]; exact hw)
    (fun t ht h ↦ (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hJ.isGeodesicCurveOn
      isPreconnected_Icc hsub h0 (Ioo_subset_Icc_self ht) ht.1.ne').1 h (hinj t ht))
    (fun t ht u hu ↦ hK t ht u _ hu) 1 (right_mem_Icc.2 zero_le_one)
  rw [hD, hvel, sub_zero, one_smul, zero_smul, riemannianExp_zero, one_smul] at hR
  exact hR

private theorem norm_mfderiv_riemannianExp_zero (w : TangentSpace I p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 w‖ ^ 2 = modelSq κ 0 w := by
  have h := riemannianExpPullbackMetric_apply (I := I) p 0 w w
  rw [riemannianExpPullbackMetric_zero, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  rw [← h, modelSq_zero_left]

/-- **The pullback metric for curvature at most `κ`.** If the sectional curvatures at the points
`exp_p (t v)`, `0 < t < 1`, are at most `κ`, and `√κ ‖v‖ < π`, then the pullback of the Riemannian
metric under `exp_p` is at `v` at least the metric of the model space of curvature `κ`. -/
theorem modelSq_le_norm_mfderiv_riemannianExp_sq (hv : v ∈ expDomain I M p)
    (hκ : √κ * ‖v‖ < Real.pi)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, SectionalCurvatureLEAt I M κ (riemannianExp I M p (t • v)))
    (w : TangentSpace I p) :
    modelSq κ v w ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact (norm_mfderiv_riemannianExp_zero w).ge
  obtain ⟨h1, h2⟩ := norm_mfderiv_riemannianExp_sq_eq hv hv0 w
  rw [h2, modelSq_eq hv0, ← mul_pow]
  gcongr
  · exact mul_nonneg (radialFactor_pos hκ).le (norm_nonneg _)
  · exact radialFactor_mul_norm_le hv hκ hK _ h1

/-- **The pullback metric for curvature at least `κ`.** If the sectional curvatures at the points
`exp_p (t v)`, `0 < t < 1`, are at least `κ`, and the differential of `exp_p` is injective at these
vectors `t v`, then the pullback of the Riemannian metric under `exp_p` is at `v` at most the metric
of the model space of curvature `κ`. -/
theorem norm_mfderiv_riemannianExp_sq_le_modelSq (hv : v ∈ expDomain I M p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)))
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, SectionalCurvatureGEAt I M κ (riemannianExp I M p (t • v)))
    (w : TangentSpace I p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 ≤ modelSq κ v w := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact (norm_mfderiv_riemannianExp_zero w).le
  obtain ⟨h1, h2⟩ := norm_mfderiv_riemannianExp_sq_eq hv hv0 w
  rw [h2, modelSq_eq hv0, ← mul_pow]
  gcongr
  exact norm_le_radialFactor_mul hv hinj hK _ h1

end TopComb.RiemannianCurvature
