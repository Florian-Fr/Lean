module

public import TopComb.FermiCoordinates.EquidistantFamilies
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Fermi coordinates along a curve

Let `γ` be a curve in a Riemannian manifold and let `N` be a smooth unit field along `γ`,
orthogonal to the velocity. The map `(ε, t) ↦ exp_{γ(t)} (ε N(t))` is an equidistant family of
curves with `γ_0 = γ` (`isEquidistantFamily_exponentialVariation`); the curves orthogonal to the
family are geodesics, and `X` stays orthogonal to `Y` by the lemma of Gauss. For a curve on a
surface these are the *Fermi coordinates* along the curve.

At `ε = 0` the metric coefficient `G` is the square of the speed of `γ`
(`coeffG_exponentialVariation_zero`), and the curvature of the family is the geodesic curvature of
`γ` with respect to `N` (`familyCurvature_exponentialVariation_zero`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.4.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.FermiCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {N : ∀ t, TangentSpace I (γ t)} {S : Set ℝ}

variable (I γ N S) in
/-- The domain of the Fermi coordinates along a curve with parameters in `S`: the pairs `(ε, t)`
such that the geodesic with the initial velocity `N(t)` is defined up to the parameter `ε`. -/
@[expose] def fermiDomain : Set (ℝ × ℝ) :=
  {z | z.2 ∈ S ∧ z.1 • N z.2 ∈ expDomain I M (γ z.2)}

omit [I.Boundaryless] [T2Space M] in
theorem zero_mem_fermiDomain {t : ℝ} (ht : t ∈ S) : (0, t) ∈ fermiDomain I γ N S :=
  ⟨ht, by simp⟩

/-- At `ε = 0` the variation field is `N`. -/
theorem coordVector_fst_exponentialVariation_zero {t : ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t)) :
    (coordVector I (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t) (1, 0) : E) =
      N t :=
  (curveVelocity_fst (z := (0, t)) hφ).symm.trans
    ((variationField_apply _ _).symm.trans (variationField_exponentialVariation γ N t))

/-- At `ε = 0` the velocity of the curves is the velocity of `γ`. -/
theorem coordVector_snd_exponentialVariation_zero {t : ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t)) :
    (coordVector I (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t) (0, 1) : E) =
      curveVelocity I γ t := by
  have h1 : ∀ σ : ℝ → M, σ = γ → (curveVelocity I σ t : E) = curveVelocity I γ t := by
    rintro σ rfl
    rfl
  exact (curveVelocity_snd (z := (0, t)) hφ).symm.trans (h1 _ (exponentialVariation_zero γ N))

/-- **Fermi coordinates**: for a smooth unit field `N` along `γ`, orthogonal to the velocity, the
curves `γ_ε(t) = exp_{γ(t)} (ε N(t))` form an equidistant family. -/
theorem isEquidistantFamily_exponentialVariation (hS : IsOpen S)
    (hN : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (N t)) S)
    (hunit : ∀ t ∈ S, ‖N t‖ = 1)
    (horth : ∀ t ∈ S, inner ℝ (N t) (curveVelocity I γ t) = (0 : ℝ)) :
    IsEquidistantFamily I (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2)
      (fermiDomain I γ N S) := by
  set φ : ℝ × ℝ → M := fun z ↦ exponentialVariation I γ N z.1 z.2
  set D := fermiDomain I γ N S
  have hD : IsOpen D := isOpen_setOfPred_smul_mem_expDomain γ N hS hN.continuousOn
  have hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ φ D := contMDiffOn_exponentialVariation γ N hN
  have hd (z : ℝ × ℝ) (hz : z ∈ D) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z :=
    (hφ.contMDiffAt (hD.mem_nhds hz)).mdifferentiableAt (by simp)
  have hline (t : ℝ) (ht : t ∈ S) : {x | (x, t) ∈ D} = geodesicInterval I M (γ t) (N t) := by
    ext x
    rw [mem_geodesicInterval_iff_smul_mem_expDomain]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨ht, hx⟩⟩
  have hcurve (t : ℝ) : (fun x ↦ φ (x, t)) = maximalGeodesic I M (γ t) (N t) :=
    funext fun x ↦ (exponentialVariation_apply γ N x t).trans (riemannianExp_smul (γ t) (N t) x)
  have hnormal : IsNormalCoordinateSystem I φ D := by
    refine ⟨fun t ↦ ?_, fun x t hx ↦ ?_, fun t w ht ↦ ?_⟩
    · by_cases ht : t ∈ S
      · rw [hline t ht, hcurve t]
        exact (isGeodesicCurveOnFrom_maximalGeodesic (γ t) (N t)).isGeodesicCurveOn
      · have h1 : {x | (x, t) ∈ D} = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ ht hx.1
        rw [h1]
        exact (isGeodesicCurveOn_iff_of_isOpen isOpen_empty).2
          ⟨fun x hx ↦ hx.elim, fun x hx ↦ hx.elim⟩
    · have h1 : ∀ σ : ℝ → M, σ = maximalGeodesic I M (γ t) (N t) →
          ‖curveVelocity I σ x‖ = 1 := by
        rintro σ rfl
        rw [norm_curveVelocity_maximalGeodesic (hline t hx.1 ▸ hx), hunit t hx.1]
      exact h1 _ (hcurve t)
    · have h6 : ((0, w) : ℝ × ℝ) = w • (0, 1) := by ext <;> simp
      rw [h6, coordMetric_smul_right]
      refine mul_eq_zero_of_right _ ?_
      have h7 : coordMetric I φ (0, t) (1, 0) (0, 1) = inner ℝ (N t) (curveVelocity I γ t) :=
        inner_congr_point (congrFun (exponentialVariation_zero γ N) t)
          (coordVector_fst_exponentialVariation_zero (hd _ ht))
          (coordVector_snd_exponentialVariation_zero (hd _ ht))
      rw [h7, horth t ht.1]
  refine ⟨hD, hφ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine (coordMetric_one_zero (F := ℝ) (x := z.1) (y := z.2) (hd z hz)).trans ?_
    rw [hnormal.norm_curveVelocity z.1 z.2 hz, one_pow]
  · refine hnormal.coordMetric_eq_zero hD (hφ.of_le (by simp)) (x := z.1) (y := z.2)
      (fun r hr ↦ ?_) 1
    have h1 : z.1 ∈ {x | (x, z.2) ∈ D} := hz
    have h2 : (0 : ℝ) ∈ {x | (x, z.2) ∈ D} := zero_mem_fermiDomain hz.1
    rw [hline z.2 hz.1] at h1 h2
    have h3 := ordConnected_geodesicInterval.uIcc_subset h2 h1 hr
    rwa [← hline z.2 hz.1] at h3

section Zero

variable {t : ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
  (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t))
include hφ

/-- At `ε = 0` the metric coefficient `G` is the square of the speed of `γ`. -/
theorem coeffG_exponentialVariation_zero :
    coeffG I (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t) =
      ‖curveVelocity I γ t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_congr_point (congrFun (exponentialVariation_zero γ N) t)
    (coordVector_snd_exponentialVariation_zero hφ) (coordVector_snd_exponentialVariation_zero hφ)

/-- At `ε = 0` the curvature of the family is the geodesic curvature of `γ` with respect to `N`. -/
theorem familyCurvature_exponentialVariation_zero :
    familyCurvature I (fun z : ℝ × ℝ ↦ exponentialVariation I γ N z.1 z.2) (0, t) =
      geodesicCurvature γ N t := by
  have h1 : ∀ (σ : ℝ → M) (n : ∀ t, TangentSpace I (σ t)), σ = γ → (n t : E) = N t →
      geodesicCurvature σ n t = geodesicCurvature γ N t := by
    rintro σ n rfl h
    have h' : n t = N t := h
    rw [geodesicCurvature_def, geodesicCurvature_def, h']
  exact h1 _ _ (exponentialVariation_zero γ N) (coordVector_fst_exponentialVariation_zero hφ)

end Zero

end TopComb.FermiCoordinates
