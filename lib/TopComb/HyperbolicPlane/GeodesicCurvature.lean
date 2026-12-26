module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# The geodesic curvature of a curve in the upper half-plane

For a `C²` curve `γ = x + iy` in the upper half-plane the covariant acceleration is
`γ'' + (i|γ'|² - 2 y' γ') / y`. The geodesic curvature with respect to the unit normal on the left
of the curve is therefore `(y Im(γ̄' γ'') + x' |γ'|²) / |γ'|³`.

## Main results

* `tangentSpaceCastModel_curveVelocity`: the velocity in the coordinate `z`.
* `tangentSpaceCastModel_acceleration`: the covariant acceleration in the coordinate `z`.
* `leftNormal γ`: the unit normal on the left of a curve.
* `geodesicCurvature_leftNormal`: the formula for the geodesic curvature.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.3.
-/

@[expose] public section

open Bundle Manifold CovariantDerivative Set
open scoped ContDiff Manifold UpperHalfPlane ComplexConjugate InnerProductSpace

noncomputable section

namespace TopComb.HyperbolicPlane

open TauCeti TauCeti.Manifold TauCeti.UpperHalfPlane

variable {γ : ℝ → ℍ} {t : ℝ}

/-- A curve in the upper half-plane is `C^n` if and only if its coordinate `z` is. -/
theorem contMDiff_upperHalfPlane_iff {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n γ ↔ ContDiff ℝ n fun t ↦ (γ t : ℂ) := by
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n UpperHalfPlane.coe := fun _ ↦ contMDiffAt_extChartAt
  refine ⟨fun h ↦ (hcoe.comp h).contDiff, fun h ↦ ?_⟩
  exact ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe h.contMDiff

/-- The velocity of a curve in the upper half-plane, read in the coordinate `z`, is the derivative
of the coordinate. -/
theorem tangentSpaceCastModel_curveVelocity (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t) (curveVelocity 𝓘(ℝ, ℂ) γ t) =
      deriv (fun s ↦ (γ s : ℂ)) t := by
  have hcoe : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe (γ t) :=
    (contMDiffAt_extChartAt (n := 1) (x := γ t)).mdifferentiableAt one_ne_zero
  have h := hasDerivAt_comp_curve hcoe (hasMFDerivAt_curveVelocity hγ)
  have h1 := UpperHalfPlane.tangentSpaceCastModel_mfderiv_apply (γ t) hcoe
    (curveVelocity 𝓘(ℝ, ℂ) γ t)
  have h2 : fderiv ℝ (extChartAt 𝓘(ℝ, ℂ) ((γ t : ℍ) : ℂ) ∘ UpperHalfPlane.coe ∘
      UpperHalfPlane.ofComplex) (γ t : ℂ) = ContinuousLinearMap.id ℝ ℂ := by
    have h3 : (extChartAt 𝓘(ℝ, ℂ) ((γ t : ℍ) : ℂ) ∘ UpperHalfPlane.coe ∘
        UpperHalfPlane.ofComplex) =ᶠ[nhds (γ t : ℂ)] id := by
      simpa [Function.comp_def] using UpperHalfPlane.eventuallyEq_coe_comp_ofComplex (γ t).im_pos
    rw [h3.fderiv_eq, fderiv_id]
  rw [h2, ContinuousLinearMap.id_apply] at h1
  exact h1.symm.trans h.deriv.symm

local notation "P" => WithLp 2 (ℝ × ℝ)

private theorem mdifferentiableAt_constantField (v : P) (x : UpperHalfSpace ℝ) :
    MDifferentiableAt 𝓘(ℝ, P) ((𝓘(ℝ, P)).prod 𝓘(ℝ, P))
      (fun y ↦ (⟨y, UpperHalfSpace.constantField v y⟩ :
        TangentBundle 𝓘(ℝ, P) (UpperHalfSpace ℝ))) x :=
  (UpperHalfSpace.contMDiff_constantField v x).mdifferentiableAt (by simp)

private theorem curveVelocity_halfSpace (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 2 γ) (r : ℝ) :
    curveVelocity 𝓘(ℝ, P) (upperHalfSpaceIsometry ∘ γ) r =
      deriv (fun s ↦ (γ s).re) r •
          UpperHalfSpace.constantField (WithLp.toLp 2 (1, 0)) (upperHalfSpaceIsometry (γ r)) +
        deriv (fun s ↦ (γ s).im) r •
          UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) (upperHalfSpaceIsometry (γ r)) := by
  have hd := (contMDiff_upperHalfPlane_iff.1 hγ).differentiable two_ne_zero r
  have hre : deriv (fun s ↦ (γ s).re) r = (deriv (fun s ↦ (γ s : ℂ)) r).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
  have him : deriv (fun s ↦ (γ s).im) r = (deriv (fun s ↦ (γ s : ℂ)) r).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
  have hm := hγ.mdifferentiable two_ne_zero r
  have h1 : curveVelocity 𝓘(ℝ, P) (upperHalfSpaceIsometry ∘ γ) r =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, P) upperHalfSpaceIsometry (γ r) (curveVelocity 𝓘(ℝ, ℂ) γ r) := by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ]
    exact curveVelocityWithin_map
      ((upperHalfSpaceIsometry.contMDiff_toFun (γ r)).mdifferentiableAt (by simp))
      uniqueDiffWithinAt_univ hm.mdifferentiableWithinAt
  rw [h1]
  apply (tangentSpaceCastModel 𝓘(ℝ, P) (upperHalfSpaceIsometry (γ r))).injective
  rw [UpperHalfPlane.tangentSpaceCastModel_mfderiv_upperHalfSpaceIsometry,
    tangentSpaceCastModel_curveVelocity hm, map_add, map_smul, map_smul, hre, him]
  simp only [UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective
  ext <;> simp

/-- The covariant acceleration of a `C²` curve in the upper half-plane, read in the coordinate
`z`, is `γ'' + (i|γ'|² - 2 y' γ') / y`. -/
theorem tangentSpaceCastModel_acceleration (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 2 γ) (t : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t)
        (acceleration (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ) γ t) =
      deriv (deriv fun s ↦ (γ s : ℂ)) t +
        ((γ t).im : ℂ)⁻¹ * ((‖deriv (fun s ↦ (γ s : ℂ)) t‖ : ℂ) ^ 2 * Complex.I -
          2 * ((deriv (fun s ↦ (γ s : ℂ)) t).im : ℂ) * deriv (fun s ↦ (γ s : ℂ)) t) := by
  have hc := contMDiff_upperHalfPlane_iff.1 hγ
  have hd := hc.differentiable two_ne_zero
  have hd' : Differentiable ℝ (deriv fun s ↦ (γ s : ℂ)) :=
    (hc.differentiable_deriv_two)
  have hre : deriv (fun s ↦ (γ s).re) = fun r ↦ (deriv (fun s ↦ (γ s : ℂ)) r).re :=
    funext fun r ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hd r).hasDerivAt).deriv
  have him : deriv (fun s ↦ (γ s).im) = fun r ↦ (deriv (fun s ↦ (γ s : ℂ)) r).im :=
    funext fun r ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hd r).hasDerivAt).deriv
  have hre' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd' t).hasDerivAt
  have him' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd' t).hasDerivAt
  set σ : ℝ → UpperHalfSpace ℝ := upperHalfSpaceIsometry ∘ γ with hσ
  have hσm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, P) σ t :=
    ((upperHalfSpaceIsometry.contMDiff_toFun (γ t)).mdifferentiableAt (by simp)).comp t
      (hγ.mdifferentiable two_ne_zero t)
  have hvel : curveVelocity 𝓘(ℝ, P) σ = fun r ↦
      deriv (fun s ↦ (γ s).re) r •
          UpperHalfSpace.constantField (WithLp.toLp 2 (1, 0)) (σ r) +
        deriv (fun s ↦ (γ s).im) r •
          UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) (σ r) :=
    funext fun r ↦ curveVelocity_halfSpace hγ r
  have hcd (v : P) : DifferentiableAt ℝ (sectionCoord ℝ (F := P) σ
      (fun r ↦ UpperHalfSpace.constantField v (σ r)) (σ t)) t := by
    rw [← differentiableWithinAt_univ]
    exact differentiableWithinAt_sectionCoord σ (fun r ↦ UpperHalfSpace.constantField v (σ r))
      ((mdifferentiableAt_constantField v (σ t)).comp_mdifferentiableWithinAt t
        hσm.mdifferentiableWithinAt)
      (FiberBundle.mem_baseSet_trivializationAt P (TangentSpace 𝓘(ℝ, P)) (σ t))
  have h1 : DifferentiableAt ℝ (deriv fun s ↦ (γ s).re) t := by
    rw [hre]; exact hre'.differentiableAt
  have h2 : DifferentiableAt ℝ (deriv fun s ↦ (γ s).im) t := by
    rw [him]; exact him'.differentiableAt
  set v : ℂ := deriv (fun s ↦ (γ s : ℂ)) t with hv
  have hvt : curveVelocity 𝓘(ℝ, P) σ t = (tangentSpaceCastModel 𝓘(ℝ, P) (σ t)).symm
      (WithLp.toLp 2 (v.re, v.im)) := by
    apply (tangentSpaceCastModel 𝓘(ℝ, P) (σ t)).injective
    rw [hvel, hre, him, map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    simp only [UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective
    ext <;> simp [hv]
  have hcov (u : P) : tangentSpaceCastModel 𝓘(ℝ, P) (σ t)
      (alongCurve (leviCivitaConnection 𝓘(ℝ, P) (UpperHalfSpace ℝ)) σ
        (fun r ↦ UpperHalfSpace.constantField u (σ r)) t) =
      (UpperHalfSpace.height (σ t))⁻¹ • (inner ℝ (WithLp.toLp 2 (v.re, v.im) : P) u •
        (WithLp.toLp 2 (0, 1) : P) - v.im • u - u.snd • (WithLp.toLp 2 (v.re, v.im) : P)) := by
    rw [alongCurve_pullback (leviCivitaConnection 𝓘(ℝ, P) (UpperHalfSpace ℝ)) σ
      (UpperHalfSpace.constantField u) (hasMFDerivAt_curveVelocity hσm)
      (mdifferentiableAt_constantField u (σ t)), hvt]
    exact UpperHalfSpace.leviCivitaConnection_const_apply (σ t) (WithLp.toLp 2 (v.re, v.im)) u
  have hacc : acceleration (leviCivitaConnection 𝓘(ℝ, P) (UpperHalfSpace ℝ)) σ t =
      (deriv (deriv fun s ↦ (γ s).re) t •
          UpperHalfSpace.constantField (WithLp.toLp 2 (1, 0)) (σ t) +
        deriv (fun s ↦ (γ s).re) t •
          alongCurve (leviCivitaConnection 𝓘(ℝ, P) (UpperHalfSpace ℝ)) σ
            (fun r ↦ UpperHalfSpace.constantField (WithLp.toLp 2 (1, 0)) (σ r)) t) +
      (deriv (deriv fun s ↦ (γ s).im) t •
          UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) (σ t) +
        deriv (fun s ↦ (γ s).im) t •
          alongCurve (leviCivitaConnection 𝓘(ℝ, P) (UpperHalfSpace ℝ)) σ
            (fun r ↦ UpperHalfSpace.constantField (WithLp.toLp 2 (0, 1)) (σ r)) t) := by
    rw [acceleration_def, hvel, alongCurve_add _ _ _ _ ?_ ?_, alongCurve_smul _ _ _ _ h1 (hcd _),
      alongCurve_smul _ _ _ _ h2 (hcd _)]
    · rw [sectionCoord_fun_smul]; exact h1.smul (hcd _)
    · rw [sectionCoord_fun_smul]; exact h2.smul (hcd _)
  have hiso := upperHalfSpaceIsometry.isLocalRiemannianIsometry.mfderiv_acceleration hγ t
  have hfin := congrArg (tangentSpaceCastModel 𝓘(ℝ, P) (σ t)) (hiso.trans hacc)
  have hh : UpperHalfSpace.height (σ t) = (γ t).im :=
    UpperHalfPlane.height_upperHalfSpaceIsometry_apply (γ t)
  have hl := UpperHalfPlane.tangentSpaceCastModel_mfderiv_upperHalfSpaceIsometry (γ t)
    (acceleration (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ) γ t)
  have hfin' := hl.symm.trans hfin
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hcov, hcov, hh, hre,
    him] at hfin'
  simp only [UpperHalfSpace.constantField_apply, ContinuousLinearEquiv.apply_symm_apply] at hfin'
  have hr1 : deriv (fun r ↦ (deriv (fun s ↦ (γ s : ℂ)) r).re) t =
    (deriv (deriv fun s ↦ (γ s : ℂ)) t).re := hre'.deriv
  have hr2 : deriv (fun r ↦ (deriv (fun s ↦ (γ s : ℂ)) r).im) t =
    (deriv (deriv fun s ↦ (γ s : ℂ)) t).im := him'.deriv
  rw [hr1, hr2, ← hv] at hfin'
  have hsq : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hsq' : (‖v‖ : ℂ) ^ 2 = ((v.re * v.re + v.im * v.im : ℝ) : ℂ) := by
    rw [← hsq]; push_cast; rfl
  rw [hsq']
  have e1 := congrArg (fun p : P ↦ p.fst) hfin'
  have e2 := congrArg (fun p : P ↦ p.snd) hfin'
  simp [WithLp.prod_inner_apply] at e1 e2
  apply Complex.ext
  · rw [e1]; simp [← Complex.ofReal_inv]; ring
  · rw [e2]; simp [← Complex.ofReal_inv]; ring

/-- The unit normal on the left of a curve in the upper half-plane: the vector `i γ' / |γ'|` in
the coordinate `z`, scaled to unit length. It vanishes where the velocity vanishes. -/
def leftNormal (γ : ℝ → ℍ) (t : ℝ) : TangentSpace 𝓘(ℝ, ℂ) (γ t) :=
  (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t)).symm
    (((γ t).im / ‖deriv (fun s ↦ (γ s : ℂ)) t‖ : ℝ) *
      (Complex.I * deriv (fun s ↦ (γ s : ℂ)) t))

/-- The normal on the left has unit length where the velocity does not vanish. -/
theorem norm_leftNormal (h : deriv (fun s ↦ (γ s : ℂ)) t ≠ 0) : ‖leftNormal γ t‖ = 1 := by
  rw [UpperHalfPlane.norm_tangentSpace, leftNormal, ContinuousLinearEquiv.apply_symm_apply,
    norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (γ t).im_pos.le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h), div_self (γ t).im_ne_zero]

/-- The normal on the left is orthogonal to the velocity. -/
theorem inner_leftNormal (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) :
    ⟪leftNormal γ t, curveVelocity 𝓘(ℝ, ℂ) γ t⟫_ℝ = 0 := by
  rw [UpperHalfPlane.inner_tangentSpace, leftNormal, ContinuousLinearEquiv.apply_symm_apply,
    tangentSpaceCastModel_curveVelocity hγ, Complex.inner]
  simp
  ring_nf
  simp

/-- The speed of a curve in the upper half-plane is `|γ'| / y`. -/
theorem norm_curveVelocity_eq (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) :
    ‖curveVelocity 𝓘(ℝ, ℂ) γ t‖ = ‖deriv (fun s ↦ (γ s : ℂ)) t‖ / (γ t).im := by
  rw [UpperHalfPlane.norm_tangentSpace, tangentSpaceCastModel_curveVelocity hγ]

/-- **The geodesic curvature in the upper half-plane.** The geodesic curvature of a `C²` curve
`γ = x + iy` with respect to the unit normal on its left is
`(y Im(γ̄' γ'') + x' |γ'|²) / |γ'|³`. -/
theorem geodesicCurvature_leftNormal (hγ : ContDiff ℝ 2 fun s ↦ (γ s : ℂ)) (t : ℝ) :
    geodesicCurvature γ (leftNormal γ) t =
      ((γ t).im * (conj (deriv (fun s ↦ (γ s : ℂ)) t) *
          deriv (deriv fun s ↦ (γ s : ℂ)) t).im +
        (deriv (fun s ↦ (γ s : ℂ)) t).re * ‖deriv (fun s ↦ (γ s : ℂ)) t‖ ^ 2) /
      ‖deriv (fun s ↦ (γ s : ℂ)) t‖ ^ 3 := by
  have hm := contMDiff_upperHalfPlane_iff.2 hγ
  rw [geodesicCurvature_def, norm_curveVelocity_eq (hm.mdifferentiable two_ne_zero t),
    UpperHalfPlane.inner_tangentSpace, tangentSpaceCastModel_acceleration hm, leftNormal,
    ContinuousLinearEquiv.apply_symm_apply, Complex.inner]
  set v : ℂ := deriv (fun s ↦ (γ s : ℂ)) t
  set a : ℂ := deriv (deriv fun s ↦ (γ s : ℂ)) t
  have hy := (γ t).im_ne_zero
  have hsq : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  by_cases h : ‖v‖ = 0
  · simp [h]
  have hsq' : (‖v‖ : ℂ) ^ 2 = ((v.re * v.re + v.im * v.im : ℝ) : ℂ) := by
    rw [← hsq]; push_cast; rfl
  rw [hsq']
  simp [← Complex.ofReal_inv]
  field_simp
  rw [hsq]
  ring

end TopComb.HyperbolicPlane
