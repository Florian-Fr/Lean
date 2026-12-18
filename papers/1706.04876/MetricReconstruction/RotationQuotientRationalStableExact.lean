module

public import MetricReconstruction.RotationQuotientRationalStable
public import MetricReconstruction.RotationQuotientRationalNine

@[expose] public section

/-! # Tenth and eleventh rational Betti numbers of the rotation quotients -/

noncomputable section

open Metric Module TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- From the eight-sphere onward, the tenth rational Betti number is one.
The eleventh is two for the eleven-sphere and one in the other dimensions. -/
theorem finrank_rotationQuotientTenthEleventhRationalHomology (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 10) = 1 ∧
      finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 11) = if n = 11 then 2 else 1 :=
  finrank_rotationQuotientTenthEleventhRationalHomology_of_eight
    ((finrank_rotationQuotientEightRationalHomology 10).trans (by decide))
    ((finrank_rotationQuotientEightRationalHomology 11).trans (by decide)) n hn

/-- The shifted tenth and eleventh rational Betti numbers of the critical
geodesic thickening in sphere dimensions at least eight. -/
theorem finrank_criticalGeodesicSphereRationalHomology_tenth_eleventh (n : ℕ) (hn : 8 ≤ n) :
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
      (Real.arccos (-1 / ((n : ℝ) + 1)))))
    finrank ℚ (fieldHomology ℚ X (n + 11)) = 1 ∧
      finrank ℚ (fieldHomology ℚ X (n + 12)) = if n = 11 then 2 else 1 := by
  have h := finrank_rotationQuotientTenthEleventhRationalHomology n hn
  have h₁₀ := (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 9)).toLinearEquiv.finrank_eq.trans h.1
  have h₁₁ := (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 10)).toLinearEquiv.finrank_eq.trans h.2
  rw [show 9 + (n + 1) + 1 = n + 11 by omega] at h₁₀
  rw [show 10 + (n + 1) + 1 = n + 12 by omega] at h₁₁
  exact ⟨h₁₀, h₁₁⟩

/-- The shifted tenth and eleventh rational Betti numbers of the critical
chordal thickening in sphere dimensions at least eight. -/
theorem finrank_criticalChordalSphereRationalHomology_tenth_eleventh (n : ℕ) (hn : 8 ≤ n) :
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
      (Real.sqrt (2 + 2 / ((n : ℝ) + 1)))))
    finrank ℚ (fieldHomology ℚ X (n + 11)) = 1 ∧
      finrank ℚ (fieldHomology ℚ X (n + 12)) = if n = 11 then 2 else 1 := by
  have h := finrank_rotationQuotientTenthEleventhRationalHomology n hn
  have h₁₀ := (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 9)).toLinearEquiv.finrank_eq.trans h.1
  have h₁₁ := (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 10)).toLinearEquiv.finrank_eq.trans h.2
  rw [show 9 + (n + 1) + 1 = n + 11 by omega] at h₁₀
  rw [show 10 + (n + 1) + 1 = n + 12 by omega] at h₁₁
  exact ⟨h₁₀, h₁₁⟩

end MetricReconstruction
