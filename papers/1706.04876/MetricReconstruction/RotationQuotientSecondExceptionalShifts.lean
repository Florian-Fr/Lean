module

public import MetricReconstruction.JoinSphereHomologyCoefficients
public import MetricReconstruction.RotationQuotientSecondExceptional

public section

/-!
# The critical thickening groups detected by second homology

With abelian coefficients, the exceptional groups of the four- and
five-sphere thickenings are the quotient by three in degree `n + 3`
and the subgroup killed by three in codimension two.
-/

open CategoryTheory Real TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- For the four- and five-spheres, the critical geodesic thickening has
homology `M/3M` in degree `n + 3` with coefficients in `M`. -/
theorem criticalGeodesicSphereHomology_add_three_equiv_quotSMulTopThree
    (n : ℕ) (hn : n = 4 ∨ n = 5) (M : ModuleCat.{0} ℤ) :
    Nonempty (↥((TopCat.toSSet.obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology M (n + 3)) ≃+ QuotSMulTop (3 : ℤ) M) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  obtain ⟨e⟩ := rotationQuotientSecondHomology_equiv_quotSMulTopThree n hn M
  exact ⟨(criticalGeodesicSphereHomologySuccIsoCoefficients n 1 M).toLinearEquiv.toAddEquiv.trans e⟩

/-- For the four- and five-spheres, the critical chordal thickening has
homology `M/3M` in degree `n + 3` with coefficients in `M`. -/
theorem criticalChordalSphereHomology_add_three_equiv_quotSMulTopThree
    (n : ℕ) (hn : n = 4 ∨ n = 5) (M : ModuleCat.{0} ℤ) :
    Nonempty (↥((TopCat.toSSet.obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology M (n + 3)) ≃+ QuotSMulTop (3 : ℤ) M) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  obtain ⟨e⟩ := rotationQuotientSecondHomology_equiv_quotSMulTopThree n hn M
  exact ⟨(criticalChordalSphereHomologySuccIsoCoefficients n 1 M).toLinearEquiv.toAddEquiv.trans e⟩

/-- For the four- and five-spheres, the homology of the critical geodesic
thickening two degrees below the top is the subgroup of `M` killed by three. -/
theorem criticalGeodesicSphereCodimensionTwoHomology_equiv_threeTorsion
    (n : ℕ) (hn : n = 4 ∨ n = 5) (M : ModuleCat.{0} ℤ) :
    Nonempty (↥((TopCat.toSSet.obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology M ((n + 1).choose 2 + n - 1))
        ≃+ AddSubgroup.torsionBy M 3) := by
  let d := (n + 1).choose 2
  let k := d - 3
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨e⟩ := rotationQuotientCodimensionTwoHomology_equiv_threeTorsion n hn M
  rw [show d - 2 = k + 1 by omega] at e
  rw [show d + n - 1 = (k + (n + 1)) + 1 by omega]
  exact ⟨(criticalGeodesicSphereHomologySuccIsoCoefficients n k M).toLinearEquiv.toAddEquiv.trans e⟩

/-- For the four- and five-spheres, the homology of the critical chordal
thickening two degrees below the top is the subgroup of `M` killed by three. -/
theorem criticalChordalSphereCodimensionTwoHomology_equiv_threeTorsion
    (n : ℕ) (hn : n = 4 ∨ n = 5) (M : ModuleCat.{0} ℤ) :
    Nonempty (↥((TopCat.toSSet.obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology M ((n + 1).choose 2 + n - 1))
        ≃+ AddSubgroup.torsionBy M 3) := by
  let d := (n + 1).choose 2
  let k := d - 3
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨e⟩ := rotationQuotientCodimensionTwoHomology_equiv_threeTorsion n hn M
  rw [show d - 2 = k + 1 by omega] at e
  rw [show d + n - 1 = (k + (n + 1)) + 1 by omega]
  exact ⟨(criticalChordalSphereHomologySuccIsoCoefficients n k M).toLinearEquiv.toAddEquiv.trans e⟩

end MetricReconstruction
