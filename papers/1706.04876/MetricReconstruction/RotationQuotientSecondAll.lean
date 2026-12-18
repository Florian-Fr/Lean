module

public import MetricReconstruction.RotationQuotientSecondAllPrimes
public import MetricReconstruction.RotationQuotientSecondOddConsequences

public section

/-! # Integral second and codimension-three homology in dimensions at least six -/

noncomputable section

open CategoryTheory Limits Real TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- The simplex rotation quotient has zero second integral homology in sphere
dimensions at least six. -/
theorem isZero_rotationQuotientSecondHomology_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) :=
  isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes n (by omega)
    (binarySimplexCentralExtensionsSplit_of_six_le n hn)

/-- In sphere dimensions at least six, integral homology in degree `n + 3` of the
critical geodesic thickening vanishes. -/
theorem isZero_criticalGeodesicSphereHomology_add_three_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 3)) :=
  isZero_criticalGeodesicSphereHomology_add_three_of_split_central_extensions_all_primes
    n (by omega) (binarySimplexCentralExtensionsSplit_of_six_le n hn)

/-- In sphere dimensions at least six, integral homology in degree `n + 3` of the
critical chordal thickening vanishes. -/
theorem isZero_criticalChordalSphereHomology_add_three_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology (n + 3)) :=
  isZero_criticalChordalSphereHomology_add_three_of_split_central_extensions_all_primes
    n (by omega) (binarySimplexCentralExtensionsSplit_of_six_le n hn)

/-- The simplex rotation quotient has infinite cyclic integral homology in codimension
three in sphere dimensions at least six. -/
theorem rotationQuotientCodimensionThreeHomology_equiv_int_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃+ ℤ) :=
  rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    n (by omega) (binarySimplexCentralExtensionsSplit_of_six_le n hn)

/-- In sphere dimensions at least six, the critical geodesic thickening has infinite
cyclic integral homology in codimension three. -/
theorem criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 2) ≃+ ℤ) :=
  criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    n (by omega) (binarySimplexCentralExtensionsSplit_of_six_le n hn)

/-- In sphere dimensions at least six, the critical chordal thickening has infinite
cyclic integral homology in codimension three. -/
theorem criticalChordalSphereCodimensionThreeHomology_equiv_int_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 2) ≃+ ℤ) :=
  criticalChordalSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    n (by omega) (binarySimplexCentralExtensionsSplit_of_six_le n hn)

end MetricReconstruction
