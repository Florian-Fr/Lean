module

public import MetricReconstruction.RotationQuotientSecondOdd
public import MetricReconstruction.RotationQuotientCodimensionThreeExtended

public section

/-! # Homology consequences of the prime-exponent splitting condition -/

noncomputable section

open CategoryTheory Limits Real TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- Splitting at every prime makes codimension-three integral homology of the rotation
quotient infinite cyclic in sphere dimensions at least four. -/
theorem rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    (n : ℕ) (hn : 4 ≤ n) (hsplit : ∀ p, p.Prime → BinarySimplexCentralExtensionsSplit n p) :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃+ ℤ) :=
  rotationQuotientCodimensionThreeHomology_equiv_int_of_isZero_secondHomology n hn
    (isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes n (by omega) hsplit)

/-- Splitting at every prime makes integral homology in degree `n + 3` of the critical
geodesic thickening vanish. -/
theorem isZero_criticalGeodesicSphereHomology_add_three_of_split_central_extensions_all_primes
    (n : ℕ) (hn : 2 ≤ n) (hsplit : ∀ p, p.Prime → BinarySimplexCentralExtensionsSplit n p) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 3)) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact (isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes n hn hsplit).of_iso
    (criticalGeodesicSphereHomologySuccIso n 1)

/-- Splitting at every prime makes integral homology in degree `n + 3` of the critical
chordal thickening vanish. -/
theorem isZero_criticalChordalSphereHomology_add_three_of_split_central_extensions_all_primes
    (n : ℕ) (hn : 2 ≤ n) (hsplit : ∀ p, p.Prime → BinarySimplexCentralExtensionsSplit n p) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology (n + 3)) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  exact (isZero_rotationQuotientSecondHomology_of_split_central_extensions_all_primes n hn hsplit).of_iso
    (criticalChordalSphereHomologySuccIso n 1)

/-- Splitting at every prime makes integral codimension-three homology of the critical
geodesic thickening infinite cyclic in sphere dimensions at least four. -/
theorem criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    (n : ℕ) (hn : 4 ≤ n) (hsplit : ∀ p, p.Prime → BinarySimplexCentralExtensionsSplit n p) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 2) ≃+ ℤ) := by
  let d := (n + 1).choose 2
  let k := d - 4
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    n hn hsplit
  change (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 3) ≃+ ℤ) at e
  rw [show d - 3 = k + 1 by omega] at e
  rw [show d + n - 2 = (k + (n + 1)) + 1 by omega]
  exact ⟨(criticalGeodesicSphereHomologySuccIso n k).toLinearEquiv.toAddEquiv.trans e⟩

/-- Splitting at every prime makes integral codimension-three homology of the critical
chordal thickening infinite cyclic in sphere dimensions at least four. -/
theorem criticalChordalSphereCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    (n : ℕ) (hn : 4 ≤ n) (hsplit : ∀ p, p.Prime → BinarySimplexCentralExtensionsSplit n p) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 2) ≃+ ℤ) := by
  let d := (n + 1).choose 2
  let k := d - 4
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_of_split_central_extensions_all_primes
    n hn hsplit
  change (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 3) ≃+ ℤ) at e
  rw [show d - 3 = k + 1 by omega] at e
  rw [show d + n - 2 = (k + (n + 1)) + 1 by omega]
  exact ⟨(criticalChordalSphereHomologySuccIso n k).toLinearEquiv.toAddEquiv.trans e⟩

end MetricReconstruction
