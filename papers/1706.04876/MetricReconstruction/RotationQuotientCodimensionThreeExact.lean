module

public import MetricReconstruction.RotationQuotientCodimensionThreeDecomposition
public import MetricReconstruction.RotationQuotientTransferFiniteness

@[expose] public section

/-!
# Exact integral homology in codimension three for dimensions four and five
-/

noncomputable section

open AlgebraicTopology CategoryTheory Real TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- In the four- and five-sphere cases, the integral homology of the simplex
rotation quotient three degrees below the top is `ℤ × ℤ/3`. -/
theorem rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (rotationQuotientCodimensionThreeHomology n ≃ₗ[ℤ] ℤ × ZMod 3) := by
  let : Module.Finite ℤ (rotationQuotientCodimensionThreeHomology n) :=
    finite_rotationQuotientCodimensionThreeIntegralHomology n hn
  exact rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree_of_exponent n hn
    (nsmul3_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree n hn)

/-- The critical geodesic thickening of the four- or five-sphere has integral
homology `ℤ × ℤ/3` in codimension three. -/
theorem criticalGeodesicSphereCodimensionThreeHomology_equiv_int_prod_zmodThree
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 2)
        ≃ₗ[ℤ] ℤ × ZMod 3) := by
  let d := (n + 1).choose 2
  let k := d - 4
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree n hn
  change (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 3)
    ≃ₗ[ℤ] ℤ × ZMod 3) at e
  rw [show d - 3 = k + 1 by omega] at e
  rw [show d + n - 2 = (k + (n + 1)) + 1 by omega]
  exact ⟨(criticalGeodesicSphereHomologySuccIso n k).toLinearEquiv.trans e⟩

/-- The critical chordal thickening of the four- or five-sphere has integral
homology `ℤ × ℤ/3` in codimension three. -/
theorem criticalChordalSphereCodimensionThreeHomology_equiv_int_prod_zmodThree
    (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 2)
        ≃ₗ[ℤ] ℤ × ZMod 3) := by
  let d := (n + 1).choose 2
  let k := d - 4
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree n hn
  change (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (d - 3)
    ≃ₗ[ℤ] ℤ × ZMod 3) at e
  rw [show d - 3 = k + 1 by omega] at e
  rw [show d + n - 2 = (k + (n + 1)) + 1 by omega]
  exact ⟨(criticalChordalSphereHomologySuccIso n k).toLinearEquiv.trans e⟩

end MetricReconstruction
