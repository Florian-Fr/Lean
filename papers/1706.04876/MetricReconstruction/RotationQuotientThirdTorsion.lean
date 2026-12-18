module

public import MetricReconstruction.RotationQuotientCodimensionThreeCyclic
public import MetricReconstruction.RotationQuotientSecondExact

@[expose] public section

/-!
# The subgroup killed by three in codimension three

The coefficient sequence identifies the three-torsion subgroup from the exact
second integral homology.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Real TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- Multiplication in the coefficient sequence induces multiplication on integral homology. -/
theorem coefficientMultiplicationHomology (X : TopCat.{0}) (p j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) j).map (modCoefficients p).f).app X =
      p • 𝟙 (((singularChains ℤ).obj X).homology j) := by
  let H := singularChainComplexFunctor (ModuleCat.{0} ℤ) ⋙
    (evaluation _ _).obj X ⋙ HomologicalComplex.homologyFunctor _ _ j
  change H.map (p • 𝟙 (ModuleCat.of ℤ ℤ)) = p • 𝟙 (H.obj (ModuleCat.of ℤ ℤ))
  rw [Functor.map_nsmul, H.map_id]

set_option maxHeartbeats 600000 in
/-- Reduction modulo three identifies second field homology with the one-dimensional
vector space over the field of three elements. -/
def rotationQuotientSecondModThreeHomologyLinearEquiv (n : ℕ) (hn : n = 4 ∨ n = 5) :
    ((singularChains (ZMod 3)).obj (TopCat.of (SimplexRotationQuotient n))).homology 2
      ≃ₗ[ZMod 3] ZMod 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let X := TopCat.of (SimplexRotationQuotient n)
  let I₂ := ((singularChains ℤ).obj X).homology 2
  let S := modCoefficients 3
  let hS := modCoefficients_shortExact 3 (by decide)
  let f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map S.f).app X
  let g := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map S.g).app X
  let e := (rotationQuotientSecondHomology_cyclicThree n hn).some
  have hthree (x : I₂) : (3 : ℕ) • x = 0 := by
    apply e.injective
    calc
      e ((3 : ℕ) • x) = (3 : ℕ) • e x := map_nsmul e 3 x
      _ = (3 : ZMod 3) * e x := (Nat.cast_smul_eq_nsmul (ZMod 3) 3 (e x)).symm
      _ = e 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul, map_zero]
  have hf : f = 0 := by
    have h : f = (3 : ℕ) • 𝟙 I₂ := coefficientMultiplicationHomology X 3 2
    rw [h]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (3 : ℕ) • x = 0
    exact hthree x
  let : Mono g := (X.singularHomology_exact_coefficient₂ hS 2).mono_g hf
  let : Epi g := (X.singularHomology_exact_coefficient₃ hS 2 1 rfl).epi_f
    ((isZero_rotationQuotientFirstHomology n (by omega)).eq_of_tgt _ _)
  let := isIso_of_mono_of_epi g
  let er := singularHomologyRestrictModPrimeIso X 3 2
  let ei := er.toLinearEquiv.trans ((asIso g).toLinearEquiv.symm.trans e)
  refine { ei.toAddEquiv with map_smul' := fun c x => ?_ }
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
  change ei ((z : ZMod 3) • x) = (z : ZMod 3) • ei x
  exact (ei.map_smul z x).trans ((Int.cast_smul_eq_zsmul (ZMod 3) z (ei x)).symm)

/-- The subgroup killed by three in integral codimension-three homology is
one cyclic group of order three. -/
def rotationQuotientCodimensionThreeKerThreeLinearEquiv (n : ℕ) (hn : n = 4 ∨ n = 5) :
    LinearMap.ker ((3 : ℕ) • (LinearMap.id :
      rotationQuotientCodimensionThreeHomology n →ₗ[ℤ] rotationQuotientCodimensionThreeHomology n))
      ≃ₗ[ℤ] ZMod 3 :=
  (rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual n (by omega) 3 (by decide)).trans
    (((rotationQuotientSecondModThreeHomologyLinearEquiv n hn).dualMap.symm.trans
      (LinearMap.ringLmapEquivSelf (ZMod 3) (ZMod 3) (ZMod 3))).toAddEquiv.toIntLinearEquiv)

/-- Second homology of the rotation quotient gives the group in degree `n + 3`
of the critical geodesic thickening, for the four- and five-spheres. -/
theorem criticalGeodesicSphereHomology_add_three_equiv_zmodThree (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 3) ≃ₗ[ℤ] ZMod 3) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  obtain ⟨e⟩ := rotationQuotientSecondHomology_cyclicThree n hn
  exact ⟨(criticalGeodesicSphereHomologySuccIso n 1).toLinearEquiv.trans e⟩

/-- Second homology of the rotation quotient gives the group in degree `n + 3`
of the critical chordal thickening, for the four- and five-spheres. -/
theorem criticalChordalSphereHomology_add_three_equiv_zmodThree (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology (n + 3) ≃ₗ[ℤ] ZMod 3) := by
  rw [show n + 3 = (1 + (n + 1)) + 1 by omega]
  obtain ⟨e⟩ := rotationQuotientSecondHomology_cyclicThree n hn
  exact ⟨(criticalChordalSphereHomologySuccIso n 1).toLinearEquiv.trans e⟩

end MetricReconstruction
