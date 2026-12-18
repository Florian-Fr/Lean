module

public import MetricReconstruction.RotationQuotientThreeIntegral

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

public section

/-!
# Third integral homology of the four-simplex rotation quotient

The exact sequence of the quaternion Thom pair expresses the third homology
of its sphere bundle as an extension of one free cyclic group by another.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti TopComb TopComb.Discontinuity
open scoped Quaternion

namespace MetricReconstruction

open RegularFrame

private def pairThirdHomologyLinearEquiv (P : TopPair.{0})
    (h₄ : IsZero (((singularChains ℤ).obj P.fst).homology 4))
    (h₃rel : IsZero (P.singularHomology (ModuleCat.of ℤ ℤ) 3))
    (e₄ : P.singularHomology (ModuleCat.of ℤ ℤ) 4 ≅ ModuleCat.of ℤ ℤ)
    (e₃ : ((singularChains ℤ).obj P.fst).homology 3 ≃ₗ[ℤ] ℤ) :
    ((singularChains ℤ).obj P.snd).homology 3 ≃ₗ[ℤ] ℤ × ℤ := by
  let R := ModuleCat.of ℤ ℤ
  let S := ShortComplex.mk _ _ (P.singularHomologyδ_comp R 4 3 rfl)
  have hex : S.Exact := P.singularHomology_exact_subspace R 4 3 rfl
  have hmono : Mono S.f :=
    (P.singularHomology_exact_relative R 4 3 rfl).mono_g (h₄.eq_of_src _ _)
  have hepi : Epi S.g := P.epi_homologyMap_map_of_isZero R h₃rel
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' hex hmono hepi
  let : Module.Free ℤ S.X₃ := Module.Free.of_equiv e₃.symm
  let : Projective S.X₃ := ModuleCat.projective_of_categoryTheory_projective S.X₃
  let split := hS.splittingOfProjective
  exact ((split.isoBinaryBiproduct ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans
    (e₄.toLinearEquiv.prodCongr e₃)

/-- The four-simplex rotation quotient is path-connected and has infinite cyclic zeroth homology. -/
def rotationQuotientThreeZerothHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology 0 ≃ₗ[ℤ] ℤ := by
  have h := QuotientGroup.isQuotientMap_mk (simplexRotationGroup 3)
  let : PathConnectedSpace (SimplexRotationQuotient 3) := h.surjective.pathConnectedSpace h.continuous
  exact (asIso (TopCat.singularHomology₀ε (TopCat.of (SimplexRotationQuotient 3))
    (ModuleCat.of ℤ ℤ))).toLinearEquiv

/-- The third integral homology of the four-simplex rotation quotient is free of rank two. -/
def rotationQuotientThreeThirdHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology 3 ≃ₗ[ℤ] ℤ × ℤ := by
  let R := ModuleCat.of ℤ ℤ
  let P := thomPair ℍ[ℝ] QuaternionSphereVectorBundle
  let e₁ := quaternionThomFstHomotopyEquiv
  let e₂ := quaternionThomSndHomotopyEquiv
  have h₄ : IsZero (((singularChains ℤ).obj P.fst).homology 4) :=
    (isZero_quaternionSimplexHomology_of_ne 4 (by decide) (by decide)).of_iso
      (e₁.singularHomologyIso R 4)
  let e₃ : ((singularChains ℤ).obj P.fst).homology 3 ≃ₗ[ℤ] ℤ :=
    (e₁.singularHomologyIso R 3).toLinearEquiv.trans quaternionSimplexThirdHomologyLinearEquiv
  exact (e₂.singularHomologyIso R 3).symm.toLinearEquiv.trans
    (pairThirdHomologyLinearEquiv P h₄ isZero_quaternionThomHomology_three
      quaternionThomRankHomologyIso e₃)

/-- The critical geodesic thickening of the three-sphere has seventh integral homology
free of rank two. -/
def criticalGeodesicThreeSphereSeventhHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 3))
        (Real.arccos (-1 / ((3 : ℝ) + 1))))))).homology 7 ≃ₗ[ℤ] ℤ × ℤ :=
  (criticalGeodesicSphereHomologySuccIso 3 2).toLinearEquiv.trans
    rotationQuotientThreeThirdHomologyLinearEquiv

/-- The critical chordal thickening of the three-sphere has seventh integral homology
free of rank two. -/
def criticalChordalThreeSphereSeventhHomologyLinearEquiv :
    ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere 3)
        (Real.sqrt (2 + 2 / ((3 : ℝ) + 1))))))).homology 7 ≃ₗ[ℤ] ℤ × ℤ :=
  (criticalChordalSphereHomologySuccIso 3 2).toLinearEquiv.trans
    rotationQuotientThreeThirdHomologyLinearEquiv

end MetricReconstruction
