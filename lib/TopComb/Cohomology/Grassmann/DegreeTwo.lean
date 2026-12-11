module

public import TopComb.Homotopy.GrassmannHomotopy
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Singular

public section

/-!
# Degree-two cohomology of complex Grassmannians

In positive rank and corank the second homology of a complex Grassmannian
is infinite cyclic, and evaluation on a generator computes degree-two
cohomology with arbitrary abelian coefficients.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannDegreeTwo.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory Limits AlgebraicTopology TauCeti Postnikov
attribute [local instance 1500] ModuleCat.instLinear

private abbrev integralHomology (X : Type) [TopologicalSpace X] (k : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj integers).obj (TopCat.of X)

/-- Integral second homology from the boundary of the Stiefel fibration and Hurewicz. -/
def complexGrassmannHomologyTwo {r n : ℕ} (hr : 0 < r) (hn : r < n) (b : CGr r n) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj integers).obj (TopCat.of (CGr r n)) ≃ₗ[ℤ] ℤ := by
  have hs := complex_grassmannian_simply_connected hn
  have hb (k : ℕ) (hk : k < 2) : Subsingleton (HomotopyGroup (Fin k) (CGr r n) b) := by
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b).1 inferInstance
    · exact (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton
  let h := _root_.HomotopyGroup.hurewiczAddEquiv (n := 0) hb
  exact (h.symm.trans (complexGrassmannPiTwo hr hn b).toAdditive).toIntLinearEquiv

private def evaluateAtOne {k : Type} [CommRing k] (M : ModuleCat.{0} k) :
    (ModuleCat.of k k ⟶ M) ≃ₗ[k] M :=
  ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k M

/-- The second cohomology of a complex Grassmannian with abelian coefficients M is M. -/
def complexGrassmannDegreeTwo {r n : ℕ} (hr : 0 < r) (hn : r < n) (M : ModuleCat.{0} ℤ) :
    H (CGr r n) M 2 ≃ₗ[ℤ] M := by
  have hs := complex_grassmannian_simply_connected hn
  let b := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℂ)).mpr hn.le |>.some
  let X := TopCat.of (CGr r n)
  have hπ : Subsingleton (FundamentalGroup X b) :=
    (simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.1 hs).2 b
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X b))) :=
    (Group.Abelianization.surjective_of (FundamentalGroup X b)).subsingleton
  have hH₁ : Subsingleton (integralHomology (CGr r n) 1) :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := X) b).surjective.subsingleton
  have : Projective (integralHomology (CGr r n) 1) := (ModuleCat.isZero_of_subsingleton _).projective
  let e := (complexGrassmannHomologyTwo hr hn b).toModuleIso
  exact X.singularKroneckerEquivSuccOfProjectiveHomology integers M 1 ≪≫ₗ
    Linear.homCongr ℤ e (Iso.refl M) ≪≫ₗ evaluateAtOne M

end TopComb.Geometry
