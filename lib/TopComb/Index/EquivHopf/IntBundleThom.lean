module

public import TopComb.Index.EquivHopf.BundleThom

/-!
# Integral normalization of the bundle class

The cap product uses the integral linear structure of a preadditive
category. The vector bundle Thom theorem uses the linear structure of
modules over the coefficient ring. On abelian groups these agree by
uniqueness of the integral module action. Transport the construction
together with its fibre restriction law along this equality.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set TauCeti Module Bundle
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private theorem intLinear_unique (a b : Linear ℤ (ModuleCat.{0} ℤ)) : a = b := by
  cases a with
  | mk x _ _ =>
    cases b with
    | mk y _ _ =>
      have h : x = y := by funext X Y; exact Subsingleton.elim _ _
      subst y
      rfl

variable {N : Type} [TopologicalSpace N] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Z : N → Type}
  [TopologicalSpace (TotalSpace F Z)] [∀ x, AddCommMonoid (Z x)] [∀ x, Module ℝ (Z x)]
  [∀ x, TopologicalSpace (Z x)] [FiberBundle F Z] [VectorBundle ℝ F Z]
  {ι : Type*} [Fintype ι] (o : VectorBundleOrientation F Z ι)
  (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι)

private def integralFamily (L : Linear ℤ (ModuleCat.{0} ℤ)) :=
  letI := L
  { t : (ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      intCoeff ℤ intCoeff (finrank ℝ F) →
      (ofSubset (X := TopCat.of (TotalSpace F Z)) (range (zeroSection F Z))ᶜ).singularCohomology
        intCoeff ℤ intCoeff (finrank ℝ F) //
    ∀ a (e : Trivialization F (π F Z)) [e.IsLinear ℝ] {x : N} (hx : x ∈ e.baseSet),
      e.mapOrientation ι hx (o x) = ω →
      ∀ {E : Type} [NormedAddCommGroup E] (j : C(F × E, TotalSpace F Z))
        (hu : MapsTo j ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) (range (zeroSection F Z))ᶜ),
        (∀ v, j (v, 0) = TotalSpace.mk x ((e.continuousLinearEquivAt ℝ x hx).symm v)) →
        TopPair.singularCohomologyMap (normalChartFibre j hu) (finrank ℝ F) (t a) = a }

private def integralFamilyOfModel (L : Linear ℤ (ModuleCat.{0} ℤ)) :
    integralFamily o ω L := by
  have he : L = ModuleCat.instLinear := intLinear_unique _ _
  subst L
  refine ⟨bundleThom o hι ω, ?_⟩
  intro a e hl x hx hor E hE j hu hj
  exact bundleThom_restrict o hι ω a e hx hor j hu hj

variable (a : PointClass (0 : F) (finrank ℝ F))

/-- The Thom construction in the integral coefficient convention for caps. -/
@[no_expose] def intBundleThom :
    (ofSubset (X := TopCat.of (TotalSpace F Z)) (range (zeroSection F Z))ᶜ).singularCohomology
      intCoeff ℤ intCoeff (finrank ℝ F) :=
  (integralFamilyOfModel o hι ω Linear.preadditiveIntLinear).val a

/-- The integral Thom class restricts to its model on positive normal fibres. -/
theorem intBundleThom_restrict
    (e : Trivialization F (π F Z)) [e.IsLinear ℝ] {x : N} (hx : x ∈ e.baseSet)
    (hor : e.mapOrientation ι hx (o x) = ω)
    {E : Type} [NormedAddCommGroup E] (j : C(F × E, TotalSpace F Z))
    (hu : MapsTo j ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) (range (zeroSection F Z))ᶜ)
    (hj : ∀ v, j (v, 0) = TotalSpace.mk x ((e.continuousLinearEquivAt ℝ x hx).symm v)) :
    TopPair.singularCohomologyMap (normalChartFibre j hu) (finrank ℝ F)
      (intBundleThom o hι ω a) = a :=
  (integralFamilyOfModel o hι ω Linear.preadditiveIntLinear).property a e hx hor j hu hj

end TopComb.EquivHopf
