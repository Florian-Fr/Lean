module

public import TopComb.Index.EquivHopf.NormalChart
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass

/-!
# Thom classes and normal charts of an oriented bundle

Use the relative class specified by a model orientation and a model fibre
class. Its restriction to a normal chart can be read from the underlying
linear trivialization at the chart centre.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set TauCeti Module Bundle
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

variable {N : Type} [TopologicalSpace N] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Z : N → Type}
  [TopologicalSpace (TotalSpace F Z)] [∀ x, AddCommMonoid (Z x)] [∀ x, Module ℝ (Z x)]
  [∀ x, TopologicalSpace (Z x)] [FiberBundle F Z] [VectorBundle ℝ F Z]
  {ι : Type*} [Fintype ι] (o : VectorBundleOrientation F Z ι)
  (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι)
  {K : Type*} [CommRing K] {R' M' : ModuleCat.{0} K} [Module.Projective K R']
  (a : (ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M' (finrank ℝ F))

/-- Identify the complement of the range of the section with the nonzero vectors. -/
def bundleThomPairMap (F : Type) [NormedAddCommGroup F] (Z : N → Type)
    [TopologicalSpace (TotalSpace F Z)] [∀ x, AddCommMonoid (Z x)] :
    ofSubset (X := TopCat.of (TotalSpace F Z)) (range (zeroSection F Z))ᶜ ⟶ thomPair F Z :=
  ofSubsetMap (𝟙 (TopCat.of (TotalSpace F Z))) (zeroSectionCompl_eq_compl_range F Z).symm.subset

/-- The cohomology class normalized by the chosen model, supported on the zero section. -/
def bundleThom :
    (ofSubset (X := TopCat.of (TotalSpace F Z)) (range (zeroSection F Z))ᶜ).singularCohomology
      R' K M' (finrank ℝ F) :=
  TopPair.singularCohomologyMap (bundleThomPairMap F Z) (finrank ℝ F)
    (o.thomClassOfModel hι ω a)

variable (e : Trivialization F (π F Z)) [e.IsLinear ℝ] {x : N} (hx : x ∈ e.baseSet)
  (hor : e.mapOrientation ι hx (o x) = ω)
  {E : Type} [NormedAddCommGroup E] (j : C(F × E, TotalSpace F Z))
  (hu : MapsTo j ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) (range (zeroSection F Z))ᶜ)
  (hj : ∀ v, j (v, 0) = TotalSpace.mk x ((e.continuousLinearEquivAt ℝ x hx).symm v))

include hj hor in
/-- In positive fibre coordinates the restriction is exactly the model class. -/
theorem bundleThom_restrict :
    TopPair.singularCohomologyMap (normalChartFibre j hu) (finrank ℝ F)
      (bundleThom o hι ω a) = a := by
  let L := e.continuousLinearEquivAt ℝ x hx
  have hs : normalChartFibre j hu ≫ bundleThomPairMap F Z =
      L.complZeroPairIso.inv ≫ fiberThomPairMap F Z x := by
    apply TopPair.hom_ext_of_fst
    unfold normalChartFibre bundleThomPairMap
    erw [Hom.fst_comp, Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, Category.comp_id]
    apply TopCat.ext
    intro v
    erw [ConcreteCategory.comp_apply, fiberThomPairMap_fst_apply,
      ContinuousLinearEquiv.complZeroPairIso_inv_fst_apply]
    exact hj v
  have hr := o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
    (hι := hι) (g := a) e hx hor
  erw [bundleThom, ← TopPair.singularCohomologyMap_comp_apply, hs,
    TopPair.singularCohomologyMap_comp_apply, hr, ← TopPair.singularCohomologyMap_comp_apply,
    Iso.inv_hom_id, TopPair.singularCohomologyMap_id]
  rfl

end TopComb.EquivHopf
