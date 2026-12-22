module

public import TopComb.Index.EquivHopf.RetractCap
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Testing normal classes on one fibre

In a chart with a vector space as base, the normal fibre over the chart
centre is a deformation retract of the whole chart as a pair. Thus the
restriction of a relative class to the chart is determined by its pullback
to that one fibre.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set TauCeti
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {F E M : Type} [NormedAddCommGroup F] [NormedAddCommGroup E]
  [TopologicalSpace M] {U : Set M} (j : C(F × E, M))
  (hu : MapsTo j ((fst (TopCat.of F) (TopCat.of E)) ⁻¹' {0}ᶜ) U)

/-- The normal fibre of the chart at its centre, as a map of pairs. -/
def normalChartFibre : pointPair (0 : F) ⟶ ofSubset (X := TopCat.of M) U :=
  ofSubsetMap (TopCat.ofHom ⟨fun v => j (v, 0), by fun_prop⟩) (fun v hv => hu (x := (v, 0)) hv)

variable [NormedSpace ℝ E] {p : ℕ}
  (t : (ofSubset (X := TopCat.of M) U).singularCohomology intCoeff ℤ intCoeff p)
  (a : PointClass (0 : F) p)

/-- A fibre test for the full relative class in a normal-first chart. The
contraction leaves the first component fixed throughout. -/
theorem normalChart_restrict_of_fibre
    (hf : TopPair.singularCohomologyMap (normalChartFibre j hu) p t = a) :
    TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom j) hu) p t =
      TopPair.singularCohomologyMap
        (ofSubsetMap (fst (TopCat.of F) (TopCat.of E)) (mapsTo_preimage _ {0}ᶜ)) p a := by
  let π : C(F × E, F) := ContinuousMap.fst
  let i : C(F, F × E) := ⟨fun v => (v, 0), by fun_prop⟩
  have hi : Function.LeftInverse π i := fun _ => rfl
  let H : (i.comp π).Homotopy (ContinuousMap.id (F × E)) :=
    { toFun := fun t => (t.2.1, (t.1 : ℝ) • t.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => Prod.ext rfl (zero_smul _ _)
      map_one_left := fun _ => Prod.ext rfl (one_smul _ _) }
  have hh := retractProjectionHomotopy π i hi H (fun _ _ => rfl) {0}
  let f := ofSubsetMap (TopCat.ofHom j) hu
  have he : normalChartFibre j hu = retractSection π i hi {0} ≫ f := by
    apply TopPair.hom_ext_of_fst
    unfold normalChartFibre retractSection f
    erw [Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst]
    rfl
  have hh' := hh.congr_singularCohomologyMap intCoeff ℤ intCoeff p
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_id] at hh'
  have hz := ConcreteCategory.congr_hom hh' (TopPair.singularCohomologyMap f p t)
  rw [he] at hf
  erw [TopPair.singularCohomologyMap_comp_apply] at hf
  erw [ConcreteCategory.comp_apply, hf] at hz
  exact hz.symm

end TopComb.EquivHopf
