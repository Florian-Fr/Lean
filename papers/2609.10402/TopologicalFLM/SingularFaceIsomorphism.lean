module

public import TopologicalFLM.SmallAffineHomotopy
public import TopologicalFLM.RoundedCochainPrimitive
public import TopologicalFLM.PositiveFaceDetection

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory TauCeti AffineRounding
attribute [local instance 1500] ModuleCat.instLinear
variable {V F : Type} [Fintype V] [LinearOrder V] [Field F] {K : AbstractSimplicialComplex V}
variable {fs : Facets V} (P : OrderedPresentation fs K)

/-- Pullback along rounded affine simplices is an isomorphism on cohomology.
The small-simplex inclusion induces the same map by the straight-line homotopy. -/
theorem straight_restriction_bijective (K : AbstractSimplicialComplex V) (d : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := RF F) (k := F) (M := RF F) (straighten K)) d) := by
  let e := smallSingularCohomologyIso (X := TopCat.of K.Realization) (RF F) F (RF F)
    (region K) (region_open K) (region_cover K) d
  have h := (((straightenHomotopy K).chainComplexMap (RF F)).linearYonedaFunctorMap F (RF F)).homologyMap_eq d
  have eq : e.hom = HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := RF F) (k := F) (M := RF F) (straighten K)) d :=
    (smallSingularCohomologyIso_hom ..).trans h
  rw [← eq]
  exact (ConcreteCategory.bijective_of_isIso e.hom)

/-- A singular class is detected on increasing affine faces in every positive degree. -/
theorem singularToFaces_succ_injective (d : ℕ) :
    Function.Injective (singularToFaces (F := F) fs P.presentation P.carried (d+1)) := by
  have zero (u : HF F K.Realization (d+1)) (hu : singularToFaces fs P.presentation P.carried (d+1) u = 0) : u = 0 := by
    obtain ⟨z,rfl⟩ := (singularCx F K.Realization).moduleCat_homologyπ_surjective (d+1) u
    apply (straight_restriction_bijective (F := F) K (d+1)).1
    rw [map_zero]
    exact straight_class_zero P d z hu
  intro u v eq
  exact sub_eq_zero.mp (zero (u-v) (by rw [map_sub,eq,sub_self]))

/-- The unit- and cup-product-preserving restriction from singular cohomology to the
ordered face computation is an isomorphism in every degree, over every field. -/
theorem singularToFaces_bijective (d : ℕ) :
    Function.Bijective (singularToFaces (F := F) fs P.presentation P.carried d) := by
  cases d with
  | zero => exact singularToFaces_zero_bijective fs P.presentation P.carried P.full
  | succ n =>
    have hinj := singularToFaces_succ_injective (F := F) P n
    exact ⟨hinj,(affine_injective_iff_surjective P (n+1)).mp hinj⟩

/-- The canonical comparison with singular cohomology, including its unit and cup product. -/
def singularFaceComparison (F : Type) [Field F] (dP : OrderedPresentation fs K) :
    Comparison fs (coho (canonicalUnit F K.Realization)) dP.presentation :=
  comparisonOfBijective fs dP.presentation dP.carried (singularToFaces_bijective dP)

theorem positiveDetection (F : Type) [Field F] [DecidableEq F] : PositiveDetection F :=
  fun P d _ _ => (singularToFaces_bijective P d).1

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
