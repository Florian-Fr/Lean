module

public import TopComb.Cohomology.Steenrod.CupOne
public import TopologicalFLM.UnitaryRankDetection
public import TopComb.Cohomology.Steenrod.CupOneSquares

/-! Squaring a degree-`p+1` mod-two cocycle with the cup-one product gives
the natural operation of degree `p`. The coboundary witness is kept explicit
so the same formula can be used on a family of paths. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry.CupOne
open TopComb TopComb.Geometry TopComb.Geometry.CupOne
open CategoryTheory HomologicalComplex MonoidalCategory Postnikov TauCeti
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first nonidentity operation in the unitary calculation, constructed
on singular cochains. -/
def sqTwo : DegreeThreeOperation 5 := ⟨fun _ _ => square 2,fun f x => square_natural f 2 x⟩

end TopologicalFLM.Geometry.CupOne
