module

public import TopComb.Cohomology.LieGroups.ChernSuspension
public import TopComb.Cohomology.Grassmann.Presentation
public import TopComb.Cohomology.Powers

@[expose] public section

/-!
# Geometric generators of Grassmannian cohomology

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GeometricGenerators.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

namespace Borel
variable {a b s t} {c : Class X ℚ s} {p : Class Y ℚ t}
variable (C : Chart X a b s c) (P : Chart Y a b t p)
/-- A consequence for every universal and complementary generator,
including generators of weight higher than one. -/
theorem iso_generators (i : Vars a b) (u : Class X ℚ (s*wt i)) (v : Class Y ℚ (t*wt i))
    (hc : C.coord _ u = proj a b (MvPolynomial.X i)) (hp : P.coord _ v = proj a b (MvPolynomial.X i)) :
    iso C P (wt i) u = v := P.inj _ ((iso_coord ..).trans (hc.trans hp.symm))
theorem iso_unit (u : Class X ℚ (s*0)) (v : Class Y ℚ (t*0)) (hc : C.coord _ u = 1) (hp : P.coord _ v = 1) :
    iso C P 0 u = v := P.inj _ ((iso_coord ..).trans (hc.trans hp.symm))
end Borel

end TopComb.Geometry
