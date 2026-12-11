module

public import TopComb.Cohomology.Flags.TopPower
public import TopologicalFLM.Grassmannians
public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TopologicalFLM.Detection
public import TopologicalFLM.GeometricPowers
public import TopComb.Cohomology.Flags.Presentation

/-! Transfer of the rational coinvariant-ring calculation to full flag
manifolds equipped with the classical Borel cohomology presentation. -/

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Postnikov ContinuousMap MvPolynomial

/-- The full-flag vertex estimate from its rational Borel presentation. -/
theorem flags_of_chart {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (n : ℕ)
    (C : FlagBorel.Chart n) (e : HomotopyEquiv K.Realization (Flags n)) :
    Estimates 2 (2*(n*(n-1)/2)) (Fintype.card V) := by
  have := flags_nonempty n
  exact power_bound K e (by decide) C.top_power

end TopologicalFLM.Geometry
