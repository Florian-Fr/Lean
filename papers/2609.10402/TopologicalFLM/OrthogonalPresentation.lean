module

public import TopologicalFLM.ClassicalGroups
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TopComb.Cohomology.LieGroups.OrthogonalPresentation

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

theorem special_orthogonal_ring (h : ∀ n hn,TruncatedRing.Chart n hn) (n) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SO n)) :
    Real.exp (Real.sqrt (maxPow n-1:ℕ)/2)/2 ≤ (Fintype.card V:ℝ) ∧
    Real.exp (Real.sqrt (n-1:ℕ)/2)/2 ≤ Real.exp (Real.sqrt (maxPow n-1:ℕ)/2)/2 :=
  special_orthogonal K (TruncatedRing.nonzero h) n hn e
end TopologicalFLM.Geometry
