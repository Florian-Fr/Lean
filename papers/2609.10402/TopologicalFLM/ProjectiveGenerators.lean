module

public import TopComb.Cohomology.EulerPeriodicity
public import TopComb.Cohomology.Projective.Representatives
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Exact
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.QuaternionicProjectiveSpace
public import TopComb.Cohomology.Projective.Generators
public import TopologicalFLM.Detection
public import TopologicalFLM.GeometricPowers

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory CategoryTheory.Limits Set Module Bundle TauCeti Postnikov ProjectiveLines
open scoped LinearAlgebra.Projectivization Quaternion
attribute [local instance 1500] ModuleCat.instLinear

/-- Corollary 26 for finite complexes homotopy equivalent to quaternionic projective space. -/
theorem quaternion_projective {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : ContinuousMap.HomotopyEquiv K.Realization (QuaternionicProjectiveSpace n)) :
    Estimates 4 (4*n) (Fintype.card V) := quaternion_projective_of_inputs K quaternion_integral_powers n e

end TopologicalFLM.Geometry
