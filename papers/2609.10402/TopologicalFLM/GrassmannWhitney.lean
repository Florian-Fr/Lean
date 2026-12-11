module

public import TopComb.Cohomology.Grassmann.TopPower
public import TauCeti.Topology.Grassmannian.Projectivization
public import TopologicalFLM.Detection
public import TopologicalFLM.GeometricPowers

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open scoped LinearAlgebra.Projectivization

set_option linter.unusedVariables false in

/-- The complex vertex estimate needs only the Borel chart for this rank and corank. -/
theorem complex_grassmannian_of_chart (a b : ℕ) {c : Class (CGr a (a+b)) ℚ 2}
    (C : Borel.Chart _ a b 2 c) (e : HomotopyEquiv K.Realization (CGr a (a+b))) :
    Estimates 2 (2*(a*b)) (Fintype.card V) := by
  have : Nonempty (CGr a (a+b)) := finiteGrassmannian.nonempty_iff_le.mpr (by omega)
  exact power_bound K e (by decide) (fun l h => ⟨c, C.top_power l h⟩ : HasPower _ ℚ 2 (a*b))

end TopologicalFLM.Geometry
