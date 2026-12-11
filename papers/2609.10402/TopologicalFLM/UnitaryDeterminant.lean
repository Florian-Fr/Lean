module

public import TopComb.Cohomology.LieGroups.ChernSuspension
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Circle
public import TopComb.Index.Antipodal
public import TopComb.Cohomology.LieGroups.UnitaryDeterminant
public import TopologicalFLM.Detection
public import TopologicalFLM.SphereProducts

/-! Splitting the determinant at one diagonal entry identifies `U(n)` with
`S¹ × SU(n)` as spaces. In rank two this computes the vertex estimates directly
from the sphere and sphere-product theorems. -/

public section
noncomputable section

namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Matrix.UnitaryGroup ContinuousMap Postnikov
open scoped Quaternion

/-- The dimension-three estimate for a finite simplicial homotopy model of `SU(2)`. -/
theorem special_unitary_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : HomotopyEquiv K.Realization (SU 2)) : Estimates 3 3 (Fintype.card V) := by
  let f : SU 2 ≃ₜ TopCat.sphere.{0} 3 := specialUnitaryTwoSphere.trans Homeomorph.ulift.symm
  exact sphere_product K [3] (by decide) (by simp) (e.trans f.toHomotopyEquiv)

/-- The sphere factors of `U(2)` give a degree-four product generated in degrees at most three. -/
theorem unitary_two_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (e : HomotopyEquiv K.Realization (Unitary 2)) : Estimates 3 4 (Fintype.card V) := by
  let f : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let g : SU 2 ≃ₜ TopCat.sphere.{0} 3 := specialUnitaryTwoSphere.trans Homeomorph.ulift.symm
  let h := (unitaryDetHomeomorph (0 : Fin 2)).trans (f.prodCongr g)
  exact sphere_product K [1, 3] (by decide) (by simp) (e.trans h.toHomotopyEquiv)

end TopologicalFLM.Geometry
