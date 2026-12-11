module

public import TopComb.Cohomology.LieGroups.UnitaryDetection
public import TopComb.Cohomology.LieGroups.UnitaryLowDegrees
public import TopComb.Cohomology.SphereProducts
public import TopologicalFLM.Detection
public import TopologicalFLM.GeneratedClasses

/-! The degree-three generator stabilizes from the unit quaternions through
all higher unitary groups. Its product with the determinant circle class gives
a degree-four class generated in degrees at most three. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

/-- The integral degree-three class gives the degree-three vertex estimate in all ranks at least two. -/
theorem special_unitary_three_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SU n)) :
    Estimates 3 3 (Fintype.card V) := by
  obtain ⟨x, hx⟩ := exists_su_three hn
  exact homotopy_generated_bound K (nodes K (by decide) (pull_ne e hx)) e (.input _ le_rfl) hx

/-- In all ranks at least two the cup of the determinant and degree-three generators
gives the degree-four vertex estimate for the unitary group. -/
theorem unitary_four_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (Unitary n)) :
    Estimates 3 4 (Fintype.card V) := by
  obtain ⟨x, hx⟩ := exists_su_three hn
  let i : Fin n := ⟨0, by omega⟩
  let c : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let h := (unitaryDetHomeomorph i).trans (c.prodCongr (Homeomorph.refl (SU n)))
  let f := e.trans h.toHomotopyEquiv
  obtain ⟨z, hz, hne⟩ := add_factor (_root_.TopCat.of (SU n)) (d := 0) (r := 3) (by decide)
    x (.input _ le_rfl) hx
  exact homotopy_generated_bound K (nodes K (by decide) (pull_ne f hne)) f hz hne

end TopologicalFLM.Geometry
