module

public import TopComb.Homotopy.GrassmannStability
public import TopologicalFLM.GrassmannProjective
public import TopComb.Cohomology.Projective.CupRings
public import TopComb.Cohomology.Grassmann.ProjectiveDetection
public import TopologicalFLM.Detection
public import TopologicalFLM.GeometricPowers

/-! Projective subspaces of a complex Grassmannian detect integral cup powers. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

/-- A vertex estimate for every nontrivial complex Grassmannian, with no Borel
presentation or characteristic-class hypothesis. -/
theorem complex_grassmannian_projective_height_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (r n : ℕ) (hr : 0 < r) (hn : r < n) (e : HomotopyEquiv K.Realization (CGr r n)) :
    Estimates 2 (2*max r (n-r)) (Fintype.card V) := by
  have : Nonempty (CGr r n) := finiteGrassmannian.nonempty_iff_le.mpr hn.le
  obtain ⟨x, hx⟩ := complex_grassmannian_degree_two_powers r n hr hn
  apply power_bound (R := ℤ) K e (by decide)
  intro l hl
  refine ⟨x, fun hz => one_ne_zero ((hx l (by omega)) (a₁ := 1) (a₂ := 0) ?_)⟩
  simp [hz]

end TopologicalFLM.Geometry
