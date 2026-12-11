module

public import TopologicalFLM.ComplexProjectiveBound
public import TopologicalFLM.GrassmannWhitney
public import TopologicalFLM.OrderedFaceDifferential
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

public section

namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

/-- The Alexander–Whitney product on ordered face cochains is strictly associative. -/
theorem faceCup_assoc {A F : Type} [Field F] (a b : ℕ) (f g h : List A → F) :
    cup (a + b) (cup a f g) h = cup a f (cup b g h) := by
  funext w
  simp only [cup, List.take_take, List.drop_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega : a + 1 ≤ a + b + 1)]
  rw [show a + b + 1 - a = b + 1 by omega, mul_assoc]

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces

namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Postnikov ContinuousMap

/-- The vertex estimates for Grassmannians of complex lines follow from the projective case. -/
theorem complex_grassmannian_lines {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (CGr 1 (n + 1))) :
    Estimates 2 (2 * n) (Fintype.card V) := by
  let lines := (ComplexProjectiveSpace.homeomorphProjectivization n).trans
    (finiteGrassmannian.projectivizationHomeomorph ℂ (n + 1))
  exact complex_projective K n (e.trans lines.symm.toHomotopyEquiv)

/-- The complex projective-space vertex bound for hyperplanes in every dimension. -/
theorem complex_grassmannian_hyperplanes {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (CGr n (n+1))) :
    Estimates 2 (2*n) (Fintype.card V) :=
  complex_grassmannian_lines K n (e.trans (grassmannDuality ℂ rfl).toHomotopyEquiv)

end TopologicalFLM.Geometry
