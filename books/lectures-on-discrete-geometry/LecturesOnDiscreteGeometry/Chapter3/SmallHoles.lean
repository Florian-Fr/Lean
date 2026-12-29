module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.ConvexPosition.Holes
import TopComb.ConvexPosition.NinePointsWithoutHoles
import TopComb.ConvexPosition.TenPointHoles

/-!
# Chapter 3: Holes with five points

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.2, p. 37, and Exercise 3.2.2.

The theorem of Harborth, which the text quotes, and the exercise which shows that the number ten is
optimal. General position means that no three of the points lie on a line.
-/

public section

open Finset TopComb.ConvexPosition

namespace LecturesOnDiscreteGeometry

variable {X : Finset (EuclideanSpace ℝ (Fin 2))}

/-- **The theorem of Harborth** (p. 37). Every set of at least `10` points in general position in
the plane contains a `5`-hole. -/
theorem page_37_harborth
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : 10 ≤ #X) :
    ∃ Y ⊆ X, #Y = 5 ∧ IsHole (X : Set (EuclideanSpace ℝ (Fin 2))) Y :=
  exists_isHole_card_five_of_ten_le hX h

/-- **Exercise 3.2.2** (p. 38). There are `9` points in general position in the plane without a
`5`-hole. -/
theorem exercise_3_2_2 : ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), #X = 9 ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
    ¬ ∃ Y ⊆ X, #Y = 5 ∧ IsHole (X : Set (EuclideanSpace ℝ (Fin 2))) Y := by
  obtain ⟨X, h1, h2, h3⟩ := exists_card_eq_nine_forall_not_isHole
  exact ⟨X, h1, h2, fun ⟨Y, _, hY, h⟩ => h3 Y hY h⟩

end LecturesOnDiscreteGeometry
