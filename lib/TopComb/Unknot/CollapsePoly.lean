module

public import TopComb.Unknot.Staircase

@[expose] public section

/-!
# Sets collapsing onto a compact polyhedron are compact polyhedra

`Collapses.isCompactPolyhedron`: if `X ↘ Y` (prism collapses) and `Y` is a compact polyhedron,
then so is `X`. In particular a set collapsing onto a point is a compact polyhedron
(`isCompactPolyhedron_of_collapses_point`). This is the polyhedrality used by the cut-down once
the cone images are delivered as set-level collapsible.
-/

noncomputable section

open Set TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An elementary collapse onto a compact polyhedron starts from a compact polyhedron. -/
theorem ElemCollapse.isCompactPolyhedron {X Y : Set E} (h : ElemCollapse X Y)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron X := by
  obtain ⟨k, φ, a, b, -, -, -, rfl, -⟩ := h
  refine hY.union ((isCompactPolyhedron_prism a b).image ?_)
  exact (isPLOn_continuousAffineMap ⟨φ, φ.continuous_of_finiteDimensional⟩ _)

/-- A collapse onto a compact polyhedron starts from a compact polyhedron. -/
theorem Collapses.isCompactPolyhedron {X Y : Set E} (h : Collapses X Y)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron X := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hY
  | head h _ ih => exact h.isCompactPolyhedron ih

/-- A set collapsing onto a point is a compact polyhedron. -/
theorem isCompactPolyhedron_of_collapses_point {X : Set E} {x₀ : E} (h : Collapses X {x₀}) :
    IsCompactPolyhedron X :=
  h.isCompactPolyhedron (by simpa using isCompactPolyhedron_convexHull_finset ({x₀} : Finset E))

end TopComb
