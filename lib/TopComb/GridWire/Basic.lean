module

public import TopComb.SquareBraids.GridGroup

/-!
# Wireframe of a rectangular grid

A point lies on a wire when at least one coordinate is integral.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.GridWire

open TopComb.SquareBraids Finset AbstractSimplicialComplex

variable {p q : ℕ}

/-- The Euclidean coordinates of a grid site. -/
def xy (v : Site p q) : ℝ × ℝ :=
  (((ofLex v).1.val : ℝ), ((ofLex v).2.val : ℝ))

/-- The horizontal and vertical wires inside the rectangle. -/
def Wire (p q : ℕ) : Set (ℝ × ℝ) :=
  {x | ((0 ≤ x.1 ∧ x.1 ≤ p) ∧ (0 ≤ x.2 ∧ x.2 ≤ q)) ∧
    ((∃ i : ℕ, x.1 = i) ∨ (∃ j : ℕ, x.2 = j))}

end TopComb.GridWire
