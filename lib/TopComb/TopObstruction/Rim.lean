module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Standard simplices and their boundaries

The boundary of the simplex on `k + 1` vertices consists of probability weights supported on at
most `k` of the vertices. This convention also gives the empty boundary of a point.
-/

namespace TopComb.TopObstruction

/-- The standard simplex on `k` vertices. -/
abbrev ObSimplex (k : ℕ) := Convexity.StdSimplex ℝ (Fin k)

/-- The boundary of the standard simplex of dimension `k`. -/
abbrev Rim (k : ℕ) := {p : ObSimplex (k + 1) // p.weights.support.card ≤ k}

end TopComb.TopObstruction
