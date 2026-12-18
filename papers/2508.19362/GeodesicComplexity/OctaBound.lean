module

public import GeodesicComplexity.OctaLower
public import GeodesicComplexity.OctaUpper

@[expose] public section

/-! # Geodesic complexity of the regular octahedron

The lower bound uses a neighbourhood of two opposite face centres. The upper bound
constructs a planner on five locally closed domains from the unfolded distances.
-/

namespace GeodesicComplexity

/-- Theorem 1.1 of arXiv:2508.19362. The regular octahedron with its intrinsic metric
has geodesic complexity four. -/
theorem theorem_1_1 : GC Octahedron.Surface = 4 :=
  le_antisymm octahedron_GC_upper octahedron_GC_lower

end GeodesicComplexity
