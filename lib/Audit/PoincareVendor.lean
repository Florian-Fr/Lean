module

import DifferentialGeometry.Topology.HighDimensional.PoincareHighDim
import DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Topology.PathComponent

/-! # Axiom audit of the library: the vendored topological Poincaré theorem

Prints the statements vendored from qinz1yang/differential-geometry @ 260d78bd and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`): the topological Poincaré theorem in dimension at least 5, the relative form of Newman's
engulfing theorem, and Brown's theorem on bicollared spheres. The TauCeti modules imported here
contain declarations with the upstream names of the five renamed declarations (see
`Vendor/DifferentialGeometry/README.md`), so this file also checks that both can be imported.
Run with `lake env lean -DwarningAsError=true Audit/PoincareVendor.lean`. -/

#check DifferentialGeometry.Topology.poincare_high_dim_topological
/-- info: 'DifferentialGeometry.Topology.poincare_high_dim_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.poincare_high_dim_topological

#check DifferentialGeometry.Topology.Engulfing.relative_newman_at
/-- info: 'DifferentialGeometry.Topology.Engulfing.relative_newman_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.Engulfing.relative_newman_at

#check DifferentialGeometry.Topology.exists_side_disks_of_height_collar
/-- info: 'DifferentialGeometry.Topology.exists_side_disks_of_height_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.exists_side_disks_of_height_collar

