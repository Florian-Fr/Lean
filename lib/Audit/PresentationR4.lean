import TopComb.Simplicial.PresentationR4
/-! # Axiom audit of the library: finitely presented groups in `ℝ⁴`

Prints the realization of finitely presented groups as fundamental groups of `2`-dimensional
polyhedra in `ℝ⁴` (Dranishnikov–Repovš, cited in arXiv:1602.04131 for Theorem III), the edge-path
group of the grid-and-cone complex of a presentation, the gluing of cones to a geometric complex,
straight-line graphs, path systems along a tree and the simple cycles of the grid, and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/PresentationR4.lean`. The file
imports only the modules of the results it checks, not the root `TopComb`. -/

-- Dranishnikov–Repovš for finitely presented groups (Simplicial/PresentationR4.lean).
#check TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented

/-- info: 'TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented

-- Dranishnikov–Repovš for a presentation (Simplicial/PresentationR4.lean).
#check TopComb.PresentationComplex.exists_geomComplex_fundamentalGroup

/-- info: 'TopComb.PresentationComplex.exists_geomComplex_fundamentalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.exists_geomComplex_fundamentalGroup

-- The polyhedron of the geometric complex and the realization (Simplicial/PresentationR4.lean).
#check TopComb.PresentationComplex.polyHomeomorph

/-- info: 'TopComb.PresentationComplex.polyHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.polyHomeomorph

-- Finitely many faces (Simplicial/PresentationR4.lean).
#check TopComb.PresentationComplex.finite_faces_geomComplex

/-- info: 'TopComb.PresentationComplex.finite_faces_geomComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.finite_faces_geomComplex

-- Dimension two (Simplicial/PresentationR4.lean).
#check TopComb.PresentationComplex.card_le_three

/-- info: 'TopComb.PresentationComplex.card_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.card_le_three

-- Straight-line graphs (Simplicial/PresentationR4.lean).
#check TopComb.Simplicial.graphComplex

/-- info: 'TopComb.Simplicial.graphComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.graphComplex

-- Gluing cones to a geometric complex (Simplicial/ConeGluing.lean).
#check TopComb.Simplicial.coneGlue

/-- info: 'TopComb.Simplicial.coneGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Simplicial.coneGlue

-- The edge-path group of the complex of a presentation (Simplicial/PresentationComplex.lean).
#check TopComb.PresentationComplex.edgePathGroupEquiv

/-- info: 'TopComb.PresentationComplex.edgePathGroupEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.edgePathGroupEquiv

-- Cocycles from potentials on generated complexes (Simplicial/PresentationComplex.lean).
#check TopComb.PresentationComplex.isEdgeCocycle_genComplex

/-- info: 'TopComb.PresentationComplex.isEdgeCocycle_genComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PresentationComplex.isEdgeCocycle_genComplex

-- Tree path systems (Simplicial/EdgePathTree.lean).
#check TopComb.parentPathSystem_elem_par

/-- info: 'TopComb.parentPathSystem_elem_par' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.parentPathSystem_elem_par

-- Cocycles along tree paths (Simplicial/EdgePathTree.lean).
#check TopComb.edgeCocycleProd_parentPath

/-- info: 'TopComb.edgeCocycleProd_parentPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeCocycleProd_parentPath

-- Cocycles from potentials (Simplicial/EdgePathTree.lean).
#check TopComb.isEdgeCocycle_of_potential

/-- info: 'TopComb.isEdgeCocycle_of_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEdgeCocycle_of_potential

-- Propagation of loop identities (Simplicial/EdgePathTree.lean).
#check TopComb.EdgePathSystem.elem_eq_of_elem_eq

/-- info: 'TopComb.EdgePathSystem.elem_eq_of_elem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EdgePathSystem.elem_eq_of_elem_eq

-- Rectangles in the grid (Simplicial/GridCycles.lean).
#check TopComb.GridCycles.isGridCycle_blockCycle

/-- info: 'TopComb.GridCycles.isGridCycle_blockCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GridCycles.isGridCycle_blockCycle

-- Two-finger combs in the grid (Simplicial/GridCycles.lean).
#check TopComb.GridCycles.isGridCycle_fingerCycle

/-- info: 'TopComb.GridCycles.isGridCycle_fingerCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GridCycles.isGridCycle_fingerCycle

-- Labels around rectangles (Simplicial/GridCycles.lean).
#check TopComb.GridCycles.pathProd_blockCycle_len

/-- info: 'TopComb.GridCycles.pathProd_blockCycle_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GridCycles.pathProd_blockCycle_len

-- Labels around combs (Simplicial/GridCycles.lean).
#check TopComb.GridCycles.pathProd_fingerCycle_len

/-- info: 'TopComb.GridCycles.pathProd_fingerCycle_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GridCycles.pathProd_fingerCycle_len

