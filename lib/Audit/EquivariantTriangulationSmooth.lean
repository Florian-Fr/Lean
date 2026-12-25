module

import TopComb.EquivariantTriangulation.CWStructure

/-! # Axiom audit of the library: equivariant triangulations of smooth manifolds

Prints the main results of the modules of `TopComb.EquivariantTriangulation` (equivariant
triangulations and `G`-CW structures of closed smooth manifolds with a smooth action of a finite
group), and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/EquivariantTriangulationSmooth.lean`. -/

#check TopComb.EquivariantTriangulation.IsPLLimitOn.of_forall_dual
/-- info: 'TopComb.EquivariantTriangulation.IsPLLimitOn.of_forall_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsPLLimitOn.of_forall_dual

#check TopComb.EquivariantTriangulation.isPLLimitOn_of_contDiff
/-- info: 'TopComb.EquivariantTriangulation.isPLLimitOn_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.isPLLimitOn_of_contDiff

#check TopComb.EquivariantTriangulation.IsPLLimitOn.contDiff_comp
/-- info: 'TopComb.EquivariantTriangulation.IsPLLimitOn.contDiff_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsPLLimitOn.contDiff_comp

#check TopComb.EquivariantTriangulation.IsPLLimitOn.mul
/-- info: 'TopComb.EquivariantTriangulation.IsPLLimitOn.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsPLLimitOn.mul

#check TopComb.EquivariantTriangulation.isModel_empty
/-- info: 'TopComb.EquivariantTriangulation.isModel_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.isModel_empty

#check TopComb.EquivariantTriangulation.IsModel.injOn
/-- info: 'TopComb.EquivariantTriangulation.IsModel.injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsModel.injOn

#check TopComb.EquivariantTriangulation.IsModel.shift_mem_iff
/-- info: 'TopComb.EquivariantTriangulation.IsModel.shift_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsModel.shift_mem_iff

#check TopComb.EquivariantTriangulation.IsModel.exists_straight
/-- info: 'TopComb.EquivariantTriangulation.IsModel.exists_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsModel.exists_straight

#check TopComb.EquivariantTriangulation.IsModel.exists_attach
/-- info: 'TopComb.EquivariantTriangulation.IsModel.exists_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsModel.exists_attach

#check TopComb.EquivariantTriangulation.exists_stabilizer_chart
/-- info: 'TopComb.EquivariantTriangulation.exists_stabilizer_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_stabilizer_chart

#check TopComb.EquivariantTriangulation.exists_sliceDatum_of_eventually_const
/-- info: 'TopComb.EquivariantTriangulation.exists_sliceDatum_of_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_sliceDatum_of_eventually_const

#check TopComb.EquivariantTriangulation.exists_sliceDatum_of_mfderiv_surjective
/-- info: 'TopComb.EquivariantTriangulation.exists_sliceDatum_of_mfderiv_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_sliceDatum_of_mfderiv_surjective

#check TopComb.IsCompactPolyhedron.exists_invariant_triangulation
/-- info: 'TopComb.IsCompactPolyhedron.exists_invariant_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCompactPolyhedron.exists_invariant_triangulation

#check TopComb.EquivariantTriangulation.IsCovered.of_forall_slice
/-- info: 'TopComb.EquivariantTriangulation.IsCovered.of_forall_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.IsCovered.of_forall_slice

#check TopComb.EquivariantTriangulation.exists_equivariant_polyhedron
/-- info: 'TopComb.EquivariantTriangulation.exists_equivariant_polyhedron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_equivariant_polyhedron

#check TopComb.EquivariantTriangulation.exists_equivariant_triangulation
/-- info: 'TopComb.EquivariantTriangulation.exists_equivariant_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_equivariant_triangulation

#check TopComb.EquivariantTriangulation.exists_equivariant_triangulation_closed
/-- info: 'TopComb.EquivariantTriangulation.exists_equivariant_triangulation_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_equivariant_triangulation_closed

#check TopComb.EquivariantTriangulation.exists_equivariant_triangulation_sublevel
/-- info: 'TopComb.EquivariantTriangulation.exists_equivariant_triangulation_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_equivariant_triangulation_sublevel

#check TopComb.EquivariantTriangulation.exists_realization_homeomorph
/-- info: 'TopComb.EquivariantTriangulation.exists_realization_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.exists_realization_homeomorph

#check TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_triangulation
/-- info: 'TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_triangulation

#check TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_smooth
/-- info: 'TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_smooth
