module

import TopComb.Polytopes.Permutohedron
import TopComb.Polytopes.Associahedron

/-! Permutohedra, nestohedra and associahedra: faces, dimensions, vertices and boundary spheres.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Polytopes.TightSystem.orderIso
/--
info: 'TopComb.Polytopes.TightSystem.orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.TightSystem.orderIso

#check @TopComb.Polytopes.TightSystem.nonempty_homeomorph_sphere
/--
info: 'TopComb.Polytopes.TightSystem.nonempty_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.TightSystem.nonempty_homeomorph_sphere

#check @TopComb.Polytopes.TightSystem.affineDim_add_card
/--
info: 'TopComb.Polytopes.TightSystem.affineDim_add_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.TightSystem.affineDim_add_card

#check @TopComb.Polytopes.exists_levels_functional
/--
info: 'TopComb.Polytopes.exists_levels_functional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_levels_functional

#check @TopComb.Polytopes.tightSystem_permutohedron
/--
info: 'TopComb.Polytopes.tightSystem_permutohedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.tightSystem_permutohedron

#check @TopComb.Polytopes.affineDim_permutohedron
/--
info: 'TopComb.Polytopes.affineDim_permutohedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.affineDim_permutohedron

#check @TopComb.Polytopes.extremePoints_permutohedron
/--
info: 'TopComb.Polytopes.extremePoints_permutohedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.extremePoints_permutohedron

#check @TopComb.Polytopes.ncard_extremePoints_permutohedron
/--
info: 'TopComb.Polytopes.ncard_extremePoints_permutohedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.ncard_extremePoints_permutohedron

#check @TopComb.Polytopes.coxeterFaceOrderIso
/--
info: 'TopComb.Polytopes.coxeterFaceOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.coxeterFaceOrderIso

#check @TopComb.Polytopes.nonempty_homeomorph_coxeterComplex_permutohedron
/--
info: 'TopComb.Polytopes.nonempty_homeomorph_coxeterComplex_permutohedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.nonempty_homeomorph_coxeterComplex_permutohedron

#check @TopComb.Polytopes.isNested_iff
/--
info: 'TopComb.Polytopes.isNested_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isNested_iff

#check @TopComb.Polytopes.IsBuildingSet.tightSystem
/--
info: 'TopComb.Polytopes.IsBuildingSet.tightSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsBuildingSet.tightSystem

#check @TopComb.Polytopes.IsBuildingSet.affineDim_nestohedron
/--
info: 'TopComb.Polytopes.IsBuildingSet.affineDim_nestohedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsBuildingSet.affineDim_nestohedron

#check @TopComb.Polytopes.IsBuildingSet.nonempty_homeomorph_sphere_nestedSetComplex
/--
info: 'TopComb.Polytopes.IsBuildingSet.nonempty_homeomorph_sphere_nestedSetComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsBuildingSet.nonempty_homeomorph_sphere_nestedSetComplex

#check @TopComb.Polytopes.map_mem_nestedSets_iff
/--
info: 'TopComb.Polytopes.map_mem_nestedSets_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.map_mem_nestedSets_iff

#check @TopComb.Polytopes.tightSystem_associahedron
/--
info: 'TopComb.Polytopes.tightSystem_associahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.tightSystem_associahedron

#check @TopComb.Polytopes.affineDim_associahedron
/--
info: 'TopComb.Polytopes.affineDim_associahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.affineDim_associahedron

#check @TopComb.Polytopes.nonempty_homeomorph_sphere_dissectionComplex
/--
info: 'TopComb.Polytopes.nonempty_homeomorph_sphere_dissectionComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.nonempty_homeomorph_sphere_dissectionComplex

#check @TopComb.Polytopes.ncard_triangulations
/--
info: 'TopComb.Polytopes.ncard_triangulations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.ncard_triangulations

#check @TopComb.Polytopes.ncard_extremePoints_associahedron
/--
info: 'TopComb.Polytopes.ncard_extremePoints_associahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.ncard_extremePoints_associahedron
