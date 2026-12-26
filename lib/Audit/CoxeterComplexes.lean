module

import TopComb.CoxeterComplex.SymmetricGroup

/-! Coxeter groups, their standard parabolic subgroups and Coxeter complexes.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Coxeter.parabolic_iInf
/--
info: 'TopComb.Coxeter.parabolic_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.parabolic_iInf

#check @TopComb.Coxeter.parabolic_inf
/--
info: 'TopComb.Coxeter.parabolic_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.parabolic_inf

#check @TopComb.Coxeter.parabolic_injective
/--
info: 'TopComb.Coxeter.parabolic_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.parabolic_injective

#check @TopComb.Coxeter.length_parabolicSystem
/--
info: 'TopComb.Coxeter.length_parabolicSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.length_parabolicSystem

#check @TopComb.Coxeter.isMinimalCosetRep_iff_disjoint
/--
info: 'TopComb.Coxeter.isMinimalCosetRep_iff_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.isMinimalCosetRep_iff_disjoint

#check @TopComb.Coxeter.descentSet_eq_univ_iff
/--
info: 'TopComb.Coxeter.descentSet_eq_univ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.descentSet_eq_univ_iff

#check @TopComb.Coxeter.exists_isLongest
/--
info: 'TopComb.Coxeter.exists_isLongest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.exists_isLongest

#check @TopComb.Coxeter.finite_of_isLongest
/--
info: 'TopComb.Coxeter.finite_of_isLongest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.finite_of_isLongest

#check @TopComb.ChamberSystem.isPure_complex
/--
info: 'TopComb.ChamberSystem.isPure_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChamberSystem.isPure_complex

#check @TopComb.ChamberSystem.mem_complex_and_card_iff
/--
info: 'TopComb.ChamberSystem.mem_complex_and_card_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChamberSystem.mem_complex_and_card_iff

#check @TopComb.ChamberSystem.nonempty_homeomorph
/--
info: 'TopComb.ChamberSystem.nonempty_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChamberSystem.nonempty_homeomorph

#check @TopComb.mem_stabilizer_cosetFace_iff
/--
info: 'TopComb.mem_stabilizer_cosetFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_stabilizer_cosetFace_iff

#check @TopComb.ChamberSystem.map_eq_orderComplex
/--
info: 'TopComb.ChamberSystem.map_eq_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChamberSystem.map_eq_orderComplex

#check @TopComb.ChamberSystem.nonempty_homeomorph_orderComplex
/--
info: 'TopComb.ChamberSystem.nonempty_homeomorph_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChamberSystem.nonempty_homeomorph_orderComplex

#check @TopComb.Coxeter.coxeterFace_subset_iff_coset
/--
info: 'TopComb.Coxeter.coxeterFace_subset_iff_coset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.coxeterFace_subset_iff_coset

#check @TopComb.Coxeter.stabilizer_coxeterFace
/--
info: 'TopComb.Coxeter.stabilizer_coxeterFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.stabilizer_coxeterFace

#check @TopComb.Coxeter.isPure_coxeterComplex
/--
info: 'TopComb.Coxeter.isPure_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.isPure_coxeterComplex

#check @TopComb.Coxeter.mem_and_card_iff
/--
info: 'TopComb.Coxeter.mem_and_card_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.mem_and_card_iff

#check @TopComb.Coxeter.isInteriorRidge_coxeterComplex
/--
info: 'TopComb.Coxeter.isInteriorRidge_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.isInteriorRidge_coxeterComplex

#check @TopComb.Coxeter.isShellingOrder_coxeterComplex
/--
info: 'TopComb.Coxeter.isShellingOrder_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.isShellingOrder_coxeterComplex

#check @TopComb.Coxeter.isShellable_coxeterComplex
/--
info: 'TopComb.Coxeter.isShellable_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.isShellable_coxeterComplex

#check @TopComb.Coxeter.nonempty_homeomorph_sphere_coxeterComplex
/--
info: 'TopComb.Coxeter.nonempty_homeomorph_sphere_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.nonempty_homeomorph_sphere_coxeterComplex

#check @TopComb.Coxeter.isCombinatorialSphere_coxeterComplex
/--
info: 'TopComb.Coxeter.isCombinatorialSphere_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.isCombinatorialSphere_coxeterComplex

#check @TopComb.Coxeter.contractibleSpace_coxeterComplex
/--
info: 'TopComb.Coxeter.contractibleSpace_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.contractibleSpace_coxeterComplex

#check @TopComb.Coxeter.hNumber_coxeterComplex
/--
info: 'TopComb.Coxeter.hNumber_coxeterComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.hNumber_coxeterComplex

#check @TopComb.Coxeter.map_coxeterComplex_perm
/--
info: 'TopComb.Coxeter.map_coxeterComplex_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.map_coxeterComplex_perm

#check @TopComb.Coxeter.nonempty_homeomorph_orderComplex_perm
/--
info: 'TopComb.Coxeter.nonempty_homeomorph_orderComplex_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.nonempty_homeomorph_orderComplex_perm

#check @TopComb.Coxeter.nonempty_homeomorph_simplexBoundary
/--
info: 'TopComb.Coxeter.nonempty_homeomorph_simplexBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coxeter.nonempty_homeomorph_simplexBoundary
