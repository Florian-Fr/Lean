module

import TopComb.SubwordComplexes.Overview

/-! Subword complexes, the Bruhat order and multitriangulations.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.SubwordComplex.isGreatest_demazureProd
/--
info: 'TopComb.SubwordComplex.isGreatest_demazureProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isGreatest_demazureProd

#check @TopComb.SubwordComplex.link_subwordComplex
/--
info: 'TopComb.SubwordComplex.link_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.link_subwordComplex

#check @TopComb.SubwordComplex.deletion_insert_min_of_not_isLeftDescent
/--
info: 'TopComb.SubwordComplex.deletion_insert_min_of_not_isLeftDescent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.deletion_insert_min_of_not_isLeftDescent

#check @TopComb.SubwordComplex.isVertexDecomposable_subwordComplex
/--
info: 'TopComb.SubwordComplex.isVertexDecomposable_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isVertexDecomposable_subwordComplex

#check @TopComb.SubwordComplex.isShellable_subwordComplex
/--
info: 'TopComb.SubwordComplex.isShellable_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isShellable_subwordComplex

#check @TopComb.SubwordComplex.isPure_subwordComplex
/--
info: 'TopComb.SubwordComplex.isPure_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isPure_subwordComplex

#check @TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff
/--
info: 'TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff

#check @TopComb.SubwordComplex.isCombinatorialSphere_subwordComplex
/--
info: 'TopComb.SubwordComplex.isCombinatorialSphere_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isCombinatorialSphere_subwordComplex

#check @TopComb.SubwordComplex.isCombinatorialBall_subwordComplex
/--
info: 'TopComb.SubwordComplex.isCombinatorialBall_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isCombinatorialBall_subwordComplex

#check @TopComb.SubwordComplex.isCombinatorialSphere_iff
/--
info: 'TopComb.SubwordComplex.isCombinatorialSphere_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isCombinatorialSphere_iff

#check @TopComb.SubwordComplex.isCombinatorialBall_iff
/--
info: 'TopComb.SubwordComplex.isCombinatorialBall_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.isCombinatorialBall_iff

#check @TopComb.SubwordComplex.nonempty_homeomorph_sphere
/--
info: 'TopComb.SubwordComplex.nonempty_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.nonempty_homeomorph_sphere

#check @TopComb.SubwordComplex.contractibleSpace_subwordComplex
/--
info: 'TopComb.SubwordComplex.contractibleSpace_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.contractibleSpace_subwordComplex

#check @TopComb.SubwordComplex.IsRemoval.exists_exchange
/--
info: 'TopComb.SubwordComplex.IsRemoval.exists_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.IsRemoval.exists_exchange

#check @TopComb.SubwordComplex.exists_isRemoval
/--
info: 'TopComb.SubwordComplex.exists_isRemoval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubwordComplex.exists_isRemoval

#check @TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable
/--
info: 'TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable

#check @TopComb.BruhatPoset.covBy_iff
/--
info: 'TopComb.BruhatPoset.covBy_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.covBy_iff

#check @TopComb.BruhatPoset.instGradeOrder
/--
info: 'TopComb.BruhatPoset.instGradeOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.instGradeOrder

#check @TopComb.BruhatPoset.isThinPoset
/--
info: 'TopComb.BruhatPoset.isThinPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.isThinPoset

#check @TopComb.BruhatPoset.isShellable_orderComplex_Ioo
/--
info: 'TopComb.BruhatPoset.isShellable_orderComplex_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.isShellable_orderComplex_Ioo

#check @TopComb.BruhatPoset.isCombinatorialSphere_orderComplex_Ioo
/--
info: 'TopComb.BruhatPoset.isCombinatorialSphere_orderComplex_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.isCombinatorialSphere_orderComplex_Ioo

#check @TopComb.BruhatPoset.nonempty_homeomorph_sphere_Ioo
/--
info: 'TopComb.BruhatPoset.nonempty_homeomorph_sphere_Ioo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.nonempty_homeomorph_sphere_Ioo

#check @TopComb.BruhatPoset.nonempty_homeomorph_sphere_of_isLongest
/--
info: 'TopComb.BruhatPoset.nonempty_homeomorph_sphere_of_isLongest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.nonempty_homeomorph_sphere_of_isLongest

#check @TopComb.BruhatPoset.isEulerianPoset
/--
info: 'TopComb.BruhatPoset.isEulerianPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.isEulerianPoset

#check @TopComb.BruhatPoset.sum_neg_one_pow_length
/--
info: 'TopComb.BruhatPoset.sum_neg_one_pow_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BruhatPoset.sum_neg_one_pow_length

#check @TopComb.Multitriangulation.demazure_eq_revPerm_iff
/--
info: 'TopComb.Multitriangulation.demazure_eq_revPerm_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Multitriangulation.demazure_eq_revPerm_iff

#check @TopComb.demazure_sdiff_eq_revPerm_iff
/--
info: 'TopComb.demazure_sdiff_eq_revPerm_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.demazure_sdiff_eq_revPerm_iff

#check @TopComb.multitriangulationComplex_eq_subwordComplex
/--
info: 'TopComb.multitriangulationComplex_eq_subwordComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.multitriangulationComplex_eq_subwordComplex

#check @TopComb.card_relevantDiagonals
/--
info: 'TopComb.card_relevantDiagonals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_relevantDiagonals

#check @TopComb.isVertexDecomposable_multitriangulationComplex
/--
info: 'TopComb.isVertexDecomposable_multitriangulationComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexDecomposable_multitriangulationComplex

#check @TopComb.isPure_multitriangulationComplex
/--
info: 'TopComb.isPure_multitriangulationComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_multitriangulationComplex

#check @TopComb.isCombinatorialSphere_multitriangulationComplex
/--
info: 'TopComb.isCombinatorialSphere_multitriangulationComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCombinatorialSphere_multitriangulationComplex

#check @TopComb.nonempty_homeomorph_sphere_multitriangulationComplex
/--
info: 'TopComb.nonempty_homeomorph_sphere_multitriangulationComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_sphere_multitriangulationComplex

#check @TopComb.map_mem_multitriangulationComplex_one_iff
/--
info: 'TopComb.map_mem_multitriangulationComplex_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_multitriangulationComplex_one_iff
