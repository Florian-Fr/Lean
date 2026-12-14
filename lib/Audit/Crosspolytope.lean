module

import TopComb.Index.Crosspolytope

/-! # Axiom audit of the library: the crosspolytope boundary and Fan-type covering theorems

Prints the main results of `Index/Crosspolytope.lean` and checks that each of them depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/Crosspolytope.lean` (`scripts/verify.sh` runs every
file of `Audit/`). The file imports only the module of the results it checks, not the root
`TopComb`.

These results serve the formalizations of arXiv:2010.11996 and arXiv:2509.07247. -/

-- 1. Supports and positive parts.

#check TopComb.posMass_pos_of_sum_eq_zero

/--
info: 'TopComb.posMass_pos_of_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posMass_pos_of_sum_eq_zero

#check TopComb.supp_inv_posMass_smul_subset

/--
info: 'TopComb.supp_inv_posMass_smul_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.supp_inv_posMass_smul_subset

#check TopComb.inv_posMass_smul_mem_Simplex

/--
info: 'TopComb.inv_posMass_smul_mem_Simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_posMass_smul_mem_Simplex

-- 2. The sphere and the crosspolytope boundary (arXiv:2010.11996, Section 3.2 and Corollary 1.4).

#check TopComb.crossNormalize_mem

/--
info: 'TopComb.crossNormalize_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.crossNormalize_mem

#check TopComb.posSupp_crossNormalize

/--
info: 'TopComb.posSupp_crossNormalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posSupp_crossNormalize

#check TopComb.negSupp_crossNormalize

/--
info: 'TopComb.negSupp_crossNormalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.negSupp_crossNormalize

#check TopComb.continuousOn_crossNormalize

/--
info: 'TopComb.continuousOn_crossNormalize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_crossNormalize

#check TopComb.boundarySphereMap

/--
info: 'TopComb.boundarySphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundarySphereMap

#check TopComb.boundarySphereMap_disjoint

/--
info: 'TopComb.boundarySphereMap_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundarySphereMap_disjoint

#check TopComb.sphereToDeletedJoin

/--
info: 'TopComb.sphereToDeletedJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToDeletedJoin

#check TopComb.sphereToDeletedJoin_neg

/--
info: 'TopComb.sphereToDeletedJoin_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereToDeletedJoin_neg

-- 3. The join map of a simplex: continuous, odd, zeros give disjoint faces with meeting images.

#check TopComb.continuous_simplexJoinMap

/--
info: 'TopComb.continuous_simplexJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_simplexJoinMap

#check TopComb.simplexJoinMap_neg

/--
info: 'TopComb.simplexJoinMap_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexJoinMap_neg

#check TopComb.simplexJoinMap_eq_zero

/--
info: 'TopComb.simplexJoinMap_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexJoinMap_eq_zero

-- 4. The covering map and the limit `ε → 0`.

#check TopComb.continuous_coverMap

/--
info: 'TopComb.continuous_coverMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coverMap

#check TopComb.coverMap_apply_of_infDist

/--
info: 'TopComb.coverMap_apply_of_infDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coverMap_apply_of_infDist

#check TopComb.coverMap_ne_zero

/--
info: 'TopComb.coverMap_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coverMap_ne_zero

#check TopComb.exists_thickenings_disjoint

/--
info: 'TopComb.exists_thickenings_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_thickenings_disjoint

#check TopComb.exists_of_forall_thickening

/--
info: 'TopComb.exists_of_forall_thickening' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_forall_thickening

-- 5. The Fan-type covering theorem on spheres for odd maps on `ℝ^{M+1} ∖ 0`.

#check TopComb.exists_pattern_of_odd

/--
info: 'TopComb.exists_pattern_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pattern_of_odd
