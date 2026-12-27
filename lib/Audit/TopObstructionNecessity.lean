module

import TopComb.TopObstruction.NecessityCriterion

/-!
# Axiom audit for the necessity of the primary obstruction

If an equivariant map without zeros exists, the obstruction cochain of an equivariant map is the
coboundary of an equivariant cochain, relative to an invariant subcomplex.
-/

#check @TopComb.TopObstruction.RelFreeCx
#check @TopComb.TopObstruction.homotopyCochain
#check @TopComb.TopObstruction.brouwerDegree_comp_affineEquiv
#check @TopComb.TopObstruction.cylDeg_comp_linear
#check @TopComb.TopObstruction.cylDeg_comp_perm
#check @TopComb.TopObstruction.hdet_collarVtx
#check @TopComb.TopObstruction.brouwerDegree_eq_sum_cylDeg
#check @TopComb.TopObstruction.exists_differentiable_equivariant_approx
#check @TopComb.TopObstruction.dimH_badFamilies_lt
#check @TopComb.TopObstruction.exists_small_generic
#check @TopComb.TopObstruction.exists_generic_homotopy
#check @TopComb.TopObstruction.isAlt_homotopyCochain
#check @TopComb.TopObstruction.isEqv_homotopyCochain
#check @TopComb.TopObstruction.homotopyCochain_eq_zero
#check @TopComb.TopObstruction.cobdry_homotopyCochain
#check @TopComb.TopObstruction.obs_congr_of_norm_sub_lt
#check @TopComb.TopObstruction.exists_isEqv_cobdry_eq_obs
#check @TopComb.TopObstruction.exists_isEqv_cobdry_eq_obs_of_freeCx
#check @TopComb.TopObstruction.exists_isEqv_cobdry_eq_obsTerm
#check @TopComb.TopObstruction.exists_equivariant_ne_zero_iff

/--
info: 'TopComb.TopObstruction.brouwerDegree_comp_affineEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.brouwerDegree_comp_affineEquiv

/--
info: 'TopComb.TopObstruction.cylDeg_comp_linear' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.cylDeg_comp_linear

/--
info: 'TopComb.TopObstruction.cylDeg_comp_perm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.cylDeg_comp_perm

/--
info: 'TopComb.TopObstruction.hdet_collarVtx' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.hdet_collarVtx

/--
info: 'TopComb.TopObstruction.brouwerDegree_eq_sum_cylDeg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.brouwerDegree_eq_sum_cylDeg

/--
info: 'TopComb.TopObstruction.exists_differentiable_equivariant_approx' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_differentiable_equivariant_approx

/--
info: 'TopComb.TopObstruction.dimH_badFamilies_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.dimH_badFamilies_lt

/--
info: 'TopComb.TopObstruction.exists_small_generic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_small_generic

/--
info: 'TopComb.TopObstruction.exists_generic_homotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_generic_homotopy

/--
info: 'TopComb.TopObstruction.isAlt_homotopyCochain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.isAlt_homotopyCochain

/--
info: 'TopComb.TopObstruction.isEqv_homotopyCochain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.isEqv_homotopyCochain

/--
info: 'TopComb.TopObstruction.homotopyCochain_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.homotopyCochain_eq_zero

/--
info: 'TopComb.TopObstruction.cobdry_homotopyCochain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.cobdry_homotopyCochain

/--
info: 'TopComb.TopObstruction.obs_congr_of_norm_sub_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.obs_congr_of_norm_sub_lt

/--
info: 'TopComb.TopObstruction.exists_isEqv_cobdry_eq_obs' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_isEqv_cobdry_eq_obs

/--
info: 'TopComb.TopObstruction.exists_isEqv_cobdry_eq_obs_of_freeCx' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_isEqv_cobdry_eq_obs_of_freeCx

/--
info: 'TopComb.TopObstruction.exists_isEqv_cobdry_eq_obsTerm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_isEqv_cobdry_eq_obsTerm

/--
info: 'TopComb.TopObstruction.exists_equivariant_ne_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_equivariant_ne_zero_iff
