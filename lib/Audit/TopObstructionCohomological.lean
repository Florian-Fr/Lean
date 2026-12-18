module

import TopComb.TopObstruction.Cohomological

/-!
# Axiom audit for equivariant maps from the top cohomology of the orbit complex

The primary obstruction in the top dimension, with the invariant alternating cochains of a free
regular complex read as the cochains of its orbit complex (`TopObstruction/Cohomological.lean`;
Theorem 6.3 of arXiv:1502.02975 for `dim X ≤ dim W`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.TopObstruction.inside_comp_perm
#check @TopComb.TopObstruction.hdet_comp_perm
#check @TopComb.TopObstruction.isAlt_obsTerm
#check @TopComb.TopObstruction.freeCx_faceSet
#check @TopComb.TopObstruction.eq_of_orbitQuotMk_eq
#check @TopComb.TopObstruction.exists_smul_eq_of_faceTuple
#check @TopComb.TopObstruction.exists_lift
#check @TopComb.TopObstruction.exists_cobdry_eq_of_subsingleton
#check @TopComb.TopObstruction.chiDet_eq_one
#check @TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton

/--
info: 'TopComb.TopObstruction.inside_comp_perm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.inside_comp_perm

/--
info: 'TopComb.TopObstruction.hdet_comp_perm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.hdet_comp_perm

/--
info: 'TopComb.TopObstruction.isAlt_obsTerm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.isAlt_obsTerm

/--
info: 'TopComb.TopObstruction.freeCx_faceSet' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.freeCx_faceSet

/--
info: 'TopComb.TopObstruction.eq_of_orbitQuotMk_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.eq_of_orbitQuotMk_eq

/--
info: 'TopComb.TopObstruction.exists_smul_eq_of_faceTuple' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_smul_eq_of_faceTuple

/--
info: 'TopComb.TopObstruction.exists_lift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_lift

/--
info: 'TopComb.TopObstruction.exists_cobdry_eq_of_subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_cobdry_eq_of_subsingleton

/--
info: 'TopComb.TopObstruction.chiDet_eq_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.chiDet_eq_one

/--
info: 'TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton
