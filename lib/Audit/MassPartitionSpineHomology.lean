module

import TopComb.MassPartition.SpineHomology

/-!
# Axiom audit for the top homology of the spine of `Z_{d,k}`

Codimension-one homology of open subsets of simply connected oriented manifolds by Poincaré
duality, and the change of coefficients from a ring to its additive group
(`Cohomology/OpenCodimOne.lean`); the subdivision map as a section of `dual`
(`Nerve/ComplementEval.lean`); `H_{dk−1}(Z_{d,k}) = 0` for `d ≥ 2`, `k ≥ 3`
(`MassPartition/FreeHomology.lean`); positive determinants of `W_k` on `U_k^{⊕j}` for `k ≥ 3`
(`MassPartition/WkDeterminant.lean`); the spine of `Z_{d,k}` as a retract, its top homology, and
the `W_k`-maps `Z_{d,k} → S(U_k^{⊕j})` for `dk ≤ (2^k − 1) j + 1`
(`MassPartition/SpineHomology.lean`; Theorem 6.1 of arXiv:1502.02975). Every guarded axiom list
is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.CodimOne.isNConnected_one_subtypeVal
#check @TopComb.CodimOne.isZero_singularCohomology_ofSubset_one
#check @TopComb.CodimOne.subsingleton_singularHomology_of_restrictScalars
#check @TopComb.CodimOne.subsingleton_singularHomology_of_isOpen
#check @TopComb.ComplementDual.supp_eval
#check @TopComb.ComplementDual.eval_mem_realization
#check @TopComb.ComplementDual.dual_eval
#check @TopComb.MassPartition.isPathConnected_compl_freeConfig
#check @TopComb.MassPartition.isPathConnected_thickening
#check @TopComb.MassPartition.subsingleton_homology_freeOpens
#check @TopComb.MassPartition.subsingleton_homology_freeOpens_ring
#check @TopComb.MassPartition.sign_labelPerm
#check @TopComb.MassPartition.det_wkTest
#check @TopComb.MassPartition.spineRetr_spineIncl
#check @TopComb.MassPartition.subsingleton_spine_homology
#check @TopComb.MassPartition.exists_wkMap_of_le_succ

/--
info: 'TopComb.CodimOne.isNConnected_one_subtypeVal' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CodimOne.isNConnected_one_subtypeVal

/--
info: 'TopComb.CodimOne.isZero_singularCohomology_ofSubset_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CodimOne.isZero_singularCohomology_ofSubset_one

/--
info: 'TopComb.CodimOne.subsingleton_singularHomology_of_restrictScalars' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CodimOne.subsingleton_singularHomology_of_restrictScalars

/--
info: 'TopComb.CodimOne.subsingleton_singularHomology_of_isOpen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CodimOne.subsingleton_singularHomology_of_isOpen

/--
info: 'TopComb.ComplementDual.supp_eval' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementDual.supp_eval

/--
info: 'TopComb.ComplementDual.eval_mem_realization' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementDual.eval_mem_realization

/--
info: 'TopComb.ComplementDual.dual_eval' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplementDual.dual_eval

/--
info: 'TopComb.MassPartition.isPathConnected_compl_freeConfig' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isPathConnected_compl_freeConfig

/--
info: 'TopComb.MassPartition.isPathConnected_thickening' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isPathConnected_thickening

/--
info: 'TopComb.MassPartition.subsingleton_homology_freeOpens' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_homology_freeOpens

/--
info: 'TopComb.MassPartition.subsingleton_homology_freeOpens_ring' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_homology_freeOpens_ring

/--
info: 'TopComb.MassPartition.sign_labelPerm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.sign_labelPerm

/--
info: 'TopComb.MassPartition.det_wkTest' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.det_wkTest

/--
info: 'TopComb.MassPartition.spineRetr_spineIncl' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.spineRetr_spineIncl

/--
info: 'TopComb.MassPartition.subsingleton_spine_homology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.subsingleton_spine_homology

/--
info: 'TopComb.MassPartition.exists_wkMap_of_le_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_wkMap_of_le_succ
