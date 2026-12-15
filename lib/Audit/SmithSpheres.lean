module

import TopComb.Smith.FixedQuotient
import TopComb.Smith.Spheres

/-!
# Axiom audit for Smith's theorems on homology spheres and disks

Section III.5 of Bredon's *Introduction to Compact Transformation Groups*: the regular
`G/G'`-complex `K^{G'}` and the functoriality of relative chains (`Smith/FixedQuotient.lean`) and
Theorems III.5.1 and III.5.2 (`Smith/Spheres.lean`). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.relChainComplexIsoOfEquiv

/--
info: 'TopComb.Smith.relChainComplexIsoOfEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexIsoOfEquiv

#check @TopComb.Smith.isRegularAction_fixedComplex

/--
info: 'TopComb.Smith.isRegularAction_fixedComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isRegularAction_fixedComplex

#check @TopComb.Smith.relChainComplexFixedQuotientIso

/--
info: 'TopComb.Smith.relChainComplexFixedQuotientIso' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexFixedQuotientIso

#check @TopComb.Smith.SmulStrictMonoOnFaces.fixedComplex

/--
info: 'TopComb.Smith.SmulStrictMonoOnFaces.fixedComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.SmulStrictMonoOnFaces.fixedComplex

#check @TopComb.Smith.one_le_rankENat_homology_zero

/--
info: 'TopComb.Smith.one_le_rankENat_homology_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.one_le_rankENat_homology_zero

#check @TopComb.Smith.homologyEulerChar_fixed_modEq

/--
info: 'TopComb.Smith.homologyEulerChar_fixed_modEq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_fixed_modEq

#check @TopComb.Smith.sphere_ranks

/--
info: 'TopComb.Smith.sphere_ranks' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.sphere_ranks

#check @TopComb.Smith.disk_ranks

/--
info: 'TopComb.Smith.disk_ranks' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.disk_ranks

#check @TopComb.Smith.prime_fixed_isModHomologySphere

/--
info: 'TopComb.Smith.prime_fixed_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prime_fixed_isModHomologySphere

#check @TopComb.Smith.prime_fixed_isModHomologyDisk

/--
info: 'TopComb.Smith.prime_fixed_isModHomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prime_fixed_isModHomologyDisk

#check @TopComb.Smith.exists_normal_subgroup_card_eq_prime

/--
info: 'TopComb.Smith.exists_normal_subgroup_card_eq_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_normal_subgroup_card_eq_prime

#check @TopComb.Smith.fixed_isModHomologySphere

/--
info: 'TopComb.Smith.fixed_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixed_isModHomologySphere

#check @TopComb.Smith.fixed_isModHomologyDisk

/--
info: 'TopComb.Smith.fixed_isModHomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixed_isModHomologyDisk

#check @TopComb.Smith.relChainComplexMap_comp

/--
info: 'TopComb.Smith.relChainComplexMap_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_comp

#check @TopComb.Smith.relChainComplexMap_id

/--
info: 'TopComb.Smith.relChainComplexMap_id' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_id
