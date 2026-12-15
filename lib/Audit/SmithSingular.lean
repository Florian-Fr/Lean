module

import TopComb.Smith.Singular

/-!
# Axiom audit for Smith theory in singular homology

The topological forms of Theorems III.4.3, III.5.1, III.5.2, III.5.4 and the fixed-point theorem
for `p`-groups, from Bredon's *Introduction to Compact Transformation Groups*
(`Smith/Singular.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.singularHomologyModule
#check @TopComb.Smith.singularHomologyEquivOfHomeomorph
#check @TopComb.Smith.relHomologyBotIsoSingularHomology
#check @TopComb.Smith.IsSingularModHomologySphere
#check @TopComb.Smith.IsSingularModAcyclic
#check @TopComb.Smith.singularEulerChar
#check @TopComb.Smith.IsSingularAcyclic
#check @TopComb.Smith.fixedRealizationHomeomorph
#check @TopComb.Smith.fixedPointsHomeomorph
#check @TopComb.Smith.orbitRelQuotientHomeomorph

/--
info: 'TopComb.Smith.relHomologyBotIsoSingularHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relHomologyBotIsoSingularHomology

/--
info: 'TopComb.Smith.isAcyclic_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isAcyclic_iff

/--
info: 'TopComb.Smith.isModHomologySphere_iff_of_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModHomologySphere_iff_of_equiv

/--
info: 'TopComb.Smith.isModHomologyDisk_bot_zero_iff_of_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModHomologyDisk_bot_zero_iff_of_equiv

/--
info: 'TopComb.Smith.homologyEulerChar_eq_of_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_eq_of_equiv

/--
info: 'TopComb.Smith.isAcyclic_iff_of_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isAcyclic_iff_of_equiv

/--
info: 'TopComb.Smith.isModHomologySphere_iff_singular' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isModHomologySphere_iff_singular

/--
info: 'TopComb.Smith.isAcyclic_iff_singular' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isAcyclic_iff_singular

/--
info: 'TopComb.Smith.isEmpty_realization' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isEmpty_realization

/--
info: 'TopComb.Smith.isClosedEmbedding_fixedRealizationMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isClosedEmbedding_fixedRealizationMap

/--
info: 'TopComb.Smith.fixedRealizationHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedRealizationHomeomorph

/--
info: 'TopComb.Smith.fixedPointsHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedPointsHomeomorph

/--
info: 'TopComb.Smith.orbitRelQuotientHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.orbitRelQuotientHomeomorph

/--
info: 'TopComb.Smith.exists_regularModel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_regularModel

/--
info: 'TopComb.Smith.fixedHomologyEquivOfModel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedHomologyEquivOfModel

/--
info: 'TopComb.Smith.quotientHomologyEquivOfModel' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientHomologyEquivOfModel

/--
info: 'TopComb.Smith.singular_floyd_euler' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_floyd_euler

/--
info: 'TopComb.Smith.singular_fixed_isModHomologySphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_fixed_isModHomologySphere

/--
info: 'TopComb.Smith.exists_regularModel_fixed_acyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_regularModel_fixed_acyclic

/--
info: 'TopComb.Smith.singular_fixed_isModAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_fixed_isModAcyclic

/--
info: 'TopComb.Smith.exists_fixedPoint_of_isPGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_fixedPoint_of_isPGroup

/--
info: 'TopComb.Smith.singular_quotient_isAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.singular_quotient_isAcyclic
