module

import TopComb.Cohomology.FieldDirectedUnion
import TopComb.Cohomology.ThomArbitraryBase
import TopComb.Cohomology.BorelVectorBundle
import TopComb.Cohomology.BorelGysin

/-!
# Axiom audit for the Thom isomorphism and the Gysin sequence over the Borel construction

`Cohomology/FieldDirectedUnion.lean`, `Cohomology/ThomArbitraryBase.lean`,
`Cohomology/BorelVectorBundle.lean` and `Cohomology/BorelGysin.lean` (tom Dieck, *Transformation
Groups*, III.(1.10), III.(4.4)). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.projective_moduleCat_of_field
/--
info: 'TopComb.projective_moduleCat_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_moduleCat_of_field

#check TopComb.existsUnique_singularCohomology_of_directedUnion_field
/--
info: 'TopComb.existsUnique_singularCohomology_of_directedUnion_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_singularCohomology_of_directedUnion_field

#check TopComb.existsUnique_singularCohomology_of_directedUnion_field'
/--
info: 'TopComb.existsUnique_singularCohomology_of_directedUnion_field'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_singularCohomology_of_directedUnion_field'

#check TopComb.bijective_pullbackCup_of_iUnion_field
/--
info: 'TopComb.bijective_pullbackCup_of_iUnion_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pullbackCup_of_iUnion_field

#check TopComb.IsThomClass.bijective_thomMap_of_field
/--
info: 'TopComb.IsThomClass.bijective_thomMap_of_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsThomClass.bijective_thomMap_of_field

#check TopComb.isQuotientCoveringMap_borelMk
/--
info: 'TopComb.isQuotientCoveringMap_borelMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientCoveringMap_borelMk

#check TopComb.borelRep_apply
/--
info: 'TopComb.borelRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelRep_apply

#check TopComb.borelTotalHomeomorph
/--
info: 'TopComb.borelTotalHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelTotalHomeomorph

#check TopComb.proj_borelTotalHomeomorph
/--
info: 'TopComb.proj_borelTotalHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_borelTotalHomeomorph

#check TopComb.borelTotalHomeomorph_ne_zero_iff
/--
info: 'TopComb.borelTotalHomeomorph_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelTotalHomeomorph_ne_zero_iff

#check TopComb.borelThomPairIso
/--
info: 'TopComb.borelThomPairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelThomPairIso

#check TopComb.exists_isThomClass_borelCore
/--
info: 'TopComb.exists_isThomClass_borelCore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isThomClass_borelCore

#check TopComb.exists_bijective_borelThom
/--
info: 'TopComb.exists_bijective_borelThom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bijective_borelThom

#check TopComb.borelZero_borelProj
/--
info: 'TopComb.borelZero_borelProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelZero_borelProj

#check TopComb.borelProj_borelZero
/--
info: 'TopComb.borelProj_borelZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelProj_borelZero

#check TopComb.singularCohomologyπ_borelThomMap
/--
info: 'TopComb.singularCohomologyπ_borelThomMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyπ_borelThomMap

#check TopComb.exact_borelEulerCup_borelGysinRestrict
/--
info: 'TopComb.exact_borelEulerCup_borelGysinRestrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_borelEulerCup_borelGysinRestrict

#check TopComb.exact_borelGysinRestrict_borelGysinMap
/--
info: 'TopComb.exact_borelGysinRestrict_borelGysinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_borelGysinRestrict_borelGysinMap

#check TopComb.exact_borelGysinMap_borelEulerCup
/--
info: 'TopComb.exact_borelGysinMap_borelEulerCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_borelGysinMap_borelEulerCup
