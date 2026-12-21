module

import TopComb.Cohomology.BorelBasics
import TopComb.Cohomology.CyclicClassifyingSpace

/-!
# Axiom audit for Borel cohomology of discrete groups and classifying spaces of cyclic groups

`Cohomology/BorelBasics.lean`: change of group, restriction, free actions and the fibre restriction
for the Borel construction of the vendored PaperLib (tom Dieck, *Transformation Groups*, III.1).
`Cohomology/CyclicClassifyingSpace.lean`: `H*(BG; M)` for finite cyclic `G` (tom Dieck, III.2 and
III.(4.1)). Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.borelChangeMap
/--
info: 'TopComb.borelChangeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelChangeMap

#check TopComb.borelChangeMap_mk
/--
info: 'TopComb.borelChangeMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelChangeMap_mk

#check TopComb.borelBaseProj_comp_borelChangeMap
/--
info: 'TopComb.borelBaseProj_comp_borelChangeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelBaseProj_comp_borelChangeMap

#check TopComb.borelChangeMap_comp
/--
info: 'TopComb.borelChangeMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelChangeMap_comp

#check TopComb.borelCohomologyChange
/--
info: 'TopComb.borelCohomologyChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelCohomologyChange

#check TopComb.borelCohomologyChange_comp
/--
info: 'TopComb.borelCohomologyChange_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelCohomologyChange_comp

#check TopComb.borelCohomologyChange_borelCupAction
/--
info: 'TopComb.borelCohomologyChange_borelCupAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelCohomologyChange_borelCupAction

#check TopComb.bijective_borelCohomology_of_quotientCovering
/--
info: 'TopComb.bijective_borelCohomology_of_quotientCovering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelCohomology_of_quotientCovering

#check TopComb.smulMap
/--
info: 'TopComb.smulMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulMap

#check TopComb.borelFiberIncl_comp_smul_homotopic
/--
info: 'TopComb.borelFiberIncl_comp_smul_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelFiberIncl_comp_smul_homotopic

#check TopComb.smul_singularCohomologyMap_borelFiberIncl
/--
info: 'TopComb.smul_singularCohomologyMap_borelFiberIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_singularCohomologyMap_borelFiberIncl

#check TopComb.singularCohomologyMap_smulMap_eq_id_of_surjective
/--
info: 'TopComb.singularCohomologyMap_smulMap_eq_id_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_smulMap_eq_id_of_surjective

#check TopComb.exists_rightInverse_of_surjective_projective
/--
info: 'TopComb.exists_rightInverse_of_surjective_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rightInverse_of_surjective_projective

#check TopComb.classifyingSpaceSingularCohomologyZeroLinearEquiv
/--
info: 'TopComb.classifyingSpaceSingularCohomologyZeroLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classifyingSpaceSingularCohomologyZeroLinearEquiv

#check TopComb.subsingleton_classifyingSpace_singularCohomology_odd_iff
/--
info: 'TopComb.subsingleton_classifyingSpace_singularCohomology_odd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_classifyingSpace_singularCohomology_odd_iff

#check TopComb.subsingleton_classifyingSpace_singularCohomology_even_iff
/--
info: 'TopComb.subsingleton_classifyingSpace_singularCohomology_even_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_classifyingSpace_singularCohomology_even_iff

#check TopComb.subsingleton_classifyingSpace_singularCohomology_pos_iff
/--
info: 'TopComb.subsingleton_classifyingSpace_singularCohomology_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_classifyingSpace_singularCohomology_pos_iff

#check TopComb.nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod
/--
info: 'TopComb.nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod

#check TopComb.finrank_classifyingSpace_singularCohomology_zmod
/--
info: 'TopComb.finrank_classifyingSpace_singularCohomology_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_classifyingSpace_singularCohomology_zmod
