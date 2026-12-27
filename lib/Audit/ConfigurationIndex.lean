module

import TopComb.ConfigurationIndex.Overview

/-!
# Axiom audit: the Fadell–Husseini index of configuration spaces

The main declarations of `TopComb.ConfigurationIndex` and the axioms on which they depend.
-/

open TopComb.ConfigurationIndex

#check @cohomologyRepresentation_injTuple
#check @isProperlyInduced_cohomologyRepresentation
#check @isFilteredInduced_cohomologyRepresentation
#check @injective_borelPull_injTuple
#check @indexIdeal_injTuple_le
#check @partialIndex_injTuple_eq_bot
#check @partialIndexIdeal_injTuple_eq_bot
#check @indexIdeal_elementaryAbelian_le
#check @degreeIdeal_le_indexIdeal_injTuple
#check @indexIdeal_injTuple_of_card_eq_prime
#check @indexIdeal_injTuple_two
#check @indexIdeal_injTuple_odd
#check @partialIndexIdeal_comap_eq
#check @indexIdeal_comap_eq
#check @indexIdeal_injTuple_comap_aut
#check @partialIndexIdeal_injTuple_comap_aut
#check @indexIdeal_injTuple_comap_matrixAut
#check @partialIndexIdeal_injTuple_comap_matrixAut
#check @isEmpty_equivariantMap_of_free
#check @exists_equivariantMap_iff_of_card_eq_prime
#check @le_volovikovIndex_injTuple
#check @isEmpty_equivariantMap_injTuple
#check @iUnion_partialIndexIdeal
#check @indexIdeal_le_degreeIdeal_iff
#check @degreeIdeal_le_indexIdeal_iff
#check @subsingleton_cohomology_borelSpace_of_free
#check @cohomologyMap_borelBaseProj_eq_zero_of_free
#check @exists_equivariantMap_realization
#check @degreeIdeal_eq_span_pow
#check @degreeIdeal_eq_span_pair
#check @cohomologyMap_mem_partialIndex
#check @mem_partialIndex_iff_of_mulEquiv
#check @image_indexIdeal_eq
#check @image_partialIndexIdeal_eq
#check @injTupleAut_smul
#check @bijective_matrixAut

/--
info: 'TopComb.ConfigurationIndex.isFilteredInduced_cohomologyRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.isFilteredInduced_cohomologyRepresentation

/--
info: 'TopComb.ConfigurationIndex.injective_borelPull_injTuple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.injective_borelPull_injTuple

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_injTuple_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_injTuple_le

/--
info: 'TopComb.ConfigurationIndex.partialIndex_injTuple_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.partialIndex_injTuple_eq_bot

/--
info: 'TopComb.ConfigurationIndex.partialIndexIdeal_injTuple_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.partialIndexIdeal_injTuple_eq_bot

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_elementaryAbelian_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_elementaryAbelian_le

/--
info: 'TopComb.ConfigurationIndex.degreeIdeal_le_indexIdeal_injTuple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.degreeIdeal_le_indexIdeal_injTuple

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_injTuple_of_card_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_injTuple_of_card_eq_prime

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_injTuple_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_injTuple_two

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_injTuple_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_injTuple_odd

/--
info: 'TopComb.ConfigurationIndex.partialIndexIdeal_comap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.partialIndexIdeal_comap_eq

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_comap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_comap_eq

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_injTuple_comap_aut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_injTuple_comap_aut

/--
info: 'TopComb.ConfigurationIndex.partialIndexIdeal_injTuple_comap_aut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.partialIndexIdeal_injTuple_comap_aut

/--
info: 'TopComb.ConfigurationIndex.indexIdeal_injTuple_comap_matrixAut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.indexIdeal_injTuple_comap_matrixAut

/--
info: 'TopComb.ConfigurationIndex.partialIndexIdeal_injTuple_comap_matrixAut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.partialIndexIdeal_injTuple_comap_matrixAut

/--
info: 'TopComb.ConfigurationIndex.isEmpty_equivariantMap_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.isEmpty_equivariantMap_of_free

/--
info: 'TopComb.ConfigurationIndex.exists_equivariantMap_iff_of_card_eq_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.exists_equivariantMap_iff_of_card_eq_prime

/--
info: 'TopComb.ConfigurationIndex.image_indexIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.image_indexIdeal_eq

/--
info: 'TopComb.ConfigurationIndex.image_partialIndexIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConfigurationIndex.image_partialIndexIdeal_eq
