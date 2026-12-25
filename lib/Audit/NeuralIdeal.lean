import TopComb.NeuralIdeal.Homomorphisms
import TopComb.NeuralIdeal.ReceptiveFields

/-! Public statements on neural ideals and their transitive axioms. -/

#check TopComb.NeuralIdeal.mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.mem_neuralIdeal_iff_mem_vanishingIdeal
/--
info: 'TopComb.NeuralIdeal.mem_neuralIdeal_iff_mem_vanishingIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.mem_neuralIdeal_iff_mem_vanishingIdeal

#check TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.neuralIdeal_injective
/--
info: 'TopComb.NeuralIdeal.neuralIdeal_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.neuralIdeal_injective

#check TopComb.NeuralIdeal.span_eq_neuralIdeal
/--
info: 'TopComb.NeuralIdeal.span_eq_neuralIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.span_eq_neuralIdeal

#check TopComb.NeuralIdeal.isPseudomonomial_of_dvd
/--
info: 'TopComb.NeuralIdeal.isPseudomonomial_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.isPseudomonomial_of_dvd

#check TopComb.NeuralIdeal.prod_mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.prod_mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.prod_mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff_subset
/--
info: 'TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff_subset

#check TopComb.NeuralIdeal.prod_one_sub_mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.prod_one_sub_mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.prod_one_sub_mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.add_mem_vanishingIdeal_iff
/--
info: 'TopComb.NeuralIdeal.add_mem_vanishingIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.add_mem_vanishingIdeal_iff

#check TopComb.NeuralIdeal.add_mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.add_mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.add_mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.fieldRegion_eq_of_add_mem_neuralIdeal
/--
info: 'TopComb.NeuralIdeal.fieldRegion_eq_of_add_mem_neuralIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.fieldRegion_eq_of_add_mem_neuralIdeal

#check TopComb.NeuralIdeal.sum_mem_vanishingIdeal_iff
/--
info: 'TopComb.NeuralIdeal.sum_mem_vanishingIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.sum_mem_vanishingIdeal_iff

#check TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.subset_of_sum_mem_neuralIdeal
/--
info: 'TopComb.NeuralIdeal.subset_of_sum_mem_neuralIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.subset_of_sum_mem_neuralIdeal

#check TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff_of_card_le_three
/--
info: 'TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff_of_card_le_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff_of_card_le_three

#check TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem
/--
info: 'TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem

#check TopComb.NeuralIdeal.sum_add_one_mem_vanishingIdeal_iff
/--
info: 'TopComb.NeuralIdeal.sum_add_one_mem_vanishingIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.sum_add_one_mem_vanishingIdeal_iff

#check TopComb.NeuralIdeal.sum_add_one_mem_neuralIdeal_iff
/--
info: 'TopComb.NeuralIdeal.sum_add_one_mem_neuralIdeal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.sum_add_one_mem_neuralIdeal_iff

#check TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem_neuralIdeal
/--
info: 'TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem_neuralIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.subset_iUnion_of_sum_add_one_mem_neuralIdeal

#check TopComb.NeuralIdeal.exists_type_four_converse_fails
/--
info: 'TopComb.NeuralIdeal.exists_type_four_converse_fails' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.exists_type_four_converse_fails

#check TopComb.NeuralIdeal.exists_type_five_converse_fails_even
/--
info: 'TopComb.NeuralIdeal.exists_type_five_converse_fails_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.exists_type_five_converse_fails_even

#check TopComb.NeuralIdeal.exists_type_five_converse_fails_odd
/--
info: 'TopComb.NeuralIdeal.exists_type_five_converse_fails_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.exists_type_five_converse_fails_odd

#check TopComb.NeuralIdeal.exists_type_six_converse_fails
/--
info: 'TopComb.NeuralIdeal.exists_type_six_converse_fails' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.exists_type_six_converse_fails

#check TopComb.NeuralIdeal.add_mem_neuralIdeal_iff_of_unique
/--
info: 'TopComb.NeuralIdeal.add_mem_neuralIdeal_iff_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.add_mem_neuralIdeal_iff_of_unique

#check TopComb.NeuralIdeal.preservesNeuralIdeals_iff
/--
info: 'TopComb.NeuralIdeal.preservesNeuralIdeals_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.preservesNeuralIdeals_iff

#check TopComb.NeuralIdeal.PreservesNeuralIdeals.map_X
/--
info: 'TopComb.NeuralIdeal.PreservesNeuralIdeals.map_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.PreservesNeuralIdeals.map_X

#check TopComb.NeuralIdeal.PreservesNeuralIdeals.image_neuralIdeal
/--
info: 'TopComb.NeuralIdeal.PreservesNeuralIdeals.image_neuralIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.PreservesNeuralIdeals.image_neuralIdeal

#check TopComb.NeuralIdeal.PreservesNeuralIdeals.exists_image_eq
/--
info: 'TopComb.NeuralIdeal.PreservesNeuralIdeals.exists_image_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.PreservesNeuralIdeals.exists_image_eq

#check TopComb.NeuralIdeal.image_neuralIdeal_permMap
/--
info: 'TopComb.NeuralIdeal.image_neuralIdeal_permMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.image_neuralIdeal_permMap

#check TopComb.NeuralIdeal.image_neuralIdeal_bitFlip
/--
info: 'TopComb.NeuralIdeal.image_neuralIdeal_bitFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.image_neuralIdeal_bitFlip

#check TopComb.NeuralIdeal.image_neuralIdeal_restrictionMap
/--
info: 'TopComb.NeuralIdeal.image_neuralIdeal_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.image_neuralIdeal_restrictionMap

#check TopComb.NeuralIdeal.preservesNeuralIdeals_iff_exists_comp
/--
info: 'TopComb.NeuralIdeal.preservesNeuralIdeals_iff_exists_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.preservesNeuralIdeals_iff_exists_comp

#check TopComb.NeuralIdeal.fieldCode_permCode
/--
info: 'TopComb.NeuralIdeal.fieldCode_permCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.fieldCode_permCode

#check TopComb.NeuralIdeal.fieldCode_bitFlipCode
/--
info: 'TopComb.NeuralIdeal.fieldCode_bitFlipCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.fieldCode_bitFlipCode

#check TopComb.NeuralIdeal.fieldCode_restrictCode
/--
info: 'TopComb.NeuralIdeal.fieldCode_restrictCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.fieldCode_restrictCode

#check TopComb.NeuralIdeal.IsConvexCode.permCode
/--
info: 'TopComb.NeuralIdeal.IsConvexCode.permCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.IsConvexCode.permCode

#check TopComb.NeuralIdeal.IsConvexCode.restrictCode
/--
info: 'TopComb.NeuralIdeal.IsConvexCode.restrictCode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.IsConvexCode.restrictCode

#check TopComb.NeuralIdeal.PreservesNeuralIdeals.canonicalForm_subset
/--
info: 'TopComb.NeuralIdeal.PreservesNeuralIdeals.canonicalForm_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.PreservesNeuralIdeals.canonicalForm_subset

#check TopComb.NeuralIdeal.canonicalForm_permMap_comp_bitFlip
/--
info: 'TopComb.NeuralIdeal.canonicalForm_permMap_comp_bitFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NeuralIdeal.canonicalForm_permMap_comp_bitFlip
