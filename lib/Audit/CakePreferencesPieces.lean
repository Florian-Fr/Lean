import TopComb.SegmentDivision.CakePreferences
import TopComb.FairDivision.SymmetricSperner

/-! # Axiom audit: envy-free cake division with preferences for empty pieces

The main results of F. Meunier and S. Zerbib, *Envy-free cake division without assuming the players
prefer nonempty pieces*, arXiv:1804.00449: the envy-free divisions and the theorems of Sperner type. -/

#check TopComb.SegmentDivision.exists_isEnvyFree_of_prime_or_eq_four

/--
info: 'TopComb.SegmentDivision.exists_isEnvyFree_of_prime_or_eq_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_isEnvyFree_of_prime_or_eq_four

#check TopComb.SegmentDivision.exists_isEnvyFree_of_isPrimePow

/--
info: 'TopComb.SegmentDivision.exists_isEnvyFree_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.exists_isEnvyFree_of_isPrimePow

#check TopComb.SegmentDivision.isCakePreference_longest

/--
info: 'TopComb.SegmentDivision.isCakePreference_longest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.isCakePreference_longest

#check TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow

/--
info: 'TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow

#check TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_prime

/--
info: 'TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_prime

#check TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_four

/--
info: 'TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_four

#check TopComb.FairDivision.SymmetricSperner.labelDet_sub_labelDet

/--
info: 'TopComb.FairDivision.SymmetricSperner.labelDet_sub_labelDet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.labelDet_sub_labelDet

#check TopComb.FairDivision.SymmetricSperner.labelDet_firstVector

/--
info: 'TopComb.FairDivision.SymmetricSperner.labelDet_firstVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.labelDet_firstVector

#check TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_sum_boundaryRidges

/--
info: 'TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_sum_boundaryRidges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_sum_boundaryRidges

#check TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_mul

/--
info: 'TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_mul

#check TopComb.FairDivision.SymmetricSperner.listPrism_listBoundary_add

/--
info: 'TopComb.FairDivision.SymmetricSperner.listPrism_listBoundary_add' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.listPrism_listBoundary_add

#check TopComb.FairDivision.SymmetricSperner.isNiceTriangulation_simplexComplex

/--
info: 'TopComb.FairDivision.SymmetricSperner.isNiceTriangulation_simplexComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.isNiceTriangulation_simplexComplex

#check TopComb.FairDivision.SymmetricSperner.isNiceLabeling_firstIndex

/--
info: 'TopComb.FairDivision.SymmetricSperner.isNiceLabeling_firstIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.SymmetricSperner.isNiceLabeling_firstIndex

#check TopComb.FairDivision.sum_sign_mul_det

/--
info: 'TopComb.FairDivision.sum_sign_mul_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.sum_sign_mul_det
