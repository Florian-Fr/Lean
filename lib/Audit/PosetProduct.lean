import TopComb.Nerve.PosetProduct

/-! # Axiom audit: Order complexes of products and of posets of intervals

Prints the main results of `Nerve/PosetProduct.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/PosetProduct.lean`. -/

#check TopComb.Nerve.isCompact_setOf_support_subset
/--
info: 'TopComb.Nerve.isCompact_setOf_support_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isCompact_setOf_support_subset

#check TopComb.Nerve.exists_lower_upper_split
/--
info: 'TopComb.Nerve.exists_lower_upper_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.exists_lower_upper_split

#check TopComb.Nerve.orderComplexProdMap_bijective_of_poset
/--
info: 'TopComb.Nerve.orderComplexProdMap_bijective_of_poset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexProdMap_bijective_of_poset

#check TopComb.Nerve.support_midpointWeights
/--
info: 'TopComb.Nerve.support_midpointWeights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_midpointWeights

#check TopComb.Nerve.support_intervalComplexMap_subset_iff
/--
info: 'TopComb.Nerve.support_intervalComplexMap_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_intervalComplexMap_subset_iff

#check TopComb.Nerve.continuous_intervalComplexMap
/--
info: 'TopComb.Nerve.continuous_intervalComplexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.continuous_intervalComplexMap

#check TopComb.Nerve.intervalComplexMap_bijective
/--
info: 'TopComb.Nerve.intervalComplexMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.intervalComplexMap_bijective

#check TopComb.Nerve.intervalComplexHomeomorph
/--
info: 'TopComb.Nerve.intervalComplexHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.intervalComplexHomeomorph

#check TopComb.Nerve.intervalComplexHomeomorph_val
/--
info: 'TopComb.Nerve.intervalComplexHomeomorph_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.intervalComplexHomeomorph_val
