import TopComb.OrientedMatroid.InvolutionCircuits
import TopComb.OrientedMatroid.OrderedBases
import TopComb.OrientedMatroid.SphereArrangement

/-! # Axiom audit of the library: oriented matroids with an involution

Prints the statements on the circuits, the signs of the ordered bases and the arrangement of
hemispheres, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/InvolutionOrientedMatroids.lean`. -/

#check @TopComb.InvolutionOrientedMatroid.mem_star_image
/--
info: 'TopComb.InvolutionOrientedMatroid.mem_star_image' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.mem_star_image

#check @TopComb.InvolutionOrientedMatroid.star_image_star_image
/--
info: 'TopComb.InvolutionOrientedMatroid.star_image_star_image' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.star_image_star_image

#check @TopComb.InvolutionOrientedMatroid.pair_eq_iff
/--
info: 'TopComb.InvolutionOrientedMatroid.pair_eq_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.pair_eq_iff

#check @TopComb.InvolutionOrientedMatroid.pair_surjective
/--
info: 'TopComb.InvolutionOrientedMatroid.pair_surjective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.pair_surjective

#check @TopComb.InvolutionOrientedMatroid.pair_star
/--
info: 'TopComb.InvolutionOrientedMatroid.pair_star' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.pair_star

#check @TopComb.InvolutionOrientedMatroid.mem_pair_image
/--
info: 'TopComb.InvolutionOrientedMatroid.mem_pair_image' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.mem_pair_image

#check @TopComb.InvolutionOrientedMatroid.pair_image_star
/--
info: 'TopComb.InvolutionOrientedMatroid.pair_image_star' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.pair_image_star

#check @TopComb.InvolutionOrientedMatroid.pair_rep
/--
info: 'TopComb.InvolutionOrientedMatroid.pair_rep' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.pair_rep

#check @TopComb.InvolutionOrientedMatroid.sgn_rep
/--
info: 'TopComb.InvolutionOrientedMatroid.sgn_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.sgn_rep

#check @TopComb.InvolutionOrientedMatroid.sgn_ne_zero
/--
info: 'TopComb.InvolutionOrientedMatroid.sgn_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.sgn_ne_zero

#check @TopComb.InvolutionOrientedMatroid.sgn_star
/--
info: 'TopComb.InvolutionOrientedMatroid.sgn_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.sgn_star

#check @TopComb.InvolutionOrientedMatroid.eq_of_pair_eq_of_sgn_eq
/--
info: 'TopComb.InvolutionOrientedMatroid.eq_of_pair_eq_of_sgn_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.eq_of_pair_eq_of_sgn_eq

#check @TopComb.InvolutionOrientedMatroid.mem_toSet
/--
info: 'TopComb.InvolutionOrientedMatroid.mem_toSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.mem_toSet

#check @TopComb.InvolutionOrientedMatroid.toSet_neg
/--
info: 'TopComb.InvolutionOrientedMatroid.toSet_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.toSet_neg

#check @TopComb.InvolutionOrientedMatroid.star_mem_toSet
/--
info: 'TopComb.InvolutionOrientedMatroid.star_mem_toSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.star_mem_toSet

#check @TopComb.InvolutionOrientedMatroid.apply_ne_zero_iff
/--
info: 'TopComb.InvolutionOrientedMatroid.apply_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.apply_ne_zero_iff

#check @TopComb.InvolutionOrientedMatroid.toSet_injective
/--
info: 'TopComb.InvolutionOrientedMatroid.toSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.toSet_injective

#check @TopComb.InvolutionOrientedMatroid.toSet_inter_star
/--
info: 'TopComb.InvolutionOrientedMatroid.toSet_inter_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.toSet_inter_star

#check @TopComb.InvolutionOrientedMatroid.exists_toSet_eq
/--
info: 'TopComb.InvolutionOrientedMatroid.exists_toSet_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.exists_toSet_eq

#check @TopComb.InvolutionOrientedMatroid.pair_image_toSet
/--
info: 'TopComb.InvolutionOrientedMatroid.pair_image_toSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.pair_image_toSet

#check @TopComb.InvolutionOrientedMatroid.exists_signedCircuit
/--
info: 'TopComb.InvolutionOrientedMatroid.exists_signedCircuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.exists_signedCircuit

#check @TopComb.InvolutionOrientedMatroid.eq_or_eq_star_of_subset
/--
info: 'TopComb.InvolutionOrientedMatroid.eq_or_eq_star_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.eq_or_eq_star_of_subset

#check @TopComb.InvolutionOrientedMatroid.isSignedCircuitSet
/--
info: 'TopComb.InvolutionOrientedMatroid.isSignedCircuitSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.isSignedCircuitSet

#check @TopComb.InvolutionOrientedMatroid.mem_circuits_toOrientedMatroid
/--
info: 'TopComb.InvolutionOrientedMatroid.mem_circuits_toOrientedMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.mem_circuits_toOrientedMatroid

#check @TopComb.InvolutionOrientedMatroid.isCircuit_underlying_iff
/--
info: 'TopComb.InvolutionOrientedMatroid.isCircuit_underlying_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.isCircuit_underlying_iff

#check @TopComb.InvolutionOrientedMatroid.ground_underlying
/--
info: 'TopComb.InvolutionOrientedMatroid.ground_underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.ground_underlying

#check @TopComb.InvolutionOrientedMatroid.coe_rank
/--
info: 'TopComb.InvolutionOrientedMatroid.coe_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.coe_rank

#check @TopComb.InvolutionOrientedMatroid.graphSet_neg
/--
info: 'TopComb.InvolutionOrientedMatroid.graphSet_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.graphSet_neg

#check @TopComb.InvolutionOrientedMatroid.conforms_of_graphSet_subset
/--
info: 'TopComb.InvolutionOrientedMatroid.conforms_of_graphSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.conforms_of_graphSet_subset

#check @TopComb.InvolutionOrientedMatroid.graphSet_injective
/--
info: 'TopComb.InvolutionOrientedMatroid.graphSet_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.graphSet_injective

#check @TopComb.OrientedMatroid.IsBasisTuple.isBase
/--
info: 'TopComb.OrientedMatroid.IsBasisTuple.isBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.IsBasisTuple.isBase

#check @TopComb.OrientedMatroid.isBasisTuple_iff_isBase
/--
info: 'TopComb.OrientedMatroid.isBasisTuple_iff_isBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.isBasisTuple_iff_isBase

#check @TopComb.OrientedMatroid.IsBasisTuple.notMem_range
/--
info: 'TopComb.OrientedMatroid.IsBasisTuple.notMem_range' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.IsBasisTuple.notMem_range

#check @TopComb.OrientedMatroid.IsBasisTuple.exists_circuit
/--
info: 'TopComb.OrientedMatroid.IsBasisTuple.exists_circuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.IsBasisTuple.exists_circuit

#check @TopComb.OrientedMatroid.IsBasisTuple.circuit_unique
/--
info: 'TopComb.OrientedMatroid.IsBasisTuple.circuit_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.IsBasisTuple.circuit_unique

#check @TopComb.OrientedMatroid.IsBasisTuple.mul_eq_neg_mul
/--
info: 'TopComb.OrientedMatroid.IsBasisTuple.mul_eq_neg_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.IsBasisTuple.mul_eq_neg_mul

#check @TopComb.InvolutionOrientedMatroid.isOrderedBasis_iff
/--
info: 'TopComb.InvolutionOrientedMatroid.isOrderedBasis_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.isOrderedBasis_iff

#check @TopComb.InvolutionOrientedMatroid.nonempty_orderedBasis_iff
/--
info: 'TopComb.InvolutionOrientedMatroid.nonempty_orderedBasis_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.nonempty_orderedBasis_iff

#check @TopComb.InvolutionOrientedMatroid.exchangeSign_star
/--
info: 'TopComb.InvolutionOrientedMatroid.exchangeSign_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.exchangeSign_star

#check @TopComb.InvolutionOrientedMatroid.update_pair
/--
info: 'TopComb.InvolutionOrientedMatroid.update_pair' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.update_pair

#check @TopComb.InvolutionOrientedMatroid.sign_exchangeSign
/--
info: 'TopComb.InvolutionOrientedMatroid.sign_exchangeSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.sign_exchangeSign

#check @TopComb.InvolutionOrientedMatroid.IsOrderedBasis.comp_perm
/--
info: 'TopComb.InvolutionOrientedMatroid.IsOrderedBasis.comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.IsOrderedBasis.comp_perm

#check @TopComb.InvolutionOrientedMatroid.IsBasisSignature.exchange_any
/--
info: 'TopComb.InvolutionOrientedMatroid.IsBasisSignature.exchange_any' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.IsBasisSignature.exchange_any

#check @TopComb.InvolutionOrientedMatroid.IsBasisSignature.eq_prod_mul
/--
info: 'TopComb.InvolutionOrientedMatroid.IsBasisSignature.eq_prod_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.IsBasisSignature.eq_prod_mul

#check @TopComb.InvolutionOrientedMatroid.existsUnique_basisSignature
/--
info: 'TopComb.InvolutionOrientedMatroid.existsUnique_basisSignature' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.existsUnique_basisSignature

#check @TopComb.OrientedMatroid.exists_circuit_or_covector
/--
info: 'TopComb.OrientedMatroid.exists_circuit_or_covector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_circuit_or_covector

#check @TopComb.OrientedMatroid.not_covector_of_circuit
/--
info: 'TopComb.OrientedMatroid.not_covector_of_circuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.not_covector_of_circuit

#check @TopComb.OrientedMatroid.exists_sides_in_sphere
/--
info: 'TopComb.OrientedMatroid.exists_sides_in_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientedMatroid.exists_sides_in_sphere

#check @TopComb.InvolutionOrientedMatroid.exists_hemispheres
/--
info: 'TopComb.InvolutionOrientedMatroid.exists_hemispheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InvolutionOrientedMatroid.exists_hemispheres
