module

import TopComb.TransformationGroups.TwistedProduct
import TopComb.TransformationGroups.TubesSlices

/-!
# Axiom audit for twisted products, tubes and slices

Twisted products, tubes and slices of G. E. Bredon, *Introduction to Compact Transformation
Groups*, Chapter II, Sections 2–4.
-/

#check TopComb.isOpenQuotientMap_balancedProduct_mk
/--
info: 'TopComb.isOpenQuotientMap_balancedProduct_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_balancedProduct_mk

#check TopComb.smul_balancedProduct_mk
/--
info: 'TopComb.smul_balancedProduct_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_balancedProduct_mk

#check TopComb.balancedProductAssocHomeomorph
/--
info: 'TopComb.balancedProductAssocHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductAssocHomeomorph

#check TopComb.balancedProductAssocHomeomorph_mk
/--
info: 'TopComb.balancedProductAssocHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductAssocHomeomorph_mk

#check TopComb.isClosedMap_smul_restrict
/--
info: 'TopComb.isClosedMap_smul_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_smul_restrict

#check TopComb.TwistedProduct.mk_eq_mk_iff
/--
info: 'TopComb.TwistedProduct.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.mk_eq_mk_iff

#check TopComb.TwistedProduct.isOpenQuotientMap_mk'
/--
info: 'TopComb.TwistedProduct.isOpenQuotientMap_mk'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isOpenQuotientMap_mk'

#check TopComb.TwistedProduct.continuous_prod_iff
/--
info: 'TopComb.TwistedProduct.continuous_prod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.continuous_prod_iff

#check TopComb.TwistedProduct.isOpenMap_map
/--
info: 'TopComb.TwistedProduct.isOpenMap_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isOpenMap_map

#check TopComb.TwistedProduct.mapHomeomorph
/--
info: 'TopComb.TwistedProduct.mapHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.mapHomeomorph

#check TopComb.TwistedProduct.stabilizer_mk_one
/--
info: 'TopComb.TwistedProduct.stabilizer_mk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.stabilizer_mk_one

#check TopComb.TwistedProduct.isClosedEmbedding_mk_one
/--
info: 'TopComb.TwistedProduct.isClosedEmbedding_mk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isClosedEmbedding_mk_one

#check TopComb.TwistedProduct.subgroupHomeomorph
/--
info: 'TopComb.TwistedProduct.subgroupHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.subgroupHomeomorph

#check TopComb.TwistedProduct.subgroupHomeomorph_mk
/--
info: 'TopComb.TwistedProduct.subgroupHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.subgroupHomeomorph_mk

#check TopComb.TwistedProduct.subgroupHomeomorph_smul
/--
info: 'TopComb.TwistedProduct.subgroupHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.subgroupHomeomorph_smul

#check TopComb.TwistedProduct.orbitQuotientHomeomorph
/--
info: 'TopComb.TwistedProduct.orbitQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.orbitQuotientHomeomorph

#check TopComb.TwistedProduct.orbitQuotientHomeomorph_mk
/--
info: 'TopComb.TwistedProduct.orbitQuotientHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.orbitQuotientHomeomorph_mk

#check TopComb.TwistedProduct.range_twistedSMul
/--
info: 'TopComb.TwistedProduct.range_twistedSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.range_twistedSMul

#check TopComb.TwistedProduct.twistedSMul_injective
/--
info: 'TopComb.TwistedProduct.twistedSMul_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.twistedSMul_injective

#check TopComb.TwistedProduct.isEmbedding_twistedSMul
/--
info: 'TopComb.TwistedProduct.isEmbedding_twistedSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isEmbedding_twistedSMul

#check TopComb.TwistedProduct.isHomeomorph_twistedSMul_fiber
/--
info: 'TopComb.TwistedProduct.isHomeomorph_twistedSMul_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isHomeomorph_twistedSMul_fiber

#check TopComb.isClosed_preimage_saturation_iff
/--
info: 'TopComb.isClosed_preimage_saturation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_preimage_saturation_iff

#check TopComb.IsSlice.mem_stabilizer
/--
info: 'TopComb.IsSlice.mem_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.mem_stabilizer

#check TopComb.isSlice_of_isTube
/--
info: 'TopComb.isSlice_of_isTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSlice_of_isTube

#check TopComb.IsSlice.exists_retraction
/--
info: 'TopComb.IsSlice.exists_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_retraction

#check TopComb.isSlice_of_retraction
/--
info: 'TopComb.isSlice_of_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSlice_of_retraction

#check TopComb.isSlice_iff
/--
info: 'TopComb.isSlice_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSlice_iff

#check TopComb.IsSlice.smul
/--
info: 'TopComb.IsSlice.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.smul

#check TopComb.IsSlice.isOpen_univ_smul
/--
info: 'TopComb.IsSlice.isOpen_univ_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpen_univ_smul

#check TopComb.IsSlice.trans
/--
info: 'TopComb.IsSlice.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.trans

#check TopComb.IsSlice.isOpenEmbedding_orbitQuotientMap
/--
info: 'TopComb.IsSlice.isOpenEmbedding_orbitQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.isOpenEmbedding_orbitQuotientMap

#check TopComb.IsTube.comp
/--
info: 'TopComb.IsTube.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTube.comp
