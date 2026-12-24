import TopComb.AcyclicCat.JoinChain
import TopComb.AcyclicCat.LexFunctor
import TopComb.AcyclicCat.NervePoint
import TopComb.AcyclicCat.Product
import TopComb.AcyclicCat.ProductJoin
import TopComb.AcyclicCat.ProductLink
import TopComb.AcyclicCat.ProductSuspension
import TopComb.AcyclicCat.Subdivision
import TopComb.Nerve.CubeChains
import TopComb.Nerve.JoinWeights
import TopComb.Trisp.ChainPoints
import TopComb.Trisp.ProductRealization
import TopComb.Trisp.SubdivisionMap

/-! # Axiom audit: subdivisions of nerves given by intervals and by products

Prints the main results on the nerve of the category of intervals of an acyclic category, on the
nerve of the product of two categories, on products without terminal or initial objects as
subdivisions of joins and suspensions, and on the triangulated cube, and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/AcyclicCatSubdivision.lean`. -/

#check TopComb.ChainPoint.exists_map_eq
/--
info: 'TopComb.ChainPoint.exists_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChainPoint.exists_map_eq

#check TopComb.PosetSimplices.continuous_toRealization
/--
info: 'TopComb.PosetSimplices.continuous_toRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetSimplices.continuous_toRealization

#check TopComb.IsSubdivision.trans
/--
info: 'TopComb.IsSubdivision.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubdivision.trans

#check TopComb.IsSubdivision.exists_finite_iUnion_eq
/--
info: 'TopComb.IsSubdivision.exists_finite_iUnion_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubdivision.exists_finite_iUnion_eq

#check TopComb.isHomeomorph_of_forall_nonDegenerate
/--
info: 'TopComb.isHomeomorph_of_forall_nonDegenerate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHomeomorph_of_forall_nonDegenerate

#check TopComb.prodRealizationMap_bijective
/--
info: 'TopComb.prodRealizationMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRealizationMap_bijective

#check TopComb.image_range_prodSimplices
/--
info: 'TopComb.image_range_prodSimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_range_prodSimplices

#check TopComb.isOpen_preimage_prodRealizationMap
/--
info: 'TopComb.isOpen_preimage_prodRealizationMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_preimage_prodRealizationMap

#check TopComb.prodRealizationHomeomorph
/--
info: 'TopComb.prodRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodRealizationHomeomorph

#check TopComb.AcyclicCat.LinearCarrier.isHomeomorph
/--
info: 'TopComb.AcyclicCat.LinearCarrier.isHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinearCarrier.isHomeomorph

#check TopComb.AcyclicCat.LinearCarrier.isLinearOnSimplices_map
/--
info: 'TopComb.AcyclicCat.LinearCarrier.isLinearOnSimplices_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinearCarrier.isLinearOnSimplices_map

#check TopComb.AcyclicCat.lexFunctor
/--
info: 'TopComb.AcyclicCat.lexFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.lexFunctor

#check TopComb.AcyclicCat.isHomeomorph_intervalCarrier
/--
info: 'TopComb.AcyclicCat.isHomeomorph_intervalCarrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isHomeomorph_intervalCarrier

#check TopComb.AcyclicCat.intervalNerveHomeomorph
/--
info: 'TopComb.AcyclicCat.intervalNerveHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intervalNerveHomeomorph

#check TopComb.AcyclicCat.isSubdivision_intervalNerveHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_intervalNerveHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_intervalNerveHomeomorph

#check TopComb.AcyclicCat.intervalNerveHomeomorph_mk
/--
info: 'TopComb.AcyclicCat.intervalNerveHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.intervalNerveHomeomorph_mk

#check TopComb.AcyclicCat.nerveProdMap_mk
/--
info: 'TopComb.AcyclicCat.nerveProdMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveProdMap_mk

#check TopComb.AcyclicCat.nerveProdMap_bijective
/--
info: 'TopComb.AcyclicCat.nerveProdMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveProdMap_bijective

#check TopComb.AcyclicCat.isOpen_preimage_nerveProdMap
/--
info: 'TopComb.AcyclicCat.isOpen_preimage_nerveProdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isOpen_preimage_nerveProdMap

#check TopComb.AcyclicCat.nerveProdHomeomorph
/--
info: 'TopComb.AcyclicCat.nerveProdHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveProdHomeomorph

#check TopComb.AcyclicCat.locallyCompactSpace_nerve
/--
info: 'TopComb.AcyclicCat.locallyCompactSpace_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.locallyCompactSpace_nerve

#check TopComb.AcyclicCat.nerveProdMap_mem_prod_iff
/--
info: 'TopComb.AcyclicCat.nerveProdMap_mem_prod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveProdMap_mem_prod_iff

#check TopComb.Nerve.bijective_affineMapMk_pairMidpoint
/--
info: 'TopComb.Nerve.bijective_affineMapMk_pairMidpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.bijective_affineMapMk_pairMidpoint

#check TopComb.AcyclicCat.LinearCarrier.isHomeomorph_of_orderIso
/--
info: 'TopComb.AcyclicCat.LinearCarrier.isHomeomorph_of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.LinearCarrier.isHomeomorph_of_orderIso

#check TopComb.AcyclicCat.exists_joinChain_eq
/--
info: 'TopComb.AcyclicCat.exists_joinChain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_joinChain_eq

#check TopComb.AcyclicCat.isSubdivision_nerveRealizationHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_nerveRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_nerveRealizationHomeomorph

#check TopComb.AcyclicCat.isHomeomorph_productLinkCarrier
/--
info: 'TopComb.AcyclicCat.isHomeomorph_productLinkCarrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isHomeomorph_productLinkCarrier

#check TopComb.AcyclicCat.productLinkHomeomorph
/--
info: 'TopComb.AcyclicCat.productLinkHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.productLinkHomeomorph

#check TopComb.AcyclicCat.isSubdivision_productLinkHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_productLinkHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_productLinkHomeomorph

#check TopComb.AcyclicCat.productLinkHomeomorph_mk
/--
info: 'TopComb.AcyclicCat.productLinkHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.productLinkHomeomorph_mk

#check TopComb.AcyclicCat.isHomeomorph_productSuspensionCarrier
/--
info: 'TopComb.AcyclicCat.isHomeomorph_productSuspensionCarrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isHomeomorph_productSuspensionCarrier

#check TopComb.AcyclicCat.productSuspensionHomeomorph
/--
info: 'TopComb.AcyclicCat.productSuspensionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.productSuspensionHomeomorph

#check TopComb.AcyclicCat.isSubdivision_productSuspensionHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_productSuspensionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_productSuspensionHomeomorph

#check TopComb.AcyclicCat.productSuspensionHomeomorph_mk
/--
info: 'TopComb.AcyclicCat.productSuspensionHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.productSuspensionHomeomorph_mk

#check TopComb.AcyclicCat.belowTerminalEquiv
/--
info: 'TopComb.AcyclicCat.belowTerminalEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.belowTerminalEquiv

#check TopComb.AcyclicCat.isSubdivision_productBelowJoinHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_productBelowJoinHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_productBelowJoinHomeomorph

#check TopComb.AcyclicCat.isSubdivision_productLinkJoinHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_productLinkJoinHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_productLinkJoinHomeomorph

#check TopComb.AcyclicCat.isSubdivision_productSuspensionJoinHomeomorph
/--
info: 'TopComb.AcyclicCat.isSubdivision_productSuspensionJoinHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isSubdivision_productSuspensionJoinHomeomorph

#check TopComb.Nerve.orderComplexPiMap_bijective
/--
info: 'TopComb.Nerve.orderComplexPiMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexPiMap_bijective

#check TopComb.Nerve.orderComplexPiHomeomorph
/--
info: 'TopComb.Nerve.orderComplexPiHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.orderComplexPiHomeomorph

#check TopComb.Nerve.cubeHomeomorph
/--
info: 'TopComb.Nerve.cubeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.cubeHomeomorph

#check TopComb.Nerve.cubeHomeomorph_apply
/--
info: 'TopComb.Nerve.cubeHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.cubeHomeomorph_apply

#check TopComb.Nerve.cubeHomeomorph_vertex
/--
info: 'TopComb.Nerve.cubeHomeomorph_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.cubeHomeomorph_vertex

#check TopComb.Nerve.permChainEquiv
/--
info: 'TopComb.Nerve.permChainEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.permChainEquiv

#check TopComb.Nerve.card_isMaxChain_finset
/--
info: 'TopComb.Nerve.card_isMaxChain_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.card_isMaxChain_finset

#check TopComb.Nerve.support_subset_permChain_iff
/--
info: 'TopComb.Nerve.support_subset_permChain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.support_subset_permChain_iff

#check TopComb.Nerve.prodStdSimplexHomeomorph
/--
info: 'TopComb.Nerve.prodStdSimplexHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.prodStdSimplexHomeomorph

#check TopComb.Nerve.prodStdSimplexHomeomorph_vertex
/--
info: 'TopComb.Nerve.prodStdSimplexHomeomorph_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.prodStdSimplexHomeomorph_vertex
