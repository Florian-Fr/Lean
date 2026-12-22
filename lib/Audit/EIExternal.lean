module

import TopComb.Algebra.CategoryModules.EIExternalSequence

/-! External tensor products, tom Dieck I(11.30)–(11.32). -/

#check @TopComb.instIsEICategoryProd
/--
info: 'TopComb.instIsEICategoryProd' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instIsEICategoryProd

#check @TopComb.EIExternal.tensor
/--
info: 'TopComb.EIExternal.tensor' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensor

#check @TopComb.EIExternal.tensor_map_tmul
/--
info: 'TopComb.EIExternal.tensor_map_tmul' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensor_map_tmul

#check @TopComb.EIExternal.map
/--
info: 'TopComb.EIExternal.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.map

#check @TopComb.EIExternal.pointFactors
/--
info: 'TopComb.EIExternal.pointFactors' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pointFactors

#check @TopComb.EIExternal.pointTensor
/--
info: 'TopComb.EIExternal.pointTensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pointTensor

#check @TopComb.EIExternal.generators
/--
info: 'TopComb.EIExternal.generators' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.generators

#check @TopComb.EIExternal.singularPart_eq_span
/--
info: 'TopComb.EIExternal.singularPart_eq_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.singularPart_eq_span

#check @TopComb.EIExternal.singular_left
/--
info: 'TopComb.EIExternal.singular_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.singular_left

#check @TopComb.EIExternal.singular_right
/--
info: 'TopComb.EIExternal.singular_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.singular_right

#check @TopComb.EIExternal.Coeff
/--
info: 'TopComb.EIExternal.Coeff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.Coeff

#check @TopComb.EIExternal.extModule
/--
info: 'TopComb.EIExternal.extModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.extModule

#check @TopComb.EIExternal.act
/--
info: 'TopComb.EIExternal.act' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.act

#check @TopComb.EIExternal.gen
/--
info: 'TopComb.EIExternal.gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.gen

#check @TopComb.EIExternal.gen_act
/--
info: 'TopComb.EIExternal.gen_act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.gen_act

#check @TopComb.EIExternal.map_gen
/--
info: 'TopComb.EIExternal.map_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.map_gen

#check @TopComb.EIExternal.map_coeff_gen
/--
info: 'TopComb.EIExternal.map_coeff_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.map_coeff_gen

#check @TopComb.EIExternal.gen_ext
/--
info: 'TopComb.EIExternal.gen_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.gen_ext

#check @TopComb.EIExternal.genBalanced
/--
info: 'TopComb.EIExternal.genBalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.genBalanced

#check @TopComb.EIExternal.genDesc
/--
info: 'TopComb.EIExternal.genDesc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.genDesc

#check @TopComb.EIExternal.genDesc_gen
/--
info: 'TopComb.EIExternal.genDesc_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.genDesc_gen

#check @TopComb.EIExternal.tensor_gen_ext
/--
info: 'TopComb.EIExternal.tensor_gen_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensor_gen_ext

#check @TopComb.EIExternal.pairGen
/--
info: 'TopComb.EIExternal.pairGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pairGen

#check @TopComb.EIExternal.pairGen_left
/--
info: 'TopComb.EIExternal.pairGen_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pairGen_left

#check @TopComb.EIExternal.pairGen_right
/--
info: 'TopComb.EIExternal.pairGen_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pairGen_right

#check @TopComb.EIExternal.pairRight
/--
info: 'TopComb.EIExternal.pairRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pairRight

#check @TopComb.EIExternal.pairRight_gen
/--
info: 'TopComb.EIExternal.pairRight_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pairRight_gen

#check @TopComb.EIExternal.pairRight_balanced
/--
info: 'TopComb.EIExternal.pairRight_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pairRight_balanced

#check @TopComb.EIExternal.combine
/--
info: 'TopComb.EIExternal.combine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.combine

#check @TopComb.EIExternal.combine_gen
/--
info: 'TopComb.EIExternal.combine_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.combine_gen

#check @TopComb.EIExternal.separateAt
/--
info: 'TopComb.EIExternal.separateAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.separateAt

#check @TopComb.EIExternal.separateAt_balanced
/--
info: 'TopComb.EIExternal.separateAt_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.separateAt_balanced

#check @TopComb.EIExternal.separate
/--
info: 'TopComb.EIExternal.separate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.separate

#check @TopComb.EIExternal.separate_gen
/--
info: 'TopComb.EIExternal.separate_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.separate_gen

#check @TopComb.EIExternal.extensionEquiv
/--
info: 'TopComb.EIExternal.extensionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.extensionEquiv

#check @TopComb.EIExternal.extensionIso
/--
info: 'TopComb.EIExternal.extensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.extensionIso

#check @TopComb.EIExternal.extensionIso_hom_gen
/--
info: 'TopComb.EIExternal.extensionIso_hom_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.extensionIso_hom_gen

#check @TopComb.EIExternal.extensionIso_inv_gen
/--
info: 'TopComb.EIExternal.extensionIso_inv_gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.extensionIso_inv_gen

#check @TopComb.EIExternal.relations
/--
info: 'TopComb.EIExternal.relations' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.relations

#check @TopComb.EIExternal.range_relations
/--
info: 'TopComb.EIExternal.range_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.range_relations

#check @TopComb.EIExternal.quotientEquiv
/--
info: 'TopComb.EIExternal.quotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.quotientEquiv

#check @TopComb.EIExternal.quotientEquiv_mk
/--
info: 'TopComb.EIExternal.quotientEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.quotientEquiv_mk

#check @TopComb.EIExternal.exact_relations
/--
info: 'TopComb.EIExternal.exact_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.exact_relations

#check @TopComb.EIExternal.j
/--
info: 'TopComb.EIExternal.j' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.j

#check @TopComb.EIExternal.projection
/--
info: 'TopComb.EIExternal.projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.projection

#check @TopComb.EIExternal.exact_sequence
/--
info: 'TopComb.EIExternal.exact_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.exact_sequence

#check @TopComb.EIExternal.singularPart_eq_range
/--
info: 'TopComb.EIExternal.singularPart_eq_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.singularPart_eq_range

#check @TopComb.EIExternal.ker_projection
/--
info: 'TopComb.EIExternal.ker_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.ker_projection

#check @TopComb.EIExternal.splitEquiv
/--
info: 'TopComb.EIExternal.splitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.splitEquiv

#check @TopComb.EIExternal.splitEquiv_mk
/--
info: 'TopComb.EIExternal.splitEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.splitEquiv_mk

#check @TopComb.EIExternal.splittingIso
/--
info: 'TopComb.EIExternal.splittingIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.splittingIso

#check @TopComb.EIExternal.splittingIso_hom_mk
/--
info: 'TopComb.EIExternal.splittingIso_hom_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.splittingIso_hom_mk

#check @TopComb.EIExternal.tensorFunctor
/--
info: 'TopComb.EIExternal.tensorFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.tensorFunctor

#check @TopComb.EIExternal.pointTensorFunctor
/--
info: 'TopComb.EIExternal.pointTensorFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.pointTensorFunctor

#check @TopComb.EIExternal.extensionNatIso
/--
info: 'TopComb.EIExternal.extensionNatIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.extensionNatIso

#check @TopComb.EIExternal.splittingNatIso
/--
info: 'TopComb.EIExternal.splittingNatIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.splittingNatIso

#check @TopComb.EIExternal.sum
/--
info: 'TopComb.EIExternal.sum' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.sum

#check @TopComb.EIExternal.fromSum
/--
info: 'TopComb.EIExternal.fromSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.fromSum

#check @TopComb.EIExternal.singularModule
/--
info: 'TopComb.EIExternal.singularModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.singularModule

#check @TopComb.EIExternal.atPoint
/--
info: 'TopComb.EIExternal.atPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.atPoint

#check @TopComb.EIExternal.singularInclusion
/--
info: 'TopComb.EIExternal.singularInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.singularInclusion

#check @TopComb.EIExternal.relationModule
/--
info: 'TopComb.EIExternal.relationModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.relationModule

#check @TopComb.EIExternal.relationMap
/--
info: 'TopComb.EIExternal.relationMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.relationMap

#check @TopComb.EIExternal.projectionMap
/--
info: 'TopComb.EIExternal.projectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.projectionMap

#check @TopComb.EIExternal.relationMap_projectionMap
/--
info: 'TopComb.EIExternal.relationMap_projectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.relationMap_projectionMap

#check @TopComb.EIExternal.sequence
/--
info: 'TopComb.EIExternal.sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.sequence

#check @TopComb.EIExternal.sequence_exact
/--
info: 'TopComb.EIExternal.sequence_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EIExternal.sequence_exact
