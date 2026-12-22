module

import TopComb.TransformationGroups.Lashof

/-! Lashof–May–Segal isomorphism and the geometric image criterion, tom Dieck I (8.21). -/

#check @TopComb.Lashof.origin
/--
info: 'TopComb.Lashof.origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.origin

#check @TopComb.Lashof.contraction
/--
info: 'TopComb.Lashof.contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.contraction

#check @TopComb.Lashof.contractible
/--
info: 'TopComb.Lashof.contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.contractible

#check @TopComb.Lashof.Coordinates
/--
info: 'TopComb.Lashof.Coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.Coordinates

#check @TopComb.Lashof.exists_coordinates
/--
info: 'TopComb.Lashof.exists_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exists_coordinates

#check @TopComb.Lashof.exponential
/--
info: 'TopComb.Lashof.exponential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exponential

#check @TopComb.Lashof.exponential_zero
/--
info: 'TopComb.Lashof.exponential_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exponential_zero

#check @TopComb.Lashof.exponential_sub
/--
info: 'TopComb.Lashof.exponential_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exponential_sub

#check @TopComb.Lashof.exponential_add
/--
info: 'TopComb.Lashof.exponential_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exponential_add

#check @TopComb.Lashof.logarithm_unique
/--
info: 'TopComb.Lashof.logarithm_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.logarithm_unique

#check @TopComb.Lashof.exists_logarithm
/--
info: 'TopComb.Lashof.exists_logarithm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exists_logarithm

#check @TopComb.Lashof.average_trivialization
/--
info: 'TopComb.Lashof.average_trivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.average_trivialization

#check @TopComb.Lashof.average_cocycle
/--
info: 'TopComb.Lashof.average_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.average_cocycle

#check @TopComb.Lashof.orbitMap
/--
info: 'TopComb.Lashof.orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.orbitMap

#check @TopComb.Lashof.orbitMap_smul
/--
info: 'TopComb.Lashof.orbitMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.orbitMap_smul

#check @TopComb.Lashof.alpha_eq_iff
/--
info: 'TopComb.Lashof.alpha_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_eq_iff

#check @TopComb.Lashof.trivial_of_borel
/--
info: 'TopComb.Lashof.trivial_of_borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.trivial_of_borel

#check @TopComb.Lashof.alpha_injective
/--
info: 'TopComb.Lashof.alpha_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_injective

#check @TopComb.Lashof.ratio
/--
info: 'TopComb.Lashof.ratio' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.ratio

#check @TopComb.Lashof.ratio_mul
/--
info: 'TopComb.Lashof.ratio_mul' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.ratio_mul

#check @TopComb.Lashof.variation
/--
info: 'TopComb.Lashof.variation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.variation

#check @TopComb.Lashof.variation_mul
/--
info: 'TopComb.Lashof.variation_mul' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.variation_mul

#check @TopComb.Lashof.correct_ratio
/--
info: 'TopComb.Lashof.correct_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.correct_ratio

#check @TopComb.Lashof.InCharts
/--
info: 'TopComb.Lashof.InCharts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.InCharts

#check @TopComb.Lashof.InCharts.div
/--
info: 'TopComb.Lashof.InCharts.div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.InCharts.div

#check @TopComb.Lashof.InCharts.action
/--
info: 'TopComb.Lashof.InCharts.action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.InCharts.action

#check @TopComb.Lashof.InCharts.continuous_variation
/--
info: 'TopComb.Lashof.InCharts.continuous_variation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.InCharts.continuous_variation

#check @TopComb.Lashof.InCharts.descend
/--
info: 'TopComb.Lashof.InCharts.descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.InCharts.descend

#check @TopComb.Lashof.numerable_of_map
/--
info: 'TopComb.Lashof.numerable_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.numerable_of_map

#check @TopComb.Lashof.shiftAction
/--
info: 'TopComb.Lashof.shiftAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.shiftAction

#check @TopComb.Lashof.continuous_shiftAction
/--
info: 'TopComb.Lashof.continuous_shiftAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.continuous_shiftAction

#check @TopComb.Lashof.shiftQuotient
/--
info: 'TopComb.Lashof.shiftQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.shiftQuotient

#check @TopComb.Lashof.shiftBundle
/--
info: 'TopComb.Lashof.shiftBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.shiftBundle

#check @TopComb.Lashof.numerable_of_principal
/--
info: 'TopComb.Lashof.numerable_of_principal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.numerable_of_principal

#check @TopComb.Lashof.pullOrdinary_comp
/--
info: 'TopComb.Lashof.pullOrdinary_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.pullOrdinary_comp

#check @TopComb.Lashof.pullCoordinates
/--
info: 'TopComb.Lashof.pullCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.pullCoordinates

#check @TopComb.Lashof.pullOrdinary_classOf
/--
info: 'TopComb.Lashof.pullOrdinary_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.pullOrdinary_classOf

#check @TopComb.Lashof.underlying
/--
info: 'TopComb.Lashof.underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.underlying

#check @TopComb.Lashof.Underlying.ordinaryBundle
/--
info: 'TopComb.Lashof.Underlying.ordinaryBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.Underlying.ordinaryBundle

#check @TopComb.Lashof.Underlying.bundleClass_eq
/--
info: 'TopComb.Lashof.Underlying.bundleClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.Underlying.bundleClass_eq

#check @TopComb.Lashof.Underlying.principal
/--
info: 'TopComb.Lashof.Underlying.principal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.Underlying.principal

#check @TopComb.Lashof.inclusion
/--
info: 'TopComb.Lashof.inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.inclusion

#check @TopComb.Lashof.underlying_eq_pull
/--
info: 'TopComb.Lashof.underlying_eq_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.underlying_eq_pull

#check @TopComb.Lashof.numerable_iff_underlying
/--
info: 'TopComb.Lashof.numerable_iff_underlying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.numerable_iff_underlying

#check @TopComb.Lashof.numerable_iff_borel
/--
info: 'TopComb.Lashof.numerable_iff_borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.numerable_iff_borel

#check @TopComb.Lashof.pull_orbit_alpha
/--
info: 'TopComb.Lashof.pull_orbit_alpha' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.pull_orbit_alpha

#check @TopComb.Lashof.ConstantAlongJoin
/--
info: 'TopComb.Lashof.ConstantAlongJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.ConstantAlongJoin

#check @TopComb.Lashof.constantAlongJoin_alpha
/--
info: 'TopComb.Lashof.constantAlongJoin_alpha' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.constantAlongJoin_alpha

#check @TopComb.Lashof.constantAlongJoin_of_numerable
/--
info: 'TopComb.Lashof.constantAlongJoin_of_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.constantAlongJoin_of_numerable

#check @TopComb.Lashof.mem_image_iff
/--
info: 'TopComb.Lashof.mem_image_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.mem_image_iff

#check @TopComb.Lashof.unique_preimage
/--
info: 'TopComb.Lashof.unique_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.unique_preimage

#check @TopComb.Lashof.alphaNumerable_bijective
/--
info: 'TopComb.Lashof.alphaNumerable_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alphaNumerable_bijective

#check @TopComb.Lashof.bundleEquiv
/--
info: 'TopComb.Lashof.bundleEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.bundleEquiv

#check @TopComb.Lashof.bundleEquiv_apply
/--
info: 'TopComb.Lashof.bundleEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.bundleEquiv_apply

#check @TopComb.Lashof.alphaHomotopy_bijective
/--
info: 'TopComb.Lashof.alphaHomotopy_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alphaHomotopy_bijective

#check @TopComb.Lashof.homotopyEquiv
/--
info: 'TopComb.Lashof.homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.homotopyEquiv

#check @TopComb.Lashof.homotopyEquiv_apply
/--
info: 'TopComb.Lashof.homotopyEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.homotopyEquiv_apply

#check @TopComb.Lashof.ordinary_numerable
/--
info: 'TopComb.Lashof.ordinary_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.ordinary_numerable

#check @TopComb.Lashof.alpha_bijective
/--
info: 'TopComb.Lashof.alpha_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_bijective

#check @TopComb.Lashof.alpha_bijective_of_product
/--
info: 'TopComb.Lashof.alpha_bijective_of_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_bijective_of_product

#check @TopComb.Lashof.sigmaCompact_join
/--
info: 'TopComb.Lashof.sigmaCompact_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.sigmaCompact_join

#check @TopComb.Lashof.t2_join
/--
info: 'TopComb.Lashof.t2_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.t2_join

#check @TopComb.Lashof.regular_join
/--
info: 'TopComb.Lashof.regular_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.regular_join

#check @TopComb.Lashof.layers
/--
info: 'TopComb.Lashof.layers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.layers

#check @TopComb.Lashof.paracompact_prod
/--
info: 'TopComb.Lashof.paracompact_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.paracompact_prod

#check @TopComb.Lashof.t2_of_complex
/--
info: 'TopComb.Lashof.t2_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.t2_of_complex

#check @TopComb.Lashof.compact_cell
/--
info: 'TopComb.Lashof.compact_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.compact_cell

#check @TopComb.Lashof.extend_real
/--
info: 'TopComb.Lashof.extend_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.extend_real

#check @TopComb.Lashof.normal_of_complex
/--
info: 'TopComb.Lashof.normal_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.normal_of_complex

#check @TopComb.Lashof.paracompact_of_complex
/--
info: 'TopComb.Lashof.paracompact_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.paracompact_of_complex

#check @TopComb.Lashof.borel_t2
/--
info: 'TopComb.Lashof.borel_t2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.borel_t2

#check @TopComb.Lashof.borel_paracompact
/--
info: 'TopComb.Lashof.borel_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.borel_paracompact

#check @TopComb.Lashof.alpha_bijective_of_paracompact
/--
info: 'TopComb.Lashof.alpha_bijective_of_paracompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_bijective_of_paracompact

#check @TopComb.Lashof.allEquiv
/--
info: 'TopComb.Lashof.allEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.allEquiv

#check @TopComb.Lashof.allEquiv_apply
/--
info: 'TopComb.Lashof.allEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.allEquiv_apply

#check @TopComb.Lashof.alpha_bijective_of_complex
/--
info: 'TopComb.Lashof.alpha_bijective_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.alpha_bijective_of_complex

#check @TopComb.Lashof.inverse_natural
/--
info: 'TopComb.Lashof.inverse_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.inverse_natural

#check @TopComb.Lashof.all_numerable
/--
info: 'TopComb.Lashof.all_numerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.all_numerable

#check @TopComb.Lashof.iso_of_borel_iso
/--
info: 'TopComb.Lashof.iso_of_borel_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.iso_of_borel_iso

#check @TopComb.Lashof.exists_borel_iso
/--
info: 'TopComb.Lashof.exists_borel_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Lashof.exists_borel_iso
