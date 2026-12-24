module

import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairLocalization
import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairSpecialization
import TopComb.ClassifyingSpaces.FiniteSkeleta.PairDoubles
import TopComb.ClassifyingSpaces.FiniteSkeleta.RotationPairs

/-! Axiom audit for the relative Borel cohomology of pairs with an action of a cyclic group: the
bounds for orbit spaces of products with a circle, the localization theorem and the specialization
to the fixed points. -/

#check @TopComb.MappingTorus.pairOn

/-- info: 'TopComb.MappingTorus.pairOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.pairOn

#check @TopComb.MappingTorus.isZero_of_isEmpty

/-- info: 'TopComb.MappingTorus.isZero_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.isZero_of_isEmpty

#check @TopComb.MappingTorus.isZero_pair_union

/-- info: 'TopComb.MappingTorus.isZero_pair_union' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.isZero_pair_union

#check @TopComb.MappingTorus.isZero_of_pairOn_univ

/-- info: 'TopComb.MappingTorus.isZero_of_pairOn_univ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.isZero_of_pairOn_univ

#check @TopComb.MappingTorus.Presentation.stripHomeomorph

/-- info: 'TopComb.MappingTorus.Presentation.stripHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.stripHomeomorph

#check @TopComb.MappingTorus.Presentation.proj_stripHomeomorph

/-- info: 'TopComb.MappingTorus.Presentation.proj_stripHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.proj_stripHomeomorph

#check @TopComb.MappingTorus.Presentation.stripHomeomorph_mem

/-- info: 'TopComb.MappingTorus.Presentation.stripHomeomorph_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.stripHomeomorph_mem

#check @TopComb.MappingTorus.Presentation.stripPartHomeomorph

/-- info: 'TopComb.MappingTorus.Presentation.stripPartHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.stripPartHomeomorph

#check @TopComb.MappingTorus.Presentation.isZero_pair_strip

/-- info: 'TopComb.MappingTorus.Presentation.isZero_pair_strip' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.isZero_pair_strip

#check @TopComb.MappingTorus.Presentation.isZero_pair_succ

/-- info: 'TopComb.MappingTorus.Presentation.isZero_pair_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.isZero_pair_succ

#check @TopComb.orbitPart

/-- info: 'TopComb.orbitPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPart

#check @TopComb.mk_mem_orbitPart

/-- info: 'TopComb.mk_mem_orbitPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_orbitPart

#check @TopComb.RotationCircle.vanishing_orbit_pair

/-- info: 'TopComb.RotationCircle.vanishing_orbit_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCircle.vanishing_orbit_pair

#check @TopComb.vanishing_circle_orbit_pair

/-- info: 'TopComb.vanishing_circle_orbit_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishing_circle_orbit_pair

#check @TopComb.RelativeDouble.rangeSet

/-- info: 'TopComb.RelativeDouble.rangeSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.rangeSet

#check @TopComb.RelativeDouble.toRange

/-- info: 'TopComb.RelativeDouble.toRange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toRange

#check @TopComb.RelativeDouble.bijective_rel_toRange

/-- info: 'TopComb.RelativeDouble.bijective_rel_toRange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bijective_rel_toRange

#check @TopComb.RelativeDouble.retraction

/-- info: 'TopComb.RelativeDouble.retraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.retraction

#check @TopComb.RelativeDouble.section₀

/-- info: 'TopComb.RelativeDouble.section₀' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.section₀

#check @TopComb.RelativeDouble.section_comp_retraction

/-- info: 'TopComb.RelativeDouble.section_comp_retraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.section_comp_retraction

#check @TopComb.RelativeDouble.section_comp_homeomorph

/-- info: 'TopComb.RelativeDouble.section_comp_homeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.section_comp_homeomorph

#check @TopComb.RelativeDouble.toDegree

/-- info: 'TopComb.RelativeDouble.toDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDegree

#check @TopComb.RelativeDouble.injective_pull_homeomorph

/-- info: 'TopComb.RelativeDouble.injective_pull_homeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.injective_pull_homeomorph

#check @TopComb.RelativeDouble.injective_toDegree

/-- info: 'TopComb.RelativeDouble.injective_toDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.injective_toDegree

#check @TopComb.RelativeDouble.exact_toDegree

/-- info: 'TopComb.RelativeDouble.exact_toDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.exact_toDegree

#check @TopComb.RelativeDouble.toDegree_rel

/-- info: 'TopComb.RelativeDouble.toDegree_rel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDegree_rel

#check @TopComb.RelativeDouble.toDegree_cup

/-- info: 'TopComb.RelativeDouble.toDegree_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDegree_cup

#check @TopComb.RelativeDouble.toTotal

/-- info: 'TopComb.RelativeDouble.toTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toTotal

#check @TopComb.RelativeDouble.toTotal_of

/-- info: 'TopComb.RelativeDouble.toTotal_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toTotal_of

#check @TopComb.RelativeDouble.toTotal_apply

/-- info: 'TopComb.RelativeDouble.toTotal_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toTotal_apply

#check @TopComb.RelativeDouble.injective_toTotal

/-- info: 'TopComb.RelativeDouble.injective_toTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.injective_toTotal

#check @TopComb.RelativeDouble.exact_toTotal

/-- info: 'TopComb.RelativeDouble.exact_toTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.exact_toTotal

#check @TopComb.RelativeDouble.toTotal_smul

/-- info: 'TopComb.RelativeDouble.toTotal_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toTotal_smul

#check @TopComb.RelativeDouble.section_retraction

/-- info: 'TopComb.RelativeDouble.section_retraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.section_retraction

#check @TopComb.RelativeDouble.mem_range_toTotal

/-- info: 'TopComb.RelativeDouble.mem_range_toTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.mem_range_toTotal

#check @TopComb.RelativeDouble.fromTotal

/-- info: 'TopComb.RelativeDouble.fromTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromTotal

#check @TopComb.RelativeDouble.toTotal_fromTotal

/-- info: 'TopComb.RelativeDouble.toTotal_fromTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toTotal_fromTotal

#check @TopComb.RelativeDouble.fromTotal_toTotal

/-- info: 'TopComb.RelativeDouble.fromTotal_toTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromTotal_toTotal

#check @TopComb.RelativeDouble.fromTotal_mul

/-- info: 'TopComb.RelativeDouble.fromTotal_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromTotal_mul

#check @TopComb.RelativeDouble.mapsTo_rangeSet

/-- info: 'TopComb.RelativeDouble.mapsTo_rangeSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.mapsTo_rangeSet

#check @TopComb.RelativeDouble.toDegree_map

/-- info: 'TopComb.RelativeDouble.toDegree_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDegree_map

#check @TopComb.RelativeDouble.toTotal_map

/-- info: 'TopComb.RelativeDouble.toTotal_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toTotal_map

#check @TopComb.RelativeDouble.top

/-- info: 'TopComb.RelativeDouble.top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.top

#check @TopComb.RelativeDouble.pull_top_toDouble

/-- info: 'TopComb.RelativeDouble.pull_top_toDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.pull_top_toDouble

#check @TopComb.RelativeDouble.topSection

/-- info: 'TopComb.RelativeDouble.topSection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.topSection

#check @TopComb.RelativeDouble.top_toTotal

/-- info: 'TopComb.RelativeDouble.top_toTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.top_toTotal

#check @TopComb.RelativeDouble.continuousConstSMul_double

/-- info: 'TopComb.RelativeDouble.continuousConstSMul_double' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.continuousConstSMul_double

#check @TopComb.RelativeDouble.foldMap

/-- info: 'TopComb.RelativeDouble.foldMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.foldMap

#check @TopComb.RelativeDouble.bottomMap

/-- info: 'TopComb.RelativeDouble.bottomMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bottomMap

#check @TopComb.RelativeDouble.topMap

/-- info: 'TopComb.RelativeDouble.topMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.topMap

#check @TopComb.RelativeDouble.borelMk_mem_rangeSet

/-- info: 'TopComb.RelativeDouble.borelMk_mem_rangeSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.borelMk_mem_rangeSet

#check @TopComb.RelativeDouble.borelDouble

/-- info: 'TopComb.RelativeDouble.borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.borelDouble

#check @TopComb.RelativeDouble.isOpenQuotientMap_borelDouble

/-- info: 'TopComb.RelativeDouble.isOpenQuotientMap_borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.isOpenQuotientMap_borelDouble

#check @TopComb.RelativeDouble.borelDouble_eq_iff

/-- info: 'TopComb.RelativeDouble.borelDouble_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.borelDouble_eq_iff

#check @TopComb.RelativeDouble.doubleMk

/-- info: 'TopComb.RelativeDouble.doubleMk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.doubleMk

#check @TopComb.RelativeDouble.isQuotientMap_doubleMk

/-- info: 'TopComb.RelativeDouble.isQuotientMap_doubleMk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.isQuotientMap_doubleMk

#check @TopComb.RelativeDouble.factorsThrough_doubleMk

/-- info: 'TopComb.RelativeDouble.factorsThrough_doubleMk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.factorsThrough_doubleMk

#check @TopComb.RelativeDouble.factorsThrough_borelDouble

/-- info: 'TopComb.RelativeDouble.factorsThrough_borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.factorsThrough_borelDouble

#check @TopComb.RelativeDouble.fromBorelDouble

/-- info: 'TopComb.RelativeDouble.fromBorelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromBorelDouble

#check @TopComb.RelativeDouble.fromBorelDouble_mk

/-- info: 'TopComb.RelativeDouble.fromBorelDouble_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromBorelDouble_mk

#check @TopComb.RelativeDouble.toBorelDouble

/-- info: 'TopComb.RelativeDouble.toBorelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toBorelDouble

#check @TopComb.RelativeDouble.toBorelDouble_borelDouble

/-- info: 'TopComb.RelativeDouble.toBorelDouble_borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toBorelDouble_borelDouble

#check @TopComb.RelativeDouble.borelDoubleHomeomorph

/-- info: 'TopComb.RelativeDouble.borelDoubleHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.borelDoubleHomeomorph

#check @TopComb.RelativeDouble.borelDoubleHomeomorph_mk

/-- info: 'TopComb.RelativeDouble.borelDoubleHomeomorph_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.borelDoubleHomeomorph_mk

#check @TopComb.RelativeDouble.retraction_borelDouble

/-- info: 'TopComb.RelativeDouble.retraction_borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.retraction_borelDouble

#check @TopComb.RelativeDouble.section_borelDouble

/-- info: 'TopComb.RelativeDouble.section_borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.section_borelDouble

#check @TopComb.RelativeDouble.topSection_borelDouble

/-- info: 'TopComb.RelativeDouble.topSection_borelDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.topSection_borelDouble

#check @TopComb.RelativeDouble.subsetDoubleHomeomorph

/-- info: 'TopComb.RelativeDouble.subsetDoubleHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.subsetDoubleHomeomorph

#check @TopComb.RelativeDouble.retraction_subsetDouble

/-- info: 'TopComb.RelativeDouble.retraction_subsetDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.retraction_subsetDouble

#check @TopComb.RelativeDouble.section_subsetDouble

/-- info: 'TopComb.RelativeDouble.section_subsetDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.section_subsetDouble

#check @TopComb.RelativeDouble.topSection_subsetDouble

/-- info: 'TopComb.RelativeDouble.topSection_subsetDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.topSection_subsetDouble

#check @TopComb.EndLocalIso

/-- info: 'TopComb.EndLocalIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EndLocalIso

#check @TopComb.map_end_pow

/-- info: 'TopComb.map_end_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_end_pow

#check @TopComb.end_pow_pow

/-- info: 'TopComb.end_pow_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.end_pow_pow

#check @TopComb.end_pow_eq_zero

/-- info: 'TopComb.end_pow_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.end_pow_eq_zero

#check @TopComb.powerTorsion

/-- info: 'TopComb.powerTorsion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerTorsion

#check @TopComb.powerPreimage

/-- info: 'TopComb.powerPreimage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.powerPreimage

#check @TopComb.EndLocalIso.comp_bijective

/-- info: 'TopComb.EndLocalIso.comp_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EndLocalIso.comp_bijective

#check @TopComb.EndLocalIso.of_exact

/-- info: 'TopComb.EndLocalIso.of_exact' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EndLocalIso.of_exact

#check @TopComb.endLocalIso_map

/-- info: 'TopComb.endLocalIso_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.endLocalIso_map

#check @TopComb.CyclicPairs.absoluteAction

/-- info: 'TopComb.CyclicPairs.absoluteAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.absoluteAction

#check @TopComb.CyclicPairs.absoluteAction_pow

/-- info: 'TopComb.CyclicPairs.absoluteAction_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.absoluteAction_pow

#check @TopComb.CyclicPairs.borelPull

/-- info: 'TopComb.CyclicPairs.borelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelPull

#check @TopComb.CyclicPairs.borelPull_baseMap

/-- info: 'TopComb.CyclicPairs.borelPull_baseMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelPull_baseMap

#check @TopComb.CyclicPairs.borelPull_absoluteAction

/-- info: 'TopComb.CyclicPairs.borelPull_absoluteAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelPull_absoluteAction

#check @TopComb.CyclicPairs.borelPull_comp

/-- info: 'TopComb.CyclicPairs.borelPull_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelPull_comp

#check @TopComb.CyclicPairs.bijective_borelPull

/-- info: 'TopComb.CyclicPairs.bijective_borelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.bijective_borelPull

#check @TopComb.CyclicPairs.exists_eq_pow

/-- info: 'TopComb.CyclicPairs.exists_eq_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.exists_eq_pow

#check @TopComb.CyclicPairs.endLocalIso_of_isBorelLocalIso

/-- info: 'TopComb.CyclicPairs.endLocalIso_of_isBorelLocalIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.endLocalIso_of_isBorelLocalIso

#check @TopComb.CyclicPairs.BorelTotal

/-- info: 'TopComb.CyclicPairs.BorelTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.BorelTotal

#check @TopComb.CyclicPairs.projPair

/-- info: 'TopComb.CyclicPairs.projPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.projPair

#check @TopComb.CyclicPairs.pairBase

/-- info: 'TopComb.CyclicPairs.pairBase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairBase

#check @TopComb.CyclicPairs.classAction

/-- info: 'TopComb.CyclicPairs.classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.classAction

#check @TopComb.CyclicPairs.classAction_apply

/-- info: 'TopComb.CyclicPairs.classAction_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.classAction_apply

#check @TopComb.CyclicPairs.classAction_pow

/-- info: 'TopComb.CyclicPairs.classAction_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.classAction_pow

#check @TopComb.CyclicPairs.restrictMap

/-- info: 'TopComb.CyclicPairs.restrictMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.restrictMap

#check @TopComb.CyclicPairs.borelPairMap

/-- info: 'TopComb.CyclicPairs.borelPairMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelPairMap

#check @TopComb.CyclicPairs.pairPull

/-- info: 'TopComb.CyclicPairs.pairPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairPull

#check @TopComb.CyclicPairs.pairPull_classAction

/-- info: 'TopComb.CyclicPairs.pairPull_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairPull_classAction

#check @TopComb.CyclicPairs.forget_classAction

/-- info: 'TopComb.CyclicPairs.forget_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.forget_classAction

#check @TopComb.CyclicPairs.delta_classAction

/-- info: 'TopComb.CyclicPairs.delta_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.delta_classAction

#check @TopComb.CyclicPairs.fixedPart

/-- info: 'TopComb.CyclicPairs.fixedPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedPart

#check @TopComb.CyclicPairs.fixedPartMap

/-- info: 'TopComb.CyclicPairs.fixedPartMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedPartMap

#check @TopComb.CyclicPairs.fixedPartInv

/-- info: 'TopComb.CyclicPairs.fixedPartInv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedPartInv

#check @TopComb.CyclicPairs.complementMap

/-- info: 'TopComb.CyclicPairs.complementMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.complementMap

#check @TopComb.CyclicPairs.isFiniteSType_of_map

/-- info: 'TopComb.CyclicPairs.isFiniteSType_of_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.isFiniteSType_of_map

#check @TopComb.CyclicPairs.pairRestriction

/-- info: 'TopComb.CyclicPairs.pairRestriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairRestriction

#check @TopComb.CyclicPairs.endLocalIso_fixedPair

/-- info: 'TopComb.CyclicPairs.endLocalIso_fixedPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.endLocalIso_fixedPair

#check @TopComb.CyclicPairs.isBorelLocalIso_pair

/-- info: 'TopComb.CyclicPairs.isBorelLocalIso_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.isBorelLocalIso_pair

#check @TopComb.CyclicPairs.borelPull_fiberMap

/-- info: 'TopComb.CyclicPairs.borelPull_fiberMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelPull_fiberMap

#check @TopComb.CyclicPairs.evaluation_borelPull

/-- info: 'TopComb.CyclicPairs.evaluation_borelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.evaluation_borelPull

#check @TopComb.CyclicPairs.evaluation_fiberMap

/-- info: 'TopComb.CyclicPairs.evaluation_fiberMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.evaluation_fiberMap

#check @TopComb.CyclicPairs.mem_balancing_of_evaluation_eq_zero

/-- info: 'TopComb.CyclicPairs.mem_balancing_of_evaluation_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.mem_balancing_of_evaluation_eq_zero

#check @TopComb.CyclicPairs.evaluation_parity

/-- info: 'TopComb.CyclicPairs.evaluation_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.evaluation_parity

#check @TopComb.CyclicPairs.pairBalancing

/-- info: 'TopComb.CyclicPairs.pairBalancing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairBalancing

#check @TopComb.CyclicPairs.borelProduct

/-- info: 'TopComb.CyclicPairs.borelProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelProduct

#check @TopComb.CyclicPairs.sub_mem_pairBalancing

/-- info: 'TopComb.CyclicPairs.sub_mem_pairBalancing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.sub_mem_pairBalancing

#check @TopComb.CyclicPairs.pow_sub_mem_pairBalancing

/-- info: 'TopComb.CyclicPairs.pow_sub_mem_pairBalancing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pow_sub_mem_pairBalancing

#check @TopComb.CyclicPairs.classAction_mem_pairBalancing

/-- info: 'TopComb.CyclicPairs.classAction_mem_pairBalancing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.classAction_mem_pairBalancing

#check @TopComb.CyclicPairs.pow_classAction

/-- info: 'TopComb.CyclicPairs.pow_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pow_classAction

#check @TopComb.CyclicPairs.smul_double

/-- info: 'TopComb.CyclicPairs.smul_double' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.smul_double

#check @TopComb.CyclicPairs.smul_subset

/-- info: 'TopComb.CyclicPairs.smul_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.smul_subset

#check @TopComb.CyclicPairs.OrdinaryTotal

/-- info: 'TopComb.CyclicPairs.OrdinaryTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.OrdinaryTotal

#check @TopComb.CyclicPairs.ordinaryProduct

/-- info: 'TopComb.CyclicPairs.ordinaryProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.ordinaryProduct

#check @TopComb.CyclicPairs.borelDoubleMap

/-- info: 'TopComb.CyclicPairs.borelDoubleMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.borelDoubleMap

#check @TopComb.CyclicPairs.ordinaryDoubleMap

/-- info: 'TopComb.CyclicPairs.ordinaryDoubleMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.ordinaryDoubleMap

#check @TopComb.CyclicPairs.pairEvaluation

/-- info: 'TopComb.CyclicPairs.pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation

#check @TopComb.CyclicPairs.ordinaryDoubleMap_pairEvaluation

/-- info: 'TopComb.CyclicPairs.ordinaryDoubleMap_pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.ordinaryDoubleMap_pairEvaluation

#check @TopComb.CyclicPairs.pairEvaluation_borelProduct

/-- info: 'TopComb.CyclicPairs.pairEvaluation_borelProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_borelProduct

#check @TopComb.CyclicPairs.pairEvaluation_classAction

/-- info: 'TopComb.CyclicPairs.pairEvaluation_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_classAction

#check @TopComb.CyclicPairs.forget_pairEvaluation

/-- info: 'TopComb.CyclicPairs.forget_pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.forget_pairEvaluation

#check @TopComb.CyclicPairs.pairEvaluation_eq_zero_of_mem

/-- info: 'TopComb.CyclicPairs.pairEvaluation_eq_zero_of_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_eq_zero_of_mem

#check @TopComb.CyclicPairs.mem_pairBalancing_of_pairEvaluation

/-- info: 'TopComb.CyclicPairs.mem_pairBalancing_of_pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.mem_pairBalancing_of_pairEvaluation

#check @TopComb.CyclicPairs.pairToFiber

/-- info: 'TopComb.CyclicPairs.pairToFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairToFiber

#check @TopComb.CyclicPairs.pairEvaluation_pairToFiber

/-- info: 'TopComb.CyclicPairs.pairEvaluation_pairToFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_pairToFiber

#check @TopComb.CyclicPairs.surjective_pairEvaluation

/-- info: 'TopComb.CyclicPairs.surjective_pairEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.surjective_pairEvaluation

#check @TopComb.CyclicPairs.sign_smul_delta

/-- info: 'TopComb.CyclicPairs.sign_smul_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.sign_smul_delta

#check @TopComb.CyclicPairs.pairEvaluation_delta

/-- info: 'TopComb.CyclicPairs.pairEvaluation_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_delta

#check @TopComb.CyclicPairs.pairEvaluation_parity

/-- info: 'TopComb.CyclicPairs.pairEvaluation_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_parity

#check @TopComb.CyclicPairs.pairEvaluation_pairPull

/-- info: 'TopComb.CyclicPairs.pairEvaluation_pairPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_pairPull

#check @TopComb.CyclicPairs.fixedTopPair

/-- info: 'TopComb.CyclicPairs.fixedTopPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedTopPair

#check @TopComb.CyclicPairs.FixedTotal

/-- info: 'TopComb.CyclicPairs.FixedTotal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.FixedTotal

#check @TopComb.CyclicPairs.pairSpecialization

/-- info: 'TopComb.CyclicPairs.pairSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization

#check @TopComb.CyclicPairs.pairSpecialization_apply

/-- info: 'TopComb.CyclicPairs.pairSpecialization_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_apply

#check @TopComb.CyclicPairs.pairRestriction_borelProduct

/-- info: 'TopComb.CyclicPairs.pairRestriction_borelProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairRestriction_borelProduct

#check @TopComb.CyclicPairs.pairRestriction_classAction

/-- info: 'TopComb.CyclicPairs.pairRestriction_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairRestriction_classAction

#check @TopComb.CyclicPairs.pairSpecialization_borelProduct

/-- info: 'TopComb.CyclicPairs.pairSpecialization_borelProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_borelProduct

#check @TopComb.CyclicPairs.pairSpecialization_classAction

/-- info: 'TopComb.CyclicPairs.pairSpecialization_classAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_classAction

#check @TopComb.CyclicPairs.forget_pairSpecialization

/-- info: 'TopComb.CyclicPairs.forget_pairSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.forget_pairSpecialization

#check @TopComb.CyclicPairs.pairSpecialization_relative_product

/-- info: 'TopComb.CyclicPairs.pairSpecialization_relative_product' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_relative_product

#check @TopComb.CyclicPairs.pairSpecialization_delta

/-- info: 'TopComb.CyclicPairs.pairSpecialization_delta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_delta

#check @TopComb.CyclicPairs.pairSpecialization_parity

/-- info: 'TopComb.CyclicPairs.pairSpecialization_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_parity

#check @TopComb.CyclicPairs.fixedMap

/-- info: 'TopComb.CyclicPairs.fixedMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedMap

#check @TopComb.CyclicPairs.pairSpecialization_natural

/-- info: 'TopComb.CyclicPairs.pairSpecialization_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_natural

#check @TopComb.CyclicPairs.pairSpecialization_eq_zero_of_mem

/-- info: 'TopComb.CyclicPairs.pairSpecialization_eq_zero_of_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_eq_zero_of_mem

#check @TopComb.CyclicPairs.surjective_pairSpecialization

/-- info: 'TopComb.CyclicPairs.surjective_pairSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.surjective_pairSpecialization

#check @TopComb.CyclicPairs.exists_pairBalancing_lift

/-- info: 'TopComb.CyclicPairs.exists_pairBalancing_lift' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.exists_pairBalancing_lift

#check @TopComb.CyclicPairs.pairSpecialization_eq_zero_iff

/-- info: 'TopComb.CyclicPairs.pairSpecialization_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_eq_zero_iff

#check @TopComb.CyclicPairs.fixedPairEquiv

/-- info: 'TopComb.CyclicPairs.fixedPairEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedPairEquiv

#check @TopComb.CyclicPairs.fixedPairEquiv_mk

/-- info: 'TopComb.CyclicPairs.fixedPairEquiv_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedPairEquiv_mk
