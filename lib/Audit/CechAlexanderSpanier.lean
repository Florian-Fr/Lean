module

import TopComb.Cech.AlexanderSpanierLink
import TopComb.Cech.AlexanderSpanierDouble
import TopComb.Cech.AlexanderSpanierLinked
import TopComb.Cech.AlexanderSpanierComparison
import TopComb.CechBorel.TrivialGroupConnecting
import TopComb.Cech.AlexanderSpanierConnecting
import TopComb.Cech.AlexanderSpanierPairs
import TopComb.Cech.EmbeddingConnecting

/-! # Axiom audit of the library: Čech and Alexander–Spanier cohomology

Prints the statements of the modules `TopComb.Cech.AlexanderSpanier*`,
`TopComb.CechBorel.TrivialGroupConnecting` and `TopComb.Cech.EmbeddingConnecting` and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on
no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechAlexanderSpanier.lean`. -/

#check TopComb.Cech.AugmentedDouble
/-- info: 'TopComb.Cech.AugmentedDouble' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble

#check TopComb.Cech.AugmentedDouble.Link
/-- info: 'TopComb.Cech.AugmentedDouble.Link' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link

#check TopComb.Cech.AugmentedDouble.Link.add_eq
/-- info: 'TopComb.Cech.AugmentedDouble.Link.add_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.add_eq

#check TopComb.Cech.AugmentedDouble.link_zero_iff
/-- info: 'TopComb.Cech.AugmentedDouble.link_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.link_zero_iff

#check TopComb.Cech.AugmentedDouble.Link.exists_step
/-- info: 'TopComb.Cech.AugmentedDouble.Link.exists_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.exists_step

#check TopComb.Cech.AugmentedDouble.Link.add
/-- info: 'TopComb.Cech.AugmentedDouble.Link.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.add

#check TopComb.Cech.AugmentedDouble.Link.smul
/-- info: 'TopComb.Cech.AugmentedDouble.Link.smul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.smul

#check TopComb.Cech.AugmentedDouble.Link.neg
/-- info: 'TopComb.Cech.AugmentedDouble.Link.neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.neg

#check TopComb.Cech.AugmentedDouble.Link.zsmul
/-- info: 'TopComb.Cech.AugmentedDouble.Link.zsmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.zsmul

#check TopComb.Cech.AugmentedDouble.Link.map
/-- info: 'TopComb.Cech.AugmentedDouble.Link.map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.map

#check TopComb.Cech.AugmentedDouble.exists_link_of_closed
/-- info: 'TopComb.Cech.AugmentedDouble.exists_link_of_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_link_of_closed

#check TopComb.Cech.AugmentedDouble.exists_link_left
/-- info: 'TopComb.Cech.AugmentedDouble.exists_link_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_link_left

#check TopComb.Cech.AugmentedDouble.Link.exists_η
/-- info: 'TopComb.Cech.AugmentedDouble.Link.exists_η' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.exists_η

#check TopComb.Cech.AugmentedDouble.exists_link_right
/-- info: 'TopComb.Cech.AugmentedDouble.exists_link_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_link_right

#check TopComb.Cech.AugmentedDouble.exists_eq_δA_of_link
/-- info: 'TopComb.Cech.AugmentedDouble.exists_eq_δA_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_eq_δA_of_link

#check TopComb.Cech.AugmentedDouble.exists_eq_left_of_link
/-- info: 'TopComb.Cech.AugmentedDouble.exists_eq_left_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_eq_left_of_link

#check TopComb.Cech.AugmentedDouble.exists_eq_D_of_link
/-- info: 'TopComb.Cech.AugmentedDouble.exists_eq_D_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_eq_D_of_link

#check TopComb.Cech.AugmentedDouble.exists_eq_right_of_link
/-- info: 'TopComb.Cech.AugmentedDouble.exists_eq_right_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.exists_eq_right_of_link

#check TopComb.Cech.AugmentedDouble.eq_zero_iff_of_link_zero
/-- info: 'TopComb.Cech.AugmentedDouble.eq_zero_iff_of_link_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.eq_zero_iff_of_link_zero

#check TopComb.Cech.AugmentedDouble.Link.connecting
/-- info: 'TopComb.Cech.AugmentedDouble.Link.connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.AugmentedDouble.Link.connecting

#check TopComb.Cech.Dowker.Related
/-- info: 'TopComb.Cech.Dowker.Related' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related

#check TopComb.Cech.Dowker.Related.comp_left
/-- info: 'TopComb.Cech.Dowker.Related.comp_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.comp_left

#check TopComb.Cech.Dowker.Related.comp_right
/-- info: 'TopComb.Cech.Dowker.Related.comp_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.comp_right

#check TopComb.Cech.Dowker.Related.cons_left
/-- info: 'TopComb.Cech.Dowker.Related.cons_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.cons_left

#check TopComb.Cech.Dowker.Related.cons_right
/-- info: 'TopComb.Cech.Dowker.Related.cons_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.cons_right

#check TopComb.Cech.Dowker.Small
/-- info: 'TopComb.Cech.Dowker.Small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Small

#check TopComb.Cech.Dowker.Small.comp
/-- info: 'TopComb.Cech.Dowker.Small.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Small.comp

#check TopComb.Cech.Dowker.Related.small
/-- info: 'TopComb.Cech.Dowker.Related.small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.small

#check TopComb.Cech.Dowker.pairCochains
/-- info: 'TopComb.Cech.Dowker.pairCochains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairCochains

#check TopComb.Cech.Dowker.smallCochains
/-- info: 'TopComb.Cech.Dowker.smallCochains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallCochains

#check TopComb.Cech.Dowker.pairCochains_ext
/-- info: 'TopComb.Cech.Dowker.pairCochains_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairCochains_ext

#check TopComb.Cech.Dowker.smallCochains_ext
/-- info: 'TopComb.Cech.Dowker.smallCochains_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallCochains_ext

#check TopComb.Cech.Dowker.cutPair
/-- info: 'TopComb.Cech.Dowker.cutPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutPair

#check TopComb.Cech.Dowker.cutPair_apply
/-- info: 'TopComb.Cech.Dowker.cutPair_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutPair_apply

#check TopComb.Cech.Dowker.cutSmall
/-- info: 'TopComb.Cech.Dowker.cutSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutSmall

#check TopComb.Cech.Dowker.cutSmall_apply
/-- info: 'TopComb.Cech.Dowker.cutSmall_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutSmall_apply

#check TopComb.Cech.Dowker.cutPair_add
/-- info: 'TopComb.Cech.Dowker.cutPair_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutPair_add

#check TopComb.Cech.Dowker.cutPair_smul
/-- info: 'TopComb.Cech.Dowker.cutPair_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutPair_smul

#check TopComb.Cech.Dowker.cutSmall_add
/-- info: 'TopComb.Cech.Dowker.cutSmall_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutSmall_add

#check TopComb.Cech.Dowker.cutSmall_smul
/-- info: 'TopComb.Cech.Dowker.cutSmall_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cutSmall_smul

#check TopComb.Cech.Dowker.coboundary_eq_zero_of_forall
/-- info: 'TopComb.Cech.Dowker.coboundary_eq_zero_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.coboundary_eq_zero_of_forall

#check TopComb.Cech.Dowker.pairLeft
/-- info: 'TopComb.Cech.Dowker.pairLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairLeft

#check TopComb.Cech.Dowker.pairRight
/-- info: 'TopComb.Cech.Dowker.pairRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairRight

#check TopComb.Cech.Dowker.smallCoboundary
/-- info: 'TopComb.Cech.Dowker.smallCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallCoboundary

#check TopComb.Cech.Dowker.pairOfSmall
/-- info: 'TopComb.Cech.Dowker.pairOfSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairOfSmall

#check TopComb.Cech.Dowker.pairLeft_apply
/-- info: 'TopComb.Cech.Dowker.pairLeft_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairLeft_apply

#check TopComb.Cech.Dowker.pairRight_apply
/-- info: 'TopComb.Cech.Dowker.pairRight_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairRight_apply

#check TopComb.Cech.Dowker.smallCoboundary_apply
/-- info: 'TopComb.Cech.Dowker.smallCoboundary_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallCoboundary_apply

#check TopComb.Cech.Dowker.pairOfSmall_apply
/-- info: 'TopComb.Cech.Dowker.pairOfSmall_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairOfSmall_apply

#check TopComb.Cech.Dowker.coboundary_comm
/-- info: 'TopComb.Cech.Dowker.coboundary_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.coboundary_comm

#check TopComb.Cech.Dowker.pairLeft_pairLeft
/-- info: 'TopComb.Cech.Dowker.pairLeft_pairLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairLeft_pairLeft

#check TopComb.Cech.Dowker.pairRight_pairRight
/-- info: 'TopComb.Cech.Dowker.pairRight_pairRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairRight_pairRight

#check TopComb.Cech.Dowker.pairLeft_pairRight
/-- info: 'TopComb.Cech.Dowker.pairLeft_pairRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairLeft_pairRight

#check TopComb.Cech.Dowker.pairRight_pairOfSmall
/-- info: 'TopComb.Cech.Dowker.pairRight_pairOfSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairRight_pairOfSmall

#check TopComb.Cech.Dowker.pairLeft_pairOfSmall
/-- info: 'TopComb.Cech.Dowker.pairLeft_pairOfSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairLeft_pairOfSmall

#check TopComb.Cech.Dowker.pairOfSmall_injective
/-- info: 'TopComb.Cech.Dowker.pairOfSmall_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairOfSmall_injective

#check TopComb.Cech.Dowker.exists_pairLeft_eq
/-- info: 'TopComb.Cech.Dowker.exists_pairLeft_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.exists_pairLeft_eq

#check TopComb.Cech.Dowker.exists_pairOfSmall_eq
/-- info: 'TopComb.Cech.Dowker.exists_pairOfSmall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.exists_pairOfSmall_eq

#check TopComb.Cech.Dowker.insertPoint
/-- info: 'TopComb.Cech.Dowker.insertPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.insertPoint

#check TopComb.Cech.Dowker.insertPoint_spec
/-- info: 'TopComb.Cech.Dowker.insertPoint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.insertPoint_spec

#check TopComb.Cech.Dowker.insertPoint_mem
/-- info: 'TopComb.Cech.Dowker.insertPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.insertPoint_mem

#check TopComb.Cech.Dowker.Related.exists_point
/-- info: 'TopComb.Cech.Dowker.Related.exists_point' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.exists_point

#check TopComb.Cech.Dowker.exists_pairRight_eq
/-- info: 'TopComb.Cech.Dowker.exists_pairRight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.exists_pairRight_eq

#check TopComb.Cech.Dowker.IsDowkerPair
/-- info: 'TopComb.Cech.Dowker.IsDowkerPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.IsDowkerPair

#check TopComb.Cech.Dowker.IsDowkerPair.spans
/-- info: 'TopComb.Cech.Dowker.IsDowkerPair.spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.IsDowkerPair.spans

#check TopComb.Cech.Dowker.value_coboundary
/-- info: 'TopComb.Cech.Dowker.value_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.value_coboundary

#check TopComb.Cech.Dowker.cochains_ext
/-- info: 'TopComb.Cech.Dowker.cochains_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.cochains_ext

#check TopComb.Cech.Dowker.pairOfTuple
/-- info: 'TopComb.Cech.Dowker.pairOfTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairOfTuple

#check TopComb.Cech.Dowker.pairOfTuple_apply
/-- info: 'TopComb.Cech.Dowker.pairOfTuple_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairOfTuple_apply

#check TopComb.Cech.Dowker.pairLeft_pairOfTuple
/-- info: 'TopComb.Cech.Dowker.pairLeft_pairOfTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairLeft_pairOfTuple

#check TopComb.Cech.Dowker.pairRight_pairOfTuple
/-- info: 'TopComb.Cech.Dowker.pairRight_pairOfTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairRight_pairOfTuple

#check TopComb.Cech.Dowker.pairOfTuple_injective
/-- info: 'TopComb.Cech.Dowker.pairOfTuple_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairOfTuple_injective

#check TopComb.Cech.Dowker.exists_pairOfTuple_eq
/-- info: 'TopComb.Cech.Dowker.exists_pairOfTuple_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.exists_pairOfTuple_eq

#check TopComb.Cech.Dowker.double
/-- info: 'TopComb.Cech.Dowker.double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.double

#check TopComb.Cech.Dowker.linkSign
/-- info: 'TopComb.Cech.Dowker.linkSign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.linkSign

#check TopComb.Cech.Dowker.linkSign_mul_self
/-- info: 'TopComb.Cech.Dowker.linkSign_mul_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.linkSign_mul_self

#check TopComb.Cech.Dowker.linkSign_smul_smul
/-- info: 'TopComb.Cech.Dowker.linkSign_smul_smul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.linkSign_smul_smul

#check TopComb.Cech.Dowker.Related.map
/-- info: 'TopComb.Cech.Dowker.Related.map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Related.map

#check TopComb.Cech.Dowker.Small.map
/-- info: 'TopComb.Cech.Dowker.Small.map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Small.map

#check TopComb.Cech.Dowker.pairComap
/-- info: 'TopComb.Cech.Dowker.pairComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairComap

#check TopComb.Cech.Dowker.smallComap
/-- info: 'TopComb.Cech.Dowker.smallComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallComap

#check TopComb.Cech.Dowker.pairComap_apply
/-- info: 'TopComb.Cech.Dowker.pairComap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairComap_apply

#check TopComb.Cech.Dowker.smallComap_apply
/-- info: 'TopComb.Cech.Dowker.smallComap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallComap_apply

#check TopComb.Cech.Dowker.pairComap_pairOfSmall
/-- info: 'TopComb.Cech.Dowker.pairComap_pairOfSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairComap_pairOfSmall

#check TopComb.Cech.Dowker.pairComap_pairLeft
/-- info: 'TopComb.Cech.Dowker.pairComap_pairLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairComap_pairLeft

#check TopComb.Cech.Dowker.pairComap_pairRight
/-- info: 'TopComb.Cech.Dowker.pairComap_pairRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairComap_pairRight

#check TopComb.Cech.Dowker.pairComapHom
/-- info: 'TopComb.Cech.Dowker.pairComapHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.pairComapHom

#check TopComb.Cech.Dowker.smallComapHom
/-- info: 'TopComb.Cech.Dowker.smallComapHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallComapHom

#check TopComb.Cech.Dowker.VanishesOn
/-- info: 'TopComb.Cech.Dowker.VanishesOn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.VanishesOn

#check TopComb.Cech.Dowker.IsCocycleOn
/-- info: 'TopComb.Cech.Dowker.IsCocycleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.IsCocycleOn

#check TopComb.Cech.Dowker.Linked
/-- info: 'TopComb.Cech.Dowker.Linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked

#check TopComb.Cech.Dowker.Linked.vanishesOn
/-- info: 'TopComb.Cech.Dowker.Linked.vanishesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.vanishesOn

#check TopComb.Cech.Dowker.Linked.add
/-- info: 'TopComb.Cech.Dowker.Linked.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.add

#check TopComb.Cech.Dowker.Linked.smul
/-- info: 'TopComb.Cech.Dowker.Linked.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.smul

#check TopComb.Cech.Dowker.Linked.congr
/-- info: 'TopComb.Cech.Dowker.Linked.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.congr

#check TopComb.Cech.Dowker.Linked.comap
/-- info: 'TopComb.Cech.Dowker.Linked.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.comap

#check TopComb.Cech.Dowker.smallCoboundary_cutSmall
/-- info: 'TopComb.Cech.Dowker.smallCoboundary_cutSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.smallCoboundary_cutSmall

#check TopComb.Cech.Dowker.exists_linked_left
/-- info: 'TopComb.Cech.Dowker.exists_linked_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.exists_linked_left

#check TopComb.Cech.Dowker.exists_linked_right
/-- info: 'TopComb.Cech.Dowker.exists_linked_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.exists_linked_right

#check TopComb.Cech.Dowker.Linked.eq_zero_left
/-- info: 'TopComb.Cech.Dowker.Linked.eq_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.eq_zero_left

#check TopComb.Cech.Dowker.Linked.eq_zero_right
/-- info: 'TopComb.Cech.Dowker.Linked.eq_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.eq_zero_right

#check TopComb.Cech.Dowker.Linked.exists_eq_coboundary
/-- info: 'TopComb.Cech.Dowker.Linked.exists_eq_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.exists_eq_coboundary

#check TopComb.Cech.Dowker.Linked.exists_coboundary_eq
/-- info: 'TopComb.Cech.Dowker.Linked.exists_coboundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.exists_coboundary_eq

#check TopComb.Cech.Dowker.Linked.connecting
/-- info: 'TopComb.Cech.Dowker.Linked.connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Dowker.Linked.connecting

#check TopComb.Cech.memRel
/-- info: 'TopComb.Cech.memRel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.memRel

#check TopComb.Cech.isDowkerPair_borelNerve
/-- info: 'TopComb.Cech.isDowkerPair_borelNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isDowkerPair_borelNerve

#check TopComb.Cech.small_memRel
/-- info: 'TopComb.Cech.small_memRel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.small_memRel

#check TopComb.Cech.exists_covering
/-- info: 'TopComb.Cech.exists_covering' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_covering

#check TopComb.Cech.eventually_of_small
/-- info: 'TopComb.Cech.eventually_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_of_small

#check TopComb.Cech.exists_covering_of_eventually
/-- info: 'TopComb.Cech.exists_covering_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_covering_of_eventually

#check TopComb.Cech.exists_covering_of_vanishesNear
/-- info: 'TopComb.Cech.exists_covering_of_vanishesNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_covering_of_vanishesNear

#check TopComb.Cech.forall_small_of_refines
/-- info: 'TopComb.Cech.forall_small_of_refines' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.forall_small_of_refines

#check TopComb.Cech.tupleCech
/-- info: 'TopComb.Cech.tupleCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleCech

#check TopComb.Cech.nerveClass
/-- info: 'TopComb.Cech.nerveClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveClass

#check TopComb.Cech.Represents
/-- info: 'TopComb.Cech.Represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents

#check TopComb.Cech.pullCocycle
/-- info: 'TopComb.Cech.pullCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pullCocycle

#check TopComb.Cech.linked_pullCocycle
/-- info: 'TopComb.Cech.linked_pullCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.linked_pullCocycle

#check TopComb.Cech.isCocycleOn_pull
/-- info: 'TopComb.Cech.isCocycleOn_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCocycleOn_pull

#check TopComb.Cech.nerveClass_pullCocycle
/-- info: 'TopComb.Cech.nerveClass_pullCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveClass_pullCocycle

#check TopComb.Cech.nerveClass_pullCocycle_along
/-- info: 'TopComb.Cech.nerveClass_pullCocycle_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveClass_pullCocycle_along

#check TopComb.Cech.exists_projection_of_refines
/-- info: 'TopComb.Cech.exists_projection_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_projection_of_refines

#check TopComb.Cech.Represents.comap
/-- info: 'TopComb.Cech.Represents.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.comap

#check TopComb.Cech.Represents.exists_refines
/-- info: 'TopComb.Cech.Represents.exists_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.exists_refines

#check TopComb.Cech.Represents.add
/-- info: 'TopComb.Cech.Represents.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.add

#check TopComb.Cech.Represents.smul
/-- info: 'TopComb.Cech.Represents.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.smul

#check TopComb.Cech.exists_represents
/-- info: 'TopComb.Cech.exists_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_represents

#check TopComb.Cech.exists_represents_of_isCocycleOn
/-- info: 'TopComb.Cech.exists_represents_of_isCocycleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_represents_of_isCocycleOn

#check TopComb.Cech.Represents.exists_eq_coboundary
/-- info: 'TopComb.Cech.Represents.exists_eq_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.exists_eq_coboundary

#check TopComb.Cech.Represents.eq_zero
/-- info: 'TopComb.Cech.Represents.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.eq_zero

#check TopComb.Cech.subspaceIncl
/-- info: 'TopComb.Cech.subspaceIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subspaceIncl

#check TopComb.Cech.PairAlexanderSpanier
/-- info: 'TopComb.Cech.PairAlexanderSpanier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.PairAlexanderSpanier

#check TopComb.Cech.comparisonGraph
/-- info: 'TopComb.Cech.comparisonGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.comparisonGraph

#check TopComb.Cech.Represents.isCocycle
/-- info: 'TopComb.Cech.Represents.isCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.isCocycle

#check TopComb.Cech.exists_represents_of_isCocycle
/-- info: 'TopComb.Cech.exists_represents_of_isCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_represents_of_isCocycle

#check TopComb.Cech.Represents.eq_zero_of_isRelCoboundary
/-- info: 'TopComb.Cech.Represents.eq_zero_of_isRelCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.eq_zero_of_isRelCoboundary

#check TopComb.Cech.Represents.isRelCoboundary
/-- info: 'TopComb.Cech.Represents.isRelCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.isRelCoboundary

#check TopComb.Cech.bijective_fst_comparisonGraph
/-- info: 'TopComb.Cech.bijective_fst_comparisonGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_fst_comparisonGraph

#check TopComb.Cech.bijective_snd_comparisonGraph
/-- info: 'TopComb.Cech.bijective_snd_comparisonGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_snd_comparisonGraph

#check TopComb.Cech.relEquivTupleCech
/-- info: 'TopComb.Cech.relEquivTupleCech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivTupleCech

#check TopComb.Cech.relEquivTupleCech_relCls
/-- info: 'TopComb.Cech.relEquivTupleCech_relCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivTupleCech_relCls

#check TopComb.Cech.vanishesNear_pull
/-- info: 'TopComb.Cech.vanishesNear_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vanishesNear_pull

#check TopComb.Cech.pairAlexanderSpanierMap
/-- info: 'TopComb.Cech.pairAlexanderSpanierMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairAlexanderSpanierMap

#check TopComb.Cech.pairAlexanderSpanierMap_relCls
/-- info: 'TopComb.Cech.pairAlexanderSpanierMap_relCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairAlexanderSpanierMap_relCls

#check TopComb.Cech.vanishesNear_empty
/-- info: 'TopComb.Cech.vanishesNear_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vanishesNear_empty

#check TopComb.Cech.isRelCoboundary_empty_iff
/-- info: 'TopComb.Cech.isRelCoboundary_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRelCoboundary_empty_iff

#check TopComb.Cech.emptyPairEquiv
/-- info: 'TopComb.Cech.emptyPairEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.emptyPairEquiv

#check TopComb.Cech.emptyPairEquiv_relCls
/-- info: 'TopComb.Cech.emptyPairEquiv_relCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.emptyPairEquiv_relCls

#check TopComb.Cech.emptyPairEquiv_pairAlexanderSpanierMap
/-- info: 'TopComb.Cech.emptyPairEquiv_pairAlexanderSpanierMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.emptyPairEquiv_pairAlexanderSpanierMap

#check TopComb.Cech.relEquivAlexanderSpanier
/-- info: 'TopComb.Cech.relEquivAlexanderSpanier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivAlexanderSpanier

#check TopComb.Cech.equivAlexanderSpanier
/-- info: 'TopComb.Cech.equivAlexanderSpanier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.equivAlexanderSpanier

#check TopComb.Cech.relEquivAlexanderSpanier_trivialGroupIso
/-- info: 'TopComb.Cech.relEquivAlexanderSpanier_trivialGroupIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivAlexanderSpanier_trivialGroupIso

#check TopComb.Cech.Represents.relEquivAlexanderSpanier
/-- info: 'TopComb.Cech.Represents.relEquivAlexanderSpanier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.relEquivAlexanderSpanier

#check TopComb.Cech.relEquivAlexanderSpanier_naturality
/-- info: 'TopComb.Cech.relEquivAlexanderSpanier_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivAlexanderSpanier_naturality

#check TopComb.Cech.equivAlexanderSpanier_naturality
/-- info: 'TopComb.Cech.equivAlexanderSpanier_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.equivAlexanderSpanier_naturality

#check TopComb.CechBorel.homOfShortExact
/-- info: 'TopComb.CechBorel.homOfShortExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.homOfShortExact

#check TopComb.CechBorel.eq_of_epi_of_squares
/-- info: 'TopComb.CechBorel.eq_of_epi_of_squares' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eq_of_epi_of_squares

#check TopComb.CechBorel.orderedTripleSequence
/-- info: 'TopComb.CechBorel.orderedTripleSequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedTripleSequence

#check TopComb.CechBorel.orderedToTuple_comm
/-- info: 'TopComb.CechBorel.orderedToTuple_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orderedToTuple_comm

#check TopComb.CechBorel.tripleCompare
/-- info: 'TopComb.CechBorel.tripleCompare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleCompare

#check TopComb.CechBorel.smul_subset_of_subsingleton
/-- info: 'TopComb.CechBorel.smul_subset_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.smul_subset_of_subsingleton

#check TopComb.CechBorel.nerveCompare
/-- info: 'TopComb.CechBorel.nerveCompare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveCompare

#check TopComb.CechBorel.nerveInComparison
/-- info: 'TopComb.CechBorel.nerveInComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveInComparison

#check TopComb.CechBorel.nerveInComparison_connecting
/-- info: 'TopComb.CechBorel.nerveInComparison_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveInComparison_connecting

#check TopComb.CechBorel.tripleInclusion_nerveInComparison
/-- info: 'TopComb.CechBorel.tripleInclusion_nerveInComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.tripleInclusion_nerveInComparison

#check TopComb.CechBorel.nerveInComparison_naturality
/-- info: 'TopComb.CechBorel.nerveInComparison_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nerveInComparison_naturality

#check TopComb.CechBorel.inDiagramComparison
/-- info: 'TopComb.CechBorel.inDiagramComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.inDiagramComparison

#check TopComb.CechBorel.inComparison
/-- info: 'TopComb.CechBorel.inComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.inComparison

#check TopComb.CechBorel.toCohomologyIn_inComparison
/-- info: 'TopComb.CechBorel.toCohomologyIn_inComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomologyIn_inComparison

#check TopComb.CechBorel.toCohomology_subsingletonIso_inv
/-- info: 'TopComb.CechBorel.toCohomology_subsingletonIso_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.toCohomology_subsingletonIso_inv

#check TopComb.CechBorel.inComparison_connecting
/-- info: 'TopComb.CechBorel.inComparison_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.inComparison_connecting

#check TopComb.CechBorel.cohomologyToIn_inComparison
/-- info: 'TopComb.CechBorel.cohomologyToIn_inComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyToIn_inComparison

#check TopComb.CechBorel.inComparison_naturality
/-- info: 'TopComb.CechBorel.inComparison_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.inComparison_naturality

#check TopComb.CechBorel.cohomologyInIsoOfClosed_trivialGroupIso_inv
/-- info: 'TopComb.CechBorel.cohomologyInIsoOfClosed_trivialGroupIso_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomologyInIsoOfClosed_trivialGroupIso_inv

#check TopComb.CechBorel.trivialGroupIso_closedConnecting
/-- info: 'TopComb.CechBorel.trivialGroupIso_closedConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.trivialGroupIso_closedConnecting

#check TopComb.Cech.pull_extendZero_val
/-- info: 'TopComb.Cech.pull_extendZero_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pull_extendZero_val

#check TopComb.Cech.isCocycle_coboundary
/-- info: 'TopComb.Cech.isCocycle_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCocycle_coboundary

#check TopComb.Cech.vanishesNear_coboundary
/-- info: 'TopComb.Cech.vanishesNear_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.vanishesNear_coboundary

#check TopComb.Cech.isRelCoboundary_coboundary
/-- info: 'TopComb.Cech.isRelCoboundary_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRelCoboundary_coboundary

#check TopComb.Cech.isRelCoboundary_coboundary_extendZero
/-- info: 'TopComb.Cech.isRelCoboundary_coboundary_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRelCoboundary_coboundary_extendZero

#check TopComb.Cech.pairConnecting
/-- info: 'TopComb.Cech.pairConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnecting

#check TopComb.Cech.pairConnecting_cls
/-- info: 'TopComb.Cech.pairConnecting_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnecting_cls

#check TopComb.Cech.pairConnecting_cls_of_pull
/-- info: 'TopComb.Cech.pairConnecting_cls_of_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnecting_cls_of_pull

#check TopComb.Cech.exists_covering_trace
/-- info: 'TopComb.Cech.exists_covering_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_covering_trace

#check TopComb.Cech.exists_eq_val_comp
/-- info: 'TopComb.Cech.exists_eq_val_comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_val_comp

#check TopComb.Cech.restrictTuple
/-- info: 'TopComb.Cech.restrictTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictTuple

#check TopComb.Cech.Represents.restrictTuple
/-- info: 'TopComb.Cech.Represents.restrictTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.restrictTuple

#check TopComb.Cech.bijective_restrictTuple
/-- info: 'TopComb.Cech.bijective_restrictTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictTuple

#check TopComb.Cech.tupleConnecting
/-- info: 'TopComb.Cech.tupleConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleConnecting

#check TopComb.Cech.Represents.connecting
/-- info: 'TopComb.Cech.Represents.connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Represents.connecting

#check TopComb.Cech.relEquivAlexanderSpanier_connecting
/-- info: 'TopComb.Cech.relEquivAlexanderSpanier_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivAlexanderSpanier_connecting

#check TopComb.Cech.relEquivAlexanderSpanier_closedConnecting
/-- info: 'TopComb.Cech.relEquivAlexanderSpanier_closedConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relEquivAlexanderSpanier_closedConnecting

#check TopComb.Cech.cechCohomologyMap
/-- info: 'TopComb.Cech.cechCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cechCohomologyMap

#check TopComb.Cech.bijective_cohomologyMap_iff
/-- info: 'TopComb.Cech.bijective_cohomologyMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_iff

#check TopComb.Cech.tupleMap
/-- info: 'TopComb.Cech.tupleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleMap

#check TopComb.Cech.tupleMap_congr
/-- info: 'TopComb.Cech.tupleMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleMap_congr

#check TopComb.Cech.bijective_tupleMap_iff
/-- info: 'TopComb.Cech.bijective_tupleMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_tupleMap_iff

#check TopComb.Cech.bijective_tupleMap_restrict_iff
/-- info: 'TopComb.Cech.bijective_tupleMap_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_tupleMap_restrict_iff

#check TopComb.Cech.injective_restrict_zero
/-- info: 'TopComb.Cech.injective_restrict_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_restrict_zero

#check TopComb.Cech.tupleMap_restrict
/-- info: 'TopComb.Cech.tupleMap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleMap_restrict

#check TopComb.Cech.tupleMap_connecting
/-- info: 'TopComb.Cech.tupleMap_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleMap_connecting

#check TopComb.Cech.bijective_tupleMap_pair
/-- info: 'TopComb.Cech.bijective_tupleMap_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_tupleMap_pair

#check TopComb.Cech.bijective_cohomologyMap_pair
/-- info: 'TopComb.Cech.bijective_cohomologyMap_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_pair

#check TopComb.Cech.bijective_cohomologyMap_prod_unitInterval
/-- info: 'TopComb.Cech.bijective_cohomologyMap_prod_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_prod_unitInterval

#check TopComb.Cech.cohomologyMap_eq_of_homotopy_pair
/-- info: 'TopComb.Cech.cohomologyMap_eq_of_homotopy_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_of_homotopy_pair

#check TopComb.Cech.bijective_cohomologyMap_snd_pair
/-- info: 'TopComb.Cech.bijective_cohomologyMap_snd_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_snd_pair

#check TopComb.Cech.bijective_map_snd_of_contractible
/-- info: 'TopComb.Cech.bijective_map_snd_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_map_snd_of_contractible

#check TopComb.Cech.bijective_map_stage_snd
/-- info: 'TopComb.Cech.bijective_map_stage_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_map_stage_snd

#check TopComb.Cech.bijective_cohomologyMap_stage_snd
/-- info: 'TopComb.Cech.bijective_cohomologyMap_stage_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_stage_snd

#check TopComb.Cech.bijective_cohomologyMap_stage_snd_pair
/-- info: 'TopComb.Cech.bijective_cohomologyMap_stage_snd_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_stage_snd_pair

#check TopComb.Cech.univ_subset_preimage_of_range
/-- info: 'TopComb.Cech.univ_subset_preimage_of_range' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.univ_subset_preimage_of_range

#check TopComb.Cech.trivialGroupIso_tupleMap
/-- info: 'TopComb.Cech.trivialGroupIso_tupleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialGroupIso_tupleMap

#check TopComb.Cech.tupleMap_tupleMap
/-- info: 'TopComb.Cech.tupleMap_tupleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleMap_tupleMap

#check TopComb.Cech.bijective_tupleMap_embedding
/-- info: 'TopComb.Cech.bijective_tupleMap_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_tupleMap_embedding

#check TopComb.Cech.embeddingEquiv
/-- info: 'TopComb.Cech.embeddingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingEquiv

#check TopComb.Cech.embeddingEquiv_apply
/-- info: 'TopComb.Cech.embeddingEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingEquiv_apply

#check TopComb.Cech.embeddingConnecting
/-- info: 'TopComb.Cech.embeddingConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingConnecting

#check TopComb.Cech.embeddingConnecting_embeddingEquiv
/-- info: 'TopComb.Cech.embeddingConnecting_embeddingEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingConnecting_embeddingEquiv

#check TopComb.Cech.embeddingConnecting_subspaceIncl
/-- info: 'TopComb.Cech.embeddingConnecting_subspaceIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingConnecting_subspaceIncl

#check TopComb.Cech.cohomologyMap_trivialGroupIso_eq
/-- info: 'TopComb.Cech.cohomologyMap_trivialGroupIso_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_trivialGroupIso_eq

#check TopComb.Cech.cohomologyMap_id_trivialGroupIso
/-- info: 'TopComb.Cech.cohomologyMap_id_trivialGroupIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_id_trivialGroupIso

#check TopComb.Cech.exact_embedding₁
/-- info: 'TopComb.Cech.exact_embedding₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_embedding₁

#check TopComb.Cech.exact_embedding₂
/-- info: 'TopComb.Cech.exact_embedding₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_embedding₂

#check TopComb.Cech.exact_embedding₃
/-- info: 'TopComb.Cech.exact_embedding₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_embedding₃

#check TopComb.Cech.subset_preimage_of_square
/-- info: 'TopComb.Cech.subset_preimage_of_square' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subset_preimage_of_square

#check TopComb.Cech.embeddingEquiv_naturality
/-- info: 'TopComb.Cech.embeddingEquiv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingEquiv_naturality

#check TopComb.Cech.embeddingConnecting_naturality
/-- info: 'TopComb.Cech.embeddingConnecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingConnecting_naturality

#check TopComb.Cech.bijective_cohomologyMap_of_embeddings
/-- info: 'TopComb.Cech.bijective_cohomologyMap_of_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_of_embeddings

#check TopComb.Cech.embeddingConnecting_cup
/-- info: 'TopComb.Cech.embeddingConnecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.embeddingConnecting_cup

#check TopComb.Cech.bijective_cohomologyMap_empty_iff
/-- info: 'TopComb.Cech.bijective_cohomologyMap_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_empty_iff

#check TopComb.Cech.pairConnectingMap
/-- info: 'TopComb.Cech.pairConnectingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnectingMap

#check TopComb.Cech.pairConnectingMap_empty
/-- info: 'TopComb.Cech.pairConnectingMap_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnectingMap_empty

#check TopComb.Cech.exact_pairMap₁
/-- info: 'TopComb.Cech.exact_pairMap₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pairMap₁

#check TopComb.Cech.exact_pairMap₂
/-- info: 'TopComb.Cech.exact_pairMap₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pairMap₂

#check TopComb.Cech.exact_pairMap₃
/-- info: 'TopComb.Cech.exact_pairMap₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pairMap₃

#check TopComb.Cech.pairConnectingMap_naturality
/-- info: 'TopComb.Cech.pairConnectingMap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnectingMap_naturality

#check TopComb.Cech.pairConnectingMap_cup
/-- info: 'TopComb.Cech.pairConnectingMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairConnectingMap_cup
