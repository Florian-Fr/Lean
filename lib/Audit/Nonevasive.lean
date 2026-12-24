module

import TopComb.Evasive.Nonevasive
import TopComb.Evasive.Equivalence
import TopComb.Evasive.MonotoneMap
import TopComb.Evasive.Lattice

/-! Nonevasive complexes, NE-reductions and NE-equivalence, monotone maps of posets,
noncomplemented lattices. -/

#check TopComb.IsNonevasive
/--
info: 'TopComb.IsNonevasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive

#check TopComb.IsEvasive
/--
info: 'TopComb.IsEvasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsEvasive

#check TopComb.ElementaryNEReducesTo
/--
info: 'TopComb.ElementaryNEReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ElementaryNEReducesTo

#check TopComb.NEReducesTo
/--
info: 'TopComb.NEReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo

#check TopComb.IsNonevasive.of_deletion_link
/--
info: 'TopComb.IsNonevasive.of_deletion_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.of_deletion_link

#check TopComb.IsNonevasive.induction
/--
info: 'TopComb.IsNonevasive.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.induction

#check TopComb.IsNonevasive.ne_bot
/--
info: 'TopComb.IsNonevasive.ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.ne_bot

#check TopComb.IsNonevasive.singleton_mem
/--
info: 'TopComb.IsNonevasive.singleton_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.singleton_mem

#check TopComb.isNonevasive_iff
/--
info: 'TopComb.isNonevasive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_iff

#check TopComb.IsNonevasive.collapsible
/--
info: 'TopComb.IsNonevasive.collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.collapsible

#check TopComb.IsNonevasive.finite_faces
/--
info: 'TopComb.IsNonevasive.finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.finite_faces

#check TopComb.elementaryNEReducesTo_iff
/--
info: 'TopComb.elementaryNEReducesTo_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.elementaryNEReducesTo_iff

#check TopComb.NEReducesTo.refl
/--
info: 'TopComb.NEReducesTo.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.refl

#check TopComb.NEReducesTo.trans
/--
info: 'TopComb.NEReducesTo.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.trans

#check TopComb.NEReducesTo.deletion
/--
info: 'TopComb.NEReducesTo.deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.deletion

#check TopComb.NEReducesTo.head_induction
/--
info: 'TopComb.NEReducesTo.head_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.head_induction

#check TopComb.NEReducesTo.collapsesTo
/--
info: 'TopComb.NEReducesTo.collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.collapsesTo

#check TopComb.NEReducesTo.le
/--
info: 'TopComb.NEReducesTo.le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.le

#check TopComb.NEReducesTo.isNonevasive
/--
info: 'TopComb.NEReducesTo.isNonevasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.isNonevasive

#check TopComb.NEReducesTo.eq_fullSub
/--
info: 'TopComb.NEReducesTo.eq_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.eq_fullSub

#check TopComb.NEReducesTo.ne_bot
/--
info: 'TopComb.NEReducesTo.ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.ne_bot

#check TopComb.isNonevasive_iff_exists_point
/--
info: 'TopComb.isNonevasive_iff_exists_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_iff_exists_point

#check TopComb.NEReducesTo.eulerChar_eq
/--
info: 'TopComb.NEReducesTo.eulerChar_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.eulerChar_eq

#check TopComb.IsNonevasive.reducedEulerChar_eq_zero
/--
info: 'TopComb.IsNonevasive.reducedEulerChar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.reducedEulerChar_eq_zero

#check TopComb.IsNonevasive.of_isCone
/--
info: 'TopComb.IsNonevasive.of_isCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.of_isCone

#check TopComb.IsNonevasive.map
/--
info: 'TopComb.IsNonevasive.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.map

#check TopComb.IsNonevasive.map_iff_of_injective
/--
info: 'TopComb.IsNonevasive.map_iff_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.map_iff_of_injective

#check TopComb.NEReducesTo.map
/--
info: 'TopComb.NEReducesTo.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.map

#check TopComb.NEReducesTo.map_iff_of_injective
/--
info: 'TopComb.NEReducesTo.map_iff_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.map_iff_of_injective

#check TopComb.NEReducesTo.map_of_injOn
/--
info: 'TopComb.NEReducesTo.map_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.map_of_injOn

#check TopComb.IsNonevasive.map_iff_of_injOn
/--
info: 'TopComb.IsNonevasive.map_iff_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.map_iff_of_injOn

#check TopComb.neReducesTo_fullSub_of_exists
/--
info: 'TopComb.neReducesTo_fullSub_of_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neReducesTo_fullSub_of_exists

#check TopComb.finite_faces_join
/--
info: 'TopComb.finite_faces_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_faces_join

#check TopComb.link_join_inl
/--
info: 'TopComb.link_join_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.link_join_inl

#check TopComb.deletion_join_inl
/--
info: 'TopComb.deletion_join_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletion_join_inl

#check TopComb.IsNonevasive.join
/--
info: 'TopComb.IsNonevasive.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.join

#check TopComb.IsNonevasive.join_right
/--
info: 'TopComb.IsNonevasive.join_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.join_right

#check TopComb.NEReducesTo.join
/--
info: 'TopComb.NEReducesTo.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.join

#check TopComb.NEReducesTo.join_right
/--
info: 'TopComb.NEReducesTo.join_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.join_right

#check TopComb.isNonevasive_cone
/--
info: 'TopComb.isNonevasive_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_cone

#check TopComb.NEEquivalent
/--
info: 'TopComb.NEEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent

#check TopComb.NEEquivalent.refl
/--
info: 'TopComb.NEEquivalent.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.refl

#check TopComb.NEEquivalent.symm
/--
info: 'TopComb.NEEquivalent.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.symm

#check TopComb.NEEquivalent.trans
/--
info: 'TopComb.NEEquivalent.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.trans

#check TopComb.NEEquivalent.of_neReducesTo
/--
info: 'TopComb.NEEquivalent.of_neReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.of_neReducesTo

#check TopComb.NEEquivalent.formalDeformation
/--
info: 'TopComb.NEEquivalent.formalDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.formalDeformation

#check TopComb.NEEquivalent.finite_faces_iff
/--
info: 'TopComb.NEEquivalent.finite_faces_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.finite_faces_iff

#check TopComb.NEEquivalent.eulerChar_eq
/--
info: 'TopComb.NEEquivalent.eulerChar_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.eulerChar_eq

#check TopComb.NEEquivalent.map
/--
info: 'TopComb.NEEquivalent.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.map

#check TopComb.IsNonevasive.exists_neEquivalent_point
/--
info: 'TopComb.IsNonevasive.exists_neEquivalent_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.exists_neEquivalent_point

#check TopComb.NEReducesTo.sup_left
/--
info: 'TopComb.NEReducesTo.sup_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEReducesTo.sup_left

#check TopComb.neEquivalent_map_map
/--
info: 'TopComb.neEquivalent_map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neEquivalent_map_map

#check TopComb.neEquivalent_map_of_injOn
/--
info: 'TopComb.neEquivalent_map_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neEquivalent_map_of_injOn

#check TopComb.NEEquivalent.exists_neReducesTo
/--
info: 'TopComb.NEEquivalent.exists_neReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NEEquivalent.exists_neReducesTo

#check TopComb.SameNEType
/--
info: 'TopComb.SameNEType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType

#check TopComb.SameNEType.finite_left
/--
info: 'TopComb.SameNEType.finite_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.finite_left

#check TopComb.SameNEType.finite_right
/--
info: 'TopComb.SameNEType.finite_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.finite_right

#check TopComb.SameNEType.symm
/--
info: 'TopComb.SameNEType.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.symm

#check TopComb.SameNEType.trans
/--
info: 'TopComb.SameNEType.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.trans

#check TopComb.SameNEType.map_of_injOn
/--
info: 'TopComb.SameNEType.map_of_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.map_of_injOn

#check TopComb.SameNEType.refl
/--
info: 'TopComb.SameNEType.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.refl

#check TopComb.SameNEType.of_neReducesTo
/--
info: 'TopComb.SameNEType.of_neReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.of_neReducesTo

#check TopComb.SameNEType.of_neEquivalent
/--
info: 'TopComb.SameNEType.of_neEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.of_neEquivalent

#check TopComb.SameNEType.sameSimpleHomotopyType
/--
info: 'TopComb.SameNEType.sameSimpleHomotopyType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.sameSimpleHomotopyType

#check TopComb.SameNEType.of_isNonevasive
/--
info: 'TopComb.SameNEType.of_isNonevasive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameNEType.of_isNonevasive

#check TopComb.sameNEType_iff_neEquivalent
/--
info: 'TopComb.sameNEType_iff_neEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameNEType_iff_neEquivalent

#check TopComb.sameNEType_iff_exists_neReducesTo
/--
info: 'TopComb.sameNEType_iff_exists_neReducesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameNEType_iff_exists_neReducesTo

#check TopComb.Nerve.isNonevasive_fullSub_of_comparable
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_comparable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_comparable

#check TopComb.Nerve.map_join_fullSub_orderComplex
/--
info: 'TopComb.Nerve.map_join_fullSub_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_join_fullSub_orderComplex

#check TopComb.Nerve.isNonevasive_fullSub_union
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_union

#check TopComb.Nerve.map_toDual_fullSub_orderComplex
/--
info: 'TopComb.Nerve.map_toDual_fullSub_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.map_toDual_fullSub_orderComplex

#check TopComb.Nerve.isNonevasive_fullSub_orderDual_iff
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_orderDual_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_orderDual_iff

#check TopComb.Nerve.neReducesTo_fullSub_orderDual_iff
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_orderDual_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_orderDual_iff

#check TopComb.Nerve.neReducesTo_fullSub_diff_singleton
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_diff_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_diff_singleton

#check TopComb.Nerve.isNonevasive_fullSub_of_isNonevasive_lt
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_isNonevasive_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_isNonevasive_lt

#check TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt

#check TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt_target
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt_target' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_of_isNonevasive_lt_target

#check TopComb.Nerve.isNonevasive_fullSub_of_decreasing
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_decreasing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_decreasing

#check TopComb.Nerve.isNonevasive_fullSub_of_increasing
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_increasing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_increasing

#check TopComb.Nerve.neReducesTo_fullSub_of_decreasing
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_of_decreasing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_of_decreasing

#check TopComb.Nerve.neReducesTo_fullSub_of_increasing
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_of_increasing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_of_increasing

#check TopComb.Nerve.decreasingPart
/--
info: 'TopComb.Nerve.decreasingPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.decreasingPart

#check TopComb.Nerve.increasingPart
/--
info: 'TopComb.Nerve.increasingPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.increasingPart

#check TopComb.Nerve.decreasingPart_of_lt
/--
info: 'TopComb.Nerve.decreasingPart_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.decreasingPart_of_lt

#check TopComb.Nerve.decreasingPart_of_not_lt
/--
info: 'TopComb.Nerve.decreasingPart_of_not_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.decreasingPart_of_not_lt

#check TopComb.Nerve.increasingPart_of_lt
/--
info: 'TopComb.Nerve.increasingPart_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.increasingPart_of_lt

#check TopComb.Nerve.increasingPart_of_not_lt
/--
info: 'TopComb.Nerve.increasingPart_of_not_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.increasingPart_of_not_lt

#check TopComb.Nerve.decreasingPart_le
/--
info: 'TopComb.Nerve.decreasingPart_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.decreasingPart_le

#check TopComb.Nerve.le_increasingPart
/--
info: 'TopComb.Nerve.le_increasingPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.le_increasingPart

#check TopComb.Nerve.monotoneOn_decreasingPart
/--
info: 'TopComb.Nerve.monotoneOn_decreasingPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.monotoneOn_decreasingPart

#check TopComb.Nerve.monotoneOn_increasingPart
/--
info: 'TopComb.Nerve.monotoneOn_increasingPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.monotoneOn_increasingPart

#check TopComb.Nerve.isNonevasive_fullSub_of_monotoneMap
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_monotoneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_monotoneMap

#check TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap
/--
info: 'TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.neReducesTo_fullSub_of_monotoneMap

#check TopComb.Nerve.isNonevasive_orderComplex_coe_iff
/--
info: 'TopComb.Nerve.isNonevasive_orderComplex_coe_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_orderComplex_coe_iff

#check TopComb.Nerve.isNonevasive_join_orderComplex_iff
/--
info: 'TopComb.Nerve.isNonevasive_join_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_join_orderComplex_iff

#check TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_sup_eq_top

#check TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_inf_eq_bot

#check TopComb.Nerve.isNonevasive_fullSub_of_forall_not_isCompl
/--
info: 'TopComb.Nerve.isNonevasive_fullSub_of_forall_not_isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.isNonevasive_fullSub_of_forall_not_isCompl
