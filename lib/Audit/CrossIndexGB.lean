import TopComb.CrossIndexG.ExamplePG
import TopComb.CrossIndexG.Unions
import TopComb.CrossIndexG.UnionExample
import TopComb.CrossIndexG.UnionSharp
import TopComb.CrossIndexG.SimplicialUnions

/-! Public statements of arXiv:2605.12909 (cross-index for a general group, part B: unions,
 Lemma 3.4, Theorem 3.18, Corollary 2.6) and their transitive axioms. -/

#check TopComb.CrossIndexG.PG.xind_eq_two
/--
info: 'TopComb.CrossIndexG.PG.xind_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.PG.xind_eq_two

#check TopComb.CrossIndexG.isXMap_union_of_downClosed
/--
info: 'TopComb.CrossIndexG.isXMap_union_of_downClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isXMap_union_of_downClosed

#check TopComb.CrossIndexG.isXMap_union_zero
/--
info: 'TopComb.CrossIndexG.isXMap_union_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isXMap_union_zero

#check TopComb.CrossIndexG.isXMap_union_zero_of_order_two
/--
info: 'TopComb.CrossIndexG.isXMap_union_zero_of_order_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isXMap_union_zero_of_order_two

#check TopComb.CrossIndexG.isXMap_union_of_step
/--
info: 'TopComb.CrossIndexG.isXMap_union_of_step' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isXMap_union_of_step

#check TopComb.CrossIndexG.succ_xind_le_of_downClosed
/--
info: 'TopComb.CrossIndexG.succ_xind_le_of_downClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_le_of_downClosed

#check TopComb.CrossIndexG.xind_le_of_downClosed
/--
info: 'TopComb.CrossIndexG.xind_le_of_downClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_of_downClosed

#check TopComb.CrossIndexG.succ_xind_union_le
/--
info: 'TopComb.CrossIndexG.succ_xind_union_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_union_le

#check TopComb.CrossIndexG.xind_union_le
/--
info: 'TopComb.CrossIndexG.xind_union_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_union_le

#check TopComb.CrossIndexG.succ_xind_union_le_of_card_two
/--
info: 'TopComb.CrossIndexG.succ_xind_union_le_of_card_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_union_le_of_card_two

#check TopComb.CrossIndexG.xind_union_le_of_card_two
/--
info: 'TopComb.CrossIndexG.xind_union_le_of_card_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_union_le_of_card_two

#check TopComb.CrossIndexG.mu_le_two
/--
info: 'TopComb.CrossIndexG.mu_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.mu_le_two

#check TopComb.CrossIndexG.mu_eq_one
/--
info: 'TopComb.CrossIndexG.mu_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.mu_eq_one

#check TopComb.CrossIndexG.xind_Qn_eq_lower_add_upper
/--
info: 'TopComb.CrossIndexG.xind_Qn_eq_lower_add_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_Qn_eq_lower_add_upper

#check TopComb.CrossIndexG.succ_xind_Qn_eq_lower_add_upper
/--
info: 'TopComb.CrossIndexG.succ_xind_Qn_eq_lower_add_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_Qn_eq_lower_add_upper

#check TopComb.CrossIndexG.UEx.xind_P₁
/--
info: 'TopComb.CrossIndexG.UEx.xind_P₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.UEx.xind_P₁

#check TopComb.CrossIndexG.UEx.xind_P₂
/--
info: 'TopComb.CrossIndexG.UEx.xind_P₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.UEx.xind_P₂

#check TopComb.CrossIndexG.UEx.xind_eq_two
/--
info: 'TopComb.CrossIndexG.UEx.xind_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.UEx.xind_eq_two

#check TopComb.CrossIndexG.mu_eq_two
/--
info: 'TopComb.CrossIndexG.mu_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.mu_eq_two

#check TopComb.CrossIndexG.Copies.succ_xind_copies
/--
info: 'TopComb.CrossIndexG.Copies.succ_xind_copies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.Copies.succ_xind_copies

#check TopComb.CrossIndexG.exists_sharp_union
/--
info: 'TopComb.CrossIndexG.exists_sharp_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_sharp_union

#check TopComb.CrossIndexG.succ_xind_face_union_le
/--
info: 'TopComb.CrossIndexG.succ_xind_face_union_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_face_union_le

#check TopComb.CrossIndexG.xind_face_union_le
/--
info: 'TopComb.CrossIndexG.xind_face_union_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_face_union_le

#check TopComb.CrossIndexG.xind_le_of_sind_le
/--
info: 'TopComb.CrossIndexG.xind_le_of_sind_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_of_sind_le

#check TopComb.CrossIndexG.xind_le_of_sind_le_of_card_two
/--
info: 'TopComb.CrossIndexG.xind_le_of_sind_le_of_card_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_of_sind_le_of_card_two

#check TopComb.CrossIndexG.xind_eq_sind_of_card_two
/--
info: 'TopComb.CrossIndexG.xind_eq_sind_of_card_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_eq_sind_of_card_two

#check TopComb.CrossIndexG.sind_bounds
/--
info: 'TopComb.CrossIndexG.sind_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_bounds

#check TopComb.CrossIndexG.sind_eq_top_iff
/--
info: 'TopComb.CrossIndexG.sind_eq_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.sind_eq_top_iff
