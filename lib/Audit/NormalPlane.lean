module

import TopComb.GroupTheory.NormalPlaneDegree

/-! Normal elementary abelian subgroups, tom Dieck III(5.11). -/

#check @TopComb.NormalPlane.HasNormalPlane
/--
info: 'TopComb.NormalPlane.HasNormalPlane' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.HasNormalPlane

#check @TopComb.NormalPlane.central_element
/--
info: 'TopComb.NormalPlane.central_element' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.central_element

#check @TopComb.NormalPlane.plane_of_conjugates
/--
info: 'TopComb.NormalPlane.plane_of_conjugates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.plane_of_conjugates

#check @TopComb.NormalPlane.normal_lift
/--
info: 'TopComb.NormalPlane.normal_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.normal_lift

#check @TopComb.NormalPlane.maximal_cyclic_lift
/--
info: 'TopComb.NormalPlane.maximal_cyclic_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.maximal_cyclic_lift

#check @TopComb.NormalPlane.simple_index_bound
/--
info: 'TopComb.NormalPlane.simple_index_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.simple_index_bound

#check @TopComb.NormalPlane.exceptional_generators
/--
info: 'TopComb.NormalPlane.exceptional_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.exceptional_generators

#check @TopComb.NormalPlane.finrank_real_exceptional
/--
info: 'TopComb.NormalPlane.finrank_real_exceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.finrank_real_exceptional

#check @TopComb.NormalPlane.finrank_complex_exceptional
/--
info: 'TopComb.NormalPlane.finrank_complex_exceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.finrank_complex_exceptional

#check @TopComb.NormalPlane.classification_two
/--
info: 'TopComb.NormalPlane.classification_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.classification_two

#check @TopComb.NormalPlane.classification
/--
info: 'TopComb.NormalPlane.classification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.classification

#check @TopComb.NormalPlane.finrank_simple_real_le_two
/--
info: 'TopComb.NormalPlane.finrank_simple_real_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.finrank_simple_real_le_two

#check @TopComb.NormalPlane.finrank_real_le_two_of_simple_cyclic
/--
info: 'TopComb.NormalPlane.finrank_real_le_two_of_simple_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.finrank_real_le_two_of_simple_cyclic

#check @TopComb.NormalPlane.finrank_complex_of_simple_cyclic
/--
info: 'TopComb.NormalPlane.finrank_complex_of_simple_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.finrank_complex_of_simple_cyclic

#check @TopComb.NormalPlane.finrank_real_of_simple_cyclic
/--
info: 'TopComb.NormalPlane.finrank_real_of_simple_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.finrank_real_of_simple_cyclic

#check @TopComb.NormalPlane.central_involution_action
/--
info: 'TopComb.NormalPlane.central_involution_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.central_involution_action

#check @TopComb.NormalPlane.char_zero_outside
/--
info: 'TopComb.NormalPlane.char_zero_outside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.char_zero_outside

#check @TopComb.NormalPlane.table_eq_of_no_plane_two
/--
info: 'TopComb.NormalPlane.table_eq_of_no_plane_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.table_eq_of_no_plane_two

#check @TopComb.NormalPlane.table_eq_exceptional
/--
info: 'TopComb.NormalPlane.table_eq_exceptional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.table_eq_exceptional

#check @TopComb.NormalPlane.ker_eq_bot_of_line
/--
info: 'TopComb.NormalPlane.ker_eq_bot_of_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.ker_eq_bot_of_line

#check @TopComb.NormalPlane.quaternion_line
/--
info: 'TopComb.NormalPlane.quaternion_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.quaternion_line

#check @TopComb.NormalPlane.cyclic_half
/--
info: 'TopComb.NormalPlane.cyclic_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.cyclic_half

#check @TopComb.NormalPlane.cyclic_index_two
/--
info: 'TopComb.NormalPlane.cyclic_index_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.cyclic_index_two

#check @TopComb.NormalPlane.fixed_in_cyclic
/--
info: 'TopComb.NormalPlane.fixed_in_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.fixed_in_cyclic

#check @TopComb.NormalPlane.exists_root
/--
info: 'TopComb.NormalPlane.exists_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.exists_root

#check @TopComb.NormalPlane.mem_line
/--
info: 'TopComb.NormalPlane.mem_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.mem_line

#check @TopComb.NormalPlane.exists_normal_plane_of_odd
/--
info: 'TopComb.NormalPlane.exists_normal_plane_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.exists_normal_plane_of_odd

#check @TopComb.NormalPlane.cyclic_of_no_normal_plane
/--
info: 'TopComb.NormalPlane.cyclic_of_no_normal_plane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.cyclic_of_no_normal_plane

#check @TopComb.NormalPlane.quaternion_embedding
/--
info: 'TopComb.NormalPlane.quaternion_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.quaternion_embedding

#check @TopComb.NormalPlane.dihedral_of_relations
/--
info: 'TopComb.NormalPlane.dihedral_of_relations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.dihedral_of_relations

#check @TopComb.NormalPlane.IsSemidihedral
/--
info: 'TopComb.NormalPlane.IsSemidihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.IsSemidihedral

#check @TopComb.NormalPlane.quaternion_subgroup_of_semidihedral
/--
info: 'TopComb.NormalPlane.quaternion_subgroup_of_semidihedral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.quaternion_subgroup_of_semidihedral

#check @TopComb.NormalPlane.mem_zpowers_of_order_dvd
/--
info: 'TopComb.NormalPlane.mem_zpowers_of_order_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.mem_zpowers_of_order_dvd

#check @TopComb.NormalPlane.quaternion_subgroup
/--
info: 'TopComb.NormalPlane.quaternion_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.quaternion_subgroup

#check @TopComb.NormalPlane.quaternion_abelian_cyclic
/--
info: 'TopComb.NormalPlane.quaternion_abelian_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.quaternion_abelian_cyclic

#check @TopComb.NormalPlane.abelian_cyclic_iff
/--
info: 'TopComb.NormalPlane.abelian_cyclic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.abelian_cyclic_iff

#check @TopComb.NormalPlane.four
/--
info: 'TopComb.NormalPlane.four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.four

#check @TopComb.NormalPlane.fourth_power_element
/--
info: 'TopComb.NormalPlane.fourth_power_element' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.fourth_power_element

#check @TopComb.NormalPlane.le_centralizer_four
/--
info: 'TopComb.NormalPlane.le_centralizer_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.le_centralizer_four

#check @TopComb.NormalPlane.square_one_of_inverted
/--
info: 'TopComb.NormalPlane.square_one_of_inverted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.square_one_of_inverted

#check @TopComb.NormalPlane.four_normal
/--
info: 'TopComb.NormalPlane.four_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.four_normal

#check @TopComb.NormalPlane.cyclic_centralizer
/--
info: 'TopComb.NormalPlane.cyclic_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalPlane.cyclic_centralizer
