import TopComb.HW.SBContact
import TopComb.HW.SBContactStar
import TopComb.PLTop.StarCollapse

/-! The single-ball proof of Step B of the PL Haefliger–Weber theorem: Lemma 2, the
collapsible contact set (`HW/SBContact.lean`, `HW/SBContactStar.lean`), and the radial collapse of
a star-shaped polyhedron with a generic centre (`PLTop/StarCollapse.lean`).
`CollapsibleContactStmt` and `StarCollapseStmt` are statements; `collapsibleContact` and
`starCollapse` prove them. -/

#check TopComb.HW.CollapsibleContactStmt

#check TopComb.HW.dimLE_singleton_of_nonneg
/--
info: 'TopComb.HW.dimLE_singleton_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_singleton_of_nonneg

#check TopComb.HW.exists_collapses_face
/--
info: 'TopComb.HW.exists_collapses_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_collapses_face

#check TopComb.HW.dimLE_face
/--
info: 'TopComb.HW.dimLE_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_face

#check TopComb.HW.coneSet_subset_face
/--
info: 'TopComb.HW.coneSet_subset_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.coneSet_subset_face

#check TopComb.HW.exists_contact_of_empty
/--
info: 'TopComb.HW.exists_contact_of_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_contact_of_empty

#check TopComb.HW.exists_contact_of_card_le
/--
info: 'TopComb.HW.exists_contact_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_contact_of_card_le

#check TopComb.HW.exists_contact_of_two_mul_le
/--
info: 'TopComb.HW.exists_contact_of_two_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_contact_of_two_mul_le

#check TopComb.HW.collapsibleContact_of_cases
/--
info: 'TopComb.HW.collapsibleContact_of_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.collapsibleContact_of_cases

#check TopComb.StarCollapseStmt

#check TopComb.StarCollapse.convexHull_insert_zero_image_lift
/--
info: 'TopComb.StarCollapse.convexHull_insert_zero_image_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCollapse.convexHull_insert_zero_image_lift

#check TopComb.StarCollapse.affineIndependent_cons_zero
/--
info: 'TopComb.StarCollapse.affineIndependent_cons_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCollapse.affineIndependent_cons_zero

#check TopComb.StarCollapse.isCollapseCell_lift
/--
info: 'TopComb.StarCollapse.isCollapseCell_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCollapse.isCollapseCell_lift

#check TopComb.StarCollapse.exists_ell
/--
info: 'TopComb.StarCollapse.exists_ell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCollapse.exists_ell

#check TopComb.StarCollapse.isConvexPolyhedron_facet
/--
info: 'TopComb.StarCollapse.isConvexPolyhedron_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCollapse.isConvexPolyhedron_facet

#check TopComb.StarCollapse.collapses_insert_coneSet_zero
/--
info: 'TopComb.StarCollapse.collapses_insert_coneSet_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StarCollapse.collapses_insert_coneSet_zero

#check TopComb.image_add_coneSet_zero
/--
info: 'TopComb.image_add_coneSet_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_add_coneSet_zero

#check TopComb.starCollapse
/--
info: 'TopComb.starCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.starCollapse

#check TopComb.HW.exists_contact_of_lt
/--
info: 'TopComb.HW.exists_contact_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_contact_of_lt

#check TopComb.HW.collapsibleContact
/--
info: 'TopComb.HW.collapsibleContact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.collapsibleContact
