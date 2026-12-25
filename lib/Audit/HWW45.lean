module

import TopComb.HW.FKTCollar
import TopComb.HW.FKTFace
import TopComb.HW.FKTSlice
import TopComb.HW.FKTWeberGP
import TopComb.HW.FKTWeberDisj
import TopComb.HW.FKTLemma6
import TopComb.HW.FKTLemma5Balls
import TopComb.HW.FKTLinkBall
import TopComb.HW.FKTLemma5Sub
import TopComb.HW.FKTLemma5Prop7

/-! # Axiom audit of the library: Step B of Weber's theorem, general pieces

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWW45.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1): faces, sublevel balls and
the move of the star of a face, which the single-ball proof uses. -/

#check @TopComb.HW.isCompactPolyhedron_image_of_isSubOf
/-- info: 'TopComb.HW.isCompactPolyhedron_image_of_isSubOf' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_image_of_isSubOf

#check @TopComb.HW.isPiecewiseAffineOn_homExt
/-- info: 'TopComb.HW.isPiecewiseAffineOn_homExt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPiecewiseAffineOn_homExt

#check @TopComb.HW.lineMap_mem_weberSlice
/-- info: 'TopComb.HW.lineMap_mem_weberSlice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.lineMap_mem_weberSlice

#check @TopComb.HW.mem_of_mem_weberSlice
/-- info: 'TopComb.HW.mem_of_mem_weberSlice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_of_mem_weberSlice

#check @TopComb.HW.image_weberSlice_inter_subset
/-- info: 'TopComb.HW.image_weberSlice_inter_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_weberSlice_inter_subset

#check @TopComb.HW.oppProj_lineMap
/-- info: 'TopComb.HW.oppProj_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oppProj_lineMap

#check @TopComb.HW.radFar_spec
/-- info: 'TopComb.HW.radFar_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.radFar_spec

#check @TopComb.HW.outerSlice_eq
/-- info: 'TopComb.HW.outerSlice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.outerSlice_eq

#check @TopComb.HW.weber_gp_arith
/-- info: 'TopComb.HW.weber_gp_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_gp_arith

#check @TopComb.HW.image_inter_inter_subset
/-- info: 'TopComb.HW.image_inter_inter_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_inter_inter_subset

#check @TopComb.HW.disjoint_image_outerSlice
/-- info: 'TopComb.HW.disjoint_image_outerSlice' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_image_outerSlice

#check @TopComb.HW.disjoint_link_of_inter
/-- info: 'TopComb.HW.disjoint_link_of_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_link_of_inter

#check @TopComb.HW.disjoint_union_of_inter
/-- info: 'TopComb.HW.disjoint_union_of_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_union_of_inter

#check @TopComb.HW.prop7_face_hyps
/-- info: 'TopComb.HW.prop7_face_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.prop7_face_hyps

#check @TopComb.HW.isPiecewiseAffineOn_biUnion_face
/-- info: 'TopComb.HW.isPiecewiseAffineOn_biUnion_face' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPiecewiseAffineOn_biUnion_face

#check @TopComb.HW.starMove_eqOn
/-- info: 'TopComb.HW.starMove_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.starMove_eqOn

#check @TopComb.HW.injOn_starMove
/-- info: 'TopComb.HW.injOn_starMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_starMove

#check @TopComb.HW.clean_starMove
/-- info: 'TopComb.HW.clean_starMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.clean_starMove

#check @TopComb.HW.winv_starMove
/-- info: 'TopComb.HW.winv_starMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.winv_starMove

#check @TopComb.HW.weber_lemma6_two
/-- info: 'TopComb.HW.weber_lemma6_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_lemma6_two

#check @TopComb.HW.isPLBallE_of_isSublevelBall
/-- info: 'TopComb.HW.isPLBallE_of_isSublevelBall' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_of_isSublevelBall

#check @TopComb.HW.eventually_sublevel_ball
/-- info: 'TopComb.HW.eventually_sublevel_ball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_sublevel_ball

#check @TopComb.HW.eventually_sublevel_properPair
/-- info: 'TopComb.HW.eventually_sublevel_properPair' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_sublevel_properPair

#check @TopComb.HW.IsPLSphere.isPLInteriorPoint
/-- info: 'TopComb.HW.IsPLSphere.isPLInteriorPoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsPLSphere.isPLInteriorPoint

#check @TopComb.HW.isPLBallE_face
/-- info: 'TopComb.HW.isPLBallE_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_face

#check @TopComb.HW.notMem_plBoundary_face
/-- info: 'TopComb.HW.notMem_plBoundary_face' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_plBoundary_face

#check @TopComb.HW.isPLInteriorPoint_of_notMem_plBoundary
/-- info: 'TopComb.HW.isPLInteriorPoint_of_notMem_plBoundary' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLInteriorPoint_of_notMem_plBoundary

#check @TopComb.RelRegNbhd.IsTwoSidedCollar.restrict
/-- info: 'TopComb.RelRegNbhd.IsTwoSidedCollar.restrict' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.IsTwoSidedCollar.restrict

#check @TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict
/-- info: 'TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict

#check @TopComb.HW.notMem_plBoundary_image
/-- info: 'TopComb.HW.notMem_plBoundary_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_plBoundary_image

#check @TopComb.HW.image_face_facts
/-- info: 'TopComb.HW.image_face_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.image_face_facts

#check @TopComb.HW.face_subset_face_of_subset
/-- info: 'TopComb.HW.face_subset_face_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.face_subset_face_of_subset

#check @TopComb.HW.eventually_of_forall_le
/-- info: 'TopComb.HW.eventually_of_forall_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_of_forall_le

#check @TopComb.HW.notMem_facet_of_double
/-- info: 'TopComb.HW.notMem_facet_of_double' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.notMem_facet_of_double

#check @TopComb.HW.mem_of_product
/-- info: 'TopComb.HW.mem_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_of_product

#check @TopComb.HW.exists_tgp_of_mem
/-- info: 'TopComb.HW.exists_tgp_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_tgp_of_mem
