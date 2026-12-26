module

import TopComb.VanKampen.Main

/-!
# Axiom audit of the van Kampen obstruction

Checks the definition of the van Kampen obstruction and of its reduction mod 2, its description by
intersection numbers, its relation to equivariant maps and embeddings, and the two examples.
-/

#check @TopComb.VanKampen.EquivariantCohomology.mk_eq_zero_iff_isEqCoboundary
#check @TopComb.VanKampen.EquivariantCohomology.map_restrict
#check @TopComb.VanKampen.coboundaryMap_coboundaryMap
#check @TopComb.VanKampen.isEqCoboundary_phi_sub_phi
#check @TopComb.VanKampen.exists_ne_zero_of_brouwerDegree_eq_zero
#check @TopComb.VanKampen.exists_srMap_of_phi_eq_zero
#check @TopComb.VanKampen.isGP_restrict
#check @TopComb.VanKampen.phi_restrict
#check @TopComb.VanKampen.exists_isGP
#check @TopComb.VanKampen.exists_srMap_of_isEqCoboundary
#check @TopComb.VanKampen.obstructionClass
#check @TopComb.VanKampen.obstructionClass_eq_mk
#check @TopComb.VanKampen.restrict_obstructionClass
#check @TopComb.VanKampen.obstructionClass_eq_zero_iff
#check @TopComb.VanKampen.obstructionClass_eq_zero_of_noCoincidence
#check @TopComb.VanKampen.oddSphereMap_iff_exists_srMap
#check @TopComb.VanKampen.vanKampenClass
#check @TopComb.VanKampen.vanKampenClass_eq_mk
#check @TopComb.VanKampen.intersectionCocycle_apply
#check @TopComb.VanKampen.restrict_vanKampenClass
#check @TopComb.VanKampen.vanKampenClass_eq_zero_iff_exists_srMap
#check @TopComb.VanKampen.vanKampenClass_eq_zero_iff_oddSphereMap
#check @TopComb.VanKampen.vanKampenClass_eq_zero_iff_ind_le
#check @TopComb.VanKampen.vanKampenClass_eq_zero_of_disjoint_images
#check @TopComb.VanKampen.vanKampenClass_eq_zero_of_injective
#check @TopComb.VanKampen.vanKampen_shapiro_wu
#check @TopComb.VanKampen.vanKampenClass_eq_zero_iff_plEmbeds
#check @TopComb.VanKampen.plEmbeds_iff_exists_isEmbedding
#check @TopComb.VanKampen.vanKampenClassModTwo_eq_mk
#check @TopComb.VanKampen.parityCocycle_apply
#check @TopComb.VanKampen.exists_parity_eq_of_injective
#check @TopComb.VanKampen.intersectionNumber_mod_two_eq
#check @TopComb.VanKampen.even_intersectionNumber
#check @TopComb.VanKampen.not_injective_of_odd_intersectionNumber
#check @TopComb.VanKampen.ncard_interPts_momentMap
#check @TopComb.VanKampen.isGP_momentMap
#check @TopComb.VanKampen.intersectionNumber_skel
#check @TopComb.VanKampen.odd_intersectionNumber_skel
#check @TopComb.VanKampen.vanKampenClassModTwo_skel_ne_zero
#check @TopComb.VanKampen.vanKampenClass_skel_ne_zero
#check @TopComb.VanKampen.not_injective_skel
#check @TopComb.VanKampen.intersectionNumber_threeJoin
#check @TopComb.VanKampen.odd_intersectionNumber_threeJoin
#check @TopComb.VanKampen.vanKampenClassModTwo_threeJoin_ne_zero
#check @TopComb.VanKampen.vanKampenClass_threeJoin_ne_zero
#check @TopComb.VanKampen.not_injective_threeJoin
#check @TopComb.VanKampen.exists_disjoint_faces_images_meet
#check @TopComb.VanKampen.vanKampenClass_eq_zero_of_few_vertices

/-- info: 'TopComb.VanKampen.EquivariantCohomology.mk_eq_zero_iff_isEqCoboundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.EquivariantCohomology.mk_eq_zero_iff_isEqCoboundary

/-- info: 'TopComb.VanKampen.EquivariantCohomology.map_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.EquivariantCohomology.map_restrict

/-- info: 'TopComb.VanKampen.coboundaryMap_coboundaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.coboundaryMap_coboundaryMap

/-- info: 'TopComb.VanKampen.isEqCoboundary_phi_sub_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.isEqCoboundary_phi_sub_phi

/-- info: 'TopComb.VanKampen.exists_ne_zero_of_brouwerDegree_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.exists_ne_zero_of_brouwerDegree_eq_zero

/-- info: 'TopComb.VanKampen.exists_srMap_of_phi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.exists_srMap_of_phi_eq_zero

/-- info: 'TopComb.VanKampen.isGP_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.isGP_restrict

/-- info: 'TopComb.VanKampen.phi_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.phi_restrict

/-- info: 'TopComb.VanKampen.exists_isGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.exists_isGP

/-- info: 'TopComb.VanKampen.exists_srMap_of_isEqCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.exists_srMap_of_isEqCoboundary

/-- info: 'TopComb.VanKampen.obstructionClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.obstructionClass

/-- info: 'TopComb.VanKampen.obstructionClass_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.obstructionClass_eq_mk

/-- info: 'TopComb.VanKampen.restrict_obstructionClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.restrict_obstructionClass

/-- info: 'TopComb.VanKampen.obstructionClass_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.obstructionClass_eq_zero_iff

/-- info: 'TopComb.VanKampen.obstructionClass_eq_zero_of_noCoincidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.obstructionClass_eq_zero_of_noCoincidence

/-- info: 'TopComb.VanKampen.oddSphereMap_iff_exists_srMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.oddSphereMap_iff_exists_srMap

/-- info: 'TopComb.VanKampen.vanKampenClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_mk

/-- info: 'TopComb.VanKampen.intersectionCocycle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.intersectionCocycle_apply

/-- info: 'TopComb.VanKampen.restrict_vanKampenClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.restrict_vanKampenClass

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_iff_exists_srMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_iff_exists_srMap

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_iff_oddSphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_iff_oddSphereMap

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_iff_ind_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_iff_ind_le

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_of_disjoint_images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_of_disjoint_images

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_of_injective

/-- info: 'TopComb.VanKampen.vanKampen_shapiro_wu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampen_shapiro_wu

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_iff_plEmbeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_iff_plEmbeds

/-- info: 'TopComb.VanKampen.plEmbeds_iff_exists_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.plEmbeds_iff_exists_isEmbedding

/-- info: 'TopComb.VanKampen.vanKampenClassModTwo_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClassModTwo_eq_mk

/-- info: 'TopComb.VanKampen.parityCocycle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.parityCocycle_apply

/-- info: 'TopComb.VanKampen.exists_parity_eq_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.exists_parity_eq_of_injective

/-- info: 'TopComb.VanKampen.intersectionNumber_mod_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.intersectionNumber_mod_two_eq

/-- info: 'TopComb.VanKampen.even_intersectionNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.even_intersectionNumber

/-- info: 'TopComb.VanKampen.not_injective_of_odd_intersectionNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.not_injective_of_odd_intersectionNumber

/-- info: 'TopComb.VanKampen.ncard_interPts_momentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.ncard_interPts_momentMap

/-- info: 'TopComb.VanKampen.isGP_momentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.isGP_momentMap

/-- info: 'TopComb.VanKampen.intersectionNumber_skel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.intersectionNumber_skel

/-- info: 'TopComb.VanKampen.odd_intersectionNumber_skel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.odd_intersectionNumber_skel

/-- info: 'TopComb.VanKampen.vanKampenClassModTwo_skel_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClassModTwo_skel_ne_zero

/-- info: 'TopComb.VanKampen.vanKampenClass_skel_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_skel_ne_zero

/-- info: 'TopComb.VanKampen.not_injective_skel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.not_injective_skel

/-- info: 'TopComb.VanKampen.intersectionNumber_threeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.intersectionNumber_threeJoin

/-- info: 'TopComb.VanKampen.odd_intersectionNumber_threeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.odd_intersectionNumber_threeJoin

/-- info: 'TopComb.VanKampen.vanKampenClassModTwo_threeJoin_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClassModTwo_threeJoin_ne_zero

/-- info: 'TopComb.VanKampen.vanKampenClass_threeJoin_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_threeJoin_ne_zero

/-- info: 'TopComb.VanKampen.not_injective_threeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.not_injective_threeJoin

/-- info: 'TopComb.VanKampen.exists_disjoint_faces_images_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.exists_disjoint_faces_images_meet

/-- info: 'TopComb.VanKampen.vanKampenClass_eq_zero_of_few_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.VanKampen.vanKampenClass_eq_zero_of_few_vertices
