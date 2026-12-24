module

import TopComb.Cech.ProductFiberCovering
import TopComb.Cech.ProductFiberNerve
import TopComb.Cech.ProductFiberVanishing
import TopComb.Cech.ProductFiberZero
import TopComb.Cech.ProductFiberProjection
import TopComb.Cech.ProductFiberOrbits
import TopComb.Cech.ProductFiberPairs
import TopComb.Cech.ProductFiberSmith

/-! # Axiom audit of the library: Čech cohomology of products and of their orbit spaces

Prints the results of the modules `TopComb.Cech.ProductFiber…` (the Vietoris–Begle theorem for the
projection `X × Y → X` with `Y` compact, Corollary III.7.15 and Exercises III.7 and III.8 of
Bredon's *Introduction to Compact Transformation Groups*) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ProductFiber.lean`. -/

#check TopComb.Cech.GCovering.mem_prodCovering_sets
/-- info: 'TopComb.Cech.GCovering.mem_prodCovering_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_prodCovering_sets

#check TopComb.Cech.GCovering.fst_image_mem
/-- info: 'TopComb.Cech.GCovering.fst_image_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fst_image_mem

#check TopComb.Cech.GCovering.snd_image_mem
/-- info: 'TopComb.Cech.GCovering.snd_image_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.snd_image_mem

#check TopComb.Cech.GCovering.prodFst_prod_prodSnd
/-- info: 'TopComb.Cech.GCovering.prodFst_prod_prodSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodFst_prod_prodSnd

#check TopComb.Cech.GCovering.prodFst_prodPair
/-- info: 'TopComb.Cech.GCovering.prodFst_prodPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodFst_prodPair

#check TopComb.Cech.GCovering.prodSnd_prodPair
/-- info: 'TopComb.Cech.GCovering.prodSnd_prodPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodSnd_prodPair

#check TopComb.Cech.GCovering.prodPair_prodFst_prodSnd
/-- info: 'TopComb.Cech.GCovering.prodPair_prodFst_prodSnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodPair_prodFst_prodSnd

#check TopComb.Cech.GCovering.iInter_prodCovering
/-- info: 'TopComb.Cech.GCovering.iInter_prodCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.iInter_prodCovering

#check TopComb.Cech.GCovering.mem_nerve_prodCovering_iff
/-- info: 'TopComb.Cech.GCovering.mem_nerve_prodCovering_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerve_prodCovering_iff

#check TopComb.Cech.GCovering.mem_nerveRel_prodCovering_iff
/-- info: 'TopComb.Cech.GCovering.mem_nerveRel_prodCovering_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerveRel_prodCovering_iff

#check TopComb.Cech.GCovering.exists_tube
/-- info: 'TopComb.Cech.GCovering.exists_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_tube

#check TopComb.Cech.GCovering.exists_prodCovering_refines
/-- info: 'TopComb.Cech.GCovering.exists_prodCovering_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_prodCovering_refines

#check TopComb.Cech.GCovering.finite_vertex_of_finite
/-- info: 'TopComb.Cech.GCovering.finite_vertex_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.finite_vertex_of_finite

#check TopComb.Smith.tripleChainMap_congr_of_eqOn
/-- info: 'TopComb.Smith.tripleChainMap_congr_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap_congr_of_eqOn

#check TopComb.Cech.GCovering.mem_prodPre
/-- info: 'TopComb.Cech.GCovering.mem_prodPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_prodPre

#check TopComb.Cech.GCovering.prodPre_mono
/-- info: 'TopComb.Cech.GCovering.prodPre_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodPre_mono

#check TopComb.Cech.GCovering.nerveRel_univ_eq
/-- info: 'TopComb.Cech.GCovering.nerveRel_univ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel_univ_eq

#check TopComb.Cech.GCovering.subnerve_prod_prodCovering
/-- info: 'TopComb.Cech.GCovering.subnerve_prod_prodCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve_prod_prodCovering

#check TopComb.Cech.GCovering.subnerve_univ_prodCovering
/-- info: 'TopComb.Cech.GCovering.subnerve_univ_prodCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve_univ_prodCovering

#check TopComb.Cech.GCovering.prodFst_prodRefine
/-- info: 'TopComb.Cech.GCovering.prodFst_prodRefine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodFst_prodRefine

#check TopComb.Cech.GCovering.prodSnd_prodRefine
/-- info: 'TopComb.Cech.GCovering.prodSnd_prodRefine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodSnd_prodRefine

#check TopComb.Cech.GCovering.isProjection_prodRefine
/-- info: 'TopComb.Cech.GCovering.isProjection_prodRefine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_prodRefine

#check TopComb.Cech.GCovering.image_prodFst_image
/-- info: 'TopComb.Cech.GCovering.image_prodFst_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_prodFst_image

#check TopComb.Cech.GCovering.image_prodSnd_image
/-- info: 'TopComb.Cech.GCovering.image_prodSnd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_prodSnd_image

#check TopComb.Cech.GCovering.prodRefine_mem_prodPre
/-- info: 'TopComb.Cech.GCovering.prodRefine_mem_prodPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodRefine_mem_prodPre

#check TopComb.Cech.GCovering.fibreRel_le
/-- info: 'TopComb.Cech.GCovering.fibreRel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibreRel_le

#check TopComb.Cech.GCovering.prodRefine_mem_fibre
/-- info: 'TopComb.Cech.GCovering.prodRefine_mem_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodRefine_mem_fibre

#check TopComb.Cech.GCovering.fibreMap_eq
/-- info: 'TopComb.Cech.GCovering.fibreMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibreMap_eq

#check TopComb.Cech.GCovering.fibreMap_comp
/-- info: 'TopComb.Cech.GCovering.fibreMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibreMap_comp

#check TopComb.Cech.GCovering.fibreMap_comp_apply
/-- info: 'TopComb.Cech.GCovering.fibreMap_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibreMap_comp_apply

#check TopComb.Cech.GCovering.mapsTo_fibreQuad
/-- info: 'TopComb.Cech.GCovering.mapsTo_fibreQuad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mapsTo_fibreQuad

#check TopComb.Smith.subsingleton_tripleCohomology_of_forall_notMem
/-- info: 'TopComb.Smith.subsingleton_tripleCohomology_of_forall_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subsingleton_tripleCohomology_of_forall_notMem

#check TopComb.Cech.GCovering.mem_prodPre_closurePre
/-- info: 'TopComb.Cech.GCovering.mem_prodPre_closurePre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_prodPre_closurePre

#check TopComb.Cech.GCovering.mem_nerve_of_forall_prodFst_mem
/-- info: 'TopComb.Cech.GCovering.mem_nerve_of_forall_prodFst_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerve_of_forall_prodFst_mem

#check TopComb.Cech.GCovering.forall_prodFst_mem_of_mem
/-- info: 'TopComb.Cech.GCovering.forall_prodFst_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.forall_prodFst_mem_of_mem

#check TopComb.Cech.GCovering.fibre_base
/-- info: 'TopComb.Cech.GCovering.fibre_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibre_base

#check TopComb.Cech.GCovering.fibreMap_eq_zero_of_comp
/-- info: 'TopComb.Cech.GCovering.fibreMap_eq_zero_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibreMap_eq_zero_of_comp

#check TopComb.Cech.GCovering.fibre_vanishing
/-- info: 'TopComb.Cech.GCovering.fibre_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fibre_vanishing

#check TopComb.Cech.GCovering.prodCovering_refines
/-- info: 'TopComb.Cech.GCovering.prodCovering_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.prodCovering_refines

#check TopComb.Cech.GCovering.exists_tripleCohomologyMap_prod_eq_zero
/-- info: 'TopComb.Cech.GCovering.exists_tripleCohomologyMap_prod_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_tripleCohomologyMap_prod_eq_zero

#check TopComb.Cech.subsingleton_cohomology_prod
/-- info: 'TopComb.Cech.subsingleton_cohomology_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_prod

#check TopComb.Cech.GCovering.eq_vertex_or_eq_vertex
/-- info: 'TopComb.Cech.GCovering.eq_vertex_or_eq_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.eq_vertex_or_eq_vertex

#check TopComb.Cech.GCovering.subsingleton_relCohomology_zero_of_preconnected
/-- info: 'TopComb.Cech.GCovering.subsingleton_relCohomology_zero_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subsingleton_relCohomology_zero_of_preconnected

#check TopComb.Cech.subsingleton_cohomology_zero_of_preconnected
/-- info: 'TopComb.Cech.subsingleton_cohomology_zero_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_zero_of_preconnected

#check TopComb.Cech.injective_cohomologyMap_of_leftInverse
/-- info: 'TopComb.Cech.injective_cohomologyMap_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_cohomologyMap_of_leftInverse

#check TopComb.Cech.subsingleton_cohomology_rel_singleton
/-- info: 'TopComb.Cech.subsingleton_cohomology_rel_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_rel_singleton

#check TopComb.Cech.mono_cohomologyMap_fst
/-- info: 'TopComb.Cech.mono_cohomologyMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mono_cohomologyMap_fst

#check TopComb.Cech.mono_cohomologyMap_snd
/-- info: 'TopComb.Cech.mono_cohomologyMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mono_cohomologyMap_snd

#check TopComb.Cech.isIso_cohomologyMap_fst
/-- info: 'TopComb.Cech.isIso_cohomologyMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_fst

#check TopComb.Cech.isIso_cohomologyMap_snd
/-- info: 'TopComb.Cech.isIso_cohomologyMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_snd

#check TopComb.Cech.isEmpty_fixedPoints_of_free
/-- info: 'TopComb.Cech.isEmpty_fixedPoints_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isEmpty_fixedPoints_of_free

#check TopComb.Cech.cohomologyMap_fixedPointsMap_bot
/-- info: 'TopComb.Cech.cohomologyMap_fixedPointsMap_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_fixedPointsMap_bot

#check TopComb.Cech.fixedPointsMap_cohomology_of_free
/-- info: 'TopComb.Cech.fixedPointsMap_cohomology_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsMap_cohomology_of_free

#check TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups_succ
/-- info: 'TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_quotient_cohomology_int_of_pSubgroups_succ

#check TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups_succ
/-- info: 'TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups_succ

#check TopComb.Cech.free_prod_of_free_left
/-- info: 'TopComb.Cech.free_prod_of_free_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.free_prod_of_free_left

#check TopComb.Cech.free_prod_of_free_right
/-- info: 'TopComb.Cech.free_prod_of_free_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.free_prod_of_free_right

#check TopComb.Cech.orbitMap_fst_cohomology_of_free
/-- info: 'TopComb.Cech.orbitMap_fst_cohomology_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_fst_cohomology_of_free

#check TopComb.Cech.orbitMap_snd_cohomology_of_free
/-- info: 'TopComb.Cech.orbitMap_snd_cohomology_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_snd_cohomology_of_free

#check TopComb.Cech.subsingleton_modCohomology_of_int_lt
/-- info: 'TopComb.Cech.subsingleton_modCohomology_of_int_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_modCohomology_of_int_lt

#check TopComb.Cech.orbitMap_fst_intCohomology_of_free
/-- info: 'TopComb.Cech.orbitMap_fst_intCohomology_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_fst_intCohomology_of_free

#check TopComb.Cech.orbitMap_snd_intCohomology_of_free
/-- info: 'TopComb.Cech.orbitMap_snd_intCohomology_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_snd_intCohomology_of_free

#check TopComb.Cech.cohomologyMap_congr_pair
/-- info: 'TopComb.Cech.cohomologyMap_congr_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_congr_pair

#check TopComb.Cech.isIso_cohomologyMap_of_retraction_pair
/-- info: 'TopComb.Cech.isIso_cohomologyMap_of_retraction_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyMap_of_retraction_pair

#check TopComb.Cech.injective_surjective_iff_of_comp
/-- info: 'TopComb.Cech.injective_surjective_iff_of_comp' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_surjective_iff_of_comp

#check TopComb.Cech.subsingleton_cohomology_pair_iff_of_retraction
/-- info: 'TopComb.Cech.subsingleton_cohomology_pair_iff_of_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_pair_iff_of_retraction

#check TopComb.MappingCylinder.mkCyl_mem_pairCyl_iff
/-- info: 'TopComb.MappingCylinder.mkCyl_mem_pairCyl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkCyl_mem_pairCyl_iff

#check TopComb.MappingCylinder.mkBase_mem_pairCyl_iff
/-- info: 'TopComb.MappingCylinder.mkBase_mem_pairCyl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkBase_mem_pairCyl_iff

#check TopComb.MappingCylinder.isClosed_pairCyl
/-- info: 'TopComb.MappingCylinder.isClosed_pairCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isClosed_pairCyl

#check TopComb.MappingCylinder.preimage_incl_pairCyl
/-- info: 'TopComb.MappingCylinder.preimage_incl_pairCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.preimage_incl_pairCyl

#check TopComb.MappingCylinder.proj_mem_of_mem_pairCyl
/-- info: 'TopComb.MappingCylinder.proj_mem_of_mem_pairCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.proj_mem_of_mem_pairCyl

#check TopComb.MappingCylinder.slideMap_mem_pairCyl
/-- info: 'TopComb.MappingCylinder.slideMap_mem_pairCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slideMap_mem_pairCyl

#check TopComb.MappingCylinder.slide_symm_mem_pairCyl
/-- info: 'TopComb.MappingCylinder.slide_symm_mem_pairCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.slide_symm_mem_pairCyl

#check TopComb.MappingCylinder.smul_pairCyl_subset
/-- info: 'TopComb.MappingCylinder.smul_pairCyl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.smul_pairCyl_subset

#check TopComb.Cech.preimage_image_mk_of_smul_subset
/-- info: 'TopComb.Cech.preimage_image_mk_of_smul_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_image_mk_of_smul_subset

#check TopComb.Cech.isClosed_image_mk_of_smul_subset
/-- info: 'TopComb.Cech.isClosed_image_mk_of_smul_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_image_mk_of_smul_subset

#check TopComb.Cech.image_mk_subset_preimage_orbitMap
/-- info: 'TopComb.Cech.image_mk_subset_preimage_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_mk_subset_preimage_orbitMap

#check TopComb.Cech.preimage_val_subset_fixedPointsMap
/-- info: 'TopComb.Cech.preimage_val_subset_fixedPointsMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_val_subset_fixedPointsMap

#check TopComb.Cech.subsingleton_cohomology_mappingCylinder_pair_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_mappingCylinder_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_mappingCylinder_pair_iff

#check TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff

#check TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_pair_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_pair_iff

#check TopComb.Cech.smul_range_incl_union_pairCyl_subset
/-- info: 'TopComb.Cech.smul_range_incl_union_pairCyl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_range_incl_union_pairCyl_subset

#check TopComb.Cech.orbitMap_cohomology_pair_of_pSubgroups
/-- info: 'TopComb.Cech.orbitMap_cohomology_pair_of_pSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_cohomology_pair_of_pSubgroups

#check TopComb.Cech.orbitMap_cohomology_pair_int_of_pSubgroups
/-- info: 'TopComb.Cech.orbitMap_cohomology_pair_int_of_pSubgroups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_cohomology_pair_int_of_pSubgroups

#check TopComb.Cech.prod_univ_subset_preimage_fst
/-- info: 'TopComb.Cech.prod_univ_subset_preimage_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prod_univ_subset_preimage_fst

#check TopComb.Cech.bijective_cohomologyInMap_fst
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_fst

#check TopComb.Cech.bijective_cohomologyMap_fst_pair
/-- info: 'TopComb.Cech.bijective_cohomologyMap_fst_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_fst_pair

#check TopComb.Cech.fixedPointsMap_bot_iff
/-- info: 'TopComb.Cech.fixedPointsMap_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsMap_bot_iff

#check TopComb.Cech.orbitMap_cohomology_pair_int_of_pSubgroups_succ
/-- info: 'TopComb.Cech.orbitMap_cohomology_pair_int_of_pSubgroups_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_cohomology_pair_int_of_pSubgroups_succ

#check TopComb.Cech.smul_fixedPoints_prod_subset
/-- info: 'TopComb.Cech.smul_fixedPoints_prod_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_fixedPoints_prod_subset

#check TopComb.Cech.isClosed_fixedPoints_prod
/-- info: 'TopComb.Cech.isClosed_fixedPoints_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_fixedPoints_prod

#check TopComb.Cech.fixedPointsMap_fst_fixedPoints
/-- info: 'TopComb.Cech.fixedPointsMap_fst_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsMap_fst_fixedPoints

#check TopComb.Cech.orbitMap_fst_fixedPoints_cohomology
/-- info: 'TopComb.Cech.orbitMap_fst_fixedPoints_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_fst_fixedPoints_cohomology

#check TopComb.Cech.orbitMap_fst_fixedPoints_intCohomology
/-- info: 'TopComb.Cech.orbitMap_fst_fixedPoints_intCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitMap_fst_fixedPoints_intCohomology

#check TopComb.Cech.bijective_cohomologyRestriction_fixedPoints_prod
/-- info: 'TopComb.Cech.bijective_cohomologyRestriction_fixedPoints_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyRestriction_fixedPoints_prod
