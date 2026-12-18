module

import TopComb.Manifold.OrientationCover
import TopComb.TransformationGroups.OrientationLift

/-! # Axiom audit of the library: the orientation double cover of a topological manifold

Prints the statements of `TopComb.Manifold.OrientationCover` (the orientation double cover of a
topological manifold, built from local homology) and `TopComb.TransformationGroups.OrientationLift`
(lifting group actions to it, for Bredon's Corollary I.9.4) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrientationCover.lean`. -/

#check TopComb.localOrientationCorr
/-- info: 'TopComb.localOrientationCorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr

#check TopComb.localOrientationCorr_apply
/-- info: 'TopComb.localOrientationCorr_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr_apply

#check TopComb.localOrientationCorr_symm
/-- info: 'TopComb.localOrientationCorr_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr_symm

#check TopComb.localOrientationCorr_neg
/-- info: 'TopComb.localOrientationCorr_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr_neg

#check TopComb.localOrientationCorr_comp_right
/-- info: 'TopComb.localOrientationCorr_comp_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr_comp_right

#check TopComb.localOrientationCorr_comp_left
/-- info: 'TopComb.localOrientationCorr_comp_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr_comp_left

#check TopComb.localOrientationCorr_comp_left'
/-- info: 'TopComb.localOrientationCorr_comp_left'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationCorr_comp_left'

#check TopComb.localOrientationTransport_localOrientationEquiv
/-- info: 'TopComb.localOrientationTransport_localOrientationEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationTransport_localOrientationEquiv

#check TopComb.localOrientationTransport_localOrientationCorr
/-- info: 'TopComb.localOrientationTransport_localOrientationCorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localOrientationTransport_localOrientationCorr

#check TopComb.homologicalOrientationOfLocal
/-- info: 'TopComb.homologicalOrientationOfLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologicalOrientationOfLocal

#check TopComb.OrientationCover.LH
/-- info: 'TopComb.OrientationCover.LH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.LH

#check TopComb.OrientationCover.res
/-- info: 'TopComb.OrientationCover.res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.res

#check TopComb.OrientationCover.res_restrict
/-- info: 'TopComb.OrientationCover.res_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.res_restrict

#check TopComb.OrientationCover.res_neg
/-- info: 'TopComb.OrientationCover.res_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.res_neg

#check TopComb.OrientationCover.sheet
/-- info: 'TopComb.OrientationCover.sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.sheet

#check TopComb.OrientationCover.generatingSets
/-- info: 'TopComb.OrientationCover.generatingSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.generatingSets

#check TopComb.OrientationCover.instTopologicalSpace
/-- info: 'TopComb.OrientationCover.instTopologicalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.instTopologicalSpace

#check TopComb.OrientationCover.isOpen_preimage_proj
/-- info: 'TopComb.OrientationCover.isOpen_preimage_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.isOpen_preimage_proj

#check TopComb.OrientationCover.isOpen_sheet
/-- info: 'TopComb.OrientationCover.isOpen_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.isOpen_sheet

#check TopComb.OrientationCover.continuous_proj
/-- info: 'TopComb.OrientationCover.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuous_proj

#check TopComb.OrientationCover.mk_eq_mk
/-- info: 'TopComb.OrientationCover.mk_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.mk_eq_mk

#check TopComb.OrientationCover.injOn_proj_sheet
/-- info: 'TopComb.OrientationCover.injOn_proj_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.injOn_proj_sheet

#check TopComb.OrientationCover.IsChartBall
/-- info: 'TopComb.OrientationCover.IsChartBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.IsChartBall

#check TopComb.OrientationCover.exists_isChartBall
/-- info: 'TopComb.OrientationCover.exists_isChartBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.exists_isChartBall

#check TopComb.OrientationCover.IsChartBall.isIso
/-- info: 'TopComb.OrientationCover.IsChartBall.isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.IsChartBall.isIso

#check TopComb.OrientationCover.IsChartBall.res_injective
/-- info: 'TopComb.OrientationCover.IsChartBall.res_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.IsChartBall.res_injective

#check TopComb.OrientationCover.IsChartBall.joinedIn
/-- info: 'TopComb.OrientationCover.IsChartBall.joinedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.IsChartBall.joinedIn

#check TopComb.OrientationCover.IsChartBall.localHomologyTransport_res
/-- info: 'TopComb.OrientationCover.IsChartBall.localHomologyTransport_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.IsChartBall.localHomologyTransport_res

#check TopComb.OrientationCover.classOf
/-- info: 'TopComb.OrientationCover.classOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.classOf

#check TopComb.OrientationCover.res_classOf
/-- info: 'TopComb.OrientationCover.res_classOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.res_classOf

#check TopComb.OrientationCover.isLocalOrientation_res_classOf
/-- info: 'TopComb.OrientationCover.isLocalOrientation_res_classOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.isLocalOrientation_res_classOf

#check TopComb.OrientationCover.sectionOf
/-- info: 'TopComb.OrientationCover.sectionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.sectionOf

#check TopComb.OrientationCover.sectionOf_of_mem
/-- info: 'TopComb.OrientationCover.sectionOf_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.sectionOf_of_mem

#check TopComb.OrientationCover.eventually_res_eq
/-- info: 'TopComb.OrientationCover.eventually_res_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.eventually_res_eq

#check TopComb.OrientationCover.exists_mem_sheet
/-- info: 'TopComb.OrientationCover.exists_mem_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.exists_mem_sheet

#check TopComb.OrientationCover.continuousAt_of_eventually_mem_sheet
/-- info: 'TopComb.OrientationCover.continuousAt_of_eventually_mem_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuousAt_of_eventually_mem_sheet

#check TopComb.OrientationCover.continuous_of_forall_eventually_mem_sheet
/-- info: 'TopComb.OrientationCover.continuous_of_forall_eventually_mem_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuous_of_forall_eventually_mem_sheet

#check TopComb.OrientationCover.continuousOn_sectionOf
/-- info: 'TopComb.OrientationCover.continuousOn_sectionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuousOn_sectionOf

#check TopComb.OrientationCover.locallyConnectedSpace
/-- info: 'TopComb.OrientationCover.locallyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.locallyConnectedSpace

#check TopComb.OrientationCover.isCoveringMap_proj
/-- info: 'TopComb.OrientationCover.isCoveringMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.isCoveringMap_proj

#check TopComb.OrientationCover.instT2Space
/-- info: 'TopComb.OrientationCover.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.instT2Space

#check TopComb.OrientationCover.instChartedSpace
/-- info: 'TopComb.OrientationCover.instChartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.instChartedSpace

#check TopComb.OrientationCover.chartAt_apply
/-- info: 'TopComb.OrientationCover.chartAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.chartAt_apply

#check TopComb.OrientationCover.nonempty_localOrientation
/-- info: 'TopComb.OrientationCover.nonempty_localOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.nonempty_localOrientation

#check TopComb.OrientationCover.surjective_proj
/-- info: 'TopComb.OrientationCover.surjective_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.surjective_proj

#check TopComb.OrientationCover.localOrientation_eq_or_eq_neg
/-- info: 'TopComb.OrientationCover.localOrientation_eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.localOrientation_eq_or_eq_neg

#check TopComb.OrientationCover.localOrientation_neg_ne
/-- info: 'TopComb.OrientationCover.localOrientation_neg_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.localOrientation_neg_ne

#check TopComb.OrientationCover.neg_preimage_sheet
/-- info: 'TopComb.OrientationCover.neg_preimage_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.neg_preimage_sheet

#check TopComb.OrientationCover.continuous_neg_orientation
/-- info: 'TopComb.OrientationCover.continuous_neg_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuous_neg_orientation

#check TopComb.OrientationCover.deck
/-- info: 'TopComb.OrientationCover.deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.deck

#check TopComb.OrientationCover.deck_apply
/-- info: 'TopComb.OrientationCover.deck_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.deck_apply

#check TopComb.OrientationCover.proj_deck
/-- info: 'TopComb.OrientationCover.proj_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.proj_deck

#check TopComb.OrientationCover.orientation_deck
/-- info: 'TopComb.OrientationCover.orientation_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientation_deck

#check TopComb.OrientationCover.deck_deck
/-- info: 'TopComb.OrientationCover.deck_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.deck_deck

#check TopComb.OrientationCover.deck_ne_self
/-- info: 'TopComb.OrientationCover.deck_ne_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.deck_ne_self

#check TopComb.OrientationCover.eq_or_eq_deck
/-- info: 'TopComb.OrientationCover.eq_or_eq_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.eq_or_eq_deck

#check TopComb.OrientationCover.natCard_fiber
/-- info: 'TopComb.OrientationCover.natCard_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.natCard_fiber

#check TopComb.OrientationCover.lift
/-- info: 'TopComb.OrientationCover.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift

#check TopComb.OrientationCover.proj_lift
/-- info: 'TopComb.OrientationCover.proj_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.proj_lift

#check TopComb.OrientationCover.orientation_lift
/-- info: 'TopComb.OrientationCover.orientation_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientation_lift

#check TopComb.OrientationCover.lift_congr
/-- info: 'TopComb.OrientationCover.lift_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_congr

#check TopComb.OrientationCover.lift_id
/-- info: 'TopComb.OrientationCover.lift_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_id

#check TopComb.OrientationCover.lift_comp
/-- info: 'TopComb.OrientationCover.lift_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_comp

#check TopComb.OrientationCover.lift_deck
/-- info: 'TopComb.OrientationCover.lift_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_deck

#check TopComb.OrientationCover.lift_mem_sheet_of_preimage_subset
/-- info: 'TopComb.OrientationCover.lift_mem_sheet_of_preimage_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_mem_sheet_of_preimage_subset

#check TopComb.OrientationCover.lift_mem_sheet
/-- info: 'TopComb.OrientationCover.lift_mem_sheet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.lift_mem_sheet

#check TopComb.OrientationCover.continuous_lift
/-- info: 'TopComb.OrientationCover.continuous_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuous_lift

#check TopComb.OrientationCover.liftHomeomorph
/-- info: 'TopComb.OrientationCover.liftHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.liftHomeomorph

#check TopComb.OrientationCover.liftHomeomorph_apply
/-- info: 'TopComb.OrientationCover.liftHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.liftHomeomorph_apply

#check TopComb.OrientationCover.isOpenEmbedding_proj_restrict
/-- info: 'TopComb.OrientationCover.isOpenEmbedding_proj_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.isOpenEmbedding_proj_restrict

#check TopComb.OrientationCover.exists_isOpen_injOn
/-- info: 'TopComb.OrientationCover.exists_isOpen_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.exists_isOpen_injOn

#check TopComb.OrientationCover.corrOn
/-- info: 'TopComb.OrientationCover.corrOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.corrOn

#check TopComb.OrientationCover.corrOn_eq_of_subset
/-- info: 'TopComb.OrientationCover.corrOn_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.corrOn_eq_of_subset

#check TopComb.OrientationCover.corrOn_eq
/-- info: 'TopComb.OrientationCover.corrOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.corrOn_eq

#check TopComb.OrientationCover.orientationCorr
/-- info: 'TopComb.OrientationCover.orientationCorr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientationCorr

#check TopComb.OrientationCover.orientationCorr_eq
/-- info: 'TopComb.OrientationCover.orientationCorr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientationCorr_eq

#check TopComb.OrientationCover.canonicalOrientation
/-- info: 'TopComb.OrientationCover.canonicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.canonicalOrientation

#check TopComb.OrientationCover.canonicalOrientation_apply
/-- info: 'TopComb.OrientationCover.canonicalOrientation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.canonicalOrientation_apply

#check TopComb.OrientationCover.orientationCorr_canonicalOrientation
/-- info: 'TopComb.OrientationCover.orientationCorr_canonicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientationCorr_canonicalOrientation

#check TopComb.OrientationCover.orientationCorr_neg
/-- info: 'TopComb.OrientationCover.orientationCorr_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientationCorr_neg

#check TopComb.OrientationCover.orientationCorr_naturality
/-- info: 'TopComb.OrientationCover.orientationCorr_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.orientationCorr_naturality

#check TopComb.OrientationCover.comap_deck_canonicalOrientation
/-- info: 'TopComb.OrientationCover.comap_deck_canonicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.comap_deck_canonicalOrientation

#check TopComb.OrientationCover.comap_liftHomeomorph_canonicalOrientation
/-- info: 'TopComb.OrientationCover.comap_liftHomeomorph_canonicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.comap_liftHomeomorph_canonicalOrientation

#check TopComb.OrientationCover.continuous_mk_homologicalOrientation
/-- info: 'TopComb.OrientationCover.continuous_mk_homologicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.continuous_mk_homologicalOrientation

#check TopComb.OrientationCover.homologicalOrientationOfContinuous
/-- info: 'TopComb.OrientationCover.homologicalOrientationOfContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.homologicalOrientationOfContinuous

#check TopComb.OrientationCover.homologicalOrientationOfContinuous_apply
/-- info: 'TopComb.OrientationCover.homologicalOrientationOfContinuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.homologicalOrientationOfContinuous_apply

#check TopComb.OrientationCover.eq_empty_or_eq_univ_of_isClopen_of_forall_deck_mem
/-- info: 'TopComb.OrientationCover.eq_empty_or_eq_univ_of_isClopen_of_forall_deck_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.eq_empty_or_eq_univ_of_isClopen_of_forall_deck_mem

#check TopComb.OrientationCover.deck_mem_iff_notMem_of_isClopen
/-- info: 'TopComb.OrientationCover.deck_mem_iff_notMem_of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.deck_mem_iff_notMem_of_isClopen

#check TopComb.OrientationCover.nonempty_homologicalOrientation_iff_not_connectedSpace
/-- info: 'TopComb.OrientationCover.nonempty_homologicalOrientation_iff_not_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.nonempty_homologicalOrientation_iff_not_connectedSpace

#check TopComb.OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation
/-- info: 'TopComb.OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.connectedSpace_iff_isEmpty_homologicalOrientation

#check TopComb.OrientationCover.eq_of_comap_canonicalOrientation_eq
/-- info: 'TopComb.OrientationCover.eq_of_comap_canonicalOrientation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.eq_of_comap_canonicalOrientation_eq

#check TopComb.OrientationCover.comap_eq_self_iff_comap_canonicalOrientation_eq
/-- info: 'TopComb.OrientationCover.comap_eq_self_iff_comap_canonicalOrientation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.comap_eq_self_iff_comap_canonicalOrientation_eq

#check TopComb.OrientationCover.instMulAction
/-- info: 'TopComb.OrientationCover.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.instMulAction

#check TopComb.OrientationCover.smul_def
/-- info: 'TopComb.OrientationCover.smul_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.smul_def

#check TopComb.OrientationCover.proj_smul
/-- info: 'TopComb.OrientationCover.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.proj_smul

#check TopComb.OrientationCover.smul_deck
/-- info: 'TopComb.OrientationCover.smul_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.smul_deck

#check TopComb.OrientationCover.smul_eq_liftHomeomorph
/-- info: 'TopComb.OrientationCover.smul_eq_liftHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.smul_eq_liftHomeomorph

#check TopComb.OrientationCover.isOpenEmbedding_smul
/-- info: 'TopComb.OrientationCover.isOpenEmbedding_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.isOpenEmbedding_smul

#check TopComb.OrientationCover.comap_smul_canonicalOrientation
/-- info: 'TopComb.OrientationCover.comap_smul_canonicalOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.comap_smul_canonicalOrientation

#check TopComb.OrientationCover.eq_smul_of_comap_eq
/-- info: 'TopComb.OrientationCover.eq_smul_of_comap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.eq_smul_of_comap_eq

#check TopComb.OrientationCover.instContinuousSMul
/-- info: 'TopComb.OrientationCover.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCover.instContinuousSMul
