module

import TopComb.BurnsideRing.BundleRetractPull
import TopComb.BurnsideRing.BundleRetractVector

/-! Axiom checks for locally trivial equivariant bundles in IV (10.21). -/

#check @TopComb.BurnsideRing.BundleAtlas.exists_weights
/--
info: 'TopComb.BurnsideRing.BundleAtlas.exists_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.exists_weights

#check @TopComb.BurnsideRing.BundleAtlas.Weights.incl_apply
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.incl_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.incl_apply

#check @TopComb.BurnsideRing.BundleAtlas.Weights.proj_apply
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.proj_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.proj_apply

#check @TopComb.BurnsideRing.BundleAtlas.Weights.proj_incl
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.proj_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.proj_incl

#check @TopComb.BurnsideRing.BundleAtlas.Weights.presentation
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.presentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.presentation

#check @TopComb.BurnsideRing.MatrixOn.iff_coordinates
/--
info: 'TopComb.BurnsideRing.MatrixOn.iff_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.iff_coordinates

#check @TopComb.BurnsideRing.MatrixOn.mono
/--
info: 'TopComb.BurnsideRing.MatrixOn.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.mono

#check @TopComb.BurnsideRing.MatrixOn.congr
/--
info: 'TopComb.BurnsideRing.MatrixOn.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.congr

#check @TopComb.BurnsideRing.MatrixOn.comp
/--
info: 'TopComb.BurnsideRing.MatrixOn.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.comp

#check @TopComb.BurnsideRing.MatrixOn.const
/--
info: 'TopComb.BurnsideRing.MatrixOn.const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.const

#check @TopComb.BurnsideRing.MatrixOn.pull
/--
info: 'TopComb.BurnsideRing.MatrixOn.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.pull

#check @TopComb.BurnsideRing.MatrixOn.of_apply
/--
info: 'TopComb.BurnsideRing.MatrixOn.of_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.of_apply

#check @TopComb.BurnsideRing.MatrixOn.apply
/--
info: 'TopComb.BurnsideRing.MatrixOn.apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixOn.apply

#check @TopComb.BurnsideRing.BundleAtlas.localCoord_frame
/--
info: 'TopComb.BurnsideRing.BundleAtlas.localCoord_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.localCoord_frame

#check @TopComb.BurnsideRing.BundleAtlas.localFrame_coord
/--
info: 'TopComb.BurnsideRing.BundleAtlas.localFrame_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.localFrame_coord

#check @TopComb.BurnsideRing.BundleAtlas.coord_map_eq
/--
info: 'TopComb.BurnsideRing.BundleAtlas.coord_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.coord_map_eq

#check @TopComb.BurnsideRing.BundleAtlas.localMap_id
/--
info: 'TopComb.BurnsideRing.BundleAtlas.localMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.localMap_id

#check @TopComb.BurnsideRing.BundleAtlas.regular_iff_localMap
/--
info: 'TopComb.BurnsideRing.BundleAtlas.regular_iff_localMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.regular_iff_localMap

#check @TopComb.BurnsideRing.BundleAtlas.continuous_inverse_action
/--
info: 'TopComb.BurnsideRing.BundleAtlas.continuous_inverse_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.continuous_inverse_action

#check @TopComb.BurnsideRing.BundleAtlas.Weights.weighted_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.weighted_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.weighted_continuous

#check @TopComb.BurnsideRing.BundleAtlas.Weights.embed_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.embed_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.embed_continuous

#check @TopComb.BurnsideRing.BundleAtlas.Weights.average_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.average_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.average_continuous

#check @TopComb.BurnsideRing.BundleAtlas.Weights.realizes
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.realizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.realizes

#check @TopComb.BurnsideRing.BundleAtlas.Weights.regular
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.regular

#check @TopComb.BurnsideRing.BundleAtlas.Weights.equivariant
/--
info: 'TopComb.BurnsideRing.BundleAtlas.Weights.equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.Weights.equivariant

#check @TopComb.BurnsideRing.BundleAtlas.equivariant
/--
info: 'TopComb.BurnsideRing.BundleAtlas.equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.equivariant

#check @TopComb.BurnsideRing.BundleAtlas.equivariant_family
/--
info: 'TopComb.BurnsideRing.BundleAtlas.equivariant_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.equivariant_family

#check @TopComb.BurnsideRing.BundleAtlas.realizes_equivariant
/--
info: 'TopComb.BurnsideRing.BundleAtlas.realizes_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.realizes_equivariant

#check @TopComb.BurnsideRing.BundleAtlas.regular_equivariant_iff
/--
info: 'TopComb.BurnsideRing.BundleAtlas.regular_equivariant_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.regular_equivariant_iff

#check @TopComb.BurnsideRing.BundleAtlas.homEquiv
/--
info: 'TopComb.BurnsideRing.BundleAtlas.homEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.homEquiv

#check @TopComb.BurnsideRing.BundleAtlas.kClass
/--
info: 'TopComb.BurnsideRing.BundleAtlas.kClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.kClass

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.split
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.split

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.project_sq
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.project_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.project_sq

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.project_matrix
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.project_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.project_matrix

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.move_matrix
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.move_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.move_matrix

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.isOpen_domain
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.isOpen_domain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.isOpen_domain

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.mem_domain
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.mem_domain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.mem_domain

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.move_back
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.move_back' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.move_back

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.back_move
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.back_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.back_move

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.back_matrix
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.back_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.back_matrix

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.move_intertwines
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.move_intertwines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.move_intertwines

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.back_intertwines
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.back_intertwines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.back_intertwines

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.frame_inc
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.frame_inc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.frame_inc

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.frame_coord
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.frame_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.frame_coord

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.coord_frame
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.coord_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.coord_frame

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.frame_matrix
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.frame_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.frame_matrix

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.coord_matrix
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.coord_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.coord_matrix

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.action_eq
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.action_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.action_eq

#check @TopComb.BurnsideRing.ContinuousBundle.Charts.action_matrix
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.Charts.action_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.Charts.action_matrix

#check @TopComb.BurnsideRing.ContinuousBundle.atlas
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.atlas' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.atlas

#check @TopComb.BurnsideRing.ContinuousBundle.realizes_atlas
/--
info: 'TopComb.BurnsideRing.ContinuousBundle.realizes_atlas' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ContinuousBundle.realizes_atlas

#check @TopComb.BurnsideRing.BundleAtlas.isoOfLocal
/--
info: 'TopComb.BurnsideRing.BundleAtlas.isoOfLocal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.isoOfLocal

#check @TopComb.BurnsideRing.BundleAtlas.weightsIso
/--
info: 'TopComb.BurnsideRing.BundleAtlas.weightsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.weightsIso

#check @TopComb.BurnsideRing.BundleAtlas.kClass_of_realizes
/--
info: 'TopComb.BurnsideRing.BundleAtlas.kClass_of_realizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.kClass_of_realizes

#check @TopComb.BurnsideRing.BundleAtlas.kClass_congr
/--
info: 'TopComb.BurnsideRing.BundleAtlas.kClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.kClass_congr

#check @TopComb.BurnsideRing.AtlasBundle.toRetract
/--
info: 'TopComb.BurnsideRing.AtlasBundle.toRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.AtlasBundle.toRetract

#check @TopComb.BurnsideRing.AtlasBundle.fromRetract
/--
info: 'TopComb.BurnsideRing.AtlasBundle.fromRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.AtlasBundle.fromRetract

#check @TopComb.BurnsideRing.AtlasBundle.roundTrip
/--
info: 'TopComb.BurnsideRing.AtlasBundle.roundTrip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.AtlasBundle.roundTrip

#check @TopComb.BurnsideRing.AtlasBundle.equivalence
/--
info: 'TopComb.BurnsideRing.AtlasBundle.equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.AtlasBundle.equivalence

#check @TopComb.BurnsideRing.AtlasBundle.tensor_family
/--
info: 'TopComb.BurnsideRing.AtlasBundle.tensor_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.AtlasBundle.tensor_family

#check @TopComb.BurnsideRing.AtlasBundle.unit_family
/--
info: 'TopComb.BurnsideRing.AtlasBundle.unit_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.AtlasBundle.unit_family

#check @TopComb.BurnsideRing.atlasKEquiv
/--
info: 'TopComb.BurnsideRing.atlasKEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atlasKEquiv

#check @TopComb.BurnsideRing.atlasKEquiv_of
/--
info: 'TopComb.BurnsideRing.atlasKEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atlasKEquiv_of

#check @TopComb.BurnsideRing.productAtlasK
/--
info: 'TopComb.BurnsideRing.productAtlasK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.productAtlasK

#check @TopComb.BurnsideRing.productAtlasK_of
/--
info: 'TopComb.BurnsideRing.productAtlasK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.productAtlasK_of

#check @TopComb.BurnsideRing.atlasKCartanEquiv
/--
info: 'TopComb.BurnsideRing.atlasKCartanEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atlasKCartanEquiv

#check @TopComb.BurnsideRing.atlasKCartanEquiv_apply
/--
info: 'TopComb.BurnsideRing.atlasKCartanEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atlasKCartanEquiv_apply

#check @TopComb.BurnsideRing.BundleAtlas.pull
/--
info: 'TopComb.BurnsideRing.BundleAtlas.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.pull

#check @TopComb.BurnsideRing.BundleAtlas.realizes_pull
/--
info: 'TopComb.BurnsideRing.BundleAtlas.realizes_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.realizes_pull

#check @TopComb.BurnsideRing.BundleAtlas.kClass_pull
/--
info: 'TopComb.BurnsideRing.BundleAtlas.kClass_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.kClass_pull

#check @TopComb.BurnsideRing.pullAtlasK
/--
info: 'TopComb.BurnsideRing.pullAtlasK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullAtlasK

#check @TopComb.BurnsideRing.atlasKEquiv_pull
/--
info: 'TopComb.BurnsideRing.atlasKEquiv_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atlasKEquiv_pull

#check @TopComb.BurnsideRing.pullAtlasK_of
/--
info: 'TopComb.BurnsideRing.pullAtlasK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullAtlasK_of

#check @TopComb.BurnsideRing.pullAtlasK_product
/--
info: 'TopComb.BurnsideRing.pullAtlasK_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullAtlasK_product

#check @TopComb.BurnsideRing.pullAtlasKLinear
/--
info: 'TopComb.BurnsideRing.pullAtlasKLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullAtlasKLinear

#check @TopComb.BurnsideRing.atlasKCartanEquiv_natural
/--
info: 'TopComb.BurnsideRing.atlasKCartanEquiv_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atlasKCartanEquiv_natural

#check @TopComb.BurnsideRing.pullAtlasK_homotopy
/--
info: 'TopComb.BurnsideRing.pullAtlasK_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullAtlasK_homotopy

#check @TopComb.BurnsideRing.BundleAtlas.vectorFrame_coord
/--
info: 'TopComb.BurnsideRing.BundleAtlas.vectorFrame_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.vectorFrame_coord

#check @TopComb.BurnsideRing.BundleAtlas.vectorCoord_frame
/--
info: 'TopComb.BurnsideRing.BundleAtlas.vectorCoord_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.vectorCoord_frame

#check @TopComb.BurnsideRing.BundleAtlas.vectorCoord_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.vectorCoord_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.vectorCoord_continuous

#check @TopComb.BurnsideRing.BundleAtlas.vectorFrame_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.vectorFrame_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.vectorFrame_continuous

#check @TopComb.BurnsideRing.BundleAtlas.vectorFrame_section
/--
info: 'TopComb.BurnsideRing.BundleAtlas.vectorFrame_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.vectorFrame_section

#check @TopComb.BurnsideRing.BundleAtlas.ofVectorBundle
/--
info: 'TopComb.BurnsideRing.BundleAtlas.ofVectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.ofVectorBundle

#check @TopComb.BurnsideRing.BundleAtlas.localMap_iff_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.localMap_iff_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.localMap_iff_continuous

#check @TopComb.BurnsideRing.BundleAtlas.regular_iff_continuous
/--
info: 'TopComb.BurnsideRing.BundleAtlas.regular_iff_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.regular_iff_continuous

#check @TopComb.BurnsideRing.BundleAtlas.insertTotal
/--
info: 'TopComb.BurnsideRing.BundleAtlas.insertTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.insertTotal

#check @TopComb.BurnsideRing.BundleAtlas.projectTotal
/--
info: 'TopComb.BurnsideRing.BundleAtlas.projectTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.projectTotal

#check @TopComb.BurnsideRing.BundleAtlas.project_insert
/--
info: 'TopComb.BurnsideRing.BundleAtlas.project_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.project_insert

#check @TopComb.BurnsideRing.BundleAtlas.insert_action
/--
info: 'TopComb.BurnsideRing.BundleAtlas.insert_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.insert_action

#check @TopComb.BurnsideRing.BundleAtlas.project_action
/--
info: 'TopComb.BurnsideRing.BundleAtlas.project_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.project_action

#check @TopComb.BurnsideRing.BundleAtlas.continuous_insert
/--
info: 'TopComb.BurnsideRing.BundleAtlas.continuous_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.continuous_insert

#check @TopComb.BurnsideRing.BundleAtlas.continuous_project
/--
info: 'TopComb.BurnsideRing.BundleAtlas.continuous_project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.continuous_project

#check @TopComb.BurnsideRing.BundleAtlas.isEmbedding_insert
/--
info: 'TopComb.BurnsideRing.BundleAtlas.isEmbedding_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.BundleAtlas.isEmbedding_insert
