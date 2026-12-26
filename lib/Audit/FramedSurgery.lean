module

import TopComb.FramedSurgery.Collar
import TopComb.FramedSurgery.CollarFrames
import TopComb.FramedSurgery.CoreComplement
import TopComb.FramedSurgery.Embeddings
import TopComb.FramedSurgery.Filling
import TopComb.FramedSurgery.FillingReplacement
import TopComb.FramedSurgery.FiniteGeneration
import TopComb.FramedSurgery.FrameHomotopy
import TopComb.FramedSurgery.FramedTubes
import TopComb.FramedSurgery.FramingUnion
import TopComb.FramedSurgery.GeneralPosition
import TopComb.FramedSurgery.HighlyConnected
import TopComb.FramedSurgery.HomotopyGroups
import TopComb.FramedSurgery.Index
import TopComb.FramedSurgery.NormalFrames
import TopComb.FramedSurgery.OpenCoverHomology
import TopComb.FramedSurgery.OpenUnion
import TopComb.FramedSurgery.Operation
import TopComb.FramedSurgery.ReplacementFraming
import TopComb.FramedSurgery.SphereFramings
import TopComb.FramedSurgery.SphereTubes

/-! # Axiom audit of the library: surgery on framed manifolds

Prints the statements on framed fillings and on the replacement of tubes of embedded spheres that
are used for Section VI.9 of Bredon's *Introduction to Compact Transformation Groups* and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/FramedSurgery.lean`. -/

#check TopComb.FramedSurgery.exists_openUnion
/-- info: 'TopComb.FramedSurgery.exists_openUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_openUnion

#check TopComb.FramedSurgery.exists_vectorModel
/-- info: 'TopComb.FramedSurgery.exists_vectorModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_vectorModel

#check TopComb.FramedSurgery.IsSphereTube.exists_replacement
/-- info: 'TopComb.FramedSurgery.IsSphereTube.exists_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsSphereTube.exists_replacement

#check TopComb.FramedSurgery.IsReplacement.exists_collar
/-- info: 'TopComb.FramedSurgery.IsReplacement.exists_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.exists_collar

#check TopComb.FramedSurgery.hasFraming_of_framingsAgree
/-- info: 'TopComb.FramedSurgery.hasFraming_of_framingsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.hasFraming_of_framingsAgree

#check TopComb.FramedSurgery.pairIndex_eq_of_framingsAgree
/-- info: 'TopComb.FramedSurgery.pairIndex_eq_of_framingsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.pairIndex_eq_of_framingsAgree

#check TopComb.FramedSurgery.exists_inter_of_eq_zero
/-- info: 'TopComb.FramedSurgery.exists_inter_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_inter_of_eq_zero

#check TopComb.FramedSurgery.homMap_eq_zero_of_cover
/-- info: 'TopComb.FramedSurgery.homMap_eq_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.homMap_eq_zero_of_cover

#check TopComb.FramedSurgery.homology_prod_sphere_eq_zero
/-- info: 'TopComb.FramedSurgery.homology_prod_sphere_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.homology_prod_sphere_eq_zero

#check TopComb.FramedSurgery.exists_hasBoundaryValue
/-- info: 'TopComb.FramedSurgery.exists_hasBoundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_hasBoundaryValue

#check TopComb.FramedSurgery.homMap_eq_zero_of_boundary
/-- info: 'TopComb.FramedSurgery.homMap_eq_zero_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.homMap_eq_zero_of_boundary

#check TopComb.FramedSurgery.homotopic_param
/-- info: 'TopComb.FramedSurgery.homotopic_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.homotopic_param

#check TopComb.FramedSurgery.FramedFilling.exists_functional
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_functional

#check TopComb.FramedSurgery.FramedFilling.index_eq_pairIndex
/-- info: 'TopComb.FramedSurgery.FramedFilling.index_eq_pairIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.index_eq_pairIndex

#check TopComb.FramedSurgery.FramedFilling.index_eq_index
/-- info: 'TopComb.FramedSurgery.FramedFilling.index_eq_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.index_eq_index

#check TopComb.FramedSurgery.FramedFilling.agree_shrink
/-- info: 'TopComb.FramedSurgery.FramedFilling.agree_shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.agree_shrink

#check TopComb.FramedSurgery.isFraming_pullback
/-- info: 'TopComb.FramedSurgery.isFraming_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.isFraming_pullback

#check TopComb.FramedSurgery.exists_framing_push
/-- info: 'TopComb.FramedSurgery.exists_framing_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_framing_push

#check TopComb.FramedSurgery.exists_framing_of_union
/-- info: 'TopComb.FramedSurgery.exists_framing_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_framing_of_union

#check TopComb.FramedSurgery.isFraming_coreFraming
/-- info: 'TopComb.FramedSurgery.isFraming_coreFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.isFraming_coreFraming

#check TopComb.FramedSurgery.isFraming_cocoreFraming
/-- info: 'TopComb.FramedSurgery.isFraming_cocoreFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.isFraming_cocoreFraming

#check TopComb.FramedSurgery.isContinuousFamily_planeRotation
/-- info: 'TopComb.FramedSurgery.isContinuousFamily_planeRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.isContinuousFamily_planeRotation

#check TopComb.FramedSurgery.cocoreFraming_polarMap
/-- info: 'TopComb.FramedSurgery.cocoreFraming_polarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.cocoreFraming_polarMap

#check TopComb.FramedSurgery.IsReplacement.exists_framing
/-- info: 'TopComb.FramedSurgery.IsReplacement.exists_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.exists_framing

#check TopComb.FramedSurgery.exists_linearIndependent_homotopy
/-- info: 'TopComb.FramedSurgery.exists_linearIndependent_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_linearIndependent_homotopy

#check TopComb.FramedSurgery.exists_isotopy_lift
/-- info: 'TopComb.FramedSurgery.exists_isotopy_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_isotopy_lift

#check TopComb.FramedSurgery.exists_injective_homotopy
/-- info: 'TopComb.FramedSurgery.exists_injective_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_injective_homotopy

#check TopComb.FramedSurgery.exists_family_extension
/-- info: 'TopComb.FramedSurgery.exists_family_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_family_extension

#check TopComb.FramedSurgery.IsNullFamily.of_homotopy
/-- info: 'TopComb.FramedSurgery.IsNullFamily.of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsNullFamily.of_homotopy

#check TopComb.FramedSurgery.exists_normal_frame
/-- info: 'TopComb.FramedSurgery.exists_normal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_normal_frame

#check TopComb.FramedSurgery.IsSphereTube.isFramedTube
/-- info: 'TopComb.FramedSurgery.IsSphereTube.isFramedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsSphereTube.isFramedTube

#check TopComb.FramedSurgery.exists_euclidean_retraction
/-- info: 'TopComb.FramedSurgery.exists_euclidean_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_euclidean_retraction

#check TopComb.FramedSurgery.exists_isSphereTube
/-- info: 'TopComb.FramedSurgery.exists_isSphereTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_isSphereTube

#check TopComb.FramedSurgery.exists_framed_tube
/-- info: 'TopComb.FramedSurgery.exists_framed_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_framed_tube

#check TopComb.FramedSurgery.isPreconnected_compl_core
/-- info: 'TopComb.FramedSurgery.isPreconnected_compl_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.isPreconnected_compl_core

#check TopComb.FramedSurgery.isNConnected_compl_core
/-- info: 'TopComb.FramedSurgery.isNConnected_compl_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.isNConnected_compl_core

#check TopComb.FramedSurgery.IsSphereTube.pathConnectedSpace_compl
/-- info: 'TopComb.FramedSurgery.IsSphereTube.pathConnectedSpace_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsSphereTube.pathConnectedSpace_compl

#check TopComb.FramedSurgery.IsSphereTube.isNConnected_val
/-- info: 'TopComb.FramedSurgery.IsSphereTube.isNConnected_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsSphereTube.isNConnected_val

#check TopComb.FramedSurgery.IsReplacement.isNConnected_left
/-- info: 'TopComb.FramedSurgery.IsReplacement.isNConnected_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.isNConnected_left

#check TopComb.FramedSurgery.IsReplacement.isNConnected
/-- info: 'TopComb.FramedSurgery.IsReplacement.isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.isNConnected

#check TopComb.FramedSurgery.IsReplacement.pathConnectedSpace
/-- info: 'TopComb.FramedSurgery.IsReplacement.pathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.pathConnectedSpace

#check TopComb.FramedSurgery.IsReplacement.nullhomotopic_parallel
/-- info: 'TopComb.FramedSurgery.IsReplacement.nullhomotopic_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.nullhomotopic_parallel

#check TopComb.FramedSurgery.IsReplacement.nullhomotopic_of_homotopic
/-- info: 'TopComb.FramedSurgery.IsReplacement.nullhomotopic_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.nullhomotopic_of_homotopic

#check TopComb.FramedSurgery.IsReplacement.exists_quotient
/-- info: 'TopComb.FramedSurgery.IsReplacement.exists_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.exists_quotient

#check TopComb.FramedSurgery.smoothDimLE_double
/-- info: 'TopComb.FramedSurgery.smoothDimLE_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.smoothDimLE_double

#check TopComb.FramedSurgery.smoothDimLE_critical
/-- info: 'TopComb.FramedSurgery.smoothDimLE_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.smoothDimLE_critical

#check TopComb.FramedSurgery.smoothDimLE_point
/-- info: 'TopComb.FramedSurgery.smoothDimLE_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.smoothDimLE_point

#check TopComb.FramedSurgery.exists_submersive_retraction
/-- info: 'TopComb.FramedSurgery.exists_submersive_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_submersive_retraction

#check TopComb.FramedSurgery.exists_embedding
/-- info: 'TopComb.FramedSurgery.exists_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_embedding

#check TopComb.FramedSurgery.exists_sphere_embedding
/-- info: 'TopComb.FramedSurgery.exists_sphere_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_sphere_embedding

#check TopComb.FramedSurgery.IsReplacement.homMap_left_eq_zero
/-- info: 'TopComb.FramedSurgery.IsReplacement.homMap_left_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.IsReplacement.homMap_left_eq_zero

#check TopComb.FramedSurgery.FramedFilling.exists_replacement
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_replacement

#check TopComb.FramedSurgery.FramedFilling.exists_replacement_index
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_replacement_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_replacement_index

#check TopComb.FramedSurgery.fg_fundamentalGroup
/-- info: 'TopComb.FramedSurgery.fg_fundamentalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.fg_fundamentalGroup

#check TopComb.FramedSurgery.exists_collar_retraction
/-- info: 'TopComb.FramedSurgery.exists_collar_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_collar_retraction

#check TopComb.FramedSurgery.exists_superset_finiteCWType
/-- info: 'TopComb.FramedSurgery.exists_superset_finiteCWType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.exists_superset_finiteCWType

#check TopComb.FramedSurgery.finite_homology_of_deformation
/-- info: 'TopComb.FramedSurgery.finite_homology_of_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.finite_homology_of_deformation

#check TopComb.FramedSurgery.fg_homotopyGroup_of_deformation
/-- info: 'TopComb.FramedSurgery.fg_homotopyGroup_of_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.fg_homotopyGroup_of_deformation

#check TopComb.FramedSurgery.FramedFilling.exists_kill
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_kill

#check TopComb.FramedSurgery.FramedFilling.exists_kill_all
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_kill_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_kill_all

#check TopComb.FramedSurgery.FramedFilling.exists_isNConnected
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_isNConnected

#check TopComb.FramedSurgery.FramedFilling.exists_isNConnected_index
/-- info: 'TopComb.FramedSurgery.FramedFilling.exists_isNConnected_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedSurgery.FramedFilling.exists_isNConnected_index
