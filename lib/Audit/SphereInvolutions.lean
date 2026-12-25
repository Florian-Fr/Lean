module

import TopComb.Smooth.CollarFunction
import TopComb.Smooth.SphereCollar
import TopComb.TransformationGroups.SphereInvolutions.AcyclicFixedSets
import TopComb.TransformationGroups.SphereInvolutions.Basic
import TopComb.TransformationGroups.SphereInvolutions.Charts
import TopComb.TransformationGroups.SphereInvolutions.Cylinder
import TopComb.TransformationGroups.SphereInvolutions.DiscCenter
import TopComb.TransformationGroups.SphereInvolutions.Discs
import TopComb.TransformationGroups.SphereInvolutions.FixedCylinder
import TopComb.TransformationGroups.SphereInvolutions.Flattening
import TopComb.TransformationGroups.SphereInvolutions.Frames
import TopComb.TransformationGroups.SphereInvolutions.Germs
import TopComb.TransformationGroups.SphereInvolutions.GluedSum
import TopComb.TransformationGroups.SphereInvolutions.Graft
import TopComb.TransformationGroups.SphereInvolutions.Group
import TopComb.TransformationGroups.SphereInvolutions.Inverse
import TopComb.TransformationGroups.SphereInvolutions.InvolutionActions
import TopComb.TransformationGroups.SphereInvolutions.LEquivalence
import TopComb.TransformationGroups.SphereInvolutions.LinearObject
import TopComb.TransformationGroups.SphereInvolutions.LocalFrames
import TopComb.TransformationGroups.SphereInvolutions.LocalMaps
import TopComb.TransformationGroups.SphereInvolutions.Mirror
import TopComb.TransformationGroups.SphereInvolutions.Model
import TopComb.TransformationGroups.SphereInvolutions.Orientation
import TopComb.TransformationGroups.SphereInvolutions.PolarExtension
import TopComb.TransformationGroups.SphereInvolutions.ProductOrientation
import TopComb.TransformationGroups.SphereInvolutions.Slab
import TopComb.TransformationGroups.SphereInvolutions.Sum
import TopComb.TransformationGroups.SphereInvolutions.SumClasses
import TopComb.TransformationGroups.SphereInvolutions.Tube
import TopComb.TransformationGroups.SphereInvolutions.TubeCalculus
import TopComb.TransformationGroups.SphereInvolutions.TubeInsertion
import TopComb.TransformationGroups.SphereInvolutions.Unrolled
import TopComb.TransformationGroups.SphereInvolutions.UnrolledOrientation
import TopComb.TransformationGroups.SphereInvolutions.ZeroCriterion

/-! # Axiom audit of the library: groups of involutions of spheres

Prints the results of `TopComb/TransformationGroups/SphereInvolutions/`, of
`TopComb/Smooth/CollarFunction.lean` and of `TopComb/Smooth/SphereCollar.lean` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`): invariant charts and orientations of fixed point sets of involutions, connected sums,
`L`-equivalence and Theorem VI.8.2 of Bredon's *Introduction to Compact Transformation Groups*
(p. 339).
Run with `lake env lean -DwarningAsError=true Audit/SphereInvolutions.lean`. -/

#check TopComb.contDiffAt_of_forall_eq
/-- info: 'TopComb.contDiffAt_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffAt_of_forall_eq

#check TopComb.expNegInvGlue_sq_lt
/-- info: 'TopComb.expNegInvGlue_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expNegInvGlue_sq_lt

#check TopComb.exists_hasDerivAt_expNegInvGlue
/-- info: 'TopComb.exists_hasDerivAt_expNegInvGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hasDerivAt_expNegInvGlue

#check TopComb.exists_collarFunction
/-- info: 'TopComb.exists_collarFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collarFunction

#check TopComb.coe_sphNormalize
/-- info: 'TopComb.coe_sphNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sphNormalize

#check TopComb.norm_smul_sphNormalize
/-- info: 'TopComb.norm_smul_sphNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_smul_sphNormalize

#check TopComb.sphNormalize_smul
/-- info: 'TopComb.sphNormalize_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphNormalize_smul

#check TopComb.sphNormalize_coe
/-- info: 'TopComb.sphNormalize_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphNormalize_coe

#check TopComb.contMDiffAt_sphNormalize
/-- info: 'TopComb.contMDiffAt_sphNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_sphNormalize

#check TopComb.exists_even_sq
/-- info: 'TopComb.exists_even_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_even_sq

#check TopComb.exists_sphereCollar
/-- info: 'TopComb.exists_sphereCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sphereCollar

#check TopComb.iff_iff_of_sameSide
/-- info: 'TopComb.iff_iff_of_sameSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iff_iff_of_sameSide

#check TopComb.OrientsNear.at_point
/-- info: 'TopComb.OrientsNear.at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.at_point

#check TopComb.IsFixedFrame.span_eq
/-- info: 'TopComb.IsFixedFrame.span_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedFrame.span_eq

#check TopComb.IsFixedFrame.card_eq
/-- info: 'TopComb.IsFixedFrame.card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedFrame.card_eq

#check TopComb.iff_iff_of_isFixedFrame
/-- info: 'TopComb.iff_iff_of_isFixedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iff_iff_of_isFixedFrame

#check TopComb.OrientsNear.eventually_iff_iff
/-- info: 'TopComb.OrientsNear.eventually_iff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.eventually_iff_iff

#check TopComb.exists_isFixedFrame
/-- info: 'TopComb.exists_isFixedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFixedFrame

#check TopComb.exists_isFixedFrame_of_isPreconnected
/-- info: 'TopComb.exists_isFixedFrame_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFixedFrame_of_isPreconnected

#check TopComb.nonempty_fixedOrientation
/-- info: 'TopComb.nonempty_fixedOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedOrientation

#check TopComb.isModCohomologyDisk_fixed
/-- info: 'TopComb.isModCohomologyDisk_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologyDisk_fixed

#check TopComb.connectedSpace_fixed_euclidean
/-- info: 'TopComb.connectedSpace_fixed_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedSpace_fixed_euclidean

#check TopComb.isPreconnected_fixed_euclidean
/-- info: 'TopComb.isPreconnected_fixed_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_fixed_euclidean

#check TopComb.nonempty_fixedOrientation_euclidean
/-- info: 'TopComb.nonempty_fixedOrientation_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedOrientation_euclidean

#check TopComb.fact_finrank_euc
/-- info: 'TopComb.fact_finrank_euc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fact_finrank_euc

#check TopComb.linInvolution_apply
/-- info: 'TopComb.linInvolution_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_apply

#check TopComb.linInvolution_linInvolution
/-- info: 'TopComb.linInvolution_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_linInvolution

#check TopComb.coe_linInvolution_self
/-- info: 'TopComb.coe_linInvolution_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_linInvolution_self

#check TopComb.stdFrame_eq
/-- info: 'TopComb.stdFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stdFrame_eq

#check TopComb.linInvolution_stdFrame
/-- info: 'TopComb.linInvolution_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_stdFrame

#check TopComb.linearIndependent_stdFrame
/-- info: 'TopComb.linearIndependent_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_stdFrame

#check TopComb.eq_sum_stdFrame
/-- info: 'TopComb.eq_sum_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_sum_stdFrame

#check TopComb.mem_span_stdFrame_iff
/-- info: 'TopComb.mem_span_stdFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_span_stdFrame_iff

#check TopComb.mfderiv_linInvolution
/-- info: 'TopComb.mfderiv_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_linInvolution

#check TopComb.isFixedFrame_stdFrame
/-- info: 'TopComb.isFixedFrame_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedFrame_stdFrame

#check TopComb.isFixedFrame_id_stdFrame
/-- info: 'TopComb.isFixedFrame_id_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedFrame_id_stdFrame

#check TopComb.isPreconnected_fixed_linInvolution
/-- info: 'TopComb.isPreconnected_fixed_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_fixed_linInvolution

#check TopComb.ballParam_apply
/-- info: 'TopComb.ballParam_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballParam_apply

#check TopComb.linInvolution_ballParam
/-- info: 'TopComb.linInvolution_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_ballParam

#check TopComb.injective_ballParam
/-- info: 'TopComb.injective_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_ballParam

#check TopComb.ballParam_mem
/-- info: 'TopComb.ballParam_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballParam_mem

#check TopComb.isLocalDiffeomorph_ballParam
/-- info: 'TopComb.isLocalDiffeomorph_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_ballParam

#check TopComb.mfderiv_ballParam_zero
/-- info: 'TopComb.mfderiv_ballParam_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_ballParam_zero

#check TopComb.sameSide_smul
/-- info: 'TopComb.sameSide_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_smul

#check TopComb.SphereInvolution.mdifferentiable
/-- info: 'TopComb.SphereInvolution.mdifferentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.mdifferentiable

#check TopComb.SphereInvolution.isPositiveChart_of_point
/-- info: 'TopComb.SphereInvolution.isPositiveChart_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPositiveChart_of_point

#check TopComb.SphereInvolution.IsPositiveChart.comp
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.comp

#check TopComb.SphereInvolution.IsPositiveChart.comp_ballParam
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.comp_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.comp_ballParam

#check TopComb.SphereInvolution.exists_linearEquiv_of_frame
/-- info: 'TopComb.SphereInvolution.exists_linearEquiv_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_linearEquiv_of_frame

#check TopComb.SphereInvolution.isLocalDiffeomorphAt_symm
/-- info: 'TopComb.SphereInvolution.isLocalDiffeomorphAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isLocalDiffeomorphAt_symm

#check TopComb.SphereInvolution.sameSide_reflect_last
/-- info: 'TopComb.SphereInvolution.sameSide_reflect_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.sameSide_reflect_last

#check TopComb.SphereInvolution.exists_isPositiveChart
/-- info: 'TopComb.SphereInvolution.exists_isPositiveChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isPositiveChart

#check TopComb.SphereInvolution.IsPositiveChart.contMDiff
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.contMDiff

#check TopComb.SphereInvolution.IsPositiveChart.isOpenEmbedding
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.isOpenEmbedding

#check TopComb.SphereInvolution.IsPositiveChart.isLocallyEuclideanAt
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.isLocallyEuclideanAt

#check TopComb.SphereInvolution.isModCohomologySphere_fixed
/-- info: 'TopComb.SphereInvolution.isModCohomologySphere_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isModCohomologySphere_fixed

#check TopComb.SphereInvolution.isPreconnected_fixed
/-- info: 'TopComb.SphereInvolution.isPreconnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPreconnected_fixed

#check TopComb.mfderiv_prodMap_line
/-- info: 'TopComb.mfderiv_prodMap_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_prodMap_line

#check TopComb.SphereInvolution.Cylinder.pos_lo_iff
/-- info: 'TopComb.SphereInvolution.Cylinder.pos_lo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Cylinder.pos_lo_iff

#check TopComb.SphereInvolution.Cylinder.pos_hi_iff
/-- info: 'TopComb.SphereInvolution.Cylinder.pos_hi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Cylinder.pos_hi_iff

#check TopComb.SphereInvolution.Equivalent.cylEquivalent
/-- info: 'TopComb.SphereInvolution.Equivalent.cylEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Equivalent.cylEquivalent

#check TopComb.SphereInvolution.CylEquivalent.symm
/-- info: 'TopComb.SphereInvolution.CylEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.CylEquivalent.symm

#check TopComb.SphereInvolution.CylEquivalent.trans
/-- info: 'TopComb.SphereInvolution.CylEquivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.CylEquivalent.trans

#check TopComb.exists_diffeomorph_germ
/-- info: 'TopComb.exists_diffeomorph_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_germ

#check TopComb.exists_linear_model
/-- info: 'TopComb.exists_linear_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linear_model

#check TopComb.SphereInvolution.ExtendsOverDisc.exists_linear_center
/-- info: 'TopComb.SphereInvolution.ExtendsOverDisc.exists_linear_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ExtendsOverDisc.exists_linear_center

#check TopComb.SphereInvolution.IsEquivalence.refl
/-- info: 'TopComb.SphereInvolution.IsEquivalence.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsEquivalence.refl

#check TopComb.SphereInvolution.IsEquivalence.symm
/-- info: 'TopComb.SphereInvolution.IsEquivalence.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsEquivalence.symm

#check TopComb.SphereInvolution.IsEquivalence.trans
/-- info: 'TopComb.SphereInvolution.IsEquivalence.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsEquivalence.trans

#check TopComb.SphereInvolution.Equivalent.refl
/-- info: 'TopComb.SphereInvolution.Equivalent.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Equivalent.refl

#check TopComb.SphereInvolution.Equivalent.symm
/-- info: 'TopComb.SphereInvolution.Equivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Equivalent.symm

#check TopComb.SphereInvolution.Equivalent.trans
/-- info: 'TopComb.SphereInvolution.Equivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Equivalent.trans

#check TopComb.SphereInvolution.isPreconnected_univ_sph
/-- info: 'TopComb.SphereInvolution.isPreconnected_univ_sph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPreconnected_univ_sph

#check TopComb.SphereInvolution.isEquivalence_of_point
/-- info: 'TopComb.SphereInvolution.isEquivalence_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isEquivalence_of_point

#check TopComb.SphereInvolution.IsPositiveChart.comp_isEquivalence
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.comp_isEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.comp_isEquivalence

#check TopComb.SphereInvolution.exists_norm_eq_linInvolution
/-- info: 'TopComb.SphereInvolution.exists_norm_eq_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_norm_eq_linInvolution

#check TopComb.SphereInvolution.exists_diffeomorph_insert
/-- info: 'TopComb.SphereInvolution.exists_diffeomorph_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_diffeomorph_insert

#check TopComb.SphereInvolution.exists_notMem_image
/-- info: 'TopComb.SphereInvolution.exists_notMem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_notMem_image

#check TopComb.SphereInvolution.positive_of_eventuallyEq_id
/-- info: 'TopComb.SphereInvolution.positive_of_eventuallyEq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.positive_of_eventuallyEq_id

#check TopComb.SphereInvolution.exists_isEquivalence_insert
/-- info: 'TopComb.SphereInvolution.exists_isEquivalence_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isEquivalence_insert

#check TopComb.SphereInvolution.exists_isEquivalence_smul
/-- info: 'TopComb.SphereInvolution.exists_isEquivalence_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isEquivalence_smul

#check TopComb.SphereInvolution.exists_isEquivalence_chart
/-- info: 'TopComb.SphereInvolution.exists_isEquivalence_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isEquivalence_chart

#check TopComb.SphereInvolution.isPreconnected_fixed_of_ends
/-- info: 'TopComb.SphereInvolution.isPreconnected_fixed_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPreconnected_fixed_of_ends

#check TopComb.SphereInvolution.Cylinder.isPreconnected_fixed
/-- info: 'TopComb.SphereInvolution.Cylinder.isPreconnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Cylinder.isPreconnected_fixed

#check TopComb.contMDiff_Icc_of_coe
/-- info: 'TopComb.contMDiff_Icc_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_Icc_of_coe

#check TopComb.strictMonoOn_of_hasDerivAt_pos
/-- info: 'TopComb.strictMonoOn_of_hasDerivAt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.strictMonoOn_of_hasDerivAt_pos

#check TopComb.snd_pos_of_involutive
/-- info: 'TopComb.snd_pos_of_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snd_pos_of_involutive

#check TopComb.exists_flattening_end
/-- info: 'TopComb.exists_flattening_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_flattening_end

#check TopComb.contMDiff_reflectC
/-- info: 'TopComb.contMDiff_reflectC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_reflectC

#check TopComb.reflectC_reflectC
/-- info: 'TopComb.reflectC_reflectC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflectC_reflectC

#check TopComb.exists_flattening
/-- info: 'TopComb.exists_flattening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_flattening

#check TopComb.sum_mul_smul
/-- info: 'TopComb.sum_mul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mul_smul

#check TopComb.sum_one_smul
/-- info: 'TopComb.sum_one_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_one_smul

#check TopComb.SameSide.refl
/-- info: 'TopComb.SameSide.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSide.refl

#check TopComb.SameSide.trans
/-- info: 'TopComb.SameSide.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSide.trans

#check TopComb.SameSide.symm
/-- info: 'TopComb.SameSide.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSide.symm

#check TopComb.SameSide.map
/-- info: 'TopComb.SameSide.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSide.map

#check TopComb.sameSide_map_iff
/-- info: 'TopComb.sameSide_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_map_iff

#check TopComb.exists_matrix_of_mem_span
/-- info: 'TopComb.exists_matrix_of_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matrix_of_mem_span

#check TopComb.det_ne_zero_of_linearIndependent
/-- info: 'TopComb.det_ne_zero_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_ne_zero_of_linearIndependent

#check TopComb.matrix_unique
/-- info: 'TopComb.matrix_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.matrix_unique

#check TopComb.sameSide_iff_det_pos
/-- info: 'TopComb.sameSide_iff_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_iff_det_pos

#check TopComb.SameSide.linearIndependent
/-- info: 'TopComb.SameSide.linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSide.linearIndependent

#check TopComb.SameSide.span_eq
/-- info: 'TopComb.SameSide.span_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SameSide.span_eq

#check TopComb.flipFrame_flipFrame
/-- info: 'TopComb.flipFrame_flipFrame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipFrame_flipFrame

#check TopComb.flipFrame_map
/-- info: 'TopComb.flipFrame_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipFrame_map

#check TopComb.det_flipMatrix
/-- info: 'TopComb.det_flipMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_flipMatrix

#check TopComb.flipFrame_eq_sum
/-- info: 'TopComb.flipFrame_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipFrame_eq_sum

#check TopComb.sameSide_flipFrame_iff
/-- info: 'TopComb.sameSide_flipFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_flipFrame_iff

#check TopComb.linearIndependent_flipFrame
/-- info: 'TopComb.linearIndependent_flipFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_flipFrame

#check TopComb.span_flipFrame
/-- info: 'TopComb.span_flipFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.span_flipFrame

#check TopComb.eventually_sameSide_iff
/-- info: 'TopComb.eventually_sameSide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_sameSide_iff

#check TopComb.RealizesGerm.id
/-- info: 'TopComb.RealizesGerm.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealizesGerm.id

#check TopComb.RealizesGerm.congr
/-- info: 'TopComb.RealizesGerm.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealizesGerm.congr

#check TopComb.RealizesGerm.comp
/-- info: 'TopComb.RealizesGerm.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealizesGerm.comp

#check TopComb.exists_diffeomorph_conj_smul
/-- info: 'TopComb.exists_diffeomorph_conj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_conj_smul

#check TopComb.contDiff_radialCutoff
/-- info: 'TopComb.contDiff_radialCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_radialCutoff

#check TopComb.radialCutoff_eq_one
/-- info: 'TopComb.radialCutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialCutoff_eq_one

#check TopComb.radialCutoff_eq_zero
/-- info: 'TopComb.radialCutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialCutoff_eq_zero

#check TopComb.tsupport_radialCutoff_subset
/-- info: 'TopComb.tsupport_radialCutoff_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tsupport_radialCutoff_subset

#check TopComb.eventually_exists_equivariant_diffeomorph
/-- info: 'TopComb.eventually_exists_equivariant_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_equivariant_diffeomorph

#check TopComb.realizesGerm_of_fderiv_eq_id
/-- info: 'TopComb.realizesGerm_of_fderiv_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizesGerm_of_fderiv_eq_id

#check TopComb.eventually_realizesGerm_linear
/-- info: 'TopComb.eventually_realizesGerm_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_realizesGerm_linear

#check TopComb.realizesGerm_of_path
/-- info: 'TopComb.realizesGerm_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizesGerm_of_path

#check TopComb.exists_matrix_path
/-- info: 'TopComb.exists_matrix_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matrix_path

#check TopComb.linInvolution_single
/-- info: 'TopComb.linInvolution_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_single

#check TopComb.realizesGerm_linear
/-- info: 'TopComb.realizesGerm_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizesGerm_linear

#check TopComb.realizesGerm_linInvolution
/-- info: 'TopComb.realizesGerm_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizesGerm_linInvolution

#check TopComb.SphereInvolution.isSum_of_isConnectedSum
/-- info: 'TopComb.SphereInvolution.isSum_of_isConnectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isSum_of_isConnectedSum

#check TopComb.SphereInvolution.isLocalDiffeomorphAt_stereoInv
/-- info: 'TopComb.SphereInvolution.isLocalDiffeomorphAt_stereoInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isLocalDiffeomorphAt_stereoInv

#check TopComb.SphereInvolution.isEmbeddingOn_comp_stereoInv
/-- info: 'TopComb.SphereInvolution.isEmbeddingOn_comp_stereoInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isEmbeddingOn_comp_stereoInv

#check TopComb.SphereInvolution.IsPositiveChart.comp_scaledBall
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.comp_scaledBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.comp_scaledBall

#check TopComb.SphereInvolution.scaledBall_eq
/-- info: 'TopComb.SphereInvolution.scaledBall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.scaledBall_eq

#check TopComb.SphereInvolution.norm_scaledBall_sq
/-- info: 'TopComb.SphereInvolution.norm_scaledBall_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.norm_scaledBall_sq

#check TopComb.SphereInvolution.injective_scaledBall
/-- info: 'TopComb.SphereInvolution.injective_scaledBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.injective_scaledBall

#check TopComb.SphereInvolution.exists_scaledBall_eq
/-- info: 'TopComb.SphereInvolution.exists_scaledBall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_scaledBall_eq

#check TopComb.SphereInvolution.smul_eq_smul_of_norm
/-- info: 'TopComb.SphereInvolution.smul_eq_smul_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.smul_eq_smul_of_norm

#check TopComb.SphereInvolution.scaledBall_inversion
/-- info: 'TopComb.SphereInvolution.scaledBall_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.scaledBall_inversion

#check TopComb.SphereInvolution.exists_isConnectedSum
/-- info: 'TopComb.SphereInvolution.exists_isConnectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isConnectedSum

#check TopComb.graft_apply
/-- info: 'TopComb.graft_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graft_apply

#check TopComb.graft_of_notMem_image
/-- info: 'TopComb.graft_of_notMem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graft_of_notMem_image

#check TopComb.graft_of_notMem_range
/-- info: 'TopComb.graft_of_notMem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graft_of_notMem_range

#check TopComb.mem_range_or_notMem_image
/-- info: 'TopComb.mem_range_or_notMem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_or_notMem_image

#check TopComb.graft_involutive
/-- info: 'TopComb.graft_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graft_involutive

#check TopComb.graft_comm
/-- info: 'TopComb.graft_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graft_comm

#check TopComb.graft_injective
/-- info: 'TopComb.graft_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graft_injective

#check TopComb.eventually_graft_eq
/-- info: 'TopComb.eventually_graft_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_graft_eq

#check TopComb.eventuallyEq_graft
/-- info: 'TopComb.eventuallyEq_graft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventuallyEq_graft

#check TopComb.contMDiff_graft
/-- info: 'TopComb.contMDiff_graft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_graft

#check TopComb.isLocalDiffeomorphAt_congr
/-- info: 'TopComb.isLocalDiffeomorphAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorphAt_congr

#check TopComb.isLocalDiffeomorph_graft
/-- info: 'TopComb.isLocalDiffeomorph_graft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_graft

#check TopComb.OrientsNear.congr
/-- info: 'TopComb.OrientsNear.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.congr

#check TopComb.SphereInvolution.IsConnectedSum.equivalent
/-- info: 'TopComb.SphereInvolution.IsConnectedSum.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsConnectedSum.equivalent

#check TopComb.SphereInvolution.mk_eq_add_of_isSum
/-- info: 'TopComb.SphereInvolution.mk_eq_add_of_isSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.mk_eq_add_of_isSum

#check TopComb.SphereInvolution.EquivClass.mk_eq_mk
/-- info: 'TopComb.SphereInvolution.EquivClass.mk_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.EquivClass.mk_eq_mk

#check TopComb.SphereInvolution.Phi.mk_eq_mk
/-- info: 'TopComb.SphereInvolution.Phi.mk_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Phi.mk_eq_mk

#check TopComb.SphereInvolution.EquivClass.mk_surjective
/-- info: 'TopComb.SphereInvolution.EquivClass.mk_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.EquivClass.mk_surjective

#check TopComb.SphereInvolution.Phi.mk_surjective
/-- info: 'TopComb.SphereInvolution.Phi.mk_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Phi.mk_surjective

#check TopComb.SphereInvolution.EquivClass.mk_eq_add
/-- info: 'TopComb.SphereInvolution.EquivClass.mk_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.EquivClass.mk_eq_add

#check TopComb.SphereInvolution.Phi.mk_eq_add
/-- info: 'TopComb.SphereInvolution.Phi.mk_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Phi.mk_eq_add

#check TopComb.SphereInvolution.Phi.mk_neg
/-- info: 'TopComb.SphereInvolution.Phi.mk_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Phi.mk_neg

#check TopComb.SphereInvolution.Phi.mk_eq_zero_iff
/-- info: 'TopComb.SphereInvolution.Phi.mk_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Phi.mk_eq_zero_iff

#check TopComb.contDiff_tailVec
/-- info: 'TopComb.contDiff_tailVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_tailVec

#check TopComb.norm_sq_eq_tailVec
/-- info: 'TopComb.norm_sq_eq_tailVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_eq_tailVec

#check TopComb.euc_ext
/-- info: 'TopComb.euc_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euc_ext

#check TopComb.chordHeight_pos
/-- info: 'TopComb.chordHeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chordHeight_pos

#check TopComb.chord_zero
/-- info: 'TopComb.chord_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chord_zero

#check TopComb.tailVec_chord
/-- info: 'TopComb.tailVec_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tailVec_chord

#check TopComb.norm_tailVec_chord
/-- info: 'TopComb.norm_tailVec_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_tailVec_chord

#check TopComb.norm_chord_sq
/-- info: 'TopComb.norm_chord_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_chord_sq

#check TopComb.contDiff_chord
/-- info: 'TopComb.contDiff_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_chord

#check TopComb.chordInv_chord
/-- info: 'TopComb.chordInv_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chordInv_chord

#check TopComb.capHeight_pos
/-- info: 'TopComb.capHeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capHeight_pos

#check TopComb.chord_chordInv
/-- info: 'TopComb.chord_chordInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chord_chordInv

#check TopComb.isLocalDiffeomorph_chord
/-- info: 'TopComb.isLocalDiffeomorph_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_chord

#check TopComb.norm_ballParam_sq
/-- info: 'TopComb.norm_ballParam_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_ballParam_sq

#check TopComb.coe_innerChart
/-- info: 'TopComb.coe_innerChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_innerChart

#check TopComb.coe_outerChart
/-- info: 'TopComb.coe_outerChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_outerChart

#check TopComb.chord_linInvolution
/-- info: 'TopComb.chord_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chord_linInvolution

#check TopComb.isClosed_chord_image
/-- info: 'TopComb.isClosed_chord_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_chord_image

#check TopComb.injective_chord
/-- info: 'TopComb.injective_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_chord

#check TopComb.SphereInvolution.outerChart_notMem
/-- info: 'TopComb.SphereInvolution.outerChart_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.outerChart_notMem

#check TopComb.SphereInvolution.extendsOverDisc_double
/-- info: 'TopComb.SphereInvolution.extendsOverDisc_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.extendsOverDisc_double

#check TopComb.SphereInvolution.IsSum.lEquivalent_linear_of_neg
/-- info: 'TopComb.SphereInvolution.IsSum.lEquivalent_linear_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.lEquivalent_linear_of_neg

#check TopComb.lieGroup_units
/-- info: 'TopComb.lieGroup_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieGroup_units

#check TopComb.involutionAction_neg_one
/-- info: 'TopComb.involutionAction_neg_one' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutionAction_neg_one

#check TopComb.fixedPoints_involutionAction
/-- info: 'TopComb.fixedPoints_involutionAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_involutionAction

#check TopComb.contMDiffSMul_involutionAction
/-- info: 'TopComb.contMDiffSMul_involutionAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_involutionAction

#check TopComb.exists_linearizing_chart
/-- info: 'TopComb.exists_linearizing_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearizing_chart

#check TopComb.continuous_mfderiv_family
/-- info: 'TopComb.continuous_mfderiv_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_mfderiv_family

#check TopComb.preserves_final
/-- info: 'TopComb.preserves_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preserves_final

#check TopComb.exists_equivariant_diffeomorph_apply_eq
/-- info: 'TopComb.exists_equivariant_diffeomorph_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_diffeomorph_apply_eq

#check TopComb.Flattening.lift_of_nonpos
/-- info: 'TopComb.Flattening.lift_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.lift_of_nonpos

#check TopComb.Flattening.lift_of_one_le
/-- info: 'TopComb.Flattening.lift_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.lift_of_one_le

#check TopComb.SphereInvolution.orientation_eq_of_fits
/-- info: 'TopComb.SphereInvolution.orientation_eq_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.orientation_eq_of_fits

#check TopComb.SphereInvolution.exists_positive_map
/-- info: 'TopComb.SphereInvolution.exists_positive_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_positive_map

#check TopComb.SphereInvolution.LEquivalent.cylEquivalent
/-- info: 'TopComb.SphereInvolution.LEquivalent.cylEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.LEquivalent.cylEquivalent

#check TopComb.SphereInvolution.linSph_comm
/-- info: 'TopComb.SphereInvolution.linSph_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.linSph_comm

#check TopComb.SphereInvolution.isEquivalence_linear
/-- info: 'TopComb.SphereInvolution.isEquivalence_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isEquivalence_linear

#check TopComb.SphereInvolution.exists_stereo_differential
/-- info: 'TopComb.SphereInvolution.exists_stereo_differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_stereo_differential

#check TopComb.SphereInvolution.reflectFirst_stdFrame
/-- info: 'TopComb.SphereInvolution.reflectFirst_stdFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.reflectFirst_stdFrame

#check TopComb.SphereInvolution.stereo_reflectFirst
/-- info: 'TopComb.SphereInvolution.stereo_reflectFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.stereo_reflectFirst

#check TopComb.SphereInvolution.equivalent_linear
/-- info: 'TopComb.SphereInvolution.equivalent_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.equivalent_linear

#check TopComb.SphereInvolution.LEquivalent.exists_extendsOverDisc
/-- info: 'TopComb.SphereInvolution.LEquivalent.exists_extendsOverDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.LEquivalent.exists_extendsOverDisc

#check TopComb.sameSide_of_triangular
/-- info: 'TopComb.sameSide_of_triangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_of_triangular

#check TopComb.continuousAt_smul_add
/-- info: 'TopComb.continuousAt_smul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_smul_add

#check TopComb.continuousAt_zero_field
/-- info: 'TopComb.continuousAt_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_zero_field

#check TopComb.continuousAt_sum_smul
/-- info: 'TopComb.continuousAt_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_sum_smul

#check TopComb.OrientsNear.exists_field
/-- info: 'TopComb.OrientsNear.exists_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.exists_field

#check TopComb.exists_orientsNear
/-- info: 'TopComb.exists_orientsNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orientsNear

#check TopComb.mfderiv_eq_of_eqOn_side
/-- info: 'TopComb.mfderiv_eq_of_eqOn_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_eq_of_eqOn_side

#check TopComb.mfderiv_mfderiv_of_commute
/-- info: 'TopComb.mfderiv_mfderiv_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_mfderiv_of_commute

#check TopComb.isFixedFrame_map_iff_of_equiv
/-- info: 'TopComb.isFixedFrame_map_iff_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedFrame_map_iff_of_equiv

#check TopComb.isFixedFrame_map_iff
/-- info: 'TopComb.isFixedFrame_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFixedFrame_map_iff

#check TopComb.OrientsNear.map
/-- info: 'TopComb.OrientsNear.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.map

#check TopComb.exists_continuousLinearEquiv_mfderiv
/-- info: 'TopComb.exists_continuousLinearEquiv_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousLinearEquiv_mfderiv

#check TopComb.sameSide_mfderiv_iff
/-- info: 'TopComb.sameSide_mfderiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_mfderiv_iff

#check TopComb.OrientsNear.comap
/-- info: 'TopComb.OrientsNear.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.comap

#check TopComb.FixedOrientation.Preserves.positive_iff
/-- info: 'TopComb.FixedOrientation.Preserves.positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Preserves.positive_iff

#check TopComb.FixedOrientation.Preserves.id
/-- info: 'TopComb.FixedOrientation.Preserves.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Preserves.id

#check TopComb.FixedOrientation.Preserves.comp
/-- info: 'TopComb.FixedOrientation.Preserves.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Preserves.comp

#check TopComb.FixedOrientation.comap_preserves
/-- info: 'TopComb.FixedOrientation.comap_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.comap_preserves

#check TopComb.FixedOrientation.preserves_of_isPreconnected
/-- info: 'TopComb.FixedOrientation.preserves_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.preserves_of_isPreconnected

#check TopComb.FixedOrientation.Preserves.reverse
/-- info: 'TopComb.FixedOrientation.Preserves.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Preserves.reverse

#check TopComb.FixedOrientation.Preserves.symm
/-- info: 'TopComb.FixedOrientation.Preserves.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Preserves.symm

#check TopComb.mfderiv_reflectDiffeo
/-- info: 'TopComb.mfderiv_reflectDiffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_reflectDiffeo

#check TopComb.reflectFirst_flipFrame
/-- info: 'TopComb.reflectFirst_flipFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflectFirst_flipFrame

#check TopComb.SphereInvolution.Equivalent.neg
/-- info: 'TopComb.SphereInvolution.Equivalent.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Equivalent.neg

#check TopComb.SphereInvolution.neg_cpt_equivalent
/-- info: 'TopComb.SphereInvolution.neg_cpt_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.neg_cpt_equivalent

#check TopComb.reflectFirst_apply
/-- info: 'TopComb.reflectFirst_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflectFirst_apply

#check TopComb.inversion_eq
/-- info: 'TopComb.inversion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inversion_eq

#check TopComb.norm_reflectFirst
/-- info: 'TopComb.norm_reflectFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_reflectFirst

#check TopComb.reflectFirst_reflectFirst
/-- info: 'TopComb.reflectFirst_reflectFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reflectFirst_reflectFirst

#check TopComb.linInvolution_reflectFirst
/-- info: 'TopComb.linInvolution_reflectFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_reflectFirst

#check TopComb.norm_inversion
/-- info: 'TopComb.norm_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_inversion

#check TopComb.inversion_ne_zero
/-- info: 'TopComb.inversion_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inversion_ne_zero

#check TopComb.inversion_inversion
/-- info: 'TopComb.inversion_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inversion_inversion

#check TopComb.linInvolution_inversion
/-- info: 'TopComb.linInvolution_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_inversion

#check TopComb.contDiffAt_inversion
/-- info: 'TopComb.contDiffAt_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffAt_inversion

#check TopComb.isLocalDiffeomorphAt_inversion
/-- info: 'TopComb.isLocalDiffeomorphAt_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorphAt_inversion

#check TopComb.fderiv_inversion_apply
/-- info: 'TopComb.fderiv_inversion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_inversion_apply

#check TopComb.sameSide_fderiv_inversion
/-- info: 'TopComb.sameSide_fderiv_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_fderiv_inversion

#check TopComb.contMDiff_isometrySph
/-- info: 'TopComb.contMDiff_isometrySph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_isometrySph

#check TopComb.coe_rot_zero
/-- info: 'TopComb.coe_rot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_rot_zero

#check TopComb.coe_rot_succ
/-- info: 'TopComb.coe_rot_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_rot_succ

#check TopComb.coe_linSph_zero
/-- info: 'TopComb.coe_linSph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_linSph_zero

#check TopComb.coe_linSph_succ
/-- info: 'TopComb.coe_linSph_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_linSph_succ

#check TopComb.sph_ext
/-- info: 'TopComb.sph_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sph_ext

#check TopComb.rot_rot
/-- info: 'TopComb.rot_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rot_rot

#check TopComb.linSph_rot
/-- info: 'TopComb.linSph_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linSph_rot

#check TopComb.sph_norm_sq
/-- info: 'TopComb.sph_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sph_norm_sq

#check TopComb.stereoFun_mem
/-- info: 'TopComb.stereoFun_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stereoFun_mem

#check TopComb.coe_stereo_zero
/-- info: 'TopComb.coe_stereo_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_stereo_zero

#check TopComb.coe_stereo_succ
/-- info: 'TopComb.coe_stereo_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_stereo_succ

#check TopComb.contMDiff_stereo
/-- info: 'TopComb.contMDiff_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_stereo

#check TopComb.one_sub_stereo
/-- info: 'TopComb.one_sub_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_stereo

#check TopComb.stereoInv_stereo
/-- info: 'TopComb.stereoInv_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stereoInv_stereo

#check TopComb.stereo_stereoInv
/-- info: 'TopComb.stereo_stereoInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stereo_stereoInv

#check TopComb.contMDiffAt_stereoInv
/-- info: 'TopComb.contMDiffAt_stereoInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_stereoInv

#check TopComb.isLocalDiffeomorph_stereo
/-- info: 'TopComb.isLocalDiffeomorph_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_stereo

#check TopComb.injective_stereo
/-- info: 'TopComb.injective_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_stereo

#check TopComb.stereo_linInvolution
/-- info: 'TopComb.stereo_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stereo_linInvolution

#check TopComb.rot_stereo
/-- info: 'TopComb.rot_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rot_stereo

#check TopComb.rot_stereo_zero
/-- info: 'TopComb.rot_stereo_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rot_stereo_zero

#check TopComb.mem_range_stereo
/-- info: 'TopComb.mem_range_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_stereo

#check TopComb.isLocalDiffeomorph_rot
/-- info: 'TopComb.isLocalDiffeomorph_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_rot

#check TopComb.linSph_self
/-- info: 'TopComb.linSph_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linSph_self

#check TopComb.SphereInvolution.linear_orientation_positive
/-- info: 'TopComb.SphereInvolution.linear_orientation_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.linear_orientation_positive

#check TopComb.SphereInvolution.isPositiveChart_stereo
/-- info: 'TopComb.SphereInvolution.isPositiveChart_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPositiveChart_stereo

#check TopComb.SphereInvolution.isPositiveChart_rot_stereo
/-- info: 'TopComb.SphereInvolution.isPositiveChart_rot_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPositiveChart_rot_stereo

#check TopComb.SphereInvolution.isEquivalence_rotDiffeo
/-- info: 'TopComb.SphereInvolution.isEquivalence_rotDiffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isEquivalence_rotDiffeo

#check TopComb.IsFixedFrame.of_sameSide
/-- info: 'TopComb.IsFixedFrame.of_sameSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedFrame.of_sameSide

#check TopComb.IsFixedFrame.mem_span
/-- info: 'TopComb.IsFixedFrame.mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedFrame.mem_span

#check TopComb.FixedOrientation.ext
/-- info: 'TopComb.FixedOrientation.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.ext

#check TopComb.FixedOrientation.ext_iff
/-- info: 'TopComb.FixedOrientation.ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.ext_iff

#check TopComb.FixedOrientation.exists_frame
/-- info: 'TopComb.FixedOrientation.exists_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.exists_frame

#check TopComb.FixedOrientation.exists_positive
/-- info: 'TopComb.FixedOrientation.exists_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.exists_positive

#check TopComb.FixedOrientation.Positive.isFixedFrame
/-- info: 'TopComb.FixedOrientation.Positive.isFixedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Positive.isFixedFrame

#check TopComb.FixedOrientation.Positive.iff_sameSide
/-- info: 'TopComb.FixedOrientation.Positive.iff_sameSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Positive.iff_sameSide

#check TopComb.FixedOrientation.Positive.congr_point
/-- info: 'TopComb.FixedOrientation.Positive.congr_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.Positive.congr_point

#check TopComb.FixedOrientation.positive_flipFrame_iff
/-- info: 'TopComb.FixedOrientation.positive_flipFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.positive_flipFrame_iff

#check TopComb.IsFixedFrame.flipFrame
/-- info: 'TopComb.IsFixedFrame.flipFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedFrame.flipFrame

#check TopComb.eventually_sameSide_iff_of_continuousAt
/-- info: 'TopComb.eventually_sameSide_iff_of_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_sameSide_iff_of_continuousAt

#check TopComb.FixedOrientation.eventually_positive_iff
/-- info: 'TopComb.FixedOrientation.eventually_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.eventually_positive_iff

#check TopComb.FixedOrientation.positive_iff_of_preconnected
/-- info: 'TopComb.FixedOrientation.positive_iff_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.positive_iff_of_preconnected

#check TopComb.FixedOrientation.eq_of_isPreconnected
/-- info: 'TopComb.FixedOrientation.eq_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.eq_of_isPreconnected

#check TopComb.OrientsNear.reverse
/-- info: 'TopComb.OrientsNear.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientsNear.reverse

#check TopComb.FixedOrientation.reverse_positive
/-- info: 'TopComb.FixedOrientation.reverse_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.reverse_positive

#check TopComb.norm_expPolar
/-- info: 'TopComb.norm_expPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_expPolar

#check TopComb.expPolar_ne_zero
/-- info: 'TopComb.expPolar_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPolar_ne_zero

#check TopComb.expPolar_sphNormalize
/-- info: 'TopComb.expPolar_sphNormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPolar_sphNormalize

#check TopComb.sphNormalize_expPolar
/-- info: 'TopComb.sphNormalize_expPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphNormalize_expPolar

#check TopComb.contMDiff_expPolar
/-- info: 'TopComb.contMDiff_expPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_expPolar

#check TopComb.injective_expPolar
/-- info: 'TopComb.injective_expPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_expPolar

#check TopComb.isLocalDiffeomorph_expPolar
/-- info: 'TopComb.isLocalDiffeomorph_expPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_expPolar

#check TopComb.expPolar_linS
/-- info: 'TopComb.expPolar_linS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.expPolar_linS

#check TopComb.mem_polar_image
/-- info: 'TopComb.mem_polar_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_polar_image

#check TopComb.isClosed_polar_image
/-- info: 'TopComb.isClosed_polar_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_polar_image

#check TopComb.polarExt_polar
/-- info: 'TopComb.polarExt_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polarExt_polar

#check TopComb.comp_polar
/-- info: 'TopComb.comp_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_polar

#check TopComb.polarExt_of_lt
/-- info: 'TopComb.polarExt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.polarExt_of_lt

#check TopComb.contMDiff_polarExt
/-- info: 'TopComb.contMDiff_polarExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_polarExt

#check TopComb.involutive_polarExt
/-- info: 'TopComb.involutive_polarExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.involutive_polarExt

#check TopComb.nonempty_fixedOrientation_polar
/-- info: 'TopComb.nonempty_fixedOrientation_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedOrientation_polar

#check TopComb.SphereInvolution.positive_of_product
/-- info: 'TopComb.SphereInvolution.positive_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.positive_of_product

#check TopComb.SphereInvolution.isFixedFrame_of_product
/-- info: 'TopComb.SphereInvolution.isFixedFrame_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isFixedFrame_of_product

#check TopComb.SphereInvolution.exists_cylinder
/-- info: 'TopComb.SphereInvolution.exists_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_cylinder

#check TopComb.consFrame_zero
/-- info: 'TopComb.consFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consFrame_zero

#check TopComb.consFrame_succ
/-- info: 'TopComb.consFrame_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.consFrame_succ

#check TopComb.mem_span_consFrame
/-- info: 'TopComb.mem_span_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_span_consFrame

#check TopComb.linearIndependent_consFrame
/-- info: 'TopComb.linearIndependent_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_consFrame

#check TopComb.sameSide_consFrame_iff
/-- info: 'TopComb.sameSide_consFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_consFrame_iff

#check TopComb.sameSide_consFrame
/-- info: 'TopComb.sameSide_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_consFrame

#check TopComb.flipFrame_consFrame
/-- info: 'TopComb.flipFrame_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flipFrame_consFrame

#check TopComb.mfderiv_prodMap_id
/-- info: 'TopComb.mfderiv_prodMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_prodMap_id

#check TopComb.continuousAt_tangent_prod
/-- info: 'TopComb.continuousAt_tangent_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_tangent_prod

#check TopComb.FixedOrientation.prodLine_positive_iff
/-- info: 'TopComb.FixedOrientation.prodLine_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.prodLine_positive_iff

#check TopComb.slab_zero
/-- info: 'TopComb.slab_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.slab_zero

#check TopComb.slab_one
/-- info: 'TopComb.slab_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.slab_one

#check TopComb.injective_slab
/-- info: 'TopComb.injective_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_slab

#check TopComb.contMDiff_slab
/-- info: 'TopComb.contMDiff_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_slab

#check TopComb.mfderiv_slab
/-- info: 'TopComb.mfderiv_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_slab

#check TopComb.heightDeriv_liftVec
/-- info: 'TopComb.heightDeriv_liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.heightDeriv_liftVec

#check TopComb.continuous_one_Icc
/-- info: 'TopComb.continuous_one_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_one_Icc

#check TopComb.continuousAt_liftVec
/-- info: 'TopComb.continuousAt_liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_liftVec

#check TopComb.injective_mfderiv_slab
/-- info: 'TopComb.injective_mfderiv_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_mfderiv_slab

#check TopComb.exists_equiv_slab
/-- info: 'TopComb.exists_equiv_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equiv_slab

#check TopComb.restrictSlab_positive
/-- info: 'TopComb.restrictSlab_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictSlab_positive

#check TopComb.SphereInvolution.Cylinder.exists_slab
/-- info: 'TopComb.SphereInvolution.Cylinder.exists_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Cylinder.exists_slab

#check TopComb.SphereInvolution.CylEquivalent.lEquivalent
/-- info: 'TopComb.SphereInvolution.CylEquivalent.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.CylEquivalent.lEquivalent

#check TopComb.SphereInvolution.Equivalent.lEquivalent
/-- info: 'TopComb.SphereInvolution.Equivalent.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Equivalent.lEquivalent

#check TopComb.SphereInvolution.LEquivalent.refl
/-- info: 'TopComb.SphereInvolution.LEquivalent.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.LEquivalent.refl

#check TopComb.SphereInvolution.LEquivalent.symm
/-- info: 'TopComb.SphereInvolution.LEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.LEquivalent.symm

#check TopComb.SphereInvolution.LEquivalent.trans
/-- info: 'TopComb.SphereInvolution.LEquivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.LEquivalent.trans

#check TopComb.SphereInvolution.IsPositiveChart.isClosed_image
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.isClosed_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.isClosed_image

#check TopComb.SphereInvolution.IsPositiveChart.notMem_image
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.notMem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.notMem_image

#check TopComb.LongInvolution.eq_lin_of_notMem
/-- info: 'TopComb.LongInvolution.eq_lin_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongInvolution.eq_lin_of_notMem

#check TopComb.SphereInvolution.IsPositiveChart.comp_long
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.comp_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.comp_long

#check TopComb.SphereInvolution.IsPositiveChart.fixedPositive_iff
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.fixedPositive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.fixedPositive_iff

#check TopComb.SphereInvolution.ins_apply
/-- info: 'TopComb.SphereInvolution.ins_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_apply

#check TopComb.SphereInvolution.ins_of_notMem
/-- info: 'TopComb.SphereInvolution.ins_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_of_notMem

#check TopComb.SphereInvolution.ins_fixedPositive
/-- info: 'TopComb.SphereInvolution.ins_fixedPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_fixedPositive

#check TopComb.SphereInvolution.ins_fixedPositive_chart
/-- info: 'TopComb.SphereInvolution.ins_fixedPositive_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_fixedPositive_chart

#check TopComb.SphereInvolution.isEquivalence_refl_of_eq
/-- info: 'TopComb.SphereInvolution.isEquivalence_refl_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isEquivalence_refl_of_eq

#check TopComb.SphereInvolution.ins_equivalent_of_eqOn
/-- info: 'TopComb.SphereInvolution.ins_equivalent_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_equivalent_of_eqOn

#check TopComb.SphereInvolution.ins_equivalent_chart
/-- info: 'TopComb.SphereInvolution.ins_equivalent_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_equivalent_chart

#check TopComb.SphereInvolution.ins_equivalent_of_conj
/-- info: 'TopComb.SphereInvolution.ins_equivalent_of_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_equivalent_of_conj

#check TopComb.SphereInvolution.IsPositiveChart.ins
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.ins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.ins

#check TopComb.SphereInvolution.ins_ins_equivalent
/-- info: 'TopComb.SphereInvolution.ins_ins_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_ins_equivalent

#check TopComb.SphereInvolution.ins_lin_equivalent
/-- info: 'TopComb.SphereInvolution.ins_lin_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_lin_equivalent

#check TopComb.SphereInvolution.isEquivalence_conj
/-- info: 'TopComb.SphereInvolution.isEquivalence_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isEquivalence_conj

#check TopComb.SphereInvolution.mfderiv_mfderiv_stereo
/-- info: 'TopComb.SphereInvolution.mfderiv_mfderiv_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.mfderiv_mfderiv_stereo

#check TopComb.SphereInvolution.mfderiv_stereo_of_eq_zero
/-- info: 'TopComb.SphereInvolution.mfderiv_stereo_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.mfderiv_stereo_of_eq_zero

#check TopComb.SphereInvolution.exists_isEquivalence_orientation
/-- info: 'TopComb.SphereInvolution.exists_isEquivalence_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isEquivalence_orientation

#check TopComb.SphereInvolution.exists_stereo_eq
/-- info: 'TopComb.SphereInvolution.exists_stereo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_stereo_eq

#check TopComb.SphereInvolution.stereo_stereoConj
/-- info: 'TopComb.SphereInvolution.stereo_stereoConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.stereo_stereoConj

#check TopComb.SphereInvolution.contMDiff_stereoConj
/-- info: 'TopComb.SphereInvolution.contMDiff_stereoConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.contMDiff_stereoConj

#check TopComb.SphereInvolution.IsPositiveChart.idObject
/-- info: 'TopComb.SphereInvolution.IsPositiveChart.idObject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsPositiveChart.idObject

#check TopComb.SphereInvolution.exists_isEquivalence_cpt
/-- info: 'TopComb.SphereInvolution.exists_isEquivalence_cpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isEquivalence_cpt

#check TopComb.SphereInvolution.rot_stereo_notMem
/-- info: 'TopComb.SphereInvolution.rot_stereo_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.rot_stereo_notMem

#check TopComb.SphereInvolution.stereo_notMem
/-- info: 'TopComb.SphereInvolution.stereo_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.stereo_notMem

#check TopComb.SphereInvolution.isPositiveChart_outerChart
/-- info: 'TopComb.SphereInvolution.isPositiveChart_outerChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPositiveChart_outerChart

#check TopComb.SphereInvolution.isPositiveChart_innerChart
/-- info: 'TopComb.SphereInvolution.isPositiveChart_innerChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isPositiveChart_innerChart

#check TopComb.SphereInvolution.norm_ballParam_lt
/-- info: 'TopComb.SphereInvolution.norm_ballParam_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.norm_ballParam_lt

#check TopComb.SphereInvolution.ins_equivalent_of_cpt
/-- info: 'TopComb.SphereInvolution.ins_equivalent_of_cpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ins_equivalent_of_cpt

#check TopComb.SphereInvolution.exists_isPositiveChart'
/-- info: 'TopComb.SphereInvolution.exists_isPositiveChart'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isPositiveChart'

#check TopComb.SphereInvolution.exists_equivalent_cpt
/-- info: 'TopComb.SphereInvolution.exists_equivalent_cpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_equivalent_cpt

#check TopComb.SphereInvolution.exists_isSum
/-- info: 'TopComb.SphereInvolution.exists_isSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.exists_isSum

#check TopComb.SphereInvolution.IsSum.equivalent
/-- info: 'TopComb.SphereInvolution.IsSum.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.equivalent

#check TopComb.SphereInvolution.IsSum.congr
/-- info: 'TopComb.SphereInvolution.IsSum.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.congr

#check TopComb.SphereInvolution.isSum_linear
/-- info: 'TopComb.SphereInvolution.isSum_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isSum_linear

#check TopComb.SphereInvolution.IsSum.comm
/-- info: 'TopComb.SphereInvolution.IsSum.comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.comm

#check TopComb.SphereInvolution.IsSum.right_comm
/-- info: 'TopComb.SphereInvolution.IsSum.right_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.right_comm

#check TopComb.isLocalDiffeomorph_translate
/-- info: 'TopComb.isLocalDiffeomorph_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_translate

#check TopComb.exists_thickening
/-- info: 'TopComb.exists_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_thickening

#check TopComb.exists_invariant_tube
/-- info: 'TopComb.exists_invariant_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_tube

#check TopComb.exists_first_crossing
/-- info: 'TopComb.exists_first_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_first_crossing

#check TopComb.contDiff_rise
/-- info: 'TopComb.contDiff_rise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_rise

#check TopComb.rise_of_le
/-- info: 'TopComb.rise_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rise_of_le

#check TopComb.rise_of_ge
/-- info: 'TopComb.rise_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rise_of_ge

#check TopComb.rise_nonneg
/-- info: 'TopComb.rise_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rise_nonneg

#check TopComb.rise_le_one
/-- info: 'TopComb.rise_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rise_le_one

#check TopComb.deriv_rise_nonneg
/-- info: 'TopComb.deriv_rise_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deriv_rise_nonneg

#check TopComb.contDiff_fderiv_axis
/-- info: 'TopComb.contDiff_fderiv_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_fderiv_axis

#check TopComb.exists_slope
/-- info: 'TopComb.exists_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_slope

#check TopComb.contMDiff_iff_contDiff_prod
/-- info: 'TopComb.contMDiff_iff_contDiff_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_iff_contDiff_prod

#check TopComb.hasMFDerivAt_prod_iff
/-- info: 'TopComb.hasMFDerivAt_prod_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasMFDerivAt_prod_iff

#check TopComb.fderiv_axis_apply
/-- info: 'TopComb.fderiv_axis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_axis_apply

#check TopComb.shearTube_axis
/-- info: 'TopComb.shearTube_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shearTube_axis

#check TopComb.contDiff_height
/-- info: 'TopComb.contDiff_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_height

#check TopComb.contMDiff_shearTube
/-- info: 'TopComb.contMDiff_shearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_shearTube

#check TopComb.snd_mfderiv
/-- info: 'TopComb.snd_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snd_mfderiv

#check TopComb.mfderiv_shearTube
/-- info: 'TopComb.mfderiv_shearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_shearTube

#check TopComb.injective_mfderiv_straightTube
/-- info: 'TopComb.injective_mfderiv_straightTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_mfderiv_straightTube

#check TopComb.exists_axis_straightening
/-- info: 'TopComb.exists_axis_straightening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_axis_straightening

#check TopComb.FixedOrientation.prodLine_positive_consFrame
/-- info: 'TopComb.FixedOrientation.prodLine_positive_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.prodLine_positive_consFrame

#check TopComb.mfderiv_consFrame_of_end
/-- info: 'TopComb.mfderiv_consFrame_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_consFrame_of_end

#check TopComb.preserves_linLine
/-- info: 'TopComb.preserves_linLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preserves_linLine

#check TopComb.positive_of_preserves_linLine
/-- info: 'TopComb.positive_of_preserves_linLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.positive_of_preserves_linLine

#check TopComb.SphereInvolution.Cylinder.exists_isTube
/-- info: 'TopComb.SphereInvolution.Cylinder.exists_isTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.Cylinder.exists_isTube

#check TopComb.SphereInvolution.IsTube.isClosed_tubeCore
/-- info: 'TopComb.SphereInvolution.IsTube.isClosed_tubeCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsTube.isClosed_tubeCore

#check TopComb.SphereInvolution.IsTube.comp_long
/-- info: 'TopComb.SphereInvolution.IsTube.comp_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsTube.comp_long

#check TopComb.SphereInvolution.IsTube.contMDiff_tubeInsert
/-- info: 'TopComb.SphereInvolution.IsTube.contMDiff_tubeInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsTube.contMDiff_tubeInsert

#check TopComb.SphereInvolution.IsTube.involutive_tubeInsert
/-- info: 'TopComb.SphereInvolution.IsTube.involutive_tubeInsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsTube.involutive_tubeInsert

#check TopComb.SphereInvolution.IsTube.tubeInsert_end
/-- info: 'TopComb.SphereInvolution.IsTube.tubeInsert_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsTube.tubeInsert_end

#check TopComb.SphereInvolution.IsTube.nonempty_cylinder
/-- info: 'TopComb.SphereInvolution.IsTube.nonempty_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsTube.nonempty_cylinder

#check TopComb.SphereInvolution.IsSum.lEquivalent_left
/-- info: 'TopComb.SphereInvolution.IsSum.lEquivalent_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.lEquivalent_left

#check TopComb.SphereInvolution.IsSum.lEquivalent
/-- info: 'TopComb.SphereInvolution.IsSum.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.IsSum.lEquivalent

#check TopComb.heightDeriv_eq
/-- info: 'TopComb.heightDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.heightDeriv_eq

#check TopComb.tangent_ext
/-- info: 'TopComb.tangent_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangent_ext

#check TopComb.nonempty_flattening
/-- info: 'TopComb.nonempty_flattening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_flattening

#check TopComb.Flattening.contMDiff_D
/-- info: 'TopComb.Flattening.contMDiff_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.contMDiff_D

#check TopComb.Flattening.strictMonoOn_S
/-- info: 'TopComb.Flattening.strictMonoOn_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.strictMonoOn_S

#check TopComb.Flattening.S_mem_Ioo
/-- info: 'TopComb.Flattening.S_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.S_mem_Ioo

#check TopComb.Flattening.D_injOn
/-- info: 'TopComb.Flattening.D_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.D_injOn

#check TopComb.Flattening.exists_D_eq
/-- info: 'TopComb.Flattening.exists_D_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.exists_D_eq

#check TopComb.Flattening.J_mem_Ioo
/-- info: 'TopComb.Flattening.J_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.J_mem_Ioo

#check TopComb.Flattening.exists_height
/-- info: 'TopComb.Flattening.exists_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.exists_height

#check TopComb.Flattening.D_lift
/-- info: 'TopComb.Flattening.D_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.D_lift

#check TopComb.Flattening.lift_mem
/-- info: 'TopComb.Flattening.lift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.lift_mem

#check TopComb.Flattening.lift_eq
/-- info: 'TopComb.Flattening.lift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.lift_eq

#check TopComb.Flattening.not_mem_Ioo
/-- info: 'TopComb.Flattening.not_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.not_mem_Ioo

#check TopComb.Flattening.lift_lift
/-- info: 'TopComb.Flattening.lift_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.lift_lift

#check TopComb.Flattening.fst_mfderiv_D
/-- info: 'TopComb.Flattening.fst_mfderiv_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.fst_mfderiv_D

#check TopComb.Flattening.heightDeriv_mfderiv_D
/-- info: 'TopComb.Flattening.heightDeriv_mfderiv_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.heightDeriv_mfderiv_D

#check TopComb.Flattening.contMDiff_coe_S
/-- info: 'TopComb.Flattening.contMDiff_coe_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.contMDiff_coe_S

#check TopComb.Flattening.dS_pos
/-- info: 'TopComb.Flattening.dS_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.dS_pos

#check TopComb.Flattening.isLocalDiffeomorphAt_D
/-- info: 'TopComb.Flattening.isLocalDiffeomorphAt_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.isLocalDiffeomorphAt_D

#check TopComb.Flattening.contMDiff_lift
/-- info: 'TopComb.Flattening.contMDiff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.contMDiff_lift

#check TopComb.heightDeriv_horizontal
/-- info: 'TopComb.heightDeriv_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.heightDeriv_horizontal

#check TopComb.heightDeriv_add
/-- info: 'TopComb.heightDeriv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.heightDeriv_add

#check TopComb.heightDeriv_smul
/-- info: 'TopComb.heightDeriv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.heightDeriv_smul

#check TopComb.mfderiv_horizontal
/-- info: 'TopComb.mfderiv_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_horizontal

#check TopComb.exists_fixed_pos
/-- info: 'TopComb.exists_fixed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixed_pos

#check TopComb.Flattening.orientsNear_end
/-- info: 'TopComb.Flattening.orientsNear_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Flattening.orientsNear_end

#check TopComb.exists_annulus_involution
/-- info: 'TopComb.exists_annulus_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_annulus_involution

#check TopComb.SphereInvolution.ExtendsOverDisc.lEquivalent_linear
/-- info: 'TopComb.SphereInvolution.ExtendsOverDisc.lEquivalent_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.ExtendsOverDisc.lEquivalent_linear

#check TopComb.SphereInvolution.lEquivalent_linear_iff
/-- info: 'TopComb.SphereInvolution.lEquivalent_linear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.lEquivalent_linear_iff
