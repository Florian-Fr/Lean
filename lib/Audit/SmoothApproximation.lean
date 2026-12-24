module

import TopComb.TransformationGroups.SmoothApproximation.Approximation
import TopComb.TransformationGroups.SmoothApproximation.DiskBundleTranslation
import TopComb.TransformationGroups.SmoothApproximation.EquivariantAverage
import TopComb.TransformationGroups.SmoothApproximation.EquivariantEmbedding
import TopComb.TransformationGroups.SmoothApproximation.InvariantCutoff
import TopComb.TransformationGroups.SmoothApproximation.LinearTube
import TopComb.TransformationGroups.SmoothApproximation.LocalApproximation
import TopComb.TransformationGroups.SmoothApproximation.LocalEmbedding
import TopComb.TransformationGroups.SmoothApproximation.SmoothHomotopy
import TopComb.TransformationGroups.SmoothApproximation.SphereConjugation

/-! # Axiom audit of the library: equivariant smooth embeddings and approximation

Prints the statements on equivariant smooth embeddings, equivariant smooth approximation, smooth
equivariant homotopies and translations of disk bundles used for Section VI.4 and Exercise VI.15 of
Bredon's *Introduction to Compact Transformation Groups* and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SmoothApproximation.lean`. -/

/-- info: 'TopComb.exists_homotopyWithin_of_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyWithin_of_locallyFinite

/-- info: 'TopComb.exists_homotopyWithin_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyWithin_contMDiff

/-- info: 'TopComb.exists_equivariant_homotopy_contMDiff_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_homotopy_contMDiff_dist_lt

/-- info: 'TopComb.bundleTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleTranslation

/-- info: 'TopComb.bundleTranslation_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bundleTranslation_mk

/-- info: 'TopComb.diskTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskTranslation

/-- info: 'TopComb.diskTranslation_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskTranslation_mk

/-- info: 'TopComb.diskBundleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBundleInclusion

/-- info: 'TopComb.diskBundleInclusion_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBundleInclusion_mk

/-- info: 'TopComb.diskBundleInclusion_diskTranslation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskBundleInclusion_diskTranslation

/-- info: 'TopComb.diskPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskPoint

/-- info: 'TopComb.coe_diskPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_diskPoint

/-- info: 'TopComb.exists_eq_mk_diskPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mk_diskPoint_one

/-- info: 'TopComb.diskTranslation_mk_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskTranslation_mk_smul

/-- info: 'TopComb.exists_diskTranslation_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diskTranslation_homeomorph

/-- info: 'TopComb.IsSmoothDiskBundleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothDiskBundleMap

/-- info: 'TopComb.exists_contMDiff_retraction_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_retraction_fiber

/-- info: 'TopComb.isSmoothDiskBundleMap_diskTranslation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothDiskBundleMap_diskTranslation_iff

/-- info: 'TopComb.IsSmoothOnSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOnSet

/-- info: 'TopComb.isSmoothOnSet_of_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothOnSet_of_contMDiffOn

/-- info: 'TopComb.isSmoothOnSet_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothOnSet_empty

/-- info: 'TopComb.IsSmoothOnSet.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOnSet.comp

/-- info: 'TopComb.IsSmoothOnSet.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOnSet.union

/-- info: 'TopComb.exists_contMDiff_approx_eqOn_of_isSmoothOnSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_approx_eqOn_of_isSmoothOnSet

/-- info: 'TopComb.equivariantAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantAverage

/-- info: 'TopComb.equivariantAverage_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantAverage_apply

/-- info: 'TopComb.equivariantAverage_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantAverage_eq_of_forall

/-- info: 'TopComb.equivariantAverage_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantAverage_smul

/-- info: 'TopComb.dist_equivariantAverage_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_equivariantAverage_le

/-- info: 'TopComb.contMDiff_equivariantAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_equivariantAverage

/-- info: 'TopComb.exists_equivariant_contMDiff_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_contMDiff_approx

/-- info: 'TopComb.isSmoothEmbedding_of_local_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEmbedding_of_local_leftInverse

/-- info: 'TopComb.exists_equivariant_embedding_near_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_embedding_near_compact

/-- info: 'TopComb.smul_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_interior

/-- info: 'TopComb.smul_mem_compl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_compl

/-- info: 'TopComb.exists_isCompact_invariant_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompact_invariant_nhds

/-- info: 'TopComb.exists_le_invariantAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_le_invariantAverage

/-- info: 'TopComb.invariantAverage_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantAverage_eq_of_forall

/-- info: 'TopComb.invariantAverage_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantAverage_le_one

/-- info: 'TopComb.exists_invariant_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_exhaustion

/-- info: 'TopComb.exists_invariant_contMDiff_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_contMDiff_cutoff

/-- info: 'TopComb.contMDiff_contRepresentation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_contRepresentation_smul

/-- info: 'TopComb.exists_intertwining_summand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_intertwining_summand

/-- info: 'TopComb.exists_orbit_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbit_retraction

/-- info: 'TopComb.cosetTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetTransport

/-- info: 'TopComb.contMDiff_cosetTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_cosetTransport

/-- info: 'TopComb.exists_linearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearTube

/-- info: 'TopComb.IsHomotopyWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyWithin

/-- info: 'TopComb.IsHomotopyWithin.continuous_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyWithin.continuous_right

/-- info: 'TopComb.IsHomotopyWithin.smul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyWithin.smul_right

/-- info: 'TopComb.IsHomotopyWithin.mem_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyWithin.mem_right

/-- info: 'TopComb.IsHomotopyWithin.eqOn_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyWithin.eqOn_right

/-- info: 'TopComb.IsHomotopyWithin.exists_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsHomotopyWithin.exists_trans

/-- info: 'TopComb.exists_invariant_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_retraction

/-- info: 'TopComb.exists_uniform_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_uniform_radius

/-- info: 'TopComb.exists_homotopyWithin_near_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyWithin_near_compact

/-- info: 'TopComb.TwistedProduct.normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.normSq

/-- info: 'TopComb.TwistedProduct.normSq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.normSq_mk

/-- info: 'TopComb.TwistedProduct.normSq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.normSq_smul

/-- info: 'TopComb.TwistedProduct.contMDiff_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiff_normSq

/-- info: 'TopComb.TwistedProduct.isCompact_normSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isCompact_normSq_le

/-- info: 'TopComb.IsSmoothTube.contMDiff_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.contMDiff_extend

/-- info: 'TopComb.exists_embedding_near_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_embedding_near_orbit

/-- info: 'TopComb.exists_equivariant_homotopy_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_homotopy_contMDiff

/-- info: 'TopComb.exists_contMDiff_equivariant_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_equivariant_extension

/-- info: 'TopComb.exists_contMDiff_equivariant_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_equivariant_homotopy

/-- info: 'TopComb.conjElement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjElement

/-- info: 'TopComb.coe_conjElement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_conjElement

/-- info: 'TopComb.conjElement_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjElement_mul

/-- info: 'TopComb.conjElement_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjElement_one

/-- info: 'TopComb.conjElement_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjElement_mem_iff

/-- info: 'TopComb.mul_conjElement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_conjElement

/-- info: 'TopComb.sphereConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConj

/-- info: 'TopComb.exists_eq_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_smul_smul

/-- info: 'TopComb.sphereConj_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConj_of_nonneg

/-- info: 'TopComb.norm_sphereConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sphereConj

/-- info: 'TopComb.sphereConj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConj_smul

/-- info: 'TopComb.conjElement_smul_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjElement_smul_eq_neg

/-- info: 'TopComb.sphereConj_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConj_smul_smul

/-- info: 'TopComb.sphereConj_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConj_homogeneous

/-- info: 'TopComb.sphereConj_eq_linearIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereConj_eq_linearIsometry
