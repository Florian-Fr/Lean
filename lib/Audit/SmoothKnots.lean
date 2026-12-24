module

import TopComb.TransformationGroups.SmoothKnots.BaseTube
import TopComb.TransformationGroups.SmoothKnots.BaseTubeChange
import TopComb.TransformationGroups.SmoothKnots.BaseTubeUniqueness
import TopComb.TransformationGroups.SmoothKnots.BoundaryDefiningFunction
import TopComb.TransformationGroups.SmoothKnots.BundleFrame
import TopComb.TransformationGroups.SmoothKnots.Classification
import TopComb.TransformationGroups.SmoothKnots.EmbeddedCharts
import TopComb.TransformationGroups.SmoothKnots.EmbeddedExtension
import TopComb.TransformationGroups.SmoothKnots.EquivariantFrame
import TopComb.TransformationGroups.SmoothKnots.FibreDiffeo
import TopComb.TransformationGroups.SmoothKnots.FibreGerm
import TopComb.TransformationGroups.SmoothKnots.FibreRepresentation
import TopComb.TransformationGroups.SmoothKnots.FibrewiseLinear
import TopComb.TransformationGroups.SmoothKnots.FixedPointTube
import TopComb.TransformationGroups.SmoothKnots.GramTheta
import TopComb.TransformationGroups.SmoothKnots.HalfSpaceParam
import TopComb.TransformationGroups.SmoothKnots.LinkingPhase
import TopComb.TransformationGroups.SmoothKnots.MeanPhase
import TopComb.TransformationGroups.SmoothKnots.Model
import TopComb.TransformationGroups.SmoothKnots.ModelOrbitMap
import TopComb.TransformationGroups.SmoothKnots.ModelTube
import TopComb.TransformationGroups.SmoothKnots.NearFixedPoints
import TopComb.TransformationGroups.SmoothKnots.NormalFunction
import TopComb.TransformationGroups.SmoothKnots.OrbitChartsOff
import TopComb.TransformationGroups.SmoothKnots.OrbitPoints
import TopComb.TransformationGroups.SmoothKnots.OrbitStructure
import TopComb.TransformationGroups.SmoothKnots.PairFunction
import TopComb.TransformationGroups.SmoothKnots.PairGauge
import TopComb.TransformationGroups.SmoothKnots.PairInvariance
import TopComb.TransformationGroups.SmoothKnots.PairRepIsometry
import TopComb.TransformationGroups.SmoothKnots.PairTransport
import TopComb.TransformationGroups.SmoothKnots.PairTurn
import TopComb.TransformationGroups.SmoothKnots.Pairs
import TopComb.TransformationGroups.SmoothKnots.PhaseExtension
import TopComb.TransformationGroups.SmoothKnots.Realization
import TopComb.TransformationGroups.SmoothKnots.RotationGauge
import TopComb.TransformationGroups.SmoothKnots.SpecialPart
import TopComb.TransformationGroups.SmoothKnots.SubmanifoldStructure
import TopComb.TransformationGroups.SmoothKnots.ThetaRoot
import TopComb.TransformationGroups.SmoothKnots.TopologicalEquivalence
import TopComb.TransformationGroups.SmoothKnots.TubeCharts
import TopComb.TransformationGroups.SmoothKnots.TubeComparison
import TopComb.TransformationGroups.SmoothKnots.Uniqueness
import TopComb.TransformationGroups.SmoothTubes.AmbientIsotopy

/-! # Axiom audit of the library: O(n)-knot manifolds

Prints the statements on `O(n)`-knot manifolds (Section VI.7 of Bredon's *Introduction to
Compact Transformation Groups*) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SmoothKnots.lean`. -/

#check TopComb.IsRegularFamily.exists_local_inverse
/-- info: 'TopComb.IsRegularFamily.exists_local_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.exists_local_inverse

#check TopComb.exists_quadratic_subset
/-- info: 'TopComb.exists_quadratic_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_quadratic_subset

#check TopComb.IsRegularFamily.exists_baseTube
/-- info: 'TopComb.IsRegularFamily.exists_baseTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.exists_baseTube

#check TopComb.exists_local_extension_halfSpace
/-- info: 'TopComb.exists_local_extension_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_extension_halfSpace

#check TopComb.exists_contMDiff_extension_halfSpace
/-- info: 'TopComb.exists_contMDiff_extension_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_extension_halfSpace

#check TopComb.IsKnotTube.isBaseTube
/-- info: 'TopComb.IsKnotTube.isBaseTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.isBaseTube

#check TopComb.IsBaseTube.mem_zero
/-- info: 'TopComb.IsBaseTube.mem_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.mem_zero

#check TopComb.IsBaseTube.compactSpace
/-- info: 'TopComb.IsBaseTube.compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.compactSpace

#check TopComb.IsBaseTube.connectedSpace
/-- info: 'TopComb.IsBaseTube.connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.connectedSpace

#check TopComb.IsBaseTube.t2Space
/-- info: 'TopComb.IsBaseTube.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.t2Space

#check TopComb.IsBaseTube.exists_diffeomorph
/-- info: 'TopComb.IsBaseTube.exists_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.exists_diffeomorph

#check TopComb.exists_eq_mul_add_mul_conj
/-- info: 'TopComb.exists_eq_mul_add_mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mul_add_mul_conj

#check TopComb.norm_ne_norm_of_injective
/-- info: 'TopComb.norm_ne_norm_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_ne_norm_of_injective

#check TopComb.isUnit_of_forall_eq_zero
/-- info: 'TopComb.isUnit_of_forall_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_of_forall_eq_zero

#check TopComb.snd_eq_linCoeff_add_conjCoeff
/-- info: 'TopComb.snd_eq_linCoeff_add_conjCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.snd_eq_linCoeff_add_conjCoeff

#check TopComb.isUnit_one_add_smul_sub_one
/-- info: 'TopComb.isUnit_one_add_smul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_one_add_smul_sub_one

#check TopComb.IsBaseTube.comp_conj
/-- info: 'TopComb.IsBaseTube.comp_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.comp_conj

#check TopComb.IsBaseTube.exists_mem_image
/-- info: 'TopComb.IsBaseTube.exists_mem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.exists_mem_image

#check TopComb.IsBaseTube.surjective_fderiv
/-- info: 'TopComb.IsBaseTube.surjective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.surjective_fderiv

#check TopComb.exists_eq_change
/-- info: 'TopComb.exists_eq_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_change

#check TopComb.IsBaseTube.fst_change_eq_zero
/-- info: 'TopComb.IsBaseTube.fst_change_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.fst_change_eq_zero

#check TopComb.IsBaseTube.agreesUpToRotation
/-- info: 'TopComb.IsBaseTube.agreesUpToRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.agreesUpToRotation

#check TopComb.IsBaseTube.exists_rotation
/-- info: 'TopComb.IsBaseTube.exists_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBaseTube.exists_rotation

#check TopComb.exists_boundaryDefiningFunction
/-- info: 'TopComb.exists_boundaryDefiningFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_boundaryDefiningFunction

#check TopComb.isClosed_dependentPairs
/-- info: 'TopComb.isClosed_dependentPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_dependentPairs

#check TopComb.isometry_smul_framePair
/-- info: 'TopComb.isometry_smul_framePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometry_smul_framePair

#check TopComb.norm_smul_framePair
/-- info: 'TopComb.norm_smul_framePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_smul_framePair

#check TopComb.continuous_dependentDist
/-- info: 'TopComb.continuous_dependentDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_dependentDist

#check TopComb.dependentDist_smul
/-- info: 'TopComb.dependentDist_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dependentDist_smul

#check TopComb.dependentPairs_nonempty
/-- info: 'TopComb.dependentPairs_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dependentPairs_nonempty

#check TopComb.dependentDist_pos
/-- info: 'TopComb.dependentDist_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dependentDist_pos

#check TopComb.notMem_dependentPairs_of_norm_sub_le
/-- info: 'TopComb.notMem_dependentPairs_of_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_dependentPairs_of_norm_sub_le

#check TopComb.injective_of_basePair_notMem
/-- info: 'TopComb.injective_of_basePair_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_of_basePair_notMem

#check TopComb.exists_equivariant_basePair
/-- info: 'TopComb.exists_equivariant_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_basePair

#check TopComb.convex_closeMaps
/-- info: 'TopComb.convex_closeMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_closeMaps

#check TopComb.exists_local_closeMaps
/-- info: 'TopComb.exists_local_closeMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_closeMaps

#check TopComb.exists_equivariant_closeMaps
/-- info: 'TopComb.exists_equivariant_closeMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_closeMaps

#check TopComb.exists_equivariant_metric_equiv
/-- info: 'TopComb.exists_equivariant_metric_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_metric_equiv

#check TopComb.SmoothKnotManifold.IsEquivalent.symm
/-- info: 'TopComb.SmoothKnotManifold.IsEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothKnotManifold.IsEquivalent.symm

#check TopComb.KnotPair.IsEquivalent.symm
/-- info: 'TopComb.KnotPair.IsEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotPair.IsEquivalent.symm

#check TopComb.SmoothKnotManifold.LiesOver.of_isEquivalent
/-- info: 'TopComb.SmoothKnotManifold.LiesOver.of_isEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothKnotManifold.LiesOver.of_isEquivalent

#check TopComb.SmoothKnotManifold.exists_liesOver
/-- info: 'TopComb.SmoothKnotManifold.exists_liesOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothKnotManifold.exists_liesOver

#check TopComb.KnotPair.exists_liesOver
/-- info: 'TopComb.KnotPair.exists_liesOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotPair.exists_liesOver

#check TopComb.SmoothKnotManifold.LiesOver.isEquivalent_pair
/-- info: 'TopComb.SmoothKnotManifold.LiesOver.isEquivalent_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothKnotManifold.LiesOver.isEquivalent_pair

#check TopComb.SmoothKnotManifold.LiesOver.isEquivalent
/-- info: 'TopComb.SmoothKnotManifold.LiesOver.isEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothKnotManifold.LiesOver.isEquivalent

#check TopComb.SmoothKnotManifold.exists_equiv_classes
/-- info: 'TopComb.SmoothKnotManifold.exists_equiv_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothKnotManifold.exists_equiv_classes

#check TopComb.IsSmoothlyEmbedded.exists_retraction
/-- info: 'TopComb.IsSmoothlyEmbedded.exists_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.exists_retraction

#check TopComb.IsSmoothlyEmbedded.contMDiffAt_iff
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiffAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiffAt_iff

#check TopComb.IsSmoothlyEmbedded.contMDiff_iff
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiff_iff

#check TopComb.IsSmoothlyEmbedded.contMDiffOn_iff
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiffOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiffOn_iff

#check TopComb.IsSmoothlyEmbedded.contMDiffAt_of_comp
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiffAt_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiffAt_of_comp

#check TopComb.exists_isSmoothlyEmbedded
/-- info: 'TopComb.exists_isSmoothlyEmbedded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSmoothlyEmbedded

#check TopComb.exists_openPartialHomeomorph_of_isInvertible
/-- info: 'TopComb.exists_openPartialHomeomorph_of_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_openPartialHomeomorph_of_isInvertible

#check TopComb.exists_regularParam
/-- info: 'TopComb.exists_regularParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_regularParam

#check TopComb.IsSmoothlyEmbedded.comp
/-- info: 'TopComb.IsSmoothlyEmbedded.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.comp

#check TopComb.IsSmoothlyEmbedded.exists_extension
/-- info: 'TopComb.IsSmoothlyEmbedded.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.exists_extension

#check TopComb.IsSmoothlyEmbedded.exists_smooth_retraction
/-- info: 'TopComb.IsSmoothlyEmbedded.exists_smooth_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.exists_smooth_retraction

#check TopComb.isSmoothlyEmbedded_boundary
/-- info: 'TopComb.isSmoothlyEmbedded_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothlyEmbedded_boundary

#check TopComb.linearMap_eq_zero_of_basePair
/-- info: 'TopComb.linearMap_eq_zero_of_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearMap_eq_zero_of_basePair

#check TopComb.linearMap_eq_of_basePair
/-- info: 'TopComb.linearMap_eq_of_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearMap_eq_of_basePair

#check TopComb.frameRightLinear_apply
/-- info: 'TopComb.frameRightLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameRightLinear_apply

#check TopComb.eq_frameRight_of_equivariant
/-- info: 'TopComb.eq_frameRight_of_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_frameRight_of_equivariant

#check TopComb.planeCoeff_of_isometry
/-- info: 'TopComb.planeCoeff_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeCoeff_of_isometry

#check TopComb.exists_smul_basePair_eq_of_isometry
/-- info: 'TopComb.exists_smul_basePair_eq_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_basePair_eq_of_isometry

#check TopComb.gramTheta_frameRight_basePair
/-- info: 'TopComb.gramTheta_frameRight_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_frameRight_basePair

#check TopComb.isLocalDiffeomorph_prodMk_snd
/-- info: 'TopComb.isLocalDiffeomorph_prodMk_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_prodMk_snd

#check TopComb.IsFibreDiffeo.symm
/-- info: 'TopComb.IsFibreDiffeo.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreDiffeo.symm

#check TopComb.IsFibreDiffeo.comp
/-- info: 'TopComb.IsFibreDiffeo.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreDiffeo.comp

#check TopComb.IsFibreDiffeo.id
/-- info: 'TopComb.IsFibreDiffeo.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreDiffeo.id

#check TopComb.isFibreDiffeo_of_contracting
/-- info: 'TopComb.isFibreDiffeo_of_contracting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFibreDiffeo_of_contracting

#check TopComb.exists_isFibreDiffeo_of_lipschitz
/-- info: 'TopComb.exists_isFibreDiffeo_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFibreDiffeo_of_lipschitz

#check TopComb.contMDiffAt_fderiv_fst
/-- info: 'TopComb.contMDiffAt_fderiv_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_fderiv_fst

#check TopComb.exists_lipschitzOnWith_of_fderiv_eq_zero
/-- info: 'TopComb.exists_lipschitzOnWith_of_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lipschitzOnWith_of_fderiv_eq_zero

#check TopComb.isFibreGerm_fst
/-- info: 'TopComb.isFibreGerm_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFibreGerm_fst

#check TopComb.exists_forall_norm_lt
/-- info: 'TopComb.exists_forall_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_norm_lt

#check TopComb.IsFibreGerm.comp
/-- info: 'TopComb.IsFibreGerm.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreGerm.comp

#check TopComb.IsFibreGerm.congr
/-- info: 'TopComb.IsFibreGerm.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreGerm.congr

#check TopComb.exists_isFibreGerm_of_lipschitz
/-- info: 'TopComb.exists_isFibreGerm_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFibreGerm_of_lipschitz

#check TopComb.fst_inverse_eq_zero
/-- info: 'TopComb.fst_inverse_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fst_inverse_eq_zero

#check TopComb.isFibreGerm_linear
/-- info: 'TopComb.isFibreGerm_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFibreGerm_linear

#check TopComb.hasDerivAt_fst_smul
/-- info: 'TopComb.hasDerivAt_fst_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_fst_smul

#check TopComb.eventually_norm_smul_lt
/-- info: 'TopComb.eventually_norm_smul_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_norm_smul_lt

#check TopComb.fst_fderiv_eq_zero
/-- info: 'TopComb.fst_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fst_fderiv_eq_zero

#check TopComb.isFibreGerm_of_fderiv
/-- info: 'TopComb.isFibreGerm_of_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFibreGerm_of_fderiv

#check TopComb.isClosed_image_proj_of_subset
/-- info: 'TopComb.isClosed_image_proj_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_image_proj_of_subset

#check TopComb.IsSmoothGVectorBundle.exists_fibreRep
/-- info: 'TopComb.IsSmoothGVectorBundle.exists_fibreRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.exists_fibreRep

#check TopComb.IsSmoothGVectorBundle.smul_mk_fibreRep
/-- info: 'TopComb.IsSmoothGVectorBundle.smul_mk_fibreRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.smul_mk_fibreRep

#check TopComb.IsSmoothGVectorBundle.smul_eq_fibreRep
/-- info: 'TopComb.IsSmoothGVectorBundle.smul_eq_fibreRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothGVectorBundle.smul_eq_fibreRep

#check TopComb.inner_fibreRep
/-- info: 'TopComb.inner_fibreRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_fibreRep

#check TopComb.basePairSet_inner_self
/-- info: 'TopComb.basePairSet_inner_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.basePairSet_inner_self

#check TopComb.isClosed_basePairSet
/-- info: 'TopComb.isClosed_basePairSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_basePairSet

#check TopComb.IsFibreFrame.mk_mem
/-- info: 'TopComb.IsFibreFrame.mk_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreFrame.mk_mem

#check TopComb.IsFibreFrame.exists_eq
/-- info: 'TopComb.IsFibreFrame.exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFibreFrame.exists_eq

#check TopComb.exists_contMDiff_linear_of_local
/-- info: 'TopComb.exists_contMDiff_linear_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_linear_of_local

#check TopComb.contMDiffAt_clm_of_apply
/-- info: 'TopComb.contMDiffAt_clm_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_clm_of_apply

#check TopComb.exists_smoothBundleEquiv
/-- info: 'TopComb.exists_smoothBundleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smoothBundleEquiv

#check TopComb.exists_diffeomorph_prod
/-- info: 'TopComb.exists_diffeomorph_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_prod

#check TopComb.exists_framePair_map_of_isOrbitMap
/-- info: 'TopComb.exists_framePair_map_of_isOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_framePair_map_of_isOrbitMap

#check TopComb.IsKnotManifold.exists_framePair_map
/-- info: 'TopComb.IsKnotManifold.exists_framePair_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_framePair_map

#check TopComb.notMem_dependentPairs_of_stabilizer
/-- info: 'TopComb.notMem_dependentPairs_of_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_dependentPairs_of_stabilizer

#check TopComb.IsInvariantTube.finrank_eq
/-- info: 'TopComb.IsInvariantTube.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.finrank_eq

#check TopComb.IsInvariantTube.exists_isFibreFrame
/-- info: 'TopComb.IsInvariantTube.exists_isFibreFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsInvariantTube.exists_isFibreFrame

#check TopComb.IsKnotManifold.exists_trivialization
/-- info: 'TopComb.IsKnotManifold.exists_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_trivialization

#check TopComb.gramTheta_fst
/-- info: 'TopComb.gramTheta_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_fst

#check TopComb.gramTheta_snd
/-- info: 'TopComb.gramTheta_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_snd

#check TopComb.pairGram_fst
/-- info: 'TopComb.pairGram_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_fst

#check TopComb.pairGram_snd_re
/-- info: 'TopComb.pairGram_snd_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_snd_re

#check TopComb.pairGram_snd_im
/-- info: 'TopComb.pairGram_snd_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_snd_im

#check TopComb.pairGram_fst_nonneg
/-- info: 'TopComb.pairGram_fst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_fst_nonneg

#check TopComb.pairGram_fst_eq
/-- info: 'TopComb.pairGram_fst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_fst_eq

#check TopComb.gramTheta_nonneg
/-- info: 'TopComb.gramTheta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_nonneg

#check TopComb.gramTheta_mem
/-- info: 'TopComb.gramTheta_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_mem

#check TopComb.gramTheta_smul
/-- info: 'TopComb.gramTheta_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_smul

#check TopComb.gramTheta_eq_iff_pairGram
/-- info: 'TopComb.gramTheta_eq_iff_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_eq_iff_pairGram

#check TopComb.gramTheta_eq_iff
/-- info: 'TopComb.gramTheta_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_eq_iff

#check TopComb.gramTheta_eq_zero_iff
/-- info: 'TopComb.gramTheta_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_eq_zero_iff

#check TopComb.exists_gramTheta_eq
/-- info: 'TopComb.exists_gramTheta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gramTheta_eq

#check TopComb.contDiff_pairGram
/-- info: 'TopComb.contDiff_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_pairGram

#check TopComb.contDiff_normSq
/-- info: 'TopComb.contDiff_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_normSq

#check TopComb.contDiff_gramTheta
/-- info: 'TopComb.contDiff_gramTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_gramTheta

#check TopComb.pairGram_add_smul
/-- info: 'TopComb.pairGram_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_add_smul

#check TopComb.fderiv_apply_of_line
/-- info: 'TopComb.fderiv_apply_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_apply_of_line

#check TopComb.fderiv_pairGram
/-- info: 'TopComb.fderiv_pairGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_pairGram

#check TopComb.pairGramPolar_conj
/-- info: 'TopComb.pairGramPolar_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGramPolar_conj

#check TopComb.pairGramPolar_self
/-- info: 'TopComb.pairGramPolar_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGramPolar_self

#check TopComb.fderiv_gramTheta
/-- info: 'TopComb.fderiv_gramTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_gramTheta

#check TopComb.exists_fderiv_gramTheta_snd
/-- info: 'TopComb.exists_fderiv_gramTheta_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fderiv_gramTheta_snd

#check TopComb.fderiv_gramTheta_fst_eq_zero
/-- info: 'TopComb.fderiv_gramTheta_fst_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_gramTheta_fst_eq_zero

#check TopComb.surjective_fderiv_gramTheta
/-- info: 'TopComb.surjective_fderiv_gramTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_fderiv_gramTheta

#check TopComb.SmoothParam.exists_extension
/-- info: 'TopComb.SmoothParam.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.exists_extension

#check TopComb.SmoothParam.exists_fderiv_eq
/-- info: 'TopComb.SmoothParam.exists_fderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.exists_fderiv_eq

#check TopComb.SmoothParam.exists_mfderiv_eq
/-- info: 'TopComb.SmoothParam.exists_mfderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.exists_mfderiv_eq

#check TopComb.exists_orientation_of_compl_range
/-- info: 'TopComb.exists_orientation_of_compl_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orientation_of_compl_range

#check TopComb.secondCountableTopology_of_chartedSpace
/-- info: 'TopComb.secondCountableTopology_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_of_chartedSpace

#check TopComb.exists_boundaryData
/-- info: 'TopComb.exists_boundaryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_boundaryData

#check TopComb.IsKnotPair.exists_linkingPhase
/-- info: 'TopComb.IsKnotPair.exists_linkingPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotPair.exists_linkingPhase

#check TopComb.integrable_circle
/-- info: 'TopComb.integrable_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integrable_circle

#check TopComb.exists_isMeanPhase
/-- info: 'TopComb.exists_isMeanPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isMeanPhase

#check TopComb.exists_eq_const_of_exp_eq
/-- info: 'TopComb.exists_eq_const_of_exp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_const_of_exp_eq

#check TopComb.IsMeanPhase.unique
/-- info: 'TopComb.IsMeanPhase.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMeanPhase.unique

#check TopComb.IsMeanPhase.rotate
/-- info: 'TopComb.IsMeanPhase.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMeanPhase.rotate

#check TopComb.continuous_of_isMeanPhase
/-- info: 'TopComb.continuous_of_isMeanPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_isMeanPhase

#check TopComb.KnotModel.proj_mk
/-- info: 'TopComb.KnotModel.proj_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.proj_mk

#check TopComb.KnotModel.vec_mk
/-- info: 'TopComb.KnotModel.vec_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.vec_mk

#check TopComb.KnotModel.incl_mk
/-- info: 'TopComb.KnotModel.incl_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.incl_mk

#check TopComb.KnotModel.incl_eq
/-- info: 'TopComb.KnotModel.incl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.incl_eq

#check TopComb.KnotModel.gramTheta_vec
/-- info: 'TopComb.KnotModel.gramTheta_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.gramTheta_vec

#check TopComb.KnotModel.ext
/-- info: 'TopComb.KnotModel.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.ext

#check TopComb.KnotModel.proj_smul
/-- info: 'TopComb.KnotModel.proj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.proj_smul

#check TopComb.KnotModel.vec_smul
/-- info: 'TopComb.KnotModel.vec_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.vec_smul

#check TopComb.KnotModel.isEmbedding_incl
/-- info: 'TopComb.KnotModel.isEmbedding_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.isEmbedding_incl

#check TopComb.KnotModel.continuous_proj
/-- info: 'TopComb.KnotModel.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.continuous_proj

#check TopComb.KnotModel.continuous_vec
/-- info: 'TopComb.KnotModel.continuous_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.continuous_vec

#check TopComb.KnotModel.isClosed_range_incl
/-- info: 'TopComb.KnotModel.isClosed_range_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.isClosed_range_incl

#check TopComb.KnotModel.exists_isEmbeddedChart
/-- info: 'TopComb.KnotModel.exists_isEmbeddedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.exists_isEmbeddedChart

#check TopComb.IsRegularFamily.exists_extension
/-- info: 'TopComb.IsRegularFamily.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.exists_extension

#check TopComb.IsRegularFamily.exists_isSmoothlyEmbedded
/-- info: 'TopComb.IsRegularFamily.exists_isSmoothlyEmbedded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.exists_isSmoothlyEmbedded

#check TopComb.SmoothParam.contMDiffAt_of_sq
/-- info: 'TopComb.SmoothParam.contMDiffAt_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothParam.contMDiffAt_of_sq

#check TopComb.exists_eq_mul_of_zero
/-- info: 'TopComb.exists_eq_mul_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_mul_of_zero

#check TopComb.contDiff_const_smul_framePair
/-- info: 'TopComb.contDiff_const_smul_framePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_const_smul_framePair

#check TopComb.framePair_mem_fixedPoints_iff
/-- info: 'TopComb.framePair_mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.framePair_mem_fixedPoints_iff

#check TopComb.KnotModel.isProperMap_gramTheta
/-- info: 'TopComb.KnotModel.isProperMap_gramTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.isProperMap_gramTheta

#check TopComb.KnotModel.isProperMap_proj
/-- info: 'TopComb.KnotModel.isProperMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.isProperMap_proj

#check TopComb.KnotModel.isOrbitMap_proj
/-- info: 'TopComb.KnotModel.isOrbitMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.isOrbitMap_proj

#check TopComb.KnotModel.mem_fixedPoints_iff
/-- info: 'TopComb.KnotModel.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KnotModel.mem_fixedPoints_iff

#check TopComb.contMDiff_smul_framePair
/-- info: 'TopComb.contMDiff_smul_framePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_smul_framePair

#check TopComb.IsSmoothlyEmbedded.contMDiff_proj
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiff_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiff_proj

#check TopComb.IsSmoothlyEmbedded.contMDiff_vec
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiff_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiff_vec

#check TopComb.IsSmoothlyEmbedded.contMDiffSMul
/-- info: 'TopComb.IsSmoothlyEmbedded.contMDiffSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.contMDiffSMul

#check TopComb.IsRegularFamily.isSmoothOrbitMapOff_proj
/-- info: 'TopComb.IsRegularFamily.isSmoothOrbitMapOff_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.isSmoothOrbitMapOff_proj

#check TopComb.contDiff_baseQuad
/-- info: 'TopComb.contDiff_baseQuad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_baseQuad

#check TopComb.baseQuad_nonneg
/-- info: 'TopComb.baseQuad_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseQuad_nonneg

#check TopComb.baseQuad_smul
/-- info: 'TopComb.baseQuad_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseQuad_smul

#check TopComb.baseShrink_zero
/-- info: 'TopComb.baseShrink_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseShrink_zero

#check TopComb.baseShrink_nonneg
/-- info: 'TopComb.baseShrink_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseShrink_nonneg

#check TopComb.baseGrow_nonneg
/-- info: 'TopComb.baseGrow_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseGrow_nonneg

#check TopComb.baseQuad_baseShrink
/-- info: 'TopComb.baseQuad_baseShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseQuad_baseShrink

#check TopComb.sub_baseQuad_baseShrink
/-- info: 'TopComb.sub_baseQuad_baseShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sub_baseQuad_baseShrink

#check TopComb.baseQuad_baseShrink_lt
/-- info: 'TopComb.baseQuad_baseShrink_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseQuad_baseShrink_lt

#check TopComb.one_add_baseQuad_baseGrow
/-- info: 'TopComb.one_add_baseQuad_baseGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_add_baseQuad_baseGrow

#check TopComb.baseGrow_baseShrink
/-- info: 'TopComb.baseGrow_baseShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseGrow_baseShrink

#check TopComb.baseShrink_baseGrow
/-- info: 'TopComb.baseShrink_baseGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseShrink_baseGrow

#check TopComb.contDiffOn_baseShrink
/-- info: 'TopComb.contDiffOn_baseShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffOn_baseShrink

#check TopComb.contDiffOn_baseGrow
/-- info: 'TopComb.contDiffOn_baseGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffOn_baseGrow

#check TopComb.pairGram_const_smul
/-- info: 'TopComb.pairGram_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_const_smul

#check TopComb.gramTheta_const_smul
/-- info: 'TopComb.gramTheta_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_const_smul

#check TopComb.gramTheta_vecShrink
/-- info: 'TopComb.gramTheta_vecShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_vecShrink

#check TopComb.gramTheta_vecGrow
/-- info: 'TopComb.gramTheta_vecGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_vecGrow

#check TopComb.vecGrow_vecShrink
/-- info: 'TopComb.vecGrow_vecShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vecGrow_vecShrink

#check TopComb.vecShrink_vecGrow
/-- info: 'TopComb.vecShrink_vecGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vecShrink_vecGrow

#check TopComb.contDiff_vecShrink
/-- info: 'TopComb.contDiff_vecShrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_vecShrink

#check TopComb.contDiffOn_vecGrow
/-- info: 'TopComb.contDiffOn_vecGrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffOn_vecGrow

#check TopComb.vecShrink_smul
/-- info: 'TopComb.vecShrink_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vecShrink_smul

#check TopComb.IsRegularFamily.exists_isKnotTube
/-- info: 'TopComb.IsRegularFamily.exists_isKnotTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.exists_isKnotTube

#check IsLocalDiffeomorph.exists_leftInverse
/-- info: 'IsLocalDiffeomorph.exists_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsLocalDiffeomorph.exists_leftInverse

#check TopComb.exists_norm_baseShrink_lt
/-- info: 'TopComb.exists_norm_baseShrink_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_norm_baseShrink_lt

#check TopComb.baseShrink_rotation
/-- info: 'TopComb.baseShrink_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseShrink_rotation

#check TopComb.IsKnotTube.exists_isMapOver_near
/-- info: 'TopComb.IsKnotTube.exists_isMapOver_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.exists_isMapOver_near

#check TopComb.injective_of_le_norm
/-- info: 'TopComb.injective_of_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_of_le_norm

#check TopComb.eventually_norm_sub_le
/-- info: 'TopComb.eventually_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_norm_sub_le

#check TopComb.exists_smooth_of_linear_phase
/-- info: 'TopComb.exists_smooth_of_linear_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_of_linear_phase

#check TopComb.exists_normalFunction
/-- info: 'TopComb.exists_normalFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalFunction

#check TopComb.exists_normalFunction_of_vectorBundle
/-- info: 'TopComb.exists_normalFunction_of_vectorBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalFunction_of_vectorBundle

#check TopComb.IsOrbitSpaceChart.restr_off
/-- info: 'TopComb.IsOrbitSpaceChart.restr_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitSpaceChart.restr_off

#check TopComb.exists_isSmoothOrbitMapOff_of_charts
/-- info: 'TopComb.exists_isSmoothOrbitMapOff_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSmoothOrbitMapOff_of_charts

#check TopComb.IsOrbitMap.exists_isOpenEmbedding_slice
/-- info: 'TopComb.IsOrbitMap.exists_isOpenEmbedding_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_isOpenEmbedding_slice

#check TopComb.isProductSlice_of_continuousLinearEquiv
/-- info: 'TopComb.isProductSlice_of_continuousLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProductSlice_of_continuousLinearEquiv

#check TopComb.IsOrbitMap.exists_isSmoothTube_of_forall_stabilizer_eq
/-- info: 'TopComb.IsOrbitMap.exists_isSmoothTube_of_forall_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_isSmoothTube_of_forall_stabilizer_eq

#check TopComb.IsOrbitMap.exists_isOrbitChart_of_forall_stabilizer_eq
/-- info: 'TopComb.IsOrbitMap.exists_isOrbitChart_of_forall_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_isOrbitChart_of_forall_stabilizer_eq

#check TopComb.IsOrbitMap.isRegularOrbitPoint_of_forall_stabilizer_eq
/-- info: 'TopComb.IsOrbitMap.isRegularOrbitPoint_of_forall_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.isRegularOrbitPoint_of_forall_stabilizer_eq

#check TopComb.IsOrbitMap.exists_isProductSlice_of_boundary
/-- info: 'TopComb.IsOrbitMap.exists_isProductSlice_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_isProductSlice_of_boundary

#check TopComb.IsOrbitMap.exists_isOrbitChart_of_boundary
/-- info: 'TopComb.IsOrbitMap.exists_isOrbitChart_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_isOrbitChart_of_boundary

#check TopComb.mem_closure_compl_boundary
/-- info: 'TopComb.mem_closure_compl_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closure_compl_boundary

#check TopComb.orbitType_orthogonalStabilizer_ne
/-- info: 'TopComb.orbitType_orthogonalStabilizer_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_orthogonalStabilizer_ne

#check TopComb.knotStructure_two_le
/-- info: 'TopComb.knotStructure_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.knotStructure_two_le

#check TopComb.stabilizer_eq_of_le_of_knotStructure
/-- info: 'TopComb.stabilizer_eq_of_le_of_knotStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_le_of_knotStructure

#check TopComb.stabilizer_eq_iff_of_knotStructure
/-- info: 'TopComb.stabilizer_eq_iff_of_knotStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_iff_of_knotStructure

#check TopComb.IsKnotManifold.exists_isOrbitChart
/-- info: 'TopComb.IsKnotManifold.exists_isOrbitChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_isOrbitChart

#check TopComb.IsKnotManifold.exists_fixedPoint_tube
/-- info: 'TopComb.IsKnotManifold.exists_fixedPoint_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_fixedPoint_tube

#check TopComb.IsKnotManifold.exists_isKnotOrbitMap
/-- info: 'TopComb.IsKnotManifold.exists_isKnotOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_isKnotOrbitMap

#check TopComb.exists_chart_subset
/-- info: 'TopComb.exists_chart_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chart_subset

#check TopComb.exists_chart_of_tube
/-- info: 'TopComb.exists_chart_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chart_of_tube

#check TopComb.IsKnotPair.exists_boundaryFunction
/-- info: 'TopComb.IsKnotPair.exists_boundaryFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotPair.exists_boundaryFunction

#check TopComb.exists_isRegularFamily_of_boundary
/-- info: 'TopComb.exists_isRegularFamily_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isRegularFamily_of_boundary

#check TopComb.IsKnotPair.exists_isRegularFamily
/-- info: 'TopComb.IsKnotPair.exists_isRegularFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotPair.exists_isRegularFamily

#check TopComb.PuncturedBase.isInducing_val
/-- info: 'TopComb.PuncturedBase.isInducing_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.isInducing_val

#check TopComb.PuncturedBase.continuous_val
/-- info: 'TopComb.PuncturedBase.continuous_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.continuous_val

#check TopComb.PuncturedBase.continuous_mk
/-- info: 'TopComb.PuncturedBase.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.continuous_mk

#check TopComb.PuncturedBase.homotopic_toInterior
/-- info: 'TopComb.PuncturedBase.homotopic_toInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.homotopic_toInterior

#check TopComb.PuncturedBase.homotopic_toBoundary
/-- info: 'TopComb.PuncturedBase.homotopic_toBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.homotopic_toBoundary

#check TopComb.PuncturedBase.isPreconnected_interior
/-- info: 'TopComb.PuncturedBase.isPreconnected_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.isPreconnected_interior

#check TopComb.PuncturedBase.isPreconnected_boundary
/-- info: 'TopComb.PuncturedBase.isPreconnected_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.isPreconnected_boundary

#check TopComb.PuncturedBase.add_normSq_pos
/-- info: 'TopComb.PuncturedBase.add_normSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.add_normSq_pos

#check TopComb.PuncturedBase.gram_mem
/-- info: 'TopComb.PuncturedBase.gram_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.gram_mem

#check TopComb.PuncturedBase.gram_fst_pos
/-- info: 'TopComb.PuncturedBase.gram_fst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.gram_fst_pos

#check TopComb.PuncturedBase.continuous_gram
/-- info: 'TopComb.PuncturedBase.continuous_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.continuous_gram

#check TopComb.PuncturedBase.continuous_sect
/-- info: 'TopComb.PuncturedBase.continuous_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.continuous_sect

#check TopComb.PuncturedBase.pairGram_sect
/-- info: 'TopComb.PuncturedBase.pairGram_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.pairGram_sect

#check TopComb.PuncturedBase.gramTheta_sect
/-- info: 'TopComb.PuncturedBase.gramTheta_sect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuncturedBase.gramTheta_sect

#check TopComb.coeff_eq_of_pairGram_eq
/-- info: 'TopComb.coeff_eq_of_pairGram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_eq_of_pairGram_eq

#check TopComb.coe_unitMap_mul
/-- info: 'TopComb.coe_unitMap_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_unitMap_mul

#check TopComb.IsPairGauge.exists_coeff
/-- info: 'TopComb.IsPairGauge.exists_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairGauge.exists_coeff

#check TopComb.IsPairGauge.normSq_le_normSq
/-- info: 'TopComb.IsPairGauge.normSq_le_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairGauge.normSq_le_normSq

#check TopComb.IsPairGauge.exists_angle
/-- info: 'TopComb.IsPairGauge.exists_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairGauge.exists_angle

#check TopComb.IsPairGauge.exists_eq_near_zero
/-- info: 'TopComb.IsPairGauge.exists_eq_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairGauge.exists_eq_near_zero

#check TopComb.IsKnotTube.comp_equivariant
/-- info: 'TopComb.IsKnotTube.comp_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.comp_equivariant

#check TopComb.IsKnotTube.reparam
/-- info: 'TopComb.IsKnotTube.reparam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.reparam

#check TopComb.IsKnotOrbitMap.comp_equivariant
/-- info: 'TopComb.IsKnotOrbitMap.comp_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.comp_equivariant

#check TopComb.IsKnotTube.range_zero_section
/-- info: 'TopComb.IsKnotTube.range_zero_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.range_zero_section

#check TopComb.IsKnotTube.exists_param
/-- info: 'TopComb.IsKnotTube.exists_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.exists_param

#check TopComb.IsKnotOrbitMap.contMDiff_of_comp_eq
/-- info: 'TopComb.IsKnotOrbitMap.contMDiff_of_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.contMDiff_of_comp_eq

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_pair
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_pair

#check TopComb.pairInner_self
/-- info: 'TopComb.pairInner_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairInner_self

#check TopComb.pairInner_smul_smul
/-- info: 'TopComb.pairInner_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairInner_smul_smul

#check TopComb.eq_zero_of_pairInner_self
/-- info: 'TopComb.eq_zero_of_pairInner_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_pairInner_self

#check TopComb.exists_smul_basePair_eq_of_inner
/-- info: 'TopComb.exists_smul_basePair_eq_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_basePair_eq_of_inner

#check TopComb.inner_equivariant_eq
/-- info: 'TopComb.inner_equivariant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_equivariant_eq

#check TopComb.IsPairRep.exists_isometry
/-- info: 'TopComb.IsPairRep.exists_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPairRep.exists_isometry

#check TopComb.IsKnotTube.comp_diffeomorph
/-- info: 'TopComb.IsKnotTube.comp_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.comp_diffeomorph

#check Diffeomorph.mem_boundary_iff
/-- info: 'Diffeomorph.mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Diffeomorph.mem_boundary_iff

#check TopComb.IsKnotOrbitMap.comp_diffeomorph
/-- info: 'TopComb.IsKnotOrbitMap.comp_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.comp_diffeomorph

#check TopComb.complexMul_eq
/-- info: 'TopComb.complexMul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexMul_eq

#check TopComb.complexMul_smul
/-- info: 'TopComb.complexMul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexMul_smul

#check TopComb.complexMul_complexMul
/-- info: 'TopComb.complexMul_complexMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexMul_complexMul

#check TopComb.complexMul_one
/-- info: 'TopComb.complexMul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexMul_one

#check TopComb.contDiff_complexMul
/-- info: 'TopComb.contDiff_complexMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_complexMul

#check TopComb.gramTheta_complexMul
/-- info: 'TopComb.gramTheta_complexMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_complexMul

#check TopComb.pairConj_apply
/-- info: 'TopComb.pairConj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairConj_apply

#check TopComb.pairConj_pairConj
/-- info: 'TopComb.pairConj_pairConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairConj_pairConj

#check TopComb.gramTheta_pairConj
/-- info: 'TopComb.gramTheta_pairConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_pairConj

#check TopComb.IsKnotTube.comp_conj
/-- info: 'TopComb.IsKnotTube.comp_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotTube.comp_conj

#check TopComb.pairTurn_smul
/-- info: 'TopComb.pairTurn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairTurn_smul

#check TopComb.pairTurn_zero
/-- info: 'TopComb.pairTurn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairTurn_zero

#check TopComb.pairGram_frameRight_basePair
/-- info: 'TopComb.pairGram_frameRight_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_frameRight_basePair

#check TopComb.gramTheta_frameRight_fst
/-- info: 'TopComb.gramTheta_frameRight_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_frameRight_fst

#check TopComb.pairTurn_frameRight
/-- info: 'TopComb.pairTurn_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairTurn_frameRight

#check TopComb.exists_smul_frameRight_basePair
/-- info: 'TopComb.exists_smul_frameRight_basePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_frameRight_basePair

#check TopComb.exists_smul_frameRight_basePair_lt
/-- info: 'TopComb.exists_smul_frameRight_basePair_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_frameRight_basePair_lt

#check TopComb.gramTheta_pairTurn
/-- info: 'TopComb.gramTheta_pairTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_pairTurn

#check TopComb.pairGram_pairTurn_sub
/-- info: 'TopComb.pairGram_pairTurn_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairGram_pairTurn_sub

#check TopComb.norm_sq_le_pairGram_fst
/-- info: 'TopComb.norm_sq_le_pairGram_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_le_pairGram_fst

#check TopComb.continuousAt_frameRight
/-- info: 'TopComb.continuousAt_frameRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_frameRight

#check TopComb.continuous_pairTurn_comp
/-- info: 'TopComb.continuous_pairTurn_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_pairTurn_comp

#check TopComb.norm_mul_phaseDir
/-- info: 'TopComb.norm_mul_phaseDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_mul_phaseDir

#check TopComb.coe_phaseDir
/-- info: 'TopComb.coe_phaseDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_phaseDir

#check TopComb.continuousOn_phaseDir
/-- info: 'TopComb.continuousOn_phaseDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_phaseDir

#check TopComb.phaseDir_mul
/-- info: 'TopComb.phaseDir_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseDir_mul

#check TopComb.phaseDir_coe
/-- info: 'TopComb.phaseDir_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseDir_coe

#check TopComb.phaseExt_of_norm_le
/-- info: 'TopComb.phaseExt_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseExt_of_norm_le

#check TopComb.norm_phaseExt
/-- info: 'TopComb.norm_phaseExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_phaseExt

#check TopComb.phaseExt_of_one_le
/-- info: 'TopComb.phaseExt_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseExt_of_one_le

#check TopComb.phaseExt_rotate
/-- info: 'TopComb.phaseExt_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.phaseExt_rotate

#check TopComb.continuous_phaseExt
/-- info: 'TopComb.continuous_phaseExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_phaseExt

#check TopComb.circleDegree_fibreLoop
/-- info: 'TopComb.circleDegree_fibreLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleDegree_fibreLoop

#check TopComb.exists_degree_eq_one
/-- info: 'TopComb.exists_degree_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_degree_eq_one

#check TopComb.exists_linear_phase
/-- info: 'TopComb.exists_linear_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linear_phase

#check TopComb.IsOrientableManifold.of_homeomorph
/-- info: 'TopComb.IsOrientableManifold.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrientableManifold.of_homeomorph

#check TopComb.knotStructure_eq_top_iff
/-- info: 'TopComb.knotStructure_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.knotStructure_eq_top_iff

#check TopComb.knotStructure_congr
/-- info: 'TopComb.knotStructure_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.knotStructure_congr

#check TopComb.IsKnotOrbitMap.mem_fixedPoints_iff
/-- info: 'TopComb.IsKnotOrbitMap.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.mem_fixedPoints_iff

#check TopComb.IsOrbitMap.exists_homeomorph
/-- info: 'TopComb.IsOrbitMap.exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_homeomorph

#check TopComb.IsKnotOrbitMap.exists_homeomorph_fixedPoints
/-- info: 'TopComb.IsKnotOrbitMap.exists_homeomorph_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_homeomorph_fixedPoints

#check TopComb.IsKnotOrbitMap.isKnotManifold
/-- info: 'TopComb.IsKnotOrbitMap.isKnotManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.isKnotManifold

#check TopComb.IsRegularFamily.orbitTypeOf_eq
/-- info: 'TopComb.IsRegularFamily.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.orbitTypeOf_eq

#check TopComb.IsRegularFamily.isKnotOrbitMap_proj
/-- info: 'TopComb.IsRegularFamily.isKnotOrbitMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRegularFamily.isKnotOrbitMap_proj

#check TopComb.IsKnotPair.exists_isKnotOrbitMap
/-- info: 'TopComb.IsKnotPair.exists_isKnotOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotPair.exists_isKnotOrbitMap

#check TopComb.contMDiff_of_sq
/-- info: 'TopComb.contMDiff_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_of_sq

#check TopComb.gramTheta_unitPair
/-- info: 'TopComb.gramTheta_unitPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_unitPair

#check TopComb.continuous_unitCoeff
/-- info: 'TopComb.continuous_unitCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitCoeff

#check TopComb.complexMul_unitCoeff
/-- info: 'TopComb.complexMul_unitCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexMul_unitCoeff

#check TopComb.smul_unitPair
/-- info: 'TopComb.smul_unitPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_unitPair

#check TopComb.exists_eq_complexMul_near_zero
/-- info: 'TopComb.exists_eq_complexMul_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_complexMul_near_zero

#check TopComb.IsRigidPair.of_continuousMulEquiv
/-- info: 'TopComb.IsRigidPair.of_continuousMulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRigidPair.of_continuousMulEquiv

#check TopComb.exists_forall_mem_iff_conj_mem
/-- info: 'TopComb.exists_forall_mem_iff_conj_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_mem_iff_conj_mem

#check TopComb.isRigidPair_of_orbitType
/-- info: 'TopComb.isRigidPair_of_orbitType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRigidPair_of_orbitType

#check TopComb.isLocallyEuclideanAt_of_notMem_boundary
/-- info: 'TopComb.isLocallyEuclideanAt_of_notMem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_of_notMem_boundary

#check TopComb.IsKnotOrbitMap.isRegularOrbitPoint
/-- info: 'TopComb.IsKnotOrbitMap.isRegularOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.isRegularOrbitPoint

#check TopComb.IsKnotOrbitMap.isRigidSpecialOrbitPoint
/-- info: 'TopComb.IsKnotOrbitMap.isRigidSpecialOrbitPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.isRigidSpecialOrbitPoint

#check TopComb.contMDiffOn_comp_subtype_val_iff
/-- info: 'TopComb.contMDiffOn_comp_subtype_val_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffOn_comp_subtype_val_iff

#check TopComb.IsSmoothOrbitMapOff.isSmoothOrbitMap_restrict
/-- info: 'TopComb.IsSmoothOrbitMapOff.isSmoothOrbitMap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothOrbitMapOff.isSmoothOrbitMap_restrict

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_of_near
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_of_near

#check TopComb.exists_partialDiffeomorph
/-- info: 'TopComb.exists_partialDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_partialDiffeomorph

#check TopComb.IsSubmanifoldAt.exists_isEmbeddedChart
/-- info: 'TopComb.IsSubmanifoldAt.exists_isEmbeddedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.exists_isEmbeddedChart

#check TopComb.exists_chartedSpace_of_isSubmanifoldAt
/-- info: 'TopComb.exists_chartedSpace_of_isSubmanifoldAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_chartedSpace_of_isSubmanifoldAt

#check TopComb.IsSmoothlyEmbedded.isSmoothEmbedding
/-- info: 'TopComb.IsSmoothlyEmbedded.isSmoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothlyEmbedded.isSmoothEmbedding

#check TopComb.isOpen_slitSet
/-- info: 'TopComb.isOpen_slitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_slitSet

#check TopComb.sq_add_normSq_pos
/-- info: 'TopComb.sq_add_normSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_add_normSq_pos

#check TopComb.thetaRootNum_pos
/-- info: 'TopComb.thetaRootNum_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thetaRootNum_pos

#check TopComb.contDiffOn_thetaRootNum
/-- info: 'TopComb.contDiffOn_thetaRootNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffOn_thetaRootNum

#check TopComb.gramTheta_thetaRoot
/-- info: 'TopComb.gramTheta_thetaRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_thetaRoot

#check TopComb.contDiffOn_thetaRoot
/-- info: 'TopComb.contDiffOn_thetaRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffOn_thetaRoot

#check TopComb.IsKnotOrbitMap.exists_spaceOver
/-- info: 'TopComb.IsKnotOrbitMap.exists_spaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_spaceOver

#check TopComb.IsKnotPair.exists_gramFamily
/-- info: 'TopComb.IsKnotPair.exists_gramFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotPair.exists_gramFamily

#check TopComb.IsKnotOrbitMap.exists_isHomeoOver
/-- info: 'TopComb.IsKnotOrbitMap.exists_isHomeoOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_isHomeoOver

#check TopComb.coneSplit_fst
/-- info: 'TopComb.coneSplit_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSplit_fst

#check TopComb.coneSplit_symm_fst
/-- info: 'TopComb.coneSplit_symm_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSplit_symm_fst

#check TopComb.continuous_coneCoord
/-- info: 'TopComb.continuous_coneCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coneCoord

#check TopComb.contMDiff_coneCoordInv
/-- info: 'TopComb.contMDiff_coneCoordInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_coneCoordInv

#check TopComb.coneCoordInv_nonneg
/-- info: 'TopComb.coneCoordInv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCoordInv_nonneg

#check TopComb.coneCoordInv_coneCoord
/-- info: 'TopComb.coneCoordInv_coneCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCoordInv_coneCoord

#check TopComb.coneCoord_coneCoordInv
/-- info: 'TopComb.coneCoord_coneCoordInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCoord_coneCoordInv

#check TopComb.contMDiffOn_coneCoord
/-- info: 'TopComb.contMDiffOn_coneCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffOn_coneCoord

#check TopComb.coneCoordInv_zero_iff
/-- info: 'TopComb.coneCoordInv_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCoordInv_zero_iff

#check TopComb.isRegularFamily_coneCoordInv
/-- info: 'TopComb.isRegularFamily_coneCoordInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRegularFamily_coneCoordInv

#check TopComb.continuous_coneModelMap
/-- info: 'TopComb.continuous_coneModelMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coneModelMap

#check TopComb.coneModelMap_vec
/-- info: 'TopComb.coneModelMap_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneModelMap_vec

#check TopComb.isOpenQuotientMap_coneCoord_gramTheta
/-- info: 'TopComb.isOpenQuotientMap_coneCoord_gramTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_coneCoord_gramTheta

#check TopComb.contMDiffOn_of_comp_coneCoord
/-- info: 'TopComb.contMDiffOn_of_comp_coneCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffOn_of_comp_coneCoord

#check TopComb.contMDiffAt_of_comp_isLocalDiffeomorphAt
/-- info: 'TopComb.contMDiffAt_of_comp_isLocalDiffeomorphAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_of_comp_isLocalDiffeomorphAt

#check TopComb.IsOrbitMap.exists_tubeBase
/-- info: 'TopComb.IsOrbitMap.exists_tubeBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_tubeBase

#check TopComb.IsOrbitMap.exists_tubeChart
/-- info: 'TopComb.IsOrbitMap.exists_tubeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_tubeChart

#check TopComb.IsOrbitMap.exists_tubeStructure
/-- info: 'TopComb.IsOrbitMap.exists_tubeStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitMap.exists_tubeStructure

#check TopComb.isSubmanifoldAt_of_tubeBase
/-- info: 'TopComb.isSubmanifoldAt_of_tubeBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubmanifoldAt_of_tubeBase

#check TopComb.normSq_of_isometry
/-- info: 'TopComb.normSq_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSq_of_isometry

#check TopComb.planeTurn_planeTurn
/-- info: 'TopComb.planeTurn_planeTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeTurn_planeTurn

#check TopComb.normSq_planeTurn
/-- info: 'TopComb.normSq_planeTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normSq_planeTurn

#check TopComb.norm_planeTurn
/-- info: 'TopComb.norm_planeTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_planeTurn

#check TopComb.gramTheta_frameRight_of_isometry
/-- info: 'TopComb.gramTheta_frameRight_of_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gramTheta_frameRight_of_isometry

#check TopComb.contDiff_planeCoeff
/-- info: 'TopComb.contDiff_planeCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_planeCoeff

#check TopComb.isInvariantTube_of_trivialization
/-- info: 'TopComb.isInvariantTube_of_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInvariantTube_of_trivialization

#check TopComb.IsKnotManifold.exists_diffeomorph_tube
/-- info: 'TopComb.IsKnotManifold.exists_diffeomorph_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotManifold.exists_diffeomorph_tube

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_of_rotation
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_of_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_of_rotation

#check TopComb.IsKnotOrbitMap.exists_diffeomorph
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph

#check TopComb.IsKnotOrbitMap.exists_diffeomorph_of_pair
/-- info: 'TopComb.IsKnotOrbitMap.exists_diffeomorph_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsKnotOrbitMap.exists_diffeomorph_of_pair

#check IsLocalDiffeomorph.isImmersion_of_boundaryless
/-- info: 'IsLocalDiffeomorph.isImmersion_of_boundaryless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsLocalDiffeomorph.isImmersion_of_boundaryless

#check TopComb.TubeIsotopic.exists_diffeomorph
/-- info: 'TopComb.TubeIsotopic.exists_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeIsotopic.exists_diffeomorph
