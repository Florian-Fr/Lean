module

import TopComb.Cech.ZeroConnected
import TopComb.Cech.ManifoldFinitistic
import TopComb.TransformationGroups.ToralFixedSets
import TopComb.TransformationGroups.ToralSubgroups
import TopComb.TransformationGroups.ToralOrbitTypes

/-! # Axiom audit of the library: orbit types of toral actions

Prints the statements of Section IV.1 of Bredon's *Introduction to Compact Transformation Groups*
on toral actions (Lemma IV.1.4, Theorem IV.1.3, the mod `p` form of Corollary IV.1.5) and the
facts used in their proofs, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ToralOrbitTypes.lean`. -/

#check TopComb.Cech.boolCovering
/-- info: 'TopComb.Cech.boolCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.boolCovering

#check TopComb.Cech.isTerminalBoolCovering
/-- info: 'TopComb.Cech.isTerminalBoolCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isTerminalBoolCovering

#check TopComb.Cech.boolVertex
/-- info: 'TopComb.Cech.boolVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.boolVertex

#check TopComb.Cech.boolVertex_injective
/-- info: 'TopComb.Cech.boolVertex_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.boolVertex_injective

#check TopComb.Cech.isEmpty_realizationCell_one
/-- info: 'TopComb.Cech.isEmpty_realizationCell_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isEmpty_realizationCell_one

#check TopComb.Cech.two_le_rankENat_cohomology_bool
/-- info: 'TopComb.Cech.two_le_rankENat_cohomology_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.two_le_rankENat_cohomology_bool

#check TopComb.Cech.two_le_rankENat_cohomology_zero_of_not_preconnected
/-- info: 'TopComb.Cech.two_le_rankENat_cohomology_zero_of_not_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.two_le_rankENat_cohomology_zero_of_not_preconnected

#check TopComb.Cech.IsModCohomologyDisk.connectedSpace
/-- info: 'TopComb.Cech.IsModCohomologyDisk.connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.connectedSpace

#check TopComb.Cech.finitistic_of_chartedSpace
/-- info: 'TopComb.Cech.finitistic_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_of_chartedSpace

#check TopComb.sigmaCompactSpace_of_paracompactSpace
/-- info: 'TopComb.sigmaCompactSpace_of_paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaCompactSpace_of_paracompactSpace

#check TopComb.mem_fixedPoints_subgroup_iff
/-- info: 'TopComb.mem_fixedPoints_subgroup_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_subgroup_iff

#check TopComb.fixedPoints_subgroup_antitone
/-- info: 'TopComb.fixedPoints_subgroup_antitone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subgroup_antitone

#check TopComb.fixedPoints_subgroup_sup
/-- info: 'TopComb.fixedPoints_subgroup_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subgroup_sup

#check TopComb.fixedPoints_subgroup_bot
/-- info: 'TopComb.fixedPoints_subgroup_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subgroup_bot

#check TopComb.isClosed_fixedPoints_subgroup
/-- info: 'TopComb.isClosed_fixedPoints_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPoints_subgroup

#check TopComb.chartFix
/-- info: 'TopComb.chartFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFix

#check TopComb.mem_chartFix
/-- info: 'TopComb.mem_chartFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_chartFix

#check TopComb.chartFix_antitone
/-- info: 'TopComb.chartFix_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chartFix_antitone

#check TopComb.exists_stabilizer_chart
/-- info: 'TopComb.exists_stabilizer_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_chart

#check TopComb.le_of_homeomorph_euclidean
/-- info: 'TopComb.le_of_homeomorph_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_homeomorph_euclidean

#check TopComb.Submodule.eq_of_eventually
/-- info: 'TopComb.Submodule.eq_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Submodule.eq_of_eventually

#check TopComb.exists_nhds_fixedPoints_agree
/-- info: 'TopComb.exists_nhds_fixedPoints_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_fixedPoints_agree

#check TopComb.fixedPoints_eq_of_eventually
/-- info: 'TopComb.fixedPoints_eq_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_eq_of_eventually

#check TopComb.exists_fixedPoints_eq_of_monotone
/-- info: 'TopComb.exists_fixedPoints_eq_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoints_eq_of_monotone

#check TopComb.exists_continuousMulEquiv_pi_circle
/-- info: 'TopComb.exists_continuousMulEquiv_pi_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMulEquiv_pi_circle

#check TopComb.finite_setOf_pow_eq_one_circle
/-- info: 'TopComb.finite_setOf_pow_eq_one_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_pow_eq_one_circle

#check TopComb.finite_setOf_pow_eq_one_pi_circle
/-- info: 'TopComb.finite_setOf_pow_eq_one_pi_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_pow_eq_one_pi_circle

#check TopComb.torsionByIn
/-- info: 'TopComb.torsionByIn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torsionByIn

#check TopComb.mem_torsionByIn
/-- info: 'TopComb.mem_torsionByIn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_torsionByIn

#check TopComb.torsionByIn_le
/-- info: 'TopComb.torsionByIn_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torsionByIn_le

#check TopComb.torsionByIn_mono
/-- info: 'TopComb.torsionByIn_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torsionByIn_mono

#check TopComb.isPGroup_torsionByIn
/-- info: 'TopComb.isPGroup_torsionByIn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPGroup_torsionByIn

#check TopComb.fixedPointsSubMulAction
/-- info: 'TopComb.fixedPointsSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsSubMulAction

#check TopComb.isModCohomologyDisk_fixedPoints_sup
/-- info: 'TopComb.isModCohomologyDisk_fixedPoints_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologyDisk_fixedPoints_sup

#check TopComb.isModCohomologyDisk_fixedPoints_torus_sup
/-- info: 'TopComb.isModCohomologyDisk_fixedPoints_torus_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologyDisk_fixedPoints_torus_sup

#check TopComb.LowerConverges
/-- info: 'TopComb.LowerConverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowerConverges

#check TopComb.LowerConverges.mono_right
/-- info: 'TopComb.LowerConverges.mono_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowerConverges.mono_right

#check TopComb.LowerConverges.mono_left
/-- info: 'TopComb.LowerConverges.mono_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowerConverges.mono_left

#check TopComb.LowerConverges.comp
/-- info: 'TopComb.LowerConverges.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LowerConverges.comp

#check TopComb.Subgroup.eq_of_isConjugate
/-- info: 'TopComb.Subgroup.eq_of_isConjugate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Subgroup.eq_of_isConjugate

#check TopComb.exists_mem_nhds_finite_stabilizer
/-- info: 'TopComb.exists_mem_nhds_finite_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_nhds_finite_stabilizer

#check TopComb.eventually_le_stabilizer_of_lowerConverges
/-- info: 'TopComb.eventually_le_stabilizer_of_lowerConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_le_stabilizer_of_lowerConverges

#check TopComb.mem_closure_primePow
/-- info: 'TopComb.mem_closure_primePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closure_primePow

#check TopComb.exists_pow_eq_circle
/-- info: 'TopComb.exists_pow_eq_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_eq_circle

#check TopComb.torus_pow_surjective_and_dense
/-- info: 'TopComb.torus_pow_surjective_and_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torus_pow_surjective_and_dense

#check TopComb.subset_closure_torsion
/-- info: 'TopComb.subset_closure_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_closure_torsion

#check TopComb.exists_character
/-- info: 'TopComb.exists_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_character

#check TopComb.exists_nhds_one_circle
/-- info: 'TopComb.exists_nhds_one_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_one_circle

#check TopComb.exists_pow_ne_one_circle
/-- info: 'TopComb.exists_pow_ne_one_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_ne_one_circle

#check TopComb.secondCountableTopology_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.secondCountableTopology_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_of_isFiniteDimRealLieGroup

#check TopComb.exists_subseq_lowerConverges
/-- info: 'TopComb.exists_subseq_lowerConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_subseq_lowerConverges

#check TopComb.exists_lowerConverges_torus
/-- info: 'TopComb.exists_lowerConverges_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lowerConverges_torus

#check TopComb.lowerConverges_univ_iff
/-- info: 'TopComb.lowerConverges_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerConverges_univ_iff

#check TopComb.lowerConverges_univ_iff_tendsto_hausdorffEDist
/-- info: 'TopComb.lowerConverges_univ_iff_tendsto_hausdorffEDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerConverges_univ_iff_tendsto_hausdorffEDist

#check TopComb.fixedPoints_sup_eq_of_le
/-- info: 'TopComb.fixedPoints_sup_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_sup_eq_of_le

#check TopComb.fixedPoints_top_subgroup
/-- info: 'TopComb.fixedPoints_top_subgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_top_subgroup

#check TopComb.isPreconnected_of_isModCohomologyDisk
/-- info: 'TopComb.isPreconnected_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_of_isModCohomologyDisk

#check TopComb.exists_character_chartFix
/-- info: 'TopComb.exists_character_chartFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_character_chartFix

#check TopComb.eventually_fixedPoints_sup_eq_of_connectedSpace
/-- info: 'TopComb.eventually_fixedPoints_sup_eq_of_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fixedPoints_sup_eq_of_connectedSpace

#check TopComb.finitistic_of_isModCohomologyDisk
/-- info: 'TopComb.finitistic_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitistic_of_isModCohomologyDisk

#check TopComb.eventually_fixedPoints_eq
/-- info: 'TopComb.eventually_fixedPoints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_fixedPoints_eq

#check TopComb.finite_image_orbitTypeOf_of_isModCohomologyDisk
/-- info: 'TopComb.finite_image_orbitTypeOf_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_image_orbitTypeOf_of_isModCohomologyDisk

#check TopComb.isModCohomologyDisk_fixedPoints_of_connectedSpace
/-- info: 'TopComb.isModCohomologyDisk_fixedPoints_of_connectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologyDisk_fixedPoints_of_connectedSpace
