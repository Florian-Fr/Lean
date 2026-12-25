module

import TopComb.EquivariantHopf.CompactClassification.AdmissibleChange
import TopComb.EquivariantHopf.CompactClassification.Classification
import TopComb.EquivariantHopf.CompactClassification.DegreeCondition
import TopComb.EquivariantHopf.CompactClassification.Extension
import TopComb.EquivariantHopf.CompactClassification.MaximalRankRows
import TopComb.EquivariantHopf.CompactClassification.OrbitTypeClosure
import TopComb.EquivariantHopf.CompactClassification.Realization

/-! Equivariant maps from manifolds to unit spheres for compact Lie groups: extension, realization of
the degrees, and classification. Each `#print axioms` is guarded to list only Lean's three standard
axioms. -/

#check @TopComb.OrbitDegreeMaximalRank.exists_standardHomotopy_crossing
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_standardHomotopy_crossing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_standardHomotopy_crossing

#check @TopComb.OrbitDegreeMaximalRank.conjFix
/--
info: 'TopComb.OrbitDegreeMaximalRank.conjFix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.conjFix

#check @TopComb.OrbitDegreeMaximalRank.rowDeg_sub_eq_localDegree_mul
/--
info: 'TopComb.OrbitDegreeMaximalRank.rowDeg_sub_eq_localDegree_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.rowDeg_sub_eq_localDegree_mul

#check @TopComb.OrbitDegreeMaximalRank.exists_admissible_unit_change
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_admissible_unit_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_admissible_unit_change

#check @TopComb.OrbitDegree.finrank_eq_two_of_mem_relativeWeylSupport_of_lie
/--
info: 'TopComb.OrbitDegree.finrank_eq_two_of_mem_relativeWeylSupport_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_eq_two_of_mem_relativeWeylSupport_of_lie

#check @TopComb.OrbitDegree.homotopicRel_of_subsingleton_of_lie
/--
info: 'TopComb.OrbitDegree.homotopicRel_of_subsingleton_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.homotopicRel_of_subsingleton_of_lie

#check @TopComb.OrbitDegree.subsingleton_fixedPoints_of_coveringDim_of_lie
/--
info: 'TopComb.OrbitDegree.subsingleton_fixedPoints_of_coveringDim_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.subsingleton_fixedPoints_of_coveringDim_of_lie

#check @TopComb.OrbitDegree.relativeOrbitDegreeInjective_otherTypes_of_lie
/--
info: 'TopComb.OrbitDegree.relativeOrbitDegreeInjective_otherTypes_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.relativeOrbitDegreeInjective_otherTypes_of_lie

#check @TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq_of_lie
/--
info: 'TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq_of_lie

#check @TopComb.OrbitDegree.isGHomotopic_iff_deg_eq_of_lie
/--
info: 'TopComb.OrbitDegree.isGHomotopic_iff_deg_eq_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isGHomotopic_iff_deg_eq_of_lie

#check @TopComb.OrbitDegree.LieTopDegreeCondition
/--
info: 'TopComb.OrbitDegree.LieTopDegreeCondition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LieTopDegreeCondition

#check @TopComb.OrbitDegree.lieTopDegreeCondition_iff_topDegreeCondition
/--
info: 'TopComb.OrbitDegree.lieTopDegreeCondition_iff_topDegreeCondition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.lieTopDegreeCondition_iff_topDegreeCondition

#check @TopComb.OrbitDegree.fixedPoints_subset_skeleton_of_coveringDim_eq
/--
info: 'TopComb.OrbitDegree.fixedPoints_subset_skeleton_of_coveringDim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.fixedPoints_subset_skeleton_of_coveringDim_eq

#check @TopComb.OrbitDegree.orbitInjective_iff_homotopicRel_of_lie
/--
info: 'TopComb.OrbitDegree.orbitInjective_iff_homotopicRel_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.orbitInjective_iff_homotopicRel_of_lie

#check @TopComb.OrbitDegree.lieTopDegreeCondition_iff
/--
info: 'TopComb.OrbitDegree.lieTopDegreeCondition_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.lieTopDegreeCondition_iff

#check @TopComb.OrbitDegree.relativeExtensionAssumptions_sphere_of_lie
/--
info: 'TopComb.OrbitDegree.relativeExtensionAssumptions_sphere_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.relativeExtensionAssumptions_sphere_of_lie

#check @TopComb.OrbitDegree.finrank_pos_of_coveringDim_le_add
/--
info: 'TopComb.OrbitDegree.finrank_pos_of_coveringDim_le_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_pos_of_coveringDim_le_add

#check @TopComb.OrbitDegree.exists_equivariant_extension_unitSphere_of_lie
/--
info: 'TopComb.OrbitDegree.exists_equivariant_extension_unitSphere_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_equivariant_extension_unitSphere_of_lie

#check @TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_eq_zero
/--
info: 'TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_eq_zero

#check @TopComb.OrbitDegreeCompact.normalizerQuotientConj
/--
info: 'TopComb.OrbitDegreeCompact.normalizerQuotientConj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.normalizerQuotientConj

#check @TopComb.OrbitDegreeCompact.continuous_normalizerQuotientConj
/--
info: 'TopComb.OrbitDegreeCompact.continuous_normalizerQuotientConj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.continuous_normalizerQuotientConj

#check @TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_congr
/--
info: 'TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.coveringDim_normalizerQuotient_congr

#check @TopComb.OrbitDegreeCompact.exists_coveringDim_fixed_le
/--
info: 'TopComb.OrbitDegreeCompact.exists_coveringDim_fixed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_coveringDim_fixed_le

#check @TopComb.OrbitDegreeMaximalRank.coeff_eq_one_or_of_finrank_eq
/--
info: 'TopComb.OrbitDegreeMaximalRank.coeff_eq_one_or_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.coeff_eq_one_or_of_finrank_eq

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_ne_zero
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_ne_zero

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_self_ne_zero
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_self_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_self_ne_zero

#check @TopComb.OrbitDegreeMaximalRank.forall_deg_eq_iff_of_lie
/--
info: 'TopComb.OrbitDegreeMaximalRank.forall_deg_eq_iff_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.forall_deg_eq_iff_of_lie

#check @TopComb.eventually_exists_normalizer_mk_eq
/--
info: 'TopComb.eventually_exists_normalizer_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_normalizer_mk_eq

#check @TopComb.eventually_exists_normalizer_smul
/--
info: 'TopComb.eventually_exists_normalizer_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_normalizer_smul

#check @TopComb.eventually_mem_closure_stabilizer
/--
info: 'TopComb.eventually_mem_closure_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_mem_closure_stabilizer

#check @TopComb.fixedPoints_subset_closure_stabilizer_of_lie
/--
info: 'TopComb.fixedPoints_subset_closure_stabilizer_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subset_closure_stabilizer_of_lie

#check @TopComb.isClosed_otherTypes_of_lie
/--
info: 'TopComb.isClosed_otherTypes_of_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_otherTypes_of_lie

#check @TopComb.OrbitDegreeMaximalRank.exists_admissible_change_model
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_admissible_change_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_admissible_change_model

#check @TopComb.OrbitDegreeMaximalRank.exists_admissible_change_sum
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_admissible_change_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_admissible_change_sum

#check @TopComb.OrbitDegreeMaximalRank.exists_equivariant_extension_admissible
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_equivariant_extension_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_equivariant_extension_admissible

#check @TopComb.OrbitDegreeMaximalRank.exists_equivariant_degree_sub_eq_sum
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_equivariant_degree_sub_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_equivariant_degree_sub_eq_sum
