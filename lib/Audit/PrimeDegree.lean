module

import TopComb.Index.PrimeDegree.FixedSetCriterion
import TopComb.Index.PrimeDegree.FixedSetDegrees
import TopComb.Index.PrimeDegree.NormalRepresentation
import TopComb.Index.PrimeDegree.OrbitExtension
import TopComb.Index.PrimeDegree.SubgroupAction

/-! Equivariant maps of degree prime to `p` from manifolds to unit spheres, for finite `p`-groups:
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.OrbitDegree.LinearTube.coveringDim_eq_iff
/--
info: 'TopComb.OrbitDegree.LinearTube.coveringDim_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.coveringDim_eq_iff

#check @TopComb.OrbitDegree.LinearTube.finrank_fixedVec_rep_iff
/--
info: 'TopComb.OrbitDegree.LinearTube.finrank_fixedVec_rep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.finrank_fixedVec_rep_iff

#check @TopComb.OrbitDegree.LinearTube.conjugateInPairs_iff_coveringDim
/--
info: 'TopComb.OrbitDegree.LinearTube.conjugateInPairs_iff_coveringDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.conjugateInPairs_iff_coveringDim

#check @TopComb.OrbitDegree.exists_not_dvd_deg_of_fixedMap
/--
info: 'TopComb.OrbitDegree.exists_not_dvd_deg_of_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_not_dvd_deg_of_fixedMap

#check @TopComb.OrbitDegree.OrientedFixedSet
/--
info: 'TopComb.OrbitDegree.OrientedFixedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.OrientedFixedSet

#check @TopComb.OrbitDegree.OrientedFixedSet.exists_row
/--
info: 'TopComb.OrbitDegree.OrientedFixedSet.exists_row' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.OrientedFixedSet.exists_row

#check @TopComb.OrbitDegree.exists_mem_sphere_fixedVec
/--
info: 'TopComb.OrbitDegree.exists_mem_sphere_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_mem_sphere_fixedVec

#check @TopComb.OrbitDegree.exists_degree_modEq_mul
/--
info: 'TopComb.OrbitDegree.exists_degree_modEq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_degree_modEq_mul

#check @TopComb.OrbitDegree.dvd_deg_iff_of_exists
/--
info: 'TopComb.OrbitDegree.dvd_deg_iff_of_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.dvd_deg_iff_of_exists

#check @TopComb.OrbitDegree.LinearTube.stabilizer_eq_top
/--
info: 'TopComb.OrbitDegree.LinearTube.stabilizer_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.stabilizer_eq_top

#check @TopComb.OrbitDegree.LinearTube.finrank_fix_add_one_le
/--
info: 'TopComb.OrbitDegree.LinearTube.finrank_fix_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.finrank_fix_add_one_le

#check @TopComb.OrbitDegree.finrank_fix_add_one_of_not_dvd
/--
info: 'TopComb.OrbitDegree.finrank_fix_add_one_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_fix_add_one_of_not_dvd

#check @TopComb.OrbitDegree.finrank_fix_pos_of_not_dvd
/--
info: 'TopComb.OrbitDegree.finrank_fix_pos_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_fix_pos_of_not_dvd

#check @TopComb.OrbitDegree.not_dvd_deg_of_not_dvd
/--
info: 'TopComb.OrbitDegree.not_dvd_deg_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.not_dvd_deg_of_not_dvd

#check @TopComb.OrbitDegree.complementRep
/--
info: 'TopComb.OrbitDegree.complementRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.complementRep

#check @TopComb.OrbitDegree.finrank_fixedVec_complementRep
/--
info: 'TopComb.OrbitDegree.finrank_fixedVec_complementRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_fixedVec_complementRep

#check @TopComb.OrbitDegree.conjugateInPairs_complementRep_iff
/--
info: 'TopComb.OrbitDegree.conjugateInPairs_complementRep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.conjugateInPairs_complementRep_iff

#check @TopComb.OrbitDegree.LinearTube.exists_not_dvd_deg_collapse
/--
info: 'TopComb.OrbitDegree.LinearTube.exists_not_dvd_deg_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.exists_not_dvd_deg_collapse

#check @TopComb.OrbitDegree.IsNormalizerEquiv
/--
info: 'TopComb.OrbitDegree.IsNormalizerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsNormalizerEquiv

#check @TopComb.OrbitDegree.isNormalizerEquiv_fixedMap
/--
info: 'TopComb.OrbitDegree.isNormalizerEquiv_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isNormalizerEquiv_fixedMap

#check @TopComb.OrbitDegree.exists_extension_of_isNormalizerEquiv
/--
info: 'TopComb.OrbitDegree.exists_extension_of_isNormalizerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_extension_of_isNormalizerEquiv

#check @TopComb.OrbitDegree.LinearTube.subgroupChart
/--
info: 'TopComb.OrbitDegree.LinearTube.subgroupChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.subgroupChart

#check @TopComb.OrbitDegree.IsLocallyLinear.subgroup
/--
info: 'TopComb.OrbitDegree.IsLocallyLinear.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsLocallyLinear.subgroup

#check @TopComb.OrbitDegree.fixedVec_comp_subtype
/--
info: 'TopComb.OrbitDegree.fixedVec_comp_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.fixedVec_comp_subtype

#check @TopComb.OrbitDegree.fixedHomeomorph
/--
info: 'TopComb.OrbitDegree.fixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.fixedHomeomorph

#check @TopComb.OrbitDegree.LinearTube.finrank_fix_subgroup
/--
info: 'TopComb.OrbitDegree.LinearTube.finrank_fix_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.finrank_fix_subgroup

#check @TopComb.OrbitDegree.LinearTube.IsTube.exists_fixAt_le
/--
info: 'TopComb.OrbitDegree.LinearTube.IsTube.exists_fixAt_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsTube.exists_fixAt_le

#check @TopComb.OrbitDegree.DimLE.subgroup
/--
info: 'TopComb.OrbitDegree.DimLE.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.DimLE.subgroup

#check @TopComb.OrbitDegree.FixedRow.toSubgroup
/--
info: 'TopComb.OrbitDegree.FixedRow.toSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.toSubgroup

#check @TopComb.OrbitDegree.IsEquiv.subgroup
/--
info: 'TopComb.OrbitDegree.IsEquiv.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsEquiv.subgroup

#check @TopComb.OrbitDegree.FixedRow.deg_toSubgroup
/--
info: 'TopComb.OrbitDegree.FixedRow.deg_toSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.deg_toSubgroup

#check @TopComb.OrbitDegree.FixedRow.deg_toSubgroup_of_eq
/--
info: 'TopComb.OrbitDegree.FixedRow.deg_toSubgroup_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.deg_toSubgroup_of_eq
