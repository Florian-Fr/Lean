module

import TopComb.Index.OrbitDegreeMaximalRank.AdmissibleChange
import TopComb.Index.OrbitDegreeMaximalRank.AdmissibleInduction
import TopComb.Index.OrbitDegreeMaximalRank.AdmissibleMaps
import TopComb.Index.OrbitDegreeMaximalRank.CollapseTarget
import TopComb.Index.OrbitDegreeMaximalRank.LocalData
import TopComb.Index.OrbitDegreeMaximalRank.MaximalRankFormula
import TopComb.Index.OrbitDegreeMaximalRank.RestrictedDegree
import TopComb.Index.OrbitDegreeMaximalRank.RestrictedModel
import TopComb.Index.OrbitDegreeMaximalRank.RestrictedRows

/-! The degrees of equivariant maps on all fixed sets of maximal rank with one family of integers:
each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.OrbitDegreeMaximalRank.exists_admissible_extension
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_admissible_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_admissible_extension

#check @TopComb.OrbitDegreeMaximalRank.exists_ne_zero_on
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_ne_zero_on' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_ne_zero_on

#check @TopComb.OrbitDegreeMaximalRank.AdmissibleModel.c_eq_zero
/--
info: 'TopComb.OrbitDegreeMaximalRank.AdmissibleModel.c_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.AdmissibleModel.c_eq_zero

#check @TopComb.OrbitDegreeMaximalRank.exists_change_over_ball
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_change_over_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_change_over_ball

#check @TopComb.OrbitDegreeMaximalRank.exists_sub_eq_sum_orbits
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_sub_eq_sum_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_sub_eq_sum_orbits

#check @TopComb.OrbitDegreeMaximalRank.isAdmissibleSphereMap_fixedMap
/--
info: 'TopComb.OrbitDegreeMaximalRank.isAdmissibleSphereMap_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.isAdmissibleSphereMap_fixedMap

#check @TopComb.OrbitDegreeMaximalRank.admissibleRelated_fixedMap
/--
info: 'TopComb.OrbitDegreeMaximalRank.admissibleRelated_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.admissibleRelated_fixedMap

#check @TopComb.OrbitDegreeMaximalRank.rowDeg
/--
info: 'TopComb.OrbitDegreeMaximalRank.rowDeg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.rowDeg

#check @TopComb.OrbitDegreeMaximalRank.rowDeg_fixedMap
/--
info: 'TopComb.OrbitDegreeMaximalRank.rowDeg_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.rowDeg_fixedMap

#check @TopComb.OrbitDegreeMaximalRank.sign_mul_localDegree_rowHomotopy
/--
info: 'TopComb.OrbitDegreeMaximalRank.sign_mul_localDegree_rowHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.sign_mul_localDegree_rowHomotopy

#check @TopComb.OrbitDegreeMaximalRank.rowDeg_eq_of_related
/--
info: 'TopComb.OrbitDegreeMaximalRank.rowDeg_eq_of_related' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.rowDeg_eq_of_related

#check @TopComb.OrbitDegreeMaximalRank.isotropyDepth_le_iff
/--
info: 'TopComb.OrbitDegreeMaximalRank.isotropyDepth_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.isotropyDepth_le_iff

#check @TopComb.OrbitDegreeMaximalRank.isClosed_le_isotropyDepth
/--
info: 'TopComb.OrbitDegreeMaximalRank.isClosed_le_isotropyDepth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.isClosed_le_isotropyDepth

#check @TopComb.OrbitDegreeMaximalRank.isotropyDepth_smul
/--
info: 'TopComb.OrbitDegreeMaximalRank.isotropyDepth_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.isotropyDepth_smul

#check @TopComb.OrbitDegreeMaximalRank.fixedTube
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedTube

#check @TopComb.OrbitDegreeMaximalRank.IsFixedTube.isTube
/--
info: 'TopComb.OrbitDegreeMaximalRank.IsFixedTube.isTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.IsFixedTube.isTube

#check @TopComb.OrbitDegreeMaximalRank.IsFixedTube.directions
/--
info: 'TopComb.OrbitDegreeMaximalRank.IsFixedTube.directions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.IsFixedTube.directions

#check @TopComb.OrbitDegreeMaximalRank.fixedModel
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedModel

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_orbitCoeff
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_orbitCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_orbitCoeff

#check @TopComb.OrbitDegreeMaximalRank.exists_rowDeg_sub_eq_mul
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_rowDeg_sub_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_rowDeg_sub_eq_mul

#check @TopComb.OrbitDegreeMaximalRank.exists_isFixedTube
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_isFixedTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_isFixedTube

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_mul
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_mul

#check @TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_lt
/--
info: 'TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_lt

#check @TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_model
/--
info: 'TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_model

#check @TopComb.OrbitDegreeMaximalRank.translateRow
/--
info: 'TopComb.OrbitDegreeMaximalRank.translateRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.translateRow

#check @TopComb.OrbitDegreeMaximalRank.translateRow_concordant
/--
info: 'TopComb.OrbitDegreeMaximalRank.translateRow_concordant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.translateRow_concordant

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_translateRow
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_translateRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_translateRow

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_card_mul
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_card_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_card_mul

#check @TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_zero
/--
info: 'TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff_eq_zero

#check @TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_above
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_above' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_above

#check @TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_of_maximalRank
/--
info: 'TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_of_maximalRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.exists_degree_sub_eq_sum_of_maximalRank

#check @TopComb.OrbitDegreeMaximalRank.coveringDim_eq_of_isLocallyEuclideanAt
/--
info: 'TopComb.OrbitDegreeMaximalRank.coveringDim_eq_of_isLocallyEuclideanAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.coveringDim_eq_of_isLocallyEuclideanAt

#check @TopComb.OrbitDegreeMaximalRank.continuous_collapseRep
/--
info: 'TopComb.OrbitDegreeMaximalRank.continuous_collapseRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.continuous_collapseRep

#check @TopComb.OrbitDegreeMaximalRank.coveringDim_fixed_eq_finrank
/--
info: 'TopComb.OrbitDegreeMaximalRank.coveringDim_fixed_eq_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.coveringDim_fixed_eq_finrank

#check @TopComb.OrbitDegreeMaximalRank.coveringDim_fixedSphere_collapseRep_of_isClosed
/--
info: 'TopComb.OrbitDegreeMaximalRank.coveringDim_fixedSphere_collapseRep_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeMaximalRank.coveringDim_fixedSphere_collapseRep_of_isClosed
