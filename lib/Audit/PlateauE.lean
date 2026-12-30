import TopComb.Cohomology.CoinvariantComplexes
import TopComb.Cohomology.CoprimeTorsion
import TopComb.Cohomology.FiniteSubgroupCoset
import TopComb.Cohomology.FlatCoefficients
import TopComb.Cohomology.QuaternionFourthHomology
import TopComb.Cohomology.RegularCoverHomology
import TopComb.Index.JoinHeight
import TopComb.Index.OddMapsTopDegree
import TopComb.Rips.Plateau.FourthHomology
import TopComb.Rips.Plateau.JoinHeight
import TopComb.Rips.Plateau.JoinedGap

/-!
# Axiom audit: the height of a join and the coindex of `J_4` (arXiv:2612.10355, Section 5)
-/

#check @TopComb.QuotientJoin.t2Space
#check @TopComb.QuotientJoin.homotopic_map_left
#check @TopComb.QuotientJoin.homotopic_map_const_left
#check @TopComb.Z2.heightLE_quotientJoin
#check @TopComb.Z2.ht_quotientJoin_succ_le
#check @TopComb.Z2.HeightGE.quotientJoin_succ
#check @TopComb.Z2.HeightGE.sphere_quotientJoin
#check @TopComb.Z2.heightGE_sphere_quotientJoin_iff
#check @TopComb.Z2.heightLE_sphere_quotientJoin_iff
#check @TopComb.Z2.ht_sphere_quotientJoin
#check @TopComb.Z2.ht_quotientJoin_of_equivariantMap
#check @TopComb.Rips.Plateau.ht_simplexJoin
#check @TopComb.Rips.Plateau.heightLE_simplexJoin
#check @TopComb.Rips.Plateau.coind_simplexJoin_le
#check @TopComb.Z2.exists_pull_ne_zero
#check @TopComb.Z2.pull_ne_zero_of_sphere
#check @TopComb.Z2.not_coindexGE_of_odd_torsion
#check @TopComb.Z2.not_coindexGE_of_isZero_homology_localization
#check @TopComb.Z2.not_coindexGE_of_nsmul_homology
#check @TopComb.Z2.coind_le_of_nsmul_homology
#check @TopComb.Cohomology.surjective_reduction
#check @TopComb.Cohomology.singularHomologyMap_eq_zero_of_coprime_torsion
#check @TopComb.Cohomology.singularCohomologyMap_eq_zero_of_coprime_torsion
#check @TopComb.Cohomology.flatCoefficientsIso
#check @TopComb.Cohomology.isZero_homology_of_nsmul
#check @TopComb.Cohomology.isZero_homology_localization
#check @TopComb.Cohomology.exists_nsmul_eq_zero_of_isZero_homology_localization
#check @TopComb.Coinvariants.nonempty_iso_boundaries
#check @TopComb.Coinvariants.exists_eq_nsmul
#check @TopComb.Coinvariants.eq_zero_of_boundaries
#check @TopComb.RegularCover.nsmul_homology_eq_zero
#check @TopComb.RegularCover.groupHomology_eq_zero
#check @TopComb.FiniteSubgroup.isZero_homology_quotient
#check @TopComb.FiniteSubgroup.groupHomology_eq_zero
#check @TopComb.FiniteSubgroup.nsmul_homology_base_eq_zero
#check @TopComb.FiniteSubgroup.nsmul_homology_quotient_eq_zero
#check @TopComb.UnitQuaternion.groupHomology_four_eq_zero
#check @TopComb.UnitQuaternion.groupHomology_quaternionGroup_four_eq_zero
#check @TopComb.UnitQuaternion.nsmul_groupHomology_four_eq_zero
#check @TopComb.Rips.Plateau.exists_quaternionGroup_embedding
#check @TopComb.Rips.Plateau.nsmul_groupHomology_spinSimplexGroup
#check @TopComb.Rips.Plateau.nsmul_homology_rotationQuotient_four
#check @TopComb.Rips.Plateau.nsmul_homology_simplexSpace_four
#check @TopComb.Rips.Plateau.isZero_homology_simplexSpace_four_localization
#check @TopComb.Rips.Plateau.nsmul_homology_simplexJoin_four
#check @TopComb.Rips.Plateau.coind_simplexJoin_four_le_of_heightLE
#check @TopComb.Rips.Plateau.coind_simplexJoin_four
#check @TopComb.Rips.Plateau.cutoff_four
#check @TopComb.Rips.Plateau.threshold_four_eq_simplexAngle_iff
#check @TopComb.Rips.Plateau.exists_add_le_threshold_four

/-- info: 'TopComb.QuotientJoin.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.t2Space

/-- info: 'TopComb.QuotientJoin.homotopic_map_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.homotopic_map_left

/-- info: 'TopComb.QuotientJoin.homotopic_map_const_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuotientJoin.homotopic_map_const_left

/-- info: 'TopComb.Z2.heightLE_quotientJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_quotientJoin

/-- info: 'TopComb.Z2.ht_quotientJoin_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_quotientJoin_succ_le

/-- info: 'TopComb.Z2.HeightGE.quotientJoin_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.quotientJoin_succ

/-- info: 'TopComb.Z2.HeightGE.sphere_quotientJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.sphere_quotientJoin

/-- info: 'TopComb.Z2.heightGE_sphere_quotientJoin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightGE_sphere_quotientJoin_iff

/-- info: 'TopComb.Z2.heightLE_sphere_quotientJoin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_sphere_quotientJoin_iff

/-- info: 'TopComb.Z2.ht_sphere_quotientJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_sphere_quotientJoin

/-- info: 'TopComb.Z2.ht_quotientJoin_of_equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_quotientJoin_of_equivariantMap

/-- info: 'TopComb.Rips.Plateau.ht_simplexJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.ht_simplexJoin

/-- info: 'TopComb.Rips.Plateau.heightLE_simplexJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexJoin

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_le

/-- info: 'TopComb.Z2.exists_pull_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.exists_pull_ne_zero

/-- info: 'TopComb.Z2.pull_ne_zero_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.pull_ne_zero_of_sphere

/-- info: 'TopComb.Z2.not_coindexGE_of_odd_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.not_coindexGE_of_odd_torsion

/-- info: 'TopComb.Z2.not_coindexGE_of_isZero_homology_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.not_coindexGE_of_isZero_homology_localization

/-- info: 'TopComb.Z2.not_coindexGE_of_nsmul_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.not_coindexGE_of_nsmul_homology

/-- info: 'TopComb.Z2.coind_le_of_nsmul_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.coind_le_of_nsmul_homology

/-- info: 'TopComb.Cohomology.surjective_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.surjective_reduction

/-- info: 'TopComb.Cohomology.singularHomologyMap_eq_zero_of_coprime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.singularHomologyMap_eq_zero_of_coprime_torsion

/-- info: 'TopComb.Cohomology.singularCohomologyMap_eq_zero_of_coprime_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.singularCohomologyMap_eq_zero_of_coprime_torsion

/-- info: 'TopComb.Cohomology.flatCoefficientsIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.flatCoefficientsIso

/-- info: 'TopComb.Cohomology.isZero_homology_of_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.isZero_homology_of_nsmul

/-- info: 'TopComb.Cohomology.isZero_homology_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.isZero_homology_localization

/-- info: 'TopComb.Cohomology.exists_nsmul_eq_zero_of_isZero_homology_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cohomology.exists_nsmul_eq_zero_of_isZero_homology_localization

/-- info: 'TopComb.Coinvariants.nonempty_iso_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinvariants.nonempty_iso_boundaries

/-- info: 'TopComb.Coinvariants.exists_eq_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinvariants.exists_eq_nsmul

/-- info: 'TopComb.Coinvariants.eq_zero_of_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Coinvariants.eq_zero_of_boundaries

/-- info: 'TopComb.RegularCover.nsmul_homology_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularCover.nsmul_homology_eq_zero

/-- info: 'TopComb.RegularCover.groupHomology_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RegularCover.groupHomology_eq_zero

/-- info: 'TopComb.FiniteSubgroup.isZero_homology_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSubgroup.isZero_homology_quotient

/-- info: 'TopComb.FiniteSubgroup.groupHomology_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSubgroup.groupHomology_eq_zero

/-- info: 'TopComb.FiniteSubgroup.nsmul_homology_base_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSubgroup.nsmul_homology_base_eq_zero

/-- info: 'TopComb.FiniteSubgroup.nsmul_homology_quotient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteSubgroup.nsmul_homology_quotient_eq_zero

/-- info: 'TopComb.UnitQuaternion.groupHomology_four_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitQuaternion.groupHomology_four_eq_zero

/-- info: 'TopComb.UnitQuaternion.groupHomology_quaternionGroup_four_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitQuaternion.groupHomology_quaternionGroup_four_eq_zero

/-- info: 'TopComb.UnitQuaternion.nsmul_groupHomology_four_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitQuaternion.nsmul_groupHomology_four_eq_zero

/-- info: 'TopComb.Rips.Plateau.exists_quaternionGroup_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.exists_quaternionGroup_embedding

/-- info: 'TopComb.Rips.Plateau.nsmul_groupHomology_spinSimplexGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.nsmul_groupHomology_spinSimplexGroup

/-- info: 'TopComb.Rips.Plateau.nsmul_homology_rotationQuotient_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.nsmul_homology_rotationQuotient_four

/-- info: 'TopComb.Rips.Plateau.nsmul_homology_simplexSpace_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.nsmul_homology_simplexSpace_four

/-- info: 'TopComb.Rips.Plateau.isZero_homology_simplexSpace_four_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.isZero_homology_simplexSpace_four_localization

/-- info: 'TopComb.Rips.Plateau.nsmul_homology_simplexJoin_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.nsmul_homology_simplexJoin_four

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_four_le_of_heightLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_four_le_of_heightLE

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_four

/-- info: 'TopComb.Rips.Plateau.cutoff_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_four

/-- info: 'TopComb.Rips.Plateau.threshold_four_eq_simplexAngle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.threshold_four_eq_simplexAngle_iff

/-- info: 'TopComb.Rips.Plateau.exists_add_le_threshold_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.exists_add_le_threshold_four
