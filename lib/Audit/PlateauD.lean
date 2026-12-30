module

public import TopComb.Index.OddCover
public import TopComb.Rips.Plateau.RotationFamily
public import TopComb.Rips.Plateau.SimplexCoindex
public import TopComb.Rips.Plateau.PointedSimplices
public import TopComb.Rips.Plateau.JoinCoindexValues
public import TopComb.Rips.Plateau.PlateauWidth
public import TopComb.Rips.Plateau.ExactValues

/-!
# Axiom audit: the coindex of the space of inscribed regular simplices

Source: S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*,
arXiv:2612.10355.
-/

#check @TopComb.Height.pull_injective_of_odd_cover

/-- info: 'TopComb.Height.pull_injective_of_odd_cover' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.pull_injective_of_odd_cover

#check @TopComb.isLocalHomeomorph_of_comp_surjective

/-- info: 'TopComb.isLocalHomeomorph_of_comp_surjective' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalHomeomorph_of_comp_surjective

#check @TopComb.Z2.isCoveringMap_orbitsMap

/-- info: 'TopComb.Z2.isCoveringMap_orbitsMap' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.isCoveringMap_orbitsMap

#check @TopComb.Z2.HeightLE.of_odd_cover

/-- info: 'TopComb.Z2.HeightLE.of_odd_cover' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightLE.of_odd_cover

#check @TopComb.Z2.ht_eq_of_odd_cover

/-- info: 'TopComb.Z2.ht_eq_of_odd_cover' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_eq_of_odd_cover

#check @TopComb.Rips.Plateau.exists_rotationFamily

/-- info: 'TopComb.Rips.Plateau.exists_rotationFamily' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.exists_rotationFamily

#check @TopComb.Rips.Plateau.coindexGE_simplexSpace

/-- info: 'TopComb.Rips.Plateau.coindexGE_simplexSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_simplexSpace

#check @TopComb.Rips.Plateau.coindexGE_simplexJoin

/-- info: 'TopComb.Rips.Plateau.coindexGE_simplexJoin' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_simplexJoin

#check @TopComb.Rips.Plateau.tendsto_radonNumber

/-- info: 'TopComb.Rips.Plateau.tendsto_radonNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.tendsto_radonNumber

#check @TopComb.Rips.Plateau.two_mul_logb_sub_lt_radonNumber

/-- info: 'TopComb.Rips.Plateau.two_mul_logb_sub_lt_radonNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.two_mul_logb_sub_lt_radonNumber

#check @TopComb.Rips.Plateau.tendsto_simplexAngle

/-- info: 'TopComb.Rips.Plateau.tendsto_simplexAngle' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.tendsto_simplexAngle

#check @TopComb.Rips.Plateau.heightLE_simplexSpace_of_odd

/-- info: 'TopComb.Rips.Plateau.heightLE_simplexSpace_of_odd' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexSpace_of_odd

#check @TopComb.subsingleton_modTwo_homology_succ

/-- info: 'TopComb.subsingleton_modTwo_homology_succ' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_modTwo_homology_succ

#check @TopComb.Z2.heightLE_of_chartedSpace

/-- info: 'TopComb.Z2.heightLE_of_chartedSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightLE_of_chartedSpace

#check @TopComb.Rips.Plateau.heightLE_simplexSpace_two

/-- info: 'TopComb.Rips.Plateau.heightLE_simplexSpace_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.heightLE_simplexSpace_two

#check @TopComb.Rips.Plateau.coindexGE_simplexJoin_two

/-- info: 'TopComb.Rips.Plateau.coindexGE_simplexJoin_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_simplexJoin_two

#check @TopComb.Rips.Plateau.coindexGE_simplexJoin_add_four

/-- info: 'TopComb.Rips.Plateau.coindexGE_simplexJoin_add_four' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_simplexJoin_add_four

#check @TopComb.Rips.Plateau.coind_eq_ht_of_odd

/-- info: 'TopComb.Rips.Plateau.coind_eq_ht_of_odd' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_eq_ht_of_odd

#check @TopComb.Rips.Plateau.coind_simplexJoin_one

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_one

#check @TopComb.Rips.Plateau.coind_simplexJoin_two

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_two

#check @TopComb.Rips.Plateau.coind_simplexJoin_three

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_three

#check @TopComb.Rips.Plateau.coind_simplexJoin_seven

/-- info: 'TopComb.Rips.Plateau.coind_simplexJoin_seven' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexJoin_seven

#check @TopComb.Rips.Plateau.ht_simplexSpace_two

/-- info: 'TopComb.Rips.Plateau.ht_simplexSpace_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.ht_simplexSpace_two

#check @TopComb.Rips.Plateau.ht_simplexJoin_two

/-- info: 'TopComb.Rips.Plateau.ht_simplexJoin_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.ht_simplexJoin_two

#check @TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_radonNumber

/-- info: 'TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_radonNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_radonNumber

#check @TopComb.Rips.Plateau.cnk_eq_simplexAngle_of_le_radonNumber

/-- info: 'TopComb.Rips.Plateau.cnk_eq_simplexAngle_of_le_radonNumber' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cnk_eq_simplexAngle_of_le_radonNumber

#check @TopComb.Rips.Plateau.tendsto_threshold

/-- info: 'TopComb.Rips.Plateau.tendsto_threshold' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.tendsto_threshold

#check @TopComb.Rips.Plateau.tendsto_cnk

/-- info: 'TopComb.Rips.Plateau.tendsto_cnk' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.tendsto_cnk

#check @TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_four

/-- info: 'TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_four' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_four

#check @TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_max

/-- info: 'TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_max' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.threshold_eq_simplexAngle_of_le_max

#check @TopComb.Rips.Plateau.cnk_eq_simplexAngle_of_le_max

/-- info: 'TopComb.Rips.Plateau.cnk_eq_simplexAngle_of_le_max' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cnk_eq_simplexAngle_of_le_max

#check @TopComb.Rips.Plateau.coind_simplexSpace

/-- info: 'TopComb.Rips.Plateau.coind_simplexSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexSpace

#check @TopComb.Rips.Plateau.coindexGE_simplexSpace_iff

/-- info: 'TopComb.Rips.Plateau.coindexGE_simplexSpace_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coindexGE_simplexSpace_iff

#check @TopComb.Rips.Plateau.coind_simplexSpace_values

/-- info: 'TopComb.Rips.Plateau.coind_simplexSpace_values' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.coind_simplexSpace_values

#check @TopComb.Rips.Plateau.add_radonNumber_le_cutoff

/-- info: 'TopComb.Rips.Plateau.add_radonNumber_le_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.add_radonNumber_le_cutoff

#check @TopComb.Rips.Plateau.add_four_le_cutoff

/-- info: 'TopComb.Rips.Plateau.add_four_le_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.add_four_le_cutoff

#check @TopComb.Rips.Plateau.add_max_le_cutoff

/-- info: 'TopComb.Rips.Plateau.add_max_le_cutoff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.add_max_le_cutoff

#check @TopComb.Rips.Plateau.two_mul_logb_sub_two_lt_cutoff_sub

/-- info: 'TopComb.Rips.Plateau.two_mul_logb_sub_two_lt_cutoff_sub' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.two_mul_logb_sub_two_lt_cutoff_sub

#check @TopComb.Rips.Plateau.tendsto_cutoff_sub

/-- info: 'TopComb.Rips.Plateau.tendsto_cutoff_sub' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.tendsto_cutoff_sub

#check @TopComb.Rips.Plateau.cutoff_le_ht

/-- info: 'TopComb.Rips.Plateau.cutoff_le_ht' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_le_ht

#check @TopComb.Rips.Plateau.cutoff_one

/-- info: 'TopComb.Rips.Plateau.cutoff_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_one

#check @TopComb.Rips.Plateau.cutoff_two

/-- info: 'TopComb.Rips.Plateau.cutoff_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_two

#check @TopComb.Rips.Plateau.cutoff_three

/-- info: 'TopComb.Rips.Plateau.cutoff_three' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_three

#check @TopComb.Rips.Plateau.cutoff_seven

/-- info: 'TopComb.Rips.Plateau.cutoff_seven' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.cutoff_seven

#check @TopComb.Rips.Plateau.threshold_two_eq_iff

/-- info: 'TopComb.Rips.Plateau.threshold_two_eq_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.threshold_two_eq_iff

#check @TopComb.Rips.Plateau.low_dimensional_values

/-- info: 'TopComb.Rips.Plateau.low_dimensional_values' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.Plateau.low_dimensional_values
