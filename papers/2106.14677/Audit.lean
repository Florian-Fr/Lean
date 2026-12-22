module

import ProjectiveCodes

/-!
# Statements and axioms for projective codes and zeros of odd maps

The statement of every formalized result of arXiv:2106.14677 listed in the README, and of the
Vietoris–Rips versions of Theorems 1–4, with a guard on the axioms of each.
-/

#check ProjectiveCodes.exists_balanced_evaluations
/-- info: 'ProjectiveCodes.exists_balanced_evaluations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.exists_balanced_evaluations

#check ProjectiveCodes.theorem_1'
/-- info: 'ProjectiveCodes.theorem_1'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_1'

#check ProjectiveCodes.theorem_1
/-- info: 'ProjectiveCodes.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_1

#check ProjectiveCodes.corollary_4_1
/-- info: 'ProjectiveCodes.corollary_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_4_1

#check ProjectiveCodes.corollary_4_4
/-- info: 'ProjectiveCodes.corollary_4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_4_4

#check ProjectiveCodes.corollary_4_4_hulls
/-- info: 'ProjectiveCodes.corollary_4_4_hulls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_4_4_hulls

#check ProjectiveCodes.corollary_4_4_cara
/-- info: 'ProjectiveCodes.corollary_4_4_cara' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_4_4_cara

#check ProjectiveCodes.corollary_4_4_cara_hulls
/-- info: 'ProjectiveCodes.corollary_4_4_cara_hulls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_4_4_cara_hulls

#check ProjectiveCodes.ham_sandwich_of_code
/-- info: 'ProjectiveCodes.ham_sandwich_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.ham_sandwich_of_code

#check ProjectiveCodes.theorem_12
/-- info: 'ProjectiveCodes.theorem_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_12

#check ProjectiveCodes.theorem_12_sphere
/-- info: 'ProjectiveCodes.theorem_12_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_12_sphere

#check ProjectiveCodes.cuts_of_weights
/-- info: 'ProjectiveCodes.cuts_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.cuts_of_weights

#check ProjectiveCodes.log_bundle_of_code
/-- info: 'ProjectiveCodes.log_bundle_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.log_bundle_of_code

#check ProjectiveCodes.log_bundle_of_weights
/-- info: 'ProjectiveCodes.log_bundle_of_weights'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.log_bundle_of_weights

#check ProjectiveCodes.theorem_10
/-- info: 'ProjectiveCodes.theorem_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_10

#check ProjectiveCodes.antipodal_pair_of_small_cover
/-- info: 'ProjectiveCodes.antipodal_pair_of_small_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.antipodal_pair_of_small_cover

#check ProjectiveCodes.antipodal_pair_of_small_cover_code
/-- info: 'ProjectiveCodes.antipodal_pair_of_small_cover_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.antipodal_pair_of_small_cover_code

#check ProjectiveCodes.theorem_15
/-- info: 'ProjectiveCodes.theorem_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_15

#check ProjectiveCodes.theorem_15_code
/-- info: 'ProjectiveCodes.theorem_15_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_15_code

#check ProjectiveCodes.theorem_2_vr
/-- info: 'ProjectiveCodes.theorem_2_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_2_vr

#check ProjectiveCodes.theorem_3_vr
/-- info: 'ProjectiveCodes.theorem_3_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_3_vr

#check ProjectiveCodes.example_4_5
/-- info: 'ProjectiveCodes.example_4_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.example_4_5

#check ProjectiveCodes.theorem_4_vr
/-- info: 'ProjectiveCodes.theorem_4_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_4_vr

#check ProjectiveCodes.theorem_1_vr
/-- info: 'ProjectiveCodes.theorem_1_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_1_vr

#check ProjectiveCodes.theorem_5
/-- info: 'ProjectiveCodes.theorem_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_5

#check ProjectiveCodes.theorem_5_sphere
/-- info: 'ProjectiveCodes.theorem_5_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_5_sphere

#check ProjectiveCodes.caraNum_self
/-- info: 'ProjectiveCodes.caraNum_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.caraNum_self

#check ProjectiveCodes.exists_bisecting
/-- info: 'ProjectiveCodes.exists_bisecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.exists_bisecting

#check ProjectiveCodes.theorem_9
/-- info: 'ProjectiveCodes.theorem_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_9

#check ProjectiveCodes.theorem_11
/-- info: 'ProjectiveCodes.theorem_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_11

#check ProjectiveCodes.theorem_13
/-- info: 'ProjectiveCodes.theorem_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_13

#check ProjectiveCodes.theorem_14
/-- info: 'ProjectiveCodes.theorem_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_14

#check ProjectiveCodes.lemma_2_1
/-- info: 'ProjectiveCodes.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.lemma_2_1

#check TopComb.Circle.zero_notMem_convexHull_symTrigMoment
/-- info: 'TopComb.Circle.zero_notMem_convexHull_symTrigMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.zero_notMem_convexHull_symTrigMoment

#check ProjectiveCodes.remark_4_2_cube
/-- info: 'ProjectiveCodes.remark_4_2_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_cube

#check ProjectiveCodes.remark_4_2_cube_cara
/-- info: 'ProjectiveCodes.remark_4_2_cube_cara' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_cube_cara

#check ProjectiveCodes.remark_4_2_lattice
/-- info: 'ProjectiveCodes.remark_4_2_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_lattice

#check ProjectiveCodes.remark_4_2_lattice_cara
/-- info: 'ProjectiveCodes.remark_4_2_lattice_cara' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_lattice_cara

#check ProjectiveCodes.remark_4_2_lattice_asymptotic
/-- info: 'ProjectiveCodes.remark_4_2_lattice_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_lattice_asymptotic

#check ProjectiveCodes.remark_4_2_hexacosichoron
/-- info: 'ProjectiveCodes.remark_4_2_hexacosichoron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_hexacosichoron

#check ProjectiveCodes.remark_4_2_hexacosichoron_cara
/-- info: 'ProjectiveCodes.remark_4_2_hexacosichoron_cara' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_hexacosichoron_cara

#check TopComb.OddMaps.projCode_circle
/-- info: 'TopComb.OddMaps.projCode_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_circle

#check ProjectiveCodes.caraNum_circle_even
/-- info: 'ProjectiveCodes.caraNum_circle_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.caraNum_circle_even

#check ProjectiveCodes.le_caraNum_circle_odd
/-- info: 'ProjectiveCodes.le_caraNum_circle_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.le_caraNum_circle_odd

#check TopComb.OddMaps.caraNum_le_caraNum_succ
/-- info: 'TopComb.OddMaps.caraNum_le_caraNum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_le_caraNum_succ

#check TopComb.OddMaps.arccos_le_projCode_lattice
/-- info: 'TopComb.OddMaps.arccos_le_projCode_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.arccos_le_projCode_lattice

#check TopComb.OddMaps.Hexacosichoron.pi_div_five_le_projCode
/-- info: 'TopComb.OddMaps.Hexacosichoron.pi_div_five_le_projCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.pi_div_five_le_projCode

#check ProjectiveCodes.theorem_7
/-- info: 'ProjectiveCodes.theorem_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_7

#check ProjectiveCodes.theorem_8
/-- info: 'ProjectiveCodes.theorem_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_8

#check ProjectiveCodes.lemma_5_4
/-- info: 'ProjectiveCodes.lemma_5_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.lemma_5_4

#check ProjectiveCodes.lemma_5_3_of_eq
/-- info: 'ProjectiveCodes.lemma_5_3_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.lemma_5_3_of_eq

#check ProjectiveCodes.lemma_5_3_cycleGraph_five
/-- info: 'ProjectiveCodes.lemma_5_3_cycleGraph_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.lemma_5_3_cycleGraph_five

#check ProjectiveCodes.circularChromaticNumber_cycleGraph_five_le
/-- info: 'ProjectiveCodes.circularChromaticNumber_cycleGraph_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.circularChromaticNumber_cycleGraph_five_le

#check ProjectiveCodes.circularChromaticNumber_cone_cycleGraph_five
/-- info: 'ProjectiveCodes.circularChromaticNumber_cone_cycleGraph_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.circularChromaticNumber_cone_cycleGraph_five

#check ProjectiveCodes.not_colorable_cycleGraph_five
/-- info: 'ProjectiveCodes.not_colorable_cycleGraph_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.not_colorable_cycleGraph_five

#check ProjectiveCodes.colorable_cycleGraph_five
/-- info: 'ProjectiveCodes.colorable_cycleGraph_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.colorable_cycleGraph_five

#check TopComb.le_circularChromaticNumber_cone
/-- info: 'TopComb.le_circularChromaticNumber_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_circularChromaticNumber_cone

#check TopComb.circularChromaticNumber_cone_eq
/-- info: 'TopComb.circularChromaticNumber_cone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circularChromaticNumber_cone_eq

#check TopComb.BoxComplex.coindexGE_cone
/-- info: 'TopComb.BoxComplex.coindexGE_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoxComplex.coindexGE_cone

#check ProjectiveCodes.theorem_2
/-- info: 'ProjectiveCodes.theorem_2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_2

#check ProjectiveCodes.theorem_2_index
/-- info: 'ProjectiveCodes.theorem_2_index'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_2_index

#check ProjectiveCodes.theorem_3
/-- info: 'ProjectiveCodes.theorem_3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_3

#check ProjectiveCodes.theorem_3_index
/-- info: 'ProjectiveCodes.theorem_3_index'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_3_index

#check ProjectiveCodes.theorem_4
/-- info: 'ProjectiveCodes.theorem_4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_4

#check ProjectiveCodes.theorem_4_index
/-- info: 'ProjectiveCodes.theorem_4_index'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_4_index

#check ProjectiveCodes.theorem_1_thickening
/-- info: 'ProjectiveCodes.theorem_1_thickening'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_1_thickening

#check ProjectiveCodes.theorem_2_coindex
/-- info: 'ProjectiveCodes.theorem_2_coindex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_2_coindex

#check ProjectiveCodes.theorem_2_index_bounds
/-- info: 'ProjectiveCodes.theorem_2_index_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_2_index_bounds

#check ProjectiveCodes.theorem_2_cohomIndex
/-- info: 'ProjectiveCodes.theorem_2_cohomIndex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_2_cohomIndex

#check ProjectiveCodes.theorem_3_cohomIndex
/-- info: 'ProjectiveCodes.theorem_3_cohomIndex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_3_cohomIndex

#check ProjectiveCodes.theorem_4_cohomIndex
/-- info: 'ProjectiveCodes.theorem_4_cohomIndex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_4_cohomIndex

#check ProjectiveCodes.theorem_4_cohomIndex_zero
/-- info: 'ProjectiveCodes.theorem_4_cohomIndex_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_4_cohomIndex_zero

#check TopComb.MetricThickening.smOnGeoCircle

#check ProjectiveCodes.lemma_2_2
/-- info: 'ProjectiveCodes.lemma_2_2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.lemma_2_2

#check ProjectiveCodes.corollary_3_2
/-- info: 'ProjectiveCodes.corollary_3_2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_3_2

#check ProjectiveCodes.corollary_3_2_explicit
/-- info: 'ProjectiveCodes.corollary_3_2_explicit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_3_2_explicit

#check ProjectiveCodes.theorem_6
/-- info: 'ProjectiveCodes.theorem_6'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.theorem_6

#check ProjectiveCodes.corollary_3_2_second
/-- info: 'ProjectiveCodes.corollary_3_2_second'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.corollary_3_2_second

#check ProjectiveCodes.coindexGE_sphereThickening
/-- info: 'ProjectiveCodes.coindexGE_sphereThickening'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.coindexGE_sphereThickening

#check ProjectiveCodes.le_cohomIndex_sphereThickening
/-- info: 'ProjectiveCodes.le_cohomIndex_sphereThickening'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.le_cohomIndex_sphereThickening

#check ProjectiveCodes.remark_3_1_isLeast
/-- info: 'ProjectiveCodes.remark_3_1_isLeast'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_3_1_isLeast

#check ProjectiveCodes.exists_small_set_of_le_cohomIndex
/-- info: 'ProjectiveCodes.exists_small_set_of_le_cohomIndex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.exists_small_set_of_le_cohomIndex

#check ProjectiveCodes.exists_zero_mem_convexHull_of_le_cohomIndex
/-- info: 'ProjectiveCodes.exists_zero_mem_convexHull_of_le_cohomIndex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.exists_zero_mem_convexHull_of_le_cohomIndex

#check ProjectiveCodes.remark_3_1
/-- info: 'ProjectiveCodes.remark_3_1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_3_1

#check ProjectiveCodes.exists_common_zero
/-- info: 'ProjectiveCodes.exists_common_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.exists_common_zero

#check ProjectiveCodes.remark_3_1_zero
/-- info: 'ProjectiveCodes.remark_3_1_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_3_1_zero

#check ProjectiveCodes.remark_3_1_borsuk_ulam
/-- info: 'ProjectiveCodes.remark_3_1_borsuk_ulam'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_3_1_borsuk_ulam

#check ProjectiveCodes.posHemisphere_neg
/-- info: 'ProjectiveCodes.posHemisphere_neg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.posHemisphere_neg

#check ProjectiveCodes.posHemisphere_union_negHemisphere
/-- info: 'ProjectiveCodes.posHemisphere_union_negHemisphere'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.posHemisphere_union_negHemisphere

#check ProjectiveCodes.remark_6_2_theorem_10
/-- info: 'ProjectiveCodes.remark_6_2_theorem_10'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_6_2_theorem_10

#check ProjectiveCodes.remark_6_2_theorem_11
/-- info: 'ProjectiveCodes.remark_6_2_theorem_11'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_6_2_theorem_11

#check ProjectiveCodes.remark_6_2_theorem_12
/-- info: 'ProjectiveCodes.remark_6_2_theorem_12'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_6_2_theorem_12

#check ProjectiveCodes.remark_6_1
/-- info: 'ProjectiveCodes.remark_6_1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_6_1

#check ProjectiveCodes.remark_6_1_bisecting
/-- info: 'ProjectiveCodes.remark_6_1_bisecting'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_6_1_bisecting

#check ProjectiveCodes.affine_log_bundle_of_code
/-- info: 'ProjectiveCodes.affine_log_bundle_of_code'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.affine_log_bundle_of_code

#check ProjectiveCodes.exists_odd_median
/-- info: 'ProjectiveCodes.exists_odd_median'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.exists_odd_median

#check ProjectiveCodes.volume_hyperplane
/-- info: 'ProjectiveCodes.volume_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.volume_hyperplane

#check ProjectiveCodes.remark_6_2_remark_6_1
/-- info: 'ProjectiveCodes.remark_6_2_remark_6_1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_6_2_remark_6_1

#check ProjectiveCodes.remark_4_2_circle
/-- info: 'ProjectiveCodes.remark_4_2_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_circle

#check ProjectiveCodes.remark_4_2_odd_sphere
/-- info: 'ProjectiveCodes.remark_4_2_odd_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_odd_sphere

#check ProjectiveCodes.remark_4_2_hexacosichoron_circles
/-- info: 'ProjectiveCodes.remark_4_2_hexacosichoron_circles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_hexacosichoron_circles

#check ProjectiveCodes.remark_4_2_abf_bound
/-- info: 'ProjectiveCodes.remark_4_2_abf_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_abf_bound

#check ProjectiveCodes.remark_4_2_abf_margin
/-- info: 'ProjectiveCodes.remark_4_2_abf_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_abf_margin

#check ProjectiveCodes.remark_4_2_improves
/-- info: 'ProjectiveCodes.remark_4_2_improves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.remark_4_2_improves

#check ProjectiveCodes.lemma_2_2_optimal
/-- info: 'ProjectiveCodes.lemma_2_2_optimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.lemma_2_2_optimal

#check ProjectiveCodes.circle_coindexGE_odd
/-- info: 'ProjectiveCodes.circle_coindexGE_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.circle_coindexGE_odd

#check ProjectiveCodes.sphereThickening_homotopyEquiv_of_le_half_pi
/-- info: 'ProjectiveCodes.sphereThickening_homotopyEquiv_of_le_half_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.sphereThickening_homotopyEquiv_of_le_half_pi

#check ProjectiveCodes.circleThickening_homotopyEquiv_of_lt_two_pi_div_three
/-- info: 'ProjectiveCodes.circleThickening_homotopyEquiv_of_lt_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.circleThickening_homotopyEquiv_of_lt_two_pi_div_three

#check ProjectiveCodes.circleThickening_homotopyEquiv_two_pi_div_three
/-- info: 'ProjectiveCodes.circleThickening_homotopyEquiv_two_pi_div_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProjectiveCodes.circleThickening_homotopyEquiv_two_pi_div_three
