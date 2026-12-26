module

import TopComb.RealSphereBundles.EvenPowerSums
import TopComb.RealSphereBundles.HopfBundleIndex
import TopComb.RealSphereBundles.PowerSumIntegrality
import TopComb.RealSphereBundles.RealBundles
import TopComb.RealSphereBundles.StructuredBundles
import TopComb.RealSphereBundles.SuspensionStep

/-! # Axiom audit of the library: real vector bundles over spheres of dimension `4r`, `r` odd

Prints the statements on complexifications of real vector bundles over spheres `S⁴ʳ` with an odd
number `r`, on their characteristic numbers and on the integrality of the characteristic numbers of
complex bundles over even spheres, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/RealSphereBundles.lean`. -/

#check TopComb.RealSphereBundles.bundleCls_congr
/-- info: 'TopComb.RealSphereBundles.bundleCls_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.bundleCls_congr

#check TopComb.RealSphereBundles.pull_bundleCls
/-- info: 'TopComb.RealSphereBundles.pull_bundleCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.pull_bundleCls

#check TopComb.RealSphereBundles.coordIdem_idem
/-- info: 'TopComb.RealSphereBundles.coordIdem_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.coordIdem_idem

#check TopComb.RealSphereBundles.isStructured_of_ofOp
/-- info: 'TopComb.RealSphereBundles.isStructured_of_ofOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.isStructured_of_ofOp

#check TopComb.RealSphereBundles.coordIdem_pull
/-- info: 'TopComb.RealSphereBundles.coordIdem_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.coordIdem_pull

#check TopComb.RealSphereBundles.IsStructured.pull
/-- info: 'TopComb.RealSphereBundles.IsStructured.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.IsStructured.pull

#check TopComb.RealSphereBundles.isStructured_opBundle
/-- info: 'TopComb.RealSphereBundles.isStructured_opBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.isStructured_opBundle

#check TopComb.RealSphereBundles.isStructured_polyBundle
/-- info: 'TopComb.RealSphereBundles.isStructured_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.isStructured_polyBundle

#check TopComb.RealSphereBundles.exists_split_of_even_finrank
/-- info: 'TopComb.RealSphereBundles.exists_split_of_even_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_split_of_even_finrank

#check TopComb.RealSphereBundles.actionHom_comp_eq
/-- info: 'TopComb.RealSphereBundles.actionHom_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.actionHom_comp_eq

#check TopComb.RealSphereBundles.IsStructured.even_finrank
/-- info: 'TopComb.RealSphereBundles.IsStructured.even_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.IsStructured.even_finrank

#check TopComb.RealSphereBundles.IsStructured.exists_eq_two_mul
/-- info: 'TopComb.RealSphereBundles.IsStructured.exists_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.IsStructured.exists_eq_two_mul

#check TopComb.RealSphereBundles.structuredEven_of_discrete
/-- info: 'TopComb.RealSphereBundles.structuredEven_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.structuredEven_of_discrete

#check TopComb.RealSphereBundles.StructuredEven.of_homeomorph
/-- info: 'TopComb.RealSphereBundles.StructuredEven.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.StructuredEven.of_homeomorph

#check TopComb.RealSphereBundles.character_eq_finrank
/-- info: 'TopComb.RealSphereBundles.character_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.character_eq_finrank

#check TopComb.RealSphereBundles.repRing_of_eq_natCast
/-- info: 'TopComb.RealSphereBundles.repRing_of_eq_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.repRing_of_eq_natCast

#check TopComb.RealSphereBundles.exists_repRing_eq_intCast
/-- info: 'TopComb.RealSphereBundles.exists_repRing_eq_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_repRing_eq_intCast

#check TopComb.RealSphereBundles.bundleCls_trivial
/-- info: 'TopComb.RealSphereBundles.bundleCls_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.bundleCls_trivial

#check TopComb.RealSphereBundles.exists_eq_intCast_point
/-- info: 'TopComb.RealSphereBundles.exists_eq_intCast_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_eq_intCast_point

#check TopComb.RealSphereBundles.finrank_hopfSpace
/-- info: 'TopComb.RealSphereBundles.finrank_hopfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.finrank_hopfSpace

#check TopComb.RealSphereBundles.polyDim_hopfSpace
/-- info: 'TopComb.RealSphereBundles.polyDim_hopfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.polyDim_hopfSpace

#check TopComb.RealSphereBundles.finrank_scalarRep
/-- info: 'TopComb.RealSphereBundles.finrank_scalarRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.finrank_scalarRep

#check TopComb.RealSphereBundles.continuous_lineHopf
/-- info: 'TopComb.RealSphereBundles.continuous_lineHopf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.continuous_lineHopf

#check TopComb.RealSphereBundles.lineHopf_symmetry
/-- info: 'TopComb.RealSphereBundles.lineHopf_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.lineHopf_symmetry

#check TopComb.RealSphereBundles.bundleGerm_scalarRep
/-- info: 'TopComb.RealSphereBundles.bundleGerm_scalarRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.bundleGerm_scalarRep

#check TopComb.RealSphereBundles.indexK_one
/-- info: 'TopComb.RealSphereBundles.indexK_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.indexK_one

#check TopComb.RealSphereBundles.indexK_fieldCls
/-- info: 'TopComb.RealSphereBundles.indexK_fieldCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.indexK_fieldCls

#check TopComb.RealSphereBundles.indexK_quat
/-- info: 'TopComb.RealSphereBundles.indexK_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.indexK_quat

#check TopComb.RealSphereBundles.kernelNull_succ
/-- info: 'TopComb.RealSphereBundles.kernelNull_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.kernelNull_succ

#check TopComb.RealSphereBundles.indexK_self
/-- info: 'TopComb.RealSphereBundles.indexK_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.indexK_self

#check TopComb.RealSphereBundles.pull_hopfCls
/-- info: 'TopComb.RealSphereBundles.pull_hopfCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.pull_hopfCls

#check TopComb.RealSphereBundles.rankC_pull
/-- info: 'TopComb.RealSphereBundles.rankC_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.rankC_pull

#check TopComb.RealSphereBundles.lineHopf_firstUnit
/-- info: 'TopComb.RealSphereBundles.lineHopf_firstUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.lineHopf_firstUnit

#check TopComb.RealSphereBundles.rankC_hopfCls
/-- info: 'TopComb.RealSphereBundles.rankC_hopfCls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.rankC_hopfCls

#check TopComb.RealSphereBundles.exists_hopfCls_eq
/-- info: 'TopComb.RealSphereBundles.exists_hopfCls_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_hopfCls_eq

#check TopComb.RealSphereBundles.choose_second_difference
/-- info: 'TopComb.RealSphereBundles.choose_second_difference' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.choose_second_difference

#check TopComb.RealSphereBundles.exists_mul_indexK_bott
/-- info: 'TopComb.RealSphereBundles.exists_mul_indexK_bott' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_mul_indexK_bott

#check TopComb.RealSphereBundles.continuous_smashHopf
/-- info: 'TopComb.RealSphereBundles.continuous_smashHopf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.continuous_smashHopf

#check TopComb.RealSphereBundles.coordIdem_smashHopf_symmetry
/-- info: 'TopComb.RealSphereBundles.coordIdem_smashHopf_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.coordIdem_smashHopf_symmetry

#check TopComb.RealSphereBundles.pull_smashHopf_thomEquiv
/-- info: 'TopComb.RealSphereBundles.pull_smashHopf_thomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.pull_smashHopf_thomEquiv

#check TopComb.RealSphereBundles.exists_reduced_eq_add_self
/-- info: 'TopComb.RealSphereBundles.exists_reduced_eq_add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_reduced_eq_add_self

#check TopComb.RealSphereBundles.StructuredEven.step
/-- info: 'TopComb.RealSphereBundles.StructuredEven.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.StructuredEven.step

#check TopComb.RealSphereBundles.finrank_planeSpace
/-- info: 'TopComb.RealSphereBundles.finrank_planeSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.finrank_planeSpace

#check TopComb.RealSphereBundles.structuredEven_onePoint
/-- info: 'TopComb.RealSphereBundles.structuredEven_onePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.structuredEven_onePoint

#check TopComb.RealSphereBundles.unitKEquiv_eq_toK
/-- info: 'TopComb.RealSphereBundles.unitKEquiv_eq_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.unitKEquiv_eq_toK

#check TopComb.RealSphereBundles.unitKEquiv_projBundle
/-- info: 'TopComb.RealSphereBundles.unitKEquiv_projBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.unitKEquiv_projBundle

#check TopComb.RealSphereBundles.exists_toK_eq_of_structuredEven
/-- info: 'TopComb.RealSphereBundles.exists_toK_eq_of_structuredEven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_toK_eq_of_structuredEven

#check TopComb.RealSphereBundles.exists_toK_eq_of_struct
/-- info: 'TopComb.RealSphereBundles.exists_toK_eq_of_struct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_toK_eq_of_struct

#check TopComb.RealSphereBundles.conjCoord_repr
/-- info: 'TopComb.RealSphereBundles.conjCoord_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.conjCoord_repr

#check TopComb.RealSphereBundles.exists_complexify_toK_eq
/-- info: 'TopComb.RealSphereBundles.exists_complexify_toK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_complexify_toK_eq

#check TopComb.RealSphereBundles.rank_map_ofReal
/-- info: 'TopComb.RealSphereBundles.rank_map_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.rank_map_ofReal

#check TopComb.RealSphereBundles.exists_realProj_toK_eq
/-- info: 'TopComb.RealSphereBundles.exists_realProj_toK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_realProj_toK_eq

#check TopComb.RealSphereBundles.exists_eq_smul_of_changeRing_eq_zero
/-- info: 'TopComb.RealSphereBundles.exists_eq_smul_of_changeRing_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_eq_smul_of_changeRing_eq_zero

#check TopComb.RealSphereBundles.evalInt_changeRing
/-- info: 'TopComb.RealSphereBundles.evalInt_changeRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.evalInt_changeRing

#check TopComb.RealSphereBundles.bijective_modelToCP
/-- info: 'TopComb.RealSphereBundles.bijective_modelToCP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.bijective_modelToCP

#check TopComb.RealSphereBundles.changeRing_topPower
/-- info: 'TopComb.RealSphereBundles.changeRing_topPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.changeRing_topPower

#check TopComb.RealSphereBundles.smul_topPower_injective
/-- info: 'TopComb.RealSphereBundles.smul_topPower_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.smul_topPower_injective

#check TopComb.RealSphereBundles.exists_smul_topPower_eq
/-- info: 'TopComb.RealSphereBundles.exists_smul_topPower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_smul_topPower_eq

#check TopComb.RealSphereBundles.exists_eq_smul_cpY_pow
/-- info: 'TopComb.RealSphereBundles.exists_eq_smul_cpY_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_eq_smul_cpY_pow

#check TopComb.RealSphereBundles.cohomologyMap_kPowerSum_cpY_pow
/-- info: 'TopComb.RealSphereBundles.cohomologyMap_kPowerSum_cpY_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.cohomologyMap_kPowerSum_cpY_pow

#check TopComb.RealSphereBundles.cohomologyMap_modelCollapse
/-- info: 'TopComb.RealSphereBundles.cohomologyMap_modelCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.cohomologyMap_modelCollapse

#check TopComb.RealSphereBundles.exists_modelCollapse_kPowerSum
/-- info: 'TopComb.RealSphereBundles.exists_modelCollapse_kPowerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_modelCollapse_kPowerSum

#check TopComb.RealSphereBundles.bijective_cohomologyMap_modelToCP
/-- info: 'TopComb.RealSphereBundles.bijective_cohomologyMap_modelToCP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.bijective_cohomologyMap_modelToCP

#check TopComb.RealSphereBundles.not_subsingleton_cohomology_cp
/-- info: 'TopComb.RealSphereBundles.not_subsingleton_cohomology_cp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.not_subsingleton_cohomology_cp

#check TopComb.RealSphereBundles.boundaryless_cpModel
/-- info: 'TopComb.RealSphereBundles.boundaryless_cpModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.boundaryless_cpModel

#check TopComb.RealSphereBundles.injective_cellCollapse
/-- info: 'TopComb.RealSphereBundles.injective_cellCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.injective_cellCollapse

#check TopComb.RealSphereBundles.injective_modelCollapse
/-- info: 'TopComb.RealSphereBundles.injective_modelCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.injective_modelCollapse

#check TopComb.RealSphereBundles.nonempty_topCohomology_equiv
/-- info: 'TopComb.RealSphereBundles.nonempty_topCohomology_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.nonempty_topCohomology_equiv

#check TopComb.RealSphereBundles.exists_isUnit_modelCollapse
/-- info: 'TopComb.RealSphereBundles.exists_isUnit_modelCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_isUnit_modelCollapse

#check TopComb.RealSphereBundles.exists_kPowerSum_sphereBottK_eq
/-- info: 'TopComb.RealSphereBundles.exists_kPowerSum_sphereBottK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_kPowerSum_sphereBottK_eq

#check TopComb.RealSphereBundles.exists_generator_kPowerSum
/-- info: 'TopComb.RealSphereBundles.exists_generator_kPowerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_generator_kPowerSum

#check TopComb.RealSphereBundles.connectedSpace_of_homeomorph_sphere
/-- info: 'TopComb.RealSphereBundles.connectedSpace_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.connectedSpace_of_homeomorph_sphere

#check TopComb.RealSphereBundles.exists_kPowerSum_eq
/-- info: 'TopComb.RealSphereBundles.exists_kPowerSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_kPowerSum_eq

#check TopComb.RealSphereBundles.exists_powerSum_complexify_eq
/-- info: 'TopComb.RealSphereBundles.exists_powerSum_complexify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_powerSum_complexify_eq

#check TopComb.RealSphereBundles.exists_topEval_kPowerSum_eq
/-- info: 'TopComb.RealSphereBundles.exists_topEval_kPowerSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_topEval_kPowerSum_eq

#check TopComb.RealSphereBundles.exists_topEval_powerSum_eq
/-- info: 'TopComb.RealSphereBundles.exists_topEval_powerSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_topEval_powerSum_eq

#check TopComb.RealSphereBundles.exists_topEval_even
/-- info: 'TopComb.RealSphereBundles.exists_topEval_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_topEval_even

#check TopComb.RealSphereBundles.exists_topEval_powerSum_complexify_eq
/-- info: 'TopComb.RealSphereBundles.exists_topEval_powerSum_complexify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_topEval_powerSum_complexify_eq

#check TopComb.RealSphereBundles.exists_topEval_kPowerSum_realProj_eq
/-- info: 'TopComb.RealSphereBundles.exists_topEval_kPowerSum_realProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealSphereBundles.exists_topEval_kPowerSum_realProj_eq
