module

import TopComb.ClassifyingSpaces.FiniteSkeleta.ScalarBundle
import TopComb.ClassifyingSpaces.OrbitDimension.AcyclicOrbits
import TopComb.ClassifyingSpaces.OrbitDimension.CyclicEstimates
import TopComb.ClassifyingSpaces.OrbitDimension.CyclicTwist
import TopComb.ClassifyingSpaces.OrbitDimension.FixedPointEstimates
import TopComb.ClassifyingSpaces.OrbitDimension.LargeDegrees
import TopComb.ClassifyingSpaces.OrbitDimension.LowDegrees
import TopComb.ClassifyingSpaces.OrbitDimension.OrbitChains
import TopComb.ClassifyingSpaces.OrbitDimension.OrbitPairs
import TopComb.ClassifyingSpaces.OrbitDimension.OrbitTriples
import TopComb.ClassifyingSpaces.OrbitDimension.PowerRanks
import TopComb.ClassifyingSpaces.OrbitDimension.RelativeComparison
import TopComb.ClassifyingSpaces.OrbitDimension.RelativeScalarGysin
import TopComb.ClassifyingSpaces.OrbitDimension.ScalarGysin
import TopComb.ClassifyingSpaces.OrbitDimension.SphereOrbits
import TopComb.ClassifyingSpaces.OrbitDimension.SphereRanks
import TopComb.ClassifyingSpaces.OrbitDimension.TrivialAction
import TopComb.ClassifyingSpaces.OrbitDimension.TwistInjective
import TopComb.ClassifyingSpaces.OrbitDimension.TwistRanks
import TopComb.ClassifyingSpaces.OrbitDimension.UniversalEuler
import TopComb.ClassifyingSpaces.OrbitDimension.WangSequence

/-! Axiom audit for the dimensions of the cohomology of the spaces `S^q ×_G X`, `G = S¹` or `ℤ/p`,
and for the vector bundles with the scalar action of the circle. -/

#check @TopComb.coe_circle_smul_sphere

/-- info: 'TopComb.coe_circle_smul_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_circle_smul_sphere

#check @TopComb.CircleNumeration.scalarBundle

/-- info: 'TopComb.CircleNumeration.scalarBundle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarBundle

#check @TopComb.CircleNumeration.scalarBundle_coordChange

/-- info: 'TopComb.CircleNumeration.scalarBundle_coordChange' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarBundle_coordChange

#check @TopComb.CircleNumeration.norm_scalarBundle_localTriv

/-- info: 'TopComb.CircleNumeration.norm_scalarBundle_localTriv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.norm_scalarBundle_localTriv

#check @TopComb.CircleNumeration.toScalar

/-- info: 'TopComb.CircleNumeration.toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.toScalar

#check @TopComb.CircleNumeration.localTriv_toScalar

/-- info: 'TopComb.CircleNumeration.localTriv_toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.localTriv_toScalar

#check @TopComb.CircleNumeration.toScalar_smul

/-- info: 'TopComb.CircleNumeration.toScalar_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.toScalar_smul

#check @TopComb.CircleNumeration.toScalar_eq_iff

/-- info: 'TopComb.CircleNumeration.toScalar_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.toScalar_eq_iff

#check @TopComb.CircleNumeration.toScalar_surjective

/-- info: 'TopComb.CircleNumeration.toScalar_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.toScalar_surjective

#check @TopComb.CircleNumeration.continuous_toScalar

/-- info: 'TopComb.CircleNumeration.continuous_toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.continuous_toScalar

#check @TopComb.CircleNumeration.norm_toScalar

/-- info: 'TopComb.CircleNumeration.norm_toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.norm_toScalar

#check @TopComb.CircleNumeration.toScalarSphere

/-- info: 'TopComb.CircleNumeration.toScalarSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.toScalarSphere

#check @TopComb.CircleNumeration.isOpenMap_toScalar

/-- info: 'TopComb.CircleNumeration.isOpenMap_toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.isOpenMap_toScalar

#check @TopComb.CircleNumeration.isOpenMap_toScalarSphere

/-- info: 'TopComb.CircleNumeration.isOpenMap_toScalarSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.isOpenMap_toScalarSphere

#check @TopComb.CircleNumeration.scalarSphereHomeomorph

/-- info: 'TopComb.CircleNumeration.scalarSphereHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarSphereHomeomorph

#check @TopComb.CircleNumeration.scalarSphereHomeomorph_mk

/-- info: 'TopComb.CircleNumeration.scalarSphereHomeomorph_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarSphereHomeomorph_mk

#check @TopComb.CircleNumeration.isCountablyNumerable_scalarBundle

/-- info: 'TopComb.CircleNumeration.isCountablyNumerable_scalarBundle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.isCountablyNumerable_scalarBundle

#check @TopComb.CircleNumeration.scalarRatio

/-- info: 'TopComb.CircleNumeration.scalarRatio' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarRatio

#check @TopComb.CircleNumeration.scalarFiberEquiv

/-- info: 'TopComb.CircleNumeration.scalarFiberEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarFiberEquiv

#check @TopComb.CircleNumeration.scalarFiberEquiv_toScalar

/-- info: 'TopComb.CircleNumeration.scalarFiberEquiv_toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarFiberEquiv_toScalar

#check @TopComb.CircleNumeration.continuous_scalarFiberEquiv

/-- info: 'TopComb.CircleNumeration.continuous_scalarFiberEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.continuous_scalarFiberEquiv

#check @TopComb.CircleNumeration.scalarMap

/-- info: 'TopComb.CircleNumeration.scalarMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarMap

#check @TopComb.CircleNumeration.scalarMap_toScalar

/-- info: 'TopComb.CircleNumeration.scalarMap_toScalar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarMap_toScalar

#check @TopComb.CircleNumeration.scalarMap_fst_comp_proj

/-- info: 'TopComb.CircleNumeration.scalarMap_fst_comp_proj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarMap_fst_comp_proj

#check @TopComb.CircleNumeration.scalarMap_comp

/-- info: 'TopComb.CircleNumeration.scalarMap_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarMap_comp

#check @TopComb.OrbitDimension.homologyOver

/-- info: 'TopComb.OrbitDimension.homologyOver' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.homologyOver

#check @TopComb.OrbitDimension.toPoint

/-- info: 'TopComb.OrbitDimension.toPoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.toPoint

#check @TopComb.OrbitDimension.HasPointHomology

/-- info: 'TopComb.OrbitDimension.HasPointHomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.HasPointHomology

#check @TopComb.OrbitDimension.HasPointHomology.of_homeomorph

/-- info: 'TopComb.OrbitDimension.HasPointHomology.of_homeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.HasPointHomology.of_homeomorph

#check @TopComb.OrbitDimension.isIso_homology_sigma

/-- info: 'TopComb.OrbitDimension.isIso_homology_sigma' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.isIso_homology_sigma

#check @TopComb.OrbitDimension.isIso_homology_of_bijective

/-- info: 'TopComb.OrbitDimension.isIso_homology_of_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.isIso_homology_of_bijective

#check @TopComb.OrbitDimension.hasPointHomology_roots

/-- info: 'TopComb.OrbitDimension.hasPointHomology_roots' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasPointHomology_roots

#check @TopComb.OrbitDimension.exists_sigmaOrbitsHomeomorph

/-- info: 'TopComb.OrbitDimension.exists_sigmaOrbitsHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_sigmaOrbitsHomeomorph

#check @TopComb.OrbitDimension.exists_labelsHomeomorph

/-- info: 'TopComb.OrbitDimension.exists_labelsHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_labelsHomeomorph

#check @TopComb.OrbitDimension.quasiIso_orbitChains_of_empty

/-- info: 'TopComb.OrbitDimension.quasiIso_orbitChains_of_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.quasiIso_orbitChains_of_empty

#check @TopComb.OrbitDimension.quasiIso_timesProj_labels

/-- info: 'TopComb.OrbitDimension.quasiIso_timesProj_labels' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.quasiIso_timesProj_labels

#check @TopComb.OrbitDimension.bijective_orbitPairMap

/-- info: 'TopComb.OrbitDimension.bijective_orbitPairMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_orbitPairMap

#check @TopComb.OrbitDimension.trivialQuotient

/-- info: 'TopComb.OrbitDimension.trivialQuotient' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.trivialQuotient

#check @TopComb.OrbitDimension.pairCohomology_map_apply

/-- info: 'TopComb.OrbitDimension.pairCohomology_map_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.pairCohomology_map_apply

#check @TopComb.OrbitDimension.injective_borelOperator_congr

/-- info: 'TopComb.OrbitDimension.injective_borelOperator_congr' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_borelOperator_congr

#check @TopComb.OrbitDimension.hasPointHomology_bot

/-- info: 'TopComb.OrbitDimension.hasPointHomology_bot' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasPointHomology_bot

#check @TopComb.OrbitDimension.hasPointHomology_stabilizer_cyclic

/-- info: 'TopComb.OrbitDimension.hasPointHomology_stabilizer_cyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasPointHomology_stabilizer_cyclic

#check @TopComb.OrbitDimension.bijective_cyclicProj

/-- info: 'TopComb.OrbitDimension.bijective_cyclicProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_cyclicProj

#check @TopComb.OrbitDimension.cyclicBorelEquiv

/-- info: 'TopComb.OrbitDimension.cyclicBorelEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.cyclicBorelEquiv

#check @TopComb.OrbitDimension.subsingleton_cyclicBorel

/-- info: 'TopComb.OrbitDimension.subsingleton_cyclicBorel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.subsingleton_cyclicBorel

#check @TopComb.OrbitDimension.isClosed_twistSub

/-- info: 'TopComb.OrbitDimension.isClosed_twistSub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.isClosed_twistSub

#check @TopComb.OrbitDimension.rankENat_balanced_restr

/-- info: 'TopComb.OrbitDimension.rankENat_balanced_restr' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_balanced_restr

#check @TopComb.OrbitDimension.smul_fixed_cyclic

/-- info: 'TopComb.OrbitDimension.smul_fixed_cyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.smul_fixed_cyclic

#check @TopComb.OrbitDimension.injective_borelOperator_fixed

/-- info: 'TopComb.OrbitDimension.injective_borelOperator_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_borelOperator_fixed

#check @TopComb.OrbitDimension.rankENat_cyclic_split

/-- info: 'TopComb.OrbitDimension.rankENat_cyclic_split' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_cyclic_split

#check @TopComb.OrbitDimension.le_rankENat_cyclic

/-- info: 'TopComb.OrbitDimension.le_rankENat_cyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.le_rankENat_cyclic

#check @TopComb.OrbitDimension.sum_pairs

/-- info: 'TopComb.OrbitDimension.sum_pairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_pairs

#check @TopComb.OrbitDimension.rankENat_cyclic_le

/-- info: 'TopComb.OrbitDimension.rankENat_cyclic_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_cyclic_le

#check @TopComb.OrbitDimension.rankENat_cyclic_trivial

/-- info: 'TopComb.OrbitDimension.rankENat_cyclic_trivial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_cyclic_trivial

#check @TopComb.OrbitDimension.rankENat_cyclic_fixed

/-- info: 'TopComb.OrbitDimension.rankENat_cyclic_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_cyclic_fixed

#check @TopComb.OrbitDimension.bijective_rel_homeomorph

/-- info: 'TopComb.OrbitDimension.bijective_rel_homeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_rel_homeomorph

#check @TopComb.OrbitDimension.Rotated

/-- info: 'TopComb.OrbitDimension.Rotated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.Rotated

#check @TopComb.OrbitDimension.smul_rotated

/-- info: 'TopComb.OrbitDimension.smul_rotated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.smul_rotated

#check @TopComb.OrbitDimension.Twist

/-- info: 'TopComb.OrbitDimension.Twist' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.Twist

#check @TopComb.OrbitDimension.twistMk

/-- info: 'TopComb.OrbitDimension.twistMk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistMk

#check @TopComb.OrbitDimension.twistMk_smul

/-- info: 'TopComb.OrbitDimension.twistMk_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistMk_smul

#check @TopComb.OrbitDimension.twist_ind

/-- info: 'TopComb.OrbitDimension.twist_ind' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twist_ind

#check @TopComb.OrbitDimension.twistMk_eq_iff

/-- info: 'TopComb.OrbitDimension.twistMk_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistMk_eq_iff

#check @TopComb.OrbitDimension.smul_twistMk

/-- info: 'TopComb.OrbitDimension.smul_twistMk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.smul_twistMk

#check @TopComb.OrbitDimension.twistMk_eq_smul

/-- info: 'TopComb.OrbitDimension.twistMk_eq_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistMk_eq_smul

#check @TopComb.OrbitDimension.isOpenQuotientMap_twistMk

/-- info: 'TopComb.OrbitDimension.isOpenQuotientMap_twistMk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.isOpenQuotientMap_twistMk

#check @TopComb.OrbitDimension.twistSub

/-- info: 'TopComb.OrbitDimension.twistSub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistSub

#check @TopComb.OrbitDimension.twistMk_mem

/-- info: 'TopComb.OrbitDimension.twistMk_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistMk_mem

#check @TopComb.OrbitDimension.twistOrbitsFun

/-- info: 'TopComb.OrbitDimension.twistOrbitsFun' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistOrbitsFun

#check @TopComb.OrbitDimension.twistOrbitsInv

/-- info: 'TopComb.OrbitDimension.twistOrbitsInv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistOrbitsInv

#check @TopComb.OrbitDimension.twistOrbits

/-- info: 'TopComb.OrbitDimension.twistOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistOrbits

#check @TopComb.OrbitDimension.mem_twistOrbits

/-- info: 'TopComb.OrbitDimension.mem_twistOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.mem_twistOrbits

#check @TopComb.OrbitDimension.twistEquiv

/-- info: 'TopComb.OrbitDimension.twistEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistEquiv

#check @TopComb.OrbitDimension.hasCollar_twist

/-- info: 'TopComb.OrbitDimension.hasCollar_twist' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasCollar_twist

#check @TopComb.OrbitDimension.twistSub_unionSub

/-- info: 'TopComb.OrbitDimension.twistSub_unionSub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistSub_unionSub

#check @TopComb.OrbitDimension.twistIncl

/-- info: 'TopComb.OrbitDimension.twistIncl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistIncl

#check @TopComb.OrbitDimension.twistIncl_mk

/-- info: 'TopComb.OrbitDimension.twistIncl_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistIncl_mk

#check @TopComb.OrbitDimension.twistPartHomeomorph

/-- info: 'TopComb.OrbitDimension.twistPartHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistPartHomeomorph

#check @TopComb.OrbitDimension.coe_twistPartHomeomorph_mk

/-- info: 'TopComb.OrbitDimension.coe_twistPartHomeomorph_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.coe_twistPartHomeomorph_mk

#check @TopComb.OrbitDimension.twistPartHomeomorph_smul

/-- info: 'TopComb.OrbitDimension.twistPartHomeomorph_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistPartHomeomorph_smul

#check @TopComb.OrbitDimension.twistPartHomeomorph_mem

/-- info: 'TopComb.OrbitDimension.twistPartHomeomorph_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.twistPartHomeomorph_mem

#check @TopComb.OrbitDimension.hasCollar_of_isGCofibration

/-- info: 'TopComb.OrbitDimension.hasCollar_of_isGCofibration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasCollar_of_isGCofibration

#check @TopComb.OrbitDimension.hasCollar_of_isSubcomplex

/-- info: 'TopComb.OrbitDimension.hasCollar_of_isSubcomplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasCollar_of_isSubcomplex

#check @TopComb.OrbitDimension.isSubcomplex_unionSub

/-- info: 'TopComb.OrbitDimension.isSubcomplex_unionSub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.isSubcomplex_unionSub

#check @TopComb.OrbitDimension.bijective_borelProj

/-- info: 'TopComb.OrbitDimension.bijective_borelProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_borelProj

#check @TopComb.OrbitDimension.subsingleton_borelPair

/-- info: 'TopComb.OrbitDimension.subsingleton_borelPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.subsingleton_borelPair

#check @TopComb.OrbitDimension.rankENat_split_of_complex

/-- info: 'TopComb.OrbitDimension.rankENat_split_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_split_of_complex

#check @TopComb.OrbitDimension.le_rankENat_of_complex

/-- info: 'TopComb.OrbitDimension.le_rankENat_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.le_rankENat_of_complex

#check @TopComb.OrbitDimension.smul_fixed_top

/-- info: 'TopComb.OrbitDimension.smul_fixed_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.smul_fixed_top

#check @TopComb.OrbitDimension.hasPointHomology_stabilizer

/-- info: 'TopComb.OrbitDimension.hasPointHomology_stabilizer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.hasPointHomology_stabilizer

#check @TopComb.OrbitDimension.rankENat_fixed_eq_sum

/-- info: 'TopComb.OrbitDimension.rankENat_fixed_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_fixed_eq_sum

#check @TopComb.OrbitDimension.sum_eq_tsum_of_subset

/-- info: 'TopComb.OrbitDimension.sum_eq_tsum_of_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_eq_tsum_of_subset

#check @TopComb.OrbitDimension.sum_le_tsum_of_subset

/-- info: 'TopComb.OrbitDimension.sum_le_tsum_of_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_le_tsum_of_subset

#check @TopComb.OrbitDimension.exists_eq_zero_of_tsum_lt_top

/-- info: 'TopComb.OrbitDimension.exists_eq_zero_of_tsum_lt_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_eq_zero_of_tsum_lt_top

#check @TopComb.OrbitDimension.degrees

/-- info: 'TopComb.OrbitDimension.degrees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.degrees

#check @TopComb.OrbitDimension.evenDegrees

/-- info: 'TopComb.OrbitDimension.evenDegrees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.evenDegrees

#check @TopComb.OrbitDimension.sum_degrees

/-- info: 'TopComb.OrbitDimension.sum_degrees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_degrees

#check @TopComb.OrbitDimension.sum_evenDegrees

/-- info: 'TopComb.OrbitDimension.sum_evenDegrees' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_evenDegrees

#check @TopComb.OrbitDimension.sum_degrees_eq_tsum

/-- info: 'TopComb.OrbitDimension.sum_degrees_eq_tsum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_degrees_eq_tsum

#check @TopComb.OrbitDimension.sum_degrees_le_tsum

/-- info: 'TopComb.OrbitDimension.sum_degrees_le_tsum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_degrees_le_tsum

#check @TopComb.OrbitDimension.sum_even_degrees_eq_tsum

/-- info: 'TopComb.OrbitDimension.sum_even_degrees_eq_tsum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_even_degrees_eq_tsum

#check @TopComb.OrbitDimension.sum_even_degrees_le_tsum

/-- info: 'TopComb.OrbitDimension.sum_even_degrees_le_tsum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sum_even_degrees_le_tsum

#check @TopComb.OrbitDimension.rankENat_circle_split

/-- info: 'TopComb.OrbitDimension.rankENat_circle_split' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_circle_split

#check @TopComb.OrbitDimension.le_rankENat_circle

/-- info: 'TopComb.OrbitDimension.le_rankENat_circle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.le_rankENat_circle

#check @TopComb.OrbitDimension.rankENat_fixed_le_circle

/-- info: 'TopComb.OrbitDimension.rankENat_fixed_le_circle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_fixed_le_circle

#check @TopComb.OrbitDimension.exists_fixed_circle_eq_zero

/-- info: 'TopComb.OrbitDimension.exists_fixed_circle_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_fixed_circle_eq_zero

#check @TopComb.OrbitDimension.orbit_add_fixed_le_circle

/-- info: 'TopComb.OrbitDimension.orbit_add_fixed_le_circle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.orbit_add_fixed_le_circle

#check @TopComb.OrbitDimension.finite_of_tsum_lt_top

/-- info: 'TopComb.OrbitDimension.finite_of_tsum_lt_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.finite_of_tsum_lt_top

#check @TopComb.OrbitDimension.exists_fixed_cyclic_eq_zero

/-- info: 'TopComb.OrbitDimension.exists_fixed_cyclic_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_fixed_cyclic_eq_zero

#check @TopComb.OrbitDimension.orbit_add_fixed_le_cyclic

/-- info: 'TopComb.OrbitDimension.orbit_add_fixed_le_cyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.orbit_add_fixed_le_cyclic

#check @TopComb.surjective_of_isZero_thomPair

/-- info: 'TopComb.surjective_of_isZero_thomPair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_of_isZero_thomPair

#check @TopComb.CircleNumeration.surjective_moduleProj_zero

/-- info: 'TopComb.CircleNumeration.surjective_moduleProj_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.surjective_moduleProj_zero

#check @TopComb.CircleNumeration.surjective_relProj_zero

/-- info: 'TopComb.CircleNumeration.surjective_relProj_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.surjective_relProj_zero

#check @TopComb.CircleNumeration.injective_scalarProj

/-- info: 'TopComb.CircleNumeration.injective_scalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.injective_scalarProj

#check @TopComb.CircleNumeration.surjective_scalarProj

/-- info: 'TopComb.CircleNumeration.surjective_scalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.surjective_scalarProj

#check @TopComb.CircleNumeration.orbitToDouble_relScalarProj

/-- info: 'TopComb.CircleNumeration.orbitToDouble_relScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble_relScalarProj

#check @TopComb.CircleNumeration.injective_relScalarProj

/-- info: 'TopComb.CircleNumeration.injective_relScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.injective_relScalarProj

#check @TopComb.CircleNumeration.surjective_relScalarProj_low

/-- info: 'TopComb.CircleNumeration.surjective_relScalarProj_low' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.surjective_relScalarProj_low

#check @TopComb.OrbitDimension.orbitChains

/-- info: 'TopComb.OrbitDimension.orbitChains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.orbitChains

#check @TopComb.OrbitDimension.orbitChains_comp_zero

/-- info: 'TopComb.OrbitDimension.orbitChains_comp_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.orbitChains_comp_zero

#check @TopComb.OrbitDimension.shortExact_orbitChains

/-- info: 'TopComb.OrbitDimension.shortExact_orbitChains' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.shortExact_orbitChains

#check @TopComb.OrbitDimension.homologyMap_orbitChains_eq

/-- info: 'TopComb.OrbitDimension.homologyMap_orbitChains_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.homologyMap_orbitChains_eq

#check @TopComb.OrbitDimension.quasiIso_orbitChains_excision

/-- info: 'TopComb.OrbitDimension.quasiIso_orbitChains_excision' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.quasiIso_orbitChains_excision

#check @TopComb.OrbitDimension.toInt

/-- info: 'TopComb.OrbitDimension.toInt' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.toInt

#check @TopComb.OrbitDimension.orbitChainsInt

/-- info: 'TopComb.OrbitDimension.orbitChainsInt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.orbitChainsInt

#check @TopComb.OrbitDimension.homologicalFunctor_orbitChainsInt

/-- info: 'TopComb.OrbitDimension.homologicalFunctor_orbitChainsInt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.homologicalFunctor_orbitChainsInt

#check @TopComb.OrbitDimension.timesSpace

/-- info: 'TopComb.OrbitDimension.timesSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.timesSpace

#check @TopComb.OrbitDimension.timesProj

/-- info: 'TopComb.OrbitDimension.timesProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.timesProj

#check @TopComb.OrbitDimension.timesSubIso

/-- info: 'TopComb.OrbitDimension.timesSubIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.timesSubIso

#check @TopComb.OrbitDimension.timesSpaceIso

/-- info: 'TopComb.OrbitDimension.timesSpaceIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.timesSpaceIso

#check @TopComb.OrbitDimension.homologicalFunctor_times

/-- info: 'TopComb.OrbitDimension.homologicalFunctor_times' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.homologicalFunctor_times

#check @TopComb.OrbitDimension.excisiveClass_timesProj

/-- info: 'TopComb.OrbitDimension.excisiveClass_timesProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.excisiveClass_timesProj

#check @TopComb.OrbitPairs.mapsTo_onOrbits

/-- info: 'TopComb.OrbitPairs.mapsTo_onOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.mapsTo_onOrbits

#check @TopComb.OrbitPairs.orbitPairMap

/-- info: 'TopComb.OrbitPairs.orbitPairMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.orbitPairMap

#check @TopComb.OrbitPairs.rel_comp

/-- info: 'TopComb.OrbitPairs.rel_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.rel_comp

#check @TopComb.OrbitPairs.rel_id

/-- info: 'TopComb.OrbitPairs.rel_id' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.rel_id

#check @TopComb.OrbitPairs.rel_eq_of_homotopy

/-- info: 'TopComb.OrbitPairs.rel_eq_of_homotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.rel_eq_of_homotopy

#check @TopComb.OrbitPairs.prodRight

/-- info: 'TopComb.OrbitPairs.prodRight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.prodRight

#check @TopComb.OrbitPairs.balanced

/-- info: 'TopComb.OrbitPairs.balanced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.balanced

#check @TopComb.OrbitPairs.balancedMap

/-- info: 'TopComb.OrbitPairs.balancedMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.balancedMap

#check @TopComb.OrbitPairs.isEmbedding_onOrbits

/-- info: 'TopComb.OrbitPairs.isEmbedding_onOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.isEmbedding_onOrbits

#check @TopComb.OrbitPairs.bijective_rel_of_cover

/-- info: 'TopComb.OrbitPairs.bijective_rel_of_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.bijective_rel_of_cover

#check @TopComb.OrbitPairs.HasCollar

/-- info: 'TopComb.OrbitPairs.HasCollar' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.HasCollar

#check @TopComb.OrbitPairs.HasCollar.prodRight

/-- info: 'TopComb.OrbitPairs.HasCollar.prodRight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.HasCollar.prodRight

#check @TopComb.OrbitPairs.restr

/-- info: 'TopComb.OrbitPairs.restr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.restr

#check @TopComb.OrbitPairs.unionSub

/-- info: 'TopComb.OrbitPairs.unionSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.unionSub

#check @TopComb.OrbitPairs.subIncl

/-- info: 'TopComb.OrbitPairs.subIncl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.subIncl

#check @TopComb.OrbitPairs.inclUnion

/-- info: 'TopComb.OrbitPairs.inclUnion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.inclUnion

#check @TopComb.OrbitPairs.bijective_rel_inclUnion

/-- info: 'TopComb.OrbitPairs.bijective_rel_inclUnion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.bijective_rel_inclUnion

#check @TopComb.OrbitPairs.exists_subset_triple

/-- info: 'TopComb.OrbitPairs.exists_subset_triple' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.exists_subset_triple

#check @TopComb.OrbitPairs.toUnion

/-- info: 'TopComb.OrbitPairs.toUnion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.toUnion

#check @TopComb.OrbitPairs.fromPart

/-- info: 'TopComb.OrbitPairs.fromPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.fromPart

#check @TopComb.OrbitPairs.exists_triple

/-- info: 'TopComb.OrbitPairs.exists_triple' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitPairs.exists_triple

#check @TopComb.rankENat_eq_range_add_range

/-- info: 'TopComb.rankENat_eq_range_add_range' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankENat_eq_range_add_range

#check @TopComb.rankENat_le_of_surjective

/-- info: 'TopComb.rankENat_le_of_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankENat_le_of_surjective

#check @TopComb.OperatorPowers.relativeRank

/-- info: 'TopComb.OperatorPowers.relativeRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeRank

#check @TopComb.OperatorPowers.relativeRank_self

/-- info: 'TopComb.OperatorPowers.relativeRank_self' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeRank_self

#check @TopComb.OperatorPowers.relativeRank_add

/-- info: 'TopComb.OperatorPowers.relativeRank_add' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeRank_add

#check @TopComb.OperatorPowers.relativeMap

/-- info: 'TopComb.OperatorPowers.relativeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeMap

#check @TopComb.OperatorPowers.surjective_relativeMap

/-- info: 'TopComb.OperatorPowers.surjective_relativeMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.surjective_relativeMap

#check @TopComb.OperatorPowers.relativeRank_map_le

/-- info: 'TopComb.OperatorPowers.relativeRank_map_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeRank_map_le

#check @TopComb.OperatorPowers.relativeRank_map_eq

/-- info: 'TopComb.OperatorPowers.relativeRank_map_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeRank_map_eq

#check @TopComb.OperatorPowers.powerImage

/-- info: 'TopComb.OperatorPowers.powerImage' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.powerImage

#check @TopComb.OperatorPowers.powerKernel

/-- info: 'TopComb.OperatorPowers.powerKernel' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.powerKernel

#check @TopComb.OperatorPowers.middleRank

/-- info: 'TopComb.OperatorPowers.middleRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.middleRank

#check @TopComb.OperatorPowers.middleRank_zero

/-- info: 'TopComb.OperatorPowers.middleRank_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.middleRank_zero

#check @TopComb.OperatorPowers.pow_mem

/-- info: 'TopComb.OperatorPowers.pow_mem' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.pow_mem

#check @TopComb.OperatorPowers.powerImage_le

/-- info: 'TopComb.OperatorPowers.powerImage_le' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.powerImage_le

#check @TopComb.OperatorPowers.powerImage_succ

/-- info: 'TopComb.OperatorPowers.powerImage_succ' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.powerImage_succ

#check @TopComb.OperatorPowers.relativeRank_powerImage_succ

/-- info: 'TopComb.OperatorPowers.relativeRank_powerImage_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.relativeRank_powerImage_succ

#check @TopComb.OperatorPowers.rankENat_powerKernel_succ_le

/-- info: 'TopComb.OperatorPowers.rankENat_powerKernel_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.rankENat_powerKernel_succ_le

#check @TopComb.OperatorPowers.middleRank_succ_le

/-- info: 'TopComb.OperatorPowers.middleRank_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.middleRank_succ_le

#check @TopComb.OperatorPowers.middleRank_le_sum

/-- info: 'TopComb.OperatorPowers.middleRank_le_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.middleRank_le_sum

#check @TopComb.OperatorPowers.middleRank_eq_sum

/-- info: 'TopComb.OperatorPowers.middleRank_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.middleRank_eq_sum

#check @TopComb.OperatorPowers.le_middleRank

/-- info: 'TopComb.OperatorPowers.le_middleRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OperatorPowers.le_middleRank

#check @TopComb.OrbitDimension.bijective_cohomology_of_quasiIso

/-- info: 'TopComb.OrbitDimension.bijective_cohomology_of_quasiIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_cohomology_of_quasiIso

#check @TopComb.OrbitDimension.subPair

/-- info: 'TopComb.OrbitDimension.subPair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.subPair

#check @TopComb.OrbitDimension.exists_iso_ofSubset

/-- info: 'TopComb.OrbitDimension.exists_iso_ofSubset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_iso_ofSubset

#check @TopComb.OrbitDimension.exists_orbitPairIso

/-- info: 'TopComb.OrbitDimension.exists_orbitPairIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_orbitPairIso

#check @TopComb.OrbitDimension.bijective_rel_iso

/-- info: 'TopComb.OrbitDimension.bijective_rel_iso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_rel_iso

#check @TopComb.OrbitDimension.orbitProj

/-- info: 'TopComb.OrbitDimension.orbitProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.orbitProj

#check @TopComb.OrbitDimension.quasiIso_timesProj_complex

/-- info: 'TopComb.OrbitDimension.quasiIso_timesProj_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.quasiIso_timesProj_complex

#check @TopComb.OrbitDimension.bijective_orbitProj

/-- info: 'TopComb.OrbitDimension.bijective_orbitProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_orbitProj

#check @TopComb.OrbitDimension.subsingleton_cohomology_orbitSet

/-- info: 'TopComb.OrbitDimension.subsingleton_cohomology_orbitSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.subsingleton_cohomology_orbitSet

#check @TopComb.cupRight_even_eq

/-- info: 'TopComb.cupRight_even_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cupRight_even_eq

#check @TopComb.exact_comp_of_surjective

/-- info: 'TopComb.exact_comp_of_surjective' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_comp_of_surjective

#check @TopComb.RelativeDouble.classCup

/-- info: 'TopComb.RelativeDouble.classCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.classCup

#check @TopComb.CircleNumeration.doubleOf

/-- info: 'TopComb.CircleNumeration.doubleOf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleOf

#check @TopComb.CircleNumeration.doubleOf_smul

/-- info: 'TopComb.CircleNumeration.doubleOf_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleOf_smul

#check @TopComb.CircleNumeration.orbitToDouble_rel

/-- info: 'TopComb.CircleNumeration.orbitToDouble_rel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble_rel

#check @TopComb.CircleNumeration.sphereSub

/-- info: 'TopComb.CircleNumeration.sphereSub' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereSub

#check @TopComb.CircleNumeration.sphereDouble

/-- info: 'TopComb.CircleNumeration.sphereDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereDouble

#check @TopComb.CircleNumeration.sphereDoubleInv

/-- info: 'TopComb.CircleNumeration.sphereDoubleInv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereDoubleInv

#check @TopComb.CircleNumeration.sphereDouble_smul

/-- info: 'TopComb.CircleNumeration.sphereDouble_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereDouble_smul

#check @TopComb.CircleNumeration.sphereDoubleInv_smul

/-- info: 'TopComb.CircleNumeration.sphereDoubleInv_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereDoubleInv_smul

#check @TopComb.CircleNumeration.fst_sphere_smul

/-- info: 'TopComb.CircleNumeration.fst_sphere_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.fst_sphere_smul

#check @TopComb.CircleNumeration.sphereSwap

/-- info: 'TopComb.CircleNumeration.sphereSwap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereSwap

#check @TopComb.CircleNumeration.bijective_sphereSwap

/-- info: 'TopComb.CircleNumeration.bijective_sphereSwap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.bijective_sphereSwap

#check @TopComb.CircleNumeration.relScalarProj

/-- info: 'TopComb.CircleNumeration.relScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.relScalarProj

#check @TopComb.CircleNumeration.sphereSwap_orbitToDouble

/-- info: 'TopComb.CircleNumeration.sphereSwap_orbitToDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereSwap_orbitToDouble

#check @TopComb.CircleNumeration.bottom_sphereSwap

/-- info: 'TopComb.CircleNumeration.bottom_sphereSwap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.bottom_sphereSwap

#check @TopComb.CircleNumeration.sphereSwap_orbitOfFold

/-- info: 'TopComb.CircleNumeration.sphereSwap_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereSwap_orbitOfFold

#check @TopComb.CircleNumeration.orbitOfFold_scalarEuler

/-- info: 'TopComb.CircleNumeration.orbitOfFold_scalarEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitOfFold_scalarEuler

#check @TopComb.CircleNumeration.orbitToDouble_classCup

/-- info: 'TopComb.CircleNumeration.orbitToDouble_classCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble_classCup

#check @TopComb.CircleNumeration.orbitToBottom_cupEuler

/-- info: 'TopComb.CircleNumeration.orbitToBottom_cupEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_cupEuler

#check @TopComb.CircleNumeration.cupEuler_orbitOfFold

/-- info: 'TopComb.CircleNumeration.cupEuler_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.cupEuler_orbitOfFold

#check @TopComb.CircleNumeration.doubleScalarGysin

/-- info: 'TopComb.CircleNumeration.doubleScalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleScalarGysin

#check @TopComb.CircleNumeration.orbitToBottom_doubleScalarGysin

/-- info: 'TopComb.CircleNumeration.orbitToBottom_doubleScalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_doubleScalarGysin

#check @TopComb.CircleNumeration.doubleScalarGysin_orbitOfFold

/-- info: 'TopComb.CircleNumeration.doubleScalarGysin_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleScalarGysin_orbitOfFold

#check @TopComb.CircleNumeration.doubleScalarGysin_mem

/-- info: 'TopComb.CircleNumeration.doubleScalarGysin_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleScalarGysin_mem

#check @TopComb.CircleNumeration.relScalarGysin

/-- info: 'TopComb.CircleNumeration.relScalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.relScalarGysin

#check @TopComb.CircleNumeration.orbitToDouble_relScalarGysin

/-- info: 'TopComb.CircleNumeration.orbitToDouble_relScalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble_relScalarGysin

#check @TopComb.CircleNumeration.doubleScalarProj

/-- info: 'TopComb.CircleNumeration.doubleScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleScalarProj

#check @TopComb.CircleNumeration.sphereSwap_doubleScalarProj

/-- info: 'TopComb.CircleNumeration.sphereSwap_doubleScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.sphereSwap_doubleScalarProj

#check @TopComb.CircleNumeration.orbitToBottom_doubleScalarProj

/-- info: 'TopComb.CircleNumeration.orbitToBottom_doubleScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_doubleScalarProj

#check @TopComb.CircleNumeration.doubleScalarProj_orbitOfFold

/-- info: 'TopComb.CircleNumeration.doubleScalarProj_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleScalarProj_orbitOfFold

#check @TopComb.CircleNumeration.exact_relEuler_relScalarProj

/-- info: 'TopComb.CircleNumeration.exact_relEuler_relScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_relEuler_relScalarProj

#check @TopComb.CircleNumeration.exact_relScalarProj_relScalarGysin

/-- info: 'TopComb.CircleNumeration.exact_relScalarProj_relScalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_relScalarProj_relScalarGysin

#check @TopComb.CircleNumeration.exact_relScalarGysin_relEuler

/-- info: 'TopComb.CircleNumeration.exact_relScalarGysin_relEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_relScalarGysin_relEuler

#check @TopComb.CircleNumeration.exists_scalarThom

/-- info: 'TopComb.CircleNumeration.exists_scalarThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exists_scalarThom

#check @TopComb.CircleNumeration.scalarThom

/-- info: 'TopComb.CircleNumeration.scalarThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarThom

#check @TopComb.CircleNumeration.universalEuler

/-- info: 'TopComb.CircleNumeration.universalEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.universalEuler

#check @TopComb.CircleNumeration.scalarEuler

/-- info: 'TopComb.CircleNumeration.scalarEuler' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarEuler

#check @TopComb.CircleNumeration.eulerOf_scalarThom

/-- info: 'TopComb.CircleNumeration.eulerOf_scalarThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.eulerOf_scalarThom

#check @TopComb.CircleNumeration.generatesOnFibers_scalarThom

/-- info: 'TopComb.CircleNumeration.generatesOnFibers_scalarThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.generatesOnFibers_scalarThom

#check @TopComb.CircleNumeration.bijective_thomMap_scalarThom

/-- info: 'TopComb.CircleNumeration.bijective_thomMap_scalarThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.bijective_thomMap_scalarThom

#check @TopComb.CircleNumeration.scalarPuncturedEquiv

/-- info: 'TopComb.CircleNumeration.scalarPuncturedEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarPuncturedEquiv

#check @TopComb.CircleNumeration.coe_scalarPuncturedEquiv

/-- info: 'TopComb.CircleNumeration.coe_scalarPuncturedEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.coe_scalarPuncturedEquiv

#check @TopComb.CircleNumeration.scalarProj

/-- info: 'TopComb.CircleNumeration.scalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarProj

#check @TopComb.CircleNumeration.scalarPuncturedEquiv_comp_proj

/-- info: 'TopComb.CircleNumeration.scalarPuncturedEquiv_comp_proj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarPuncturedEquiv_comp_proj

#check @TopComb.CircleNumeration.pull_scalarProj_eq

/-- info: 'TopComb.CircleNumeration.pull_scalarProj_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.pull_scalarProj_eq

#check @TopComb.CircleNumeration.scalarGysin

/-- info: 'TopComb.CircleNumeration.scalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarGysin

#check @TopComb.CircleNumeration.scalarGysin_homotopyPullback

/-- info: 'TopComb.CircleNumeration.scalarGysin_homotopyPullback' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarGysin_homotopyPullback

#check @TopComb.CircleNumeration.exact_cup_scalarProj

/-- info: 'TopComb.CircleNumeration.exact_cup_scalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_cup_scalarProj

#check @TopComb.CircleNumeration.exact_scalarProj_scalarGysin

/-- info: 'TopComb.CircleNumeration.exact_scalarProj_scalarGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_scalarProj_scalarGysin

#check @TopComb.CircleNumeration.exact_scalarGysin_cup

/-- info: 'TopComb.CircleNumeration.exact_scalarGysin_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_scalarGysin_cup

#check @TopComb.CircleNumeration.scalarThom_natural

/-- info: 'TopComb.CircleNumeration.scalarThom_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarThom_natural

#check @TopComb.CircleNumeration.scalarSphereMap

/-- info: 'TopComb.CircleNumeration.scalarSphereMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarSphereMap

#check @TopComb.CircleNumeration.scalarGysin_natural

/-- info: 'TopComb.CircleNumeration.scalarGysin_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.scalarGysin_natural

#check @TopComb.OrbitDimension.balancedToUnion

/-- info: 'TopComb.OrbitDimension.balancedToUnion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.balancedToUnion

#check @TopComb.OrbitDimension.balancedFromPart

/-- info: 'TopComb.OrbitDimension.balancedFromPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.balancedFromPart

#check @TopComb.OrbitDimension.exists_balanced_triple

/-- info: 'TopComb.OrbitDimension.exists_balanced_triple' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_balanced_triple

#check @TopComb.OrbitDimension.exists_sphere_map

/-- info: 'TopComb.OrbitDimension.exists_sphere_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_sphere_map

#check @TopComb.OrbitDimension.sphereMap

/-- info: 'TopComb.OrbitDimension.sphereMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sphereMap

#check @TopComb.OrbitDimension.sphereMap_smul

/-- info: 'TopComb.OrbitDimension.sphereMap_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.sphereMap_smul

#check @TopComb.OrbitDimension.modelMap

/-- info: 'TopComb.OrbitDimension.modelMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.modelMap

#check @TopComb.OrbitDimension.modelMap_smul

/-- info: 'TopComb.OrbitDimension.modelMap_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.modelMap_smul

#check @TopComb.OrbitDimension.fromModel

/-- info: 'TopComb.OrbitDimension.fromModel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.fromModel

#check @TopComb.OrbitDimension.bijective_fromModel

/-- info: 'TopComb.OrbitDimension.bijective_fromModel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_fromModel

#check @TopComb.OrbitDimension.toSphere

/-- info: 'TopComb.OrbitDimension.toSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.toSphere

#check @TopComb.OrbitDimension.fromModel_relScalarProj

/-- info: 'TopComb.OrbitDimension.fromModel_relScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.fromModel_relScalarProj

#check @TopComb.OrbitDimension.borelOperator

/-- info: 'TopComb.OrbitDimension.borelOperator' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.borelOperator

#check @TopComb.OrbitDimension.rankENat_total

/-- info: 'TopComb.OrbitDimension.rankENat_total' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_total

#check @TopComb.OrbitDimension.rankENat_model

/-- info: 'TopComb.OrbitDimension.rankENat_model' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_model

#check @TopComb.OrbitDimension.rankENat_balanced_le_sum

/-- info: 'TopComb.OrbitDimension.rankENat_balanced_le_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_balanced_le_sum

#check @TopComb.OrbitDimension.rankENat_balanced_eq_sum

/-- info: 'TopComb.OrbitDimension.rankENat_balanced_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_balanced_eq_sum

#check @TopComb.OrbitDimension.le_rankENat_balanced

/-- info: 'TopComb.OrbitDimension.le_rankENat_balanced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.le_rankENat_balanced

#check @TopComb.OrbitDimension.surjective_toSphere

/-- info: 'TopComb.OrbitDimension.surjective_toSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.surjective_toSphere

#check @TopComb.OrbitDimension.surjective_balancedFromPart

/-- info: 'TopComb.OrbitDimension.surjective_balancedFromPart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.surjective_balancedFromPart

#check @TopComb.OrbitDimension.rankENat_balanced_split

/-- info: 'TopComb.OrbitDimension.rankENat_balanced_split' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_balanced_split

#check @TopComb.OrbitDimension.degreePart

/-- info: 'TopComb.OrbitDimension.degreePart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.degreePart

#check @TopComb.OrbitDimension.injective_of

/-- info: 'TopComb.OrbitDimension.injective_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_of

#check @TopComb.OrbitDimension.rankENat_degreePart

/-- info: 'TopComb.OrbitDimension.rankENat_degreePart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_degreePart

#check @TopComb.OrbitDimension.rankENat_eq_middleRank

/-- info: 'TopComb.OrbitDimension.rankENat_eq_middleRank' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_eq_middleRank

#check @TopComb.OrbitDimension.degreePart_of_neg

/-- info: 'TopComb.OrbitDimension.degreePart_of_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.degreePart_of_neg

#check @TopComb.OrbitDimension.mem_powerImage

/-- info: 'TopComb.OrbitDimension.mem_powerImage' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.mem_powerImage

#check @TopComb.OrbitDimension.powerImage_of_lt

/-- info: 'TopComb.OrbitDimension.powerImage_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.powerImage_of_lt

#check @TopComb.OrbitDimension.of_mem_powerImage_of_lt

/-- info: 'TopComb.OrbitDimension.of_mem_powerImage_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.of_mem_powerImage_of_lt

#check @TopComb.OrbitDimension.middleRank_of_lt

/-- info: 'TopComb.OrbitDimension.middleRank_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.middleRank_of_lt

#check @TopComb.OrbitDimension.middleRank_of_neg

/-- info: 'TopComb.OrbitDimension.middleRank_of_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.middleRank_of_neg

#check @TopComb.OrbitDimension.chernClass

/-- info: 'TopComb.OrbitDimension.chernClass' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.chernClass

#check @TopComb.OrbitDimension.chernOperator

/-- info: 'TopComb.OrbitDimension.chernOperator' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.chernOperator

#check @TopComb.OrbitDimension.chernOperator_pow

/-- info: 'TopComb.OrbitDimension.chernOperator_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.chernOperator_pow

#check @TopComb.OrbitDimension.chernOperator_of

/-- info: 'TopComb.OrbitDimension.chernOperator_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.chernOperator_of

#check @TopComb.OrbitDimension.chernOperator_mem

/-- info: 'TopComb.OrbitDimension.chernOperator_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.chernOperator_mem

#check @TopComb.OrbitDimension.map_chernOperator

/-- info: 'TopComb.OrbitDimension.map_chernOperator' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.map_chernOperator

#check @TopComb.OrbitDimension.rankENat_total_eq

/-- info: 'TopComb.OrbitDimension.rankENat_total_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_total_eq

#check @TopComb.OrbitDimension.middleRank_sub_eq

/-- info: 'TopComb.OrbitDimension.middleRank_sub_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.middleRank_sub_eq

#check @TopComb.OrbitDimension.exists_classCup_eq

/-- info: 'TopComb.OrbitDimension.exists_classCup_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_classCup_eq

#check @TopComb.OrbitDimension.rankENat_sphere_eq

/-- info: 'TopComb.OrbitDimension.rankENat_sphere_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_sphere_eq

#check @TopComb.OrbitDimension.surjective_relScalarProj

/-- info: 'TopComb.OrbitDimension.surjective_relScalarProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.surjective_relScalarProj

#check @TopComb.OrbitDimension.rankENat_sphere_le

/-- info: 'TopComb.OrbitDimension.rankENat_sphere_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_sphere_le

#check @TopComb.OrbitDimension.rankENat_sphere_eq_sum

/-- info: 'TopComb.OrbitDimension.rankENat_sphere_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_sphere_eq_sum

#check @TopComb.OrbitDimension.le_rankENat_sphere

/-- info: 'TopComb.OrbitDimension.le_rankENat_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.le_rankENat_sphere

#check @TopComb.OrbitDimension.chernOperator_apply

/-- info: 'TopComb.OrbitDimension.chernOperator_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.chernOperator_apply

#check @TopComb.OrbitDimension.injective_chernOperator

/-- info: 'TopComb.OrbitDimension.injective_chernOperator' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_chernOperator

#check @TopComb.OrbitDimension.injective_borelOperator

/-- info: 'TopComb.OrbitDimension.injective_borelOperator' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_borelOperator

#check @TopComb.OrbitDimension.surjective_relProj_of_trivial

/-- info: 'TopComb.OrbitDimension.surjective_relProj_of_trivial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.surjective_relProj_of_trivial

#check @TopComb.OrbitDimension.injective_borelOperator_of_trivial

/-- info: 'TopComb.OrbitDimension.injective_borelOperator_of_trivial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_borelOperator_of_trivial

#check @TopComb.OrbitDimension.rootsClass

/-- info: 'TopComb.OrbitDimension.rootsClass' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rootsClass

#check @TopComb.OrbitDimension.injective_cup_rootsOrbit

/-- info: 'TopComb.OrbitDimension.injective_cup_rootsOrbit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_cup_rootsOrbit

#check @TopComb.OrbitDimension.finite_cohomology_rootsOrbit

/-- info: 'TopComb.OrbitDimension.finite_cohomology_rootsOrbit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.finite_cohomology_rootsOrbit

#check @TopComb.OrbitDimension.doubleProdHomeomorph

/-- info: 'TopComb.OrbitDimension.doubleProdHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.doubleProdHomeomorph

#check @TopComb.OrbitDimension.injective_relCup_prod

/-- info: 'TopComb.OrbitDimension.injective_relCup_prod' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_relCup_prod

#check @TopComb.OrbitDimension.rot_mem_circleRoots

/-- info: 'TopComb.OrbitDimension.rot_mem_circleRoots' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rot_mem_circleRoots

#check @TopComb.OrbitDimension.exists_rot_eq

/-- info: 'TopComb.OrbitDimension.exists_rot_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_rot_eq

#check @TopComb.OrbitDimension.trivialOrbits

/-- info: 'TopComb.OrbitDimension.trivialOrbits' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.trivialOrbits

#check @TopComb.OrbitDimension.injective_chernOperator_of_relCup

/-- info: 'TopComb.OrbitDimension.injective_chernOperator_of_relCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_chernOperator_of_relCup

#check @TopComb.OrbitDimension.injective_borelOperator_twist

/-- info: 'TopComb.OrbitDimension.injective_borelOperator_twist' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.injective_borelOperator_twist

#check @TopComb.OrbitDimension.translation

/-- info: 'TopComb.OrbitDimension.translation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.translation

#check @TopComb.OrbitDimension.translation_apply

/-- info: 'TopComb.OrbitDimension.translation_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.translation_apply

#check @TopComb.OrbitDimension.translation_one

/-- info: 'TopComb.OrbitDimension.translation_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.translation_one

#check @TopComb.OrbitDimension.translation_mul

/-- info: 'TopComb.OrbitDimension.translation_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.translation_mul

#check @TopComb.OrbitDimension.invariants

/-- info: 'TopComb.OrbitDimension.invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.invariants

#check @TopComb.OrbitDimension.mem_invariants_of_generator

/-- info: 'TopComb.OrbitDimension.mem_invariants_of_generator' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.mem_invariants_of_generator

#check @TopComb.OrbitDimension.invariants_eq_top

/-- info: 'TopComb.OrbitDimension.invariants_eq_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.invariants_eq_top

#check @TopComb.OrbitDimension.rankENat_of_wang

/-- info: 'TopComb.OrbitDimension.rankENat_of_wang' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_of_wang

#check @TopComb.OrbitDimension.rankENat_coker_eq_ker

/-- info: 'TopComb.OrbitDimension.rankENat_coker_eq_ker' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_coker_eq_ker

#check @TopComb.OrbitDimension.bijective_pairOn_univ

/-- info: 'TopComb.OrbitDimension.bijective_pairOn_univ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.bijective_pairOn_univ

#check @TopComb.OrbitDimension.backward

/-- info: 'TopComb.OrbitDimension.backward' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.backward

#check @TopComb.OrbitDimension.mem_zpowers_backward

/-- info: 'TopComb.OrbitDimension.mem_zpowers_backward' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.mem_zpowers_backward

#check @TopComb.OrbitDimension.proj_backward

/-- info: 'TopComb.OrbitDimension.proj_backward' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.proj_backward

#check @TopComb.OrbitDimension.rankENat_twist_wang

/-- info: 'TopComb.OrbitDimension.rankENat_twist_wang' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_twist_wang

#check @TopComb.OrbitDimension.rankENat_twist_zero

/-- info: 'TopComb.OrbitDimension.rankENat_twist_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_twist_zero

#check @TopComb.OrbitDimension.rankENat_twist_succ

/-- info: 'TopComb.OrbitDimension.rankENat_twist_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_twist_succ

#check @TopComb.OrbitDimension.rankENat_twist_succ_of_trivial

/-- info: 'TopComb.OrbitDimension.rankENat_twist_succ_of_trivial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.rankENat_twist_succ_of_trivial

#check @TopComb.OrbitDimension.formSet

/-- info: 'TopComb.OrbitDimension.formSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.formSet

#check @TopComb.OrbitDimension.formMap

/-- info: 'TopComb.OrbitDimension.formMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.formMap

#check @TopComb.OrbitDimension.formMap_smul

/-- info: 'TopComb.OrbitDimension.formMap_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.formMap_smul

#check @TopComb.OrbitDimension.baseChernPow_sphere_eq_zero

/-- info: 'TopComb.OrbitDimension.baseChernPow_sphere_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.baseChernPow_sphere_eq_zero

#check @TopComb.OrbitDimension.exists_universalEuler_eq

/-- info: 'TopComb.OrbitDimension.exists_universalEuler_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDimension.exists_universalEuler_eq

#check @TopComb.MappingTorus.biprod_ext

/-- info: 'TopComb.MappingTorus.biprod_ext' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.biprod_ext

#check @TopComb.MappingTorus.exists_biprod

/-- info: 'TopComb.MappingTorus.exists_biprod' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.exists_biprod

#check @TopComb.MappingTorus.pairIncl

/-- info: 'TopComb.MappingTorus.pairIncl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.pairIncl

#check @TopComb.MappingTorus.exists_mayerVietoris_pair

/-- info: 'TopComb.MappingTorus.exists_mayerVietoris_pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.exists_mayerVietoris_pair

#check @TopComb.MappingTorus.Presentation.slice

/-- info: 'TopComb.MappingTorus.Presentation.slice' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.slice

#check @TopComb.MappingTorus.Presentation.proj_mem_strip

/-- info: 'TopComb.MappingTorus.Presentation.proj_mem_strip' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.proj_mem_strip

#check @TopComb.MappingTorus.Presentation.exists_strip_equiv

/-- info: 'TopComb.MappingTorus.Presentation.exists_strip_equiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.exists_strip_equiv

#check @TopComb.MappingTorus.Presentation.isOpen_part

/-- info: 'TopComb.MappingTorus.Presentation.isOpen_part' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.isOpen_part

#check @TopComb.MappingTorus.Presentation.slice_incl

/-- info: 'TopComb.MappingTorus.Presentation.slice_incl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.slice_incl

#check @TopComb.MappingTorus.Presentation.overlapStrip

/-- info: 'TopComb.MappingTorus.Presentation.overlapStrip' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.overlapStrip

#check @TopComb.MappingTorus.Presentation.left_subset

/-- info: 'TopComb.MappingTorus.Presentation.left_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.left_subset

#check @TopComb.MappingTorus.Presentation.right_subset

/-- info: 'TopComb.MappingTorus.Presentation.right_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.right_subset

#check @TopComb.MappingTorus.Presentation.quarter_mem

/-- info: 'TopComb.MappingTorus.Presentation.quarter_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.quarter_mem

#check @TopComb.MappingTorus.Presentation.three_quarters_mem

/-- info: 'TopComb.MappingTorus.Presentation.three_quarters_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.three_quarters_mem

#check @TopComb.MappingTorus.Presentation.overlap_bijective

/-- info: 'TopComb.MappingTorus.Presentation.overlap_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.overlap_bijective

#check @TopComb.MappingTorus.Presentation.deviation

/-- info: 'TopComb.MappingTorus.Presentation.deviation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.deviation

#check @TopComb.MappingTorus.Presentation.exists_wang_sequence

/-- info: 'TopComb.MappingTorus.Presentation.exists_wang_sequence' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingTorus.Presentation.exists_wang_sequence
