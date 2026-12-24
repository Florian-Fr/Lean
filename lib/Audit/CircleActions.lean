module

import TopComb.ClassifyingSpaces.CircleActions.JoinBorel
import TopComb.ClassifyingSpaces.CircleActions.OrbitCovers
import TopComb.ClassifyingSpaces.CircleActions.CircleComplexes
import TopComb.ClassifyingSpaces.CircleActions.NaturalGysin
import TopComb.ClassifyingSpaces.CircleActions.ReducedCohomology
import TopComb.ClassifyingSpaces.CircleActions.CohomologySpheres
import TopComb.ClassifyingSpaces.CircleActions.CharacterClasses
import TopComb.ClassifyingSpaces.CircleActions.TorusLocalization
import TopComb.ClassifyingSpaces.CircleActions.TorusProducts
import TopComb.ClassifyingSpaces.CircleActions.TorusFixedPoints

/-! Checks for localization, Thom classes and fixed points of circle and torus actions. -/

/-! ### `TopComb.ClassifyingSpaces.CircleActions.JoinBorel` -/

#check @TopComb.JoinBorel.Space

/-- info: 'TopComb.JoinBorel.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.Space

#check @TopComb.JoinBorel.proj

/-- info: 'TopComb.JoinBorel.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.proj

#check @TopComb.JoinBorel.induced

/-- info: 'TopComb.JoinBorel.induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.induced

#check @TopComb.JoinBorel.induced_mk

/-- info: 'TopComb.JoinBorel.induced_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.induced_mk

#check @TopComb.JoinBorel.proj_comp_induced

/-- info: 'TopComb.JoinBorel.proj_comp_induced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.proj_comp_induced

#check @TopComb.JoinBorel.induced_comp

/-- info: 'TopComb.JoinBorel.induced_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.induced_comp

#check @TopComb.JoinBorel.induced_id

/-- info: 'TopComb.JoinBorel.induced_id' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.induced_id

#check @TopComb.JoinBorel.induced_homotopic

/-- info: 'TopComb.JoinBorel.induced_homotopic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.induced_homotopic

#check @TopComb.JoinBorel.pull

/-- info: 'TopComb.JoinBorel.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull

#check @TopComb.JoinBorel.basePull

/-- info: 'TopComb.JoinBorel.basePull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.basePull

#check @TopComb.JoinBorel.pull_comp

/-- info: 'TopComb.JoinBorel.pull_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull_comp

#check @TopComb.JoinBorel.pull_id

/-- info: 'TopComb.JoinBorel.pull_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull_id

#check @TopComb.JoinBorel.pull_basePull

/-- info: 'TopComb.JoinBorel.pull_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull_basePull

#check @TopComb.JoinBorel.pull_eq_of_homotopic

/-- info: 'TopComb.JoinBorel.pull_eq_of_homotopic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull_eq_of_homotopic

#check @TopComb.JoinBorel.incl

/-- info: 'TopComb.JoinBorel.incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.incl

#check @TopComb.JoinBorel.mk_mem_range_incl

/-- info: 'TopComb.JoinBorel.mk_mem_range_incl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mk_mem_range_incl

#check @TopComb.JoinBorel.injective_incl

/-- info: 'TopComb.JoinBorel.injective_incl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.injective_incl

#check @TopComb.JoinBorel.isOpenEmbedding_incl

/-- info: 'TopComb.JoinBorel.isOpenEmbedding_incl' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isOpenEmbedding_incl

#check @TopComb.JoinBorel.IsTaut

/-- info: 'TopComb.JoinBorel.IsTaut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsTaut

#check @TopComb.JoinBorel.isTaut_of_cofibration

/-- info: 'TopComb.JoinBorel.isTaut_of_cofibration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isTaut_of_cofibration

#check @TopComb.JoinBorel.pull_incl_inclOfLE

/-- info: 'TopComb.JoinBorel.pull_incl_inclOfLE' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pull_incl_inclOfLE

#check @TopComb.JoinBorel.localization_of_pull_eq_zero

/-- info: 'TopComb.JoinBorel.localization_of_pull_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localization_of_pull_eq_zero

#check @TopComb.JoinBorel.localization_of_eq_zero

/-- info: 'TopComb.JoinBorel.localization_of_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.localization_of_eq_zero

#check @TopComb.JoinBorel.cupProd_eq_zero_of_cover

/-- info: 'TopComb.JoinBorel.cupProd_eq_zero_of_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.cupProd_eq_zero_of_cover

/-! ### `TopComb.ClassifyingSpaces.CircleActions.OrbitCovers` -/

#check @TopComb.JoinBorel.transfer_orbitMap

/-- info: 'TopComb.JoinBorel.transfer_orbitMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.transfer_orbitMap

#check @TopComb.JoinBorel.cellOrbitMap

/-- info: 'TopComb.JoinBorel.cellOrbitMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.cellOrbitMap

#check @TopComb.JoinBorel.exists_orbitCover_layer

/-- info: 'TopComb.JoinBorel.exists_orbitCover_layer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_orbitCover_layer

#check @TopComb.JoinBorel.exists_orbitCover

/-- info: 'TopComb.JoinBorel.exists_orbitCover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_orbitCover

#check @TopComb.JoinBorel.exists_stabilizer_eq_isotropy

/-- info: 'TopComb.JoinBorel.exists_stabilizer_eq_isotropy' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_stabilizer_eq_isotropy

/-! ### `TopComb.ClassifyingSpaces.CircleActions.CircleComplexes` -/

#check @TopComb.CircleBorel.finite_of_isClosed_circle

/-- info: 'TopComb.CircleBorel.finite_of_isClosed_circle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.finite_of_isClosed_circle

#check @TopComb.CircleBorel.isCircleTaut_of_isGCofibration

/-- info: 'TopComb.CircleBorel.isCircleTaut_of_isGCofibration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isCircleTaut_of_isGCofibration

#check @TopComb.CircleBorel.isFiniteSubgroupType_compl_of_relGCWComplex

/-- info: 'TopComb.CircleBorel.isFiniteSubgroupType_compl_of_relGCWComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isFiniteSubgroupType_compl_of_relGCWComplex

#check @TopComb.CircleBorel.isCircleLocalIso_of_relGCWComplex

/-- info: 'TopComb.CircleBorel.isCircleLocalIso_of_relGCWComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isCircleLocalIso_of_relGCWComplex

#check @TopComb.CircleBorel.isSubcomplex_fixedSet

/-- info: 'TopComb.CircleBorel.isSubcomplex_fixedSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isSubcomplex_fixedSet

#check @TopComb.CircleBorel.relFixedSet

/-- info: 'TopComb.CircleBorel.relFixedSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.relFixedSet

#check @TopComb.CircleBorel.t2Space_of_complex

/-- info: 'TopComb.CircleBorel.t2Space_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.t2Space_of_complex

#check @TopComb.CircleBorel.isCircleTaut_fixedSet_of_complex

/-- info: 'TopComb.CircleBorel.isCircleTaut_fixedSet_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isCircleTaut_fixedSet_of_complex

#check @TopComb.CircleBorel.isFiniteSubgroupType_compl_of_complex

/-- info: 'TopComb.CircleBorel.isFiniteSubgroupType_compl_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isFiniteSubgroupType_compl_of_complex

#check @TopComb.CircleBorel.isCircleLocalIso_of_complex

/-- info: 'TopComb.CircleBorel.isCircleLocalIso_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleBorel.isCircleLocalIso_of_complex

/-! ### `TopComb.ClassifyingSpaces.CircleActions.NaturalGysin` -/

#check @TopComb.CircleNumeration.lineRatio

/-- info: 'TopComb.CircleNumeration.lineRatio' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineRatio

#check @TopComb.CircleNumeration.lineFiberEquiv

/-- info: 'TopComb.CircleNumeration.lineFiberEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineFiberEquiv

#check @TopComb.CircleNumeration.lineFiberEquiv_toLine

/-- info: 'TopComb.CircleNumeration.lineFiberEquiv_toLine' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineFiberEquiv_toLine

#check @TopComb.CircleNumeration.continuous_lineFiberEquiv

/-- info: 'TopComb.CircleNumeration.continuous_lineFiberEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.continuous_lineFiberEquiv

#check @TopComb.CircleNumeration.lineMap

/-- info: 'TopComb.CircleNumeration.lineMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineMap

#check @TopComb.CircleNumeration.lineMap_toLine

/-- info: 'TopComb.CircleNumeration.lineMap_toLine' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineMap_toLine

#check @TopComb.CircleNumeration.lineMap_fst_comp_proj

/-- info: 'TopComb.CircleNumeration.lineMap_fst_comp_proj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineMap_fst_comp_proj

#check @TopComb.CircleNumeration.lineMap_comp

/-- info: 'TopComb.CircleNumeration.lineMap_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineMap_comp

#check @TopComb.CircleNumeration.universalLineThom

/-- info: 'TopComb.CircleNumeration.universalLineThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.universalLineThom

#check @TopComb.CircleNumeration.lineThom

/-- info: 'TopComb.CircleNumeration.lineThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineThom

#check @TopComb.CircleNumeration.generatesOnFibers_lineThom

/-- info: 'TopComb.CircleNumeration.generatesOnFibers_lineThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.generatesOnFibers_lineThom

#check @TopComb.CircleNumeration.eulerOf_lineThom

/-- info: 'TopComb.CircleNumeration.eulerOf_lineThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.eulerOf_lineThom

#check @TopComb.CircleNumeration.bijective_thomMap_lineThom

/-- info: 'TopComb.CircleNumeration.bijective_thomMap_lineThom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.bijective_thomMap_lineThom

#check @TopComb.CircleNumeration.puncturedEquiv

/-- info: 'TopComb.CircleNumeration.puncturedEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.puncturedEquiv

#check @TopComb.CircleNumeration.coe_puncturedEquiv

/-- info: 'TopComb.CircleNumeration.coe_puncturedEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.coe_puncturedEquiv

#check @TopComb.CircleNumeration.puncturedEquiv_comp_proj

/-- info: 'TopComb.CircleNumeration.puncturedEquiv_comp_proj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.puncturedEquiv_comp_proj

#check @TopComb.CircleNumeration.circleGysin

/-- info: 'TopComb.CircleNumeration.circleGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.circleGysin

#check @TopComb.CircleNumeration.circleGysin_homotopyPullback

/-- info: 'TopComb.CircleNumeration.circleGysin_homotopyPullback' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.circleGysin_homotopyPullback

#check @TopComb.CircleNumeration.cohomologyMap_proj_eq

/-- info: 'TopComb.CircleNumeration.cohomologyMap_proj_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.cohomologyMap_proj_eq

#check @TopComb.CircleNumeration.surjective_cohomologyMap_proj_zero

/-- info: 'TopComb.CircleNumeration.surjective_cohomologyMap_proj_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.surjective_cohomologyMap_proj_zero

#check @TopComb.CircleNumeration.exact_proj_circleGysin

/-- info: 'TopComb.CircleNumeration.exact_proj_circleGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_proj_circleGysin

#check @TopComb.CircleNumeration.exact_circleGysin_cup

/-- info: 'TopComb.CircleNumeration.exact_circleGysin_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_circleGysin_cup

#check @TopComb.CircleNumeration.lineThom_natural

/-- info: 'TopComb.CircleNumeration.lineThom_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.lineThom_natural

#check @TopComb.CircleNumeration.circleGysin_natural

/-- info: 'TopComb.CircleNumeration.circleGysin_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.circleGysin_natural

/-! ### `TopComb.ClassifyingSpaces.CircleActions.ReducedCohomology` -/

#check @TopComb.CircleEuler.BorelGroup

/-- info: 'TopComb.CircleEuler.BorelGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.BorelGroup

#check @TopComb.CircleEuler.OrdinaryGroup

/-- info: 'TopComb.CircleEuler.OrdinaryGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.OrdinaryGroup

#check @TopComb.CircleEuler.BaseGroup

/-- info: 'TopComb.CircleEuler.BaseGroup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.BaseGroup

#check @TopComb.CircleEuler.baseChernCup

/-- info: 'TopComb.CircleEuler.baseChernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseChernCup

#check @TopComb.CircleEuler.bijective_baseChernCup

/-- info: 'TopComb.CircleEuler.bijective_baseChernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.bijective_baseChernCup

#check @TopComb.CircleEuler.basePull

/-- info: 'TopComb.CircleEuler.basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.basePull

#check @TopComb.CircleEuler.chernCup

/-- info: 'TopComb.CircleEuler.chernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.chernCup

#check @TopComb.CircleEuler.cohomologyOf_chernCup

/-- info: 'TopComb.CircleEuler.cohomologyOf_chernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.cohomologyOf_chernCup

#check @TopComb.CircleEuler.basePull_baseChernCup

/-- info: 'TopComb.CircleEuler.basePull_baseChernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.basePull_baseChernCup

#check @TopComb.CircleEuler.basePull_one

/-- info: 'TopComb.CircleEuler.basePull_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.basePull_one

#check @TopComb.CircleEuler.bijective_snd

/-- info: 'TopComb.CircleEuler.bijective_snd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.bijective_snd

#check @TopComb.CircleEuler.sndEquiv

/-- info: 'TopComb.CircleEuler.sndEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.sndEquiv

#check @TopComb.CircleEuler.principalPull

/-- info: 'TopComb.CircleEuler.principalPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.principalPull

#check @TopComb.CircleEuler.toFiber

/-- info: 'TopComb.CircleEuler.toFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.toFiber

#check @TopComb.CircleEuler.sndEquiv_toFiber

/-- info: 'TopComb.CircleEuler.sndEquiv_toFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.sndEquiv_toFiber

#check @TopComb.CircleEuler.toFiber_one

/-- info: 'TopComb.CircleEuler.toFiber_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.toFiber_one

#check @TopComb.CircleEuler.toFiber_basePull

/-- info: 'TopComb.CircleEuler.toFiber_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.toFiber_basePull

#check @TopComb.CircleEuler.gysinDelta

/-- info: 'TopComb.CircleEuler.gysinDelta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.gysinDelta

#check @TopComb.CircleEuler.exact_chernCup_principalPull

/-- info: 'TopComb.CircleEuler.exact_chernCup_principalPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exact_chernCup_principalPull

#check @TopComb.CircleEuler.exact_chernCup_toFiber

/-- info: 'TopComb.CircleEuler.exact_chernCup_toFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exact_chernCup_toFiber

#check @TopComb.CircleEuler.exact_toFiber_gysinDelta

/-- info: 'TopComb.CircleEuler.exact_toFiber_gysinDelta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exact_toFiber_gysinDelta

#check @TopComb.CircleEuler.exact_gysinDelta_chernCup

/-- info: 'TopComb.CircleEuler.exact_gysinDelta_chernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exact_gysinDelta_chernCup

#check @TopComb.CircleEuler.injective_toFiber

/-- info: 'TopComb.CircleEuler.injective_toFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.injective_toFiber

#check @TopComb.CircleEuler.surjective_toFiber_zero

/-- info: 'TopComb.CircleEuler.surjective_toFiber_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.surjective_toFiber_zero

#check @TopComb.CircleEuler.borelPull

/-- info: 'TopComb.CircleEuler.borelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.borelPull

#check @TopComb.CircleEuler.ordinaryPull

/-- info: 'TopComb.CircleEuler.ordinaryPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.ordinaryPull

#check @TopComb.CircleEuler.borelPull_basePull

/-- info: 'TopComb.CircleEuler.borelPull_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.borelPull_basePull

#check @TopComb.CircleEuler.borelPull_chernCup

/-- info: 'TopComb.CircleEuler.borelPull_chernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.borelPull_chernCup

#check @TopComb.CircleEuler.sndEquiv_natural

/-- info: 'TopComb.CircleEuler.sndEquiv_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.sndEquiv_natural

#check @TopComb.CircleEuler.toFiber_natural

/-- info: 'TopComb.CircleEuler.toFiber_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.toFiber_natural

#check @TopComb.CircleEuler.gysinDelta_natural

/-- info: 'TopComb.CircleEuler.gysinDelta_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.gysinDelta_natural

#check @TopComb.CircleEuler.constants

/-- info: 'TopComb.CircleEuler.constants' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.constants

#check @TopComb.CircleEuler.Reduced

/-- info: 'TopComb.CircleEuler.Reduced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.Reduced

#check @TopComb.CircleEuler.mem_constants_iff

/-- info: 'TopComb.CircleEuler.mem_constants_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.mem_constants_iff

#check @TopComb.CircleEuler.ReducedBorel

/-- info: 'TopComb.CircleEuler.ReducedBorel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.ReducedBorel

#check @TopComb.CircleEuler.toFiber_basePull_mem

/-- info: 'TopComb.CircleEuler.toFiber_basePull_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.toFiber_basePull_mem

#check @TopComb.CircleEuler.reducedFiber

/-- info: 'TopComb.CircleEuler.reducedFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedFiber

#check @TopComb.CircleEuler.reducedChernCup

/-- info: 'TopComb.CircleEuler.reducedChernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedChernCup

#check @TopComb.CircleEuler.constants_le_comap

/-- info: 'TopComb.CircleEuler.constants_le_comap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.constants_le_comap

#check @TopComb.CircleEuler.reducedPull

/-- info: 'TopComb.CircleEuler.reducedPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedPull

#check @TopComb.CircleEuler.reducedBorelPull

/-- info: 'TopComb.CircleEuler.reducedBorelPull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedBorelPull

#check @TopComb.CircleEuler.reducedFiber_natural

/-- info: 'TopComb.CircleEuler.reducedFiber_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedFiber_natural

#check @TopComb.CircleEuler.reducedChernCup_natural

/-- info: 'TopComb.CircleEuler.reducedChernCup_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedChernCup_natural

#check @TopComb.CircleEuler.reducedBorelPull_comp

/-- info: 'TopComb.CircleEuler.reducedBorelPull_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.reducedBorelPull_comp

/-! ### `TopComb.ClassifyingSpaces.CircleActions.CohomologySpheres` -/

#check @TopComb.CircleEuler.injective_cohomologyOf

/-- info: 'TopComb.CircleEuler.injective_cohomologyOf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.injective_cohomologyOf

#check @TopComb.CircleEuler.baseActionOf

/-- info: 'TopComb.CircleEuler.baseActionOf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseActionOf

#check @TopComb.CircleEuler.baseAction

/-- info: 'TopComb.CircleEuler.baseAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseAction

#check @TopComb.CircleEuler.baseAction_natural

/-- info: 'TopComb.CircleEuler.baseAction_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseAction_natural

#check @TopComb.CircleEuler.baseAction_one

/-- info: 'TopComb.CircleEuler.baseAction_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseAction_one

#check @TopComb.CircleEuler.baseAction_baseChernCup

/-- info: 'TopComb.CircleEuler.baseAction_baseChernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.baseAction_baseChernCup

#check @TopComb.CircleEuler.IsSphere

/-- info: 'TopComb.CircleEuler.IsSphere' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere

#check @TopComb.CircleEuler.injective_basePull

/-- info: 'TopComb.CircleEuler.injective_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.injective_basePull

#check @TopComb.CircleEuler.exists_toFiber_basePull

/-- info: 'TopComb.CircleEuler.exists_toFiber_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exists_toFiber_basePull

#check @TopComb.CircleEuler.injective_reducedFiber

/-- info: 'TopComb.CircleEuler.injective_reducedFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.injective_reducedFiber

#check @TopComb.CircleEuler.exists_reducedChernCup_eq

/-- info: 'TopComb.CircleEuler.exists_reducedChernCup_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.exists_reducedChernCup_eq

#check @TopComb.CircleEuler.injective_chernCup

/-- info: 'TopComb.CircleEuler.injective_chernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.injective_chernCup

#check @TopComb.CircleEuler.bijective_reducedChernCup

/-- info: 'TopComb.CircleEuler.bijective_reducedChernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.bijective_reducedChernCup

#check @TopComb.CircleEuler.IsSphere.nonempty

/-- info: 'TopComb.CircleEuler.IsSphere.nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.nonempty

#check @TopComb.CircleEuler.IsSphere.one_ne_zero

/-- info: 'TopComb.CircleEuler.IsSphere.one_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.one_ne_zero

#check @TopComb.CircleEuler.IsSphere.finiteDimensional

/-- info: 'TopComb.CircleEuler.IsSphere.finiteDimensional' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.finiteDimensional

#check @TopComb.CircleEuler.IsSphere.finrank_reduced

/-- info: 'TopComb.CircleEuler.IsSphere.finrank_reduced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.finrank_reduced

#check @TopComb.CircleEuler.IsSphere.exists_ne_zero

/-- info: 'TopComb.CircleEuler.IsSphere.exists_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.exists_ne_zero

#check @TopComb.CircleEuler.IsSphere.subsingleton_reduced

/-- info: 'TopComb.CircleEuler.IsSphere.subsingleton_reduced' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.subsingleton_reduced

#check @TopComb.CircleEuler.IsSphere.subsingleton_above

/-- info: 'TopComb.CircleEuler.IsSphere.subsingleton_above' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.subsingleton_above

#check @TopComb.CircleEuler.IsSphere.subsingleton_reducedBorel

/-- info: 'TopComb.CircleEuler.IsSphere.subsingleton_reducedBorel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.subsingleton_reducedBorel

#check @TopComb.CircleEuler.IsSphere.surjective_basePull

/-- info: 'TopComb.CircleEuler.IsSphere.surjective_basePull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.surjective_basePull

#check @TopComb.CircleEuler.IsSphere.injective_reducedFiber_top

/-- info: 'TopComb.CircleEuler.IsSphere.injective_reducedFiber_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.injective_reducedFiber_top

#check @TopComb.CircleEuler.IsSphere.injective_chernCup

/-- info: 'TopComb.CircleEuler.IsSphere.injective_chernCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.injective_chernCup

#check @TopComb.CircleEuler.IsSphere.eq_zero_of_pow_mul

/-- info: 'TopComb.CircleEuler.IsSphere.eq_zero_of_pow_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.eq_zero_of_pow_mul

#check @TopComb.CircleEuler.IsSphere.bijective_reducedFiber

/-- info: 'TopComb.CircleEuler.IsSphere.bijective_reducedFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.bijective_reducedFiber

#check @TopComb.CircleEuler.IsSphere.thom

/-- info: 'TopComb.CircleEuler.IsSphere.thom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.thom

#check @TopComb.CircleEuler.IsSphere.reducedFiber_thom

/-- info: 'TopComb.CircleEuler.IsSphere.reducedFiber_thom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.reducedFiber_thom

#check @TopComb.CircleEuler.IsSphere.eq_thom

/-- info: 'TopComb.CircleEuler.IsSphere.eq_thom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.eq_thom

#check @TopComb.CircleEuler.IsSphere.bijective_reducedChernCup_above

/-- info: 'TopComb.CircleEuler.IsSphere.bijective_reducedChernCup_above' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.bijective_reducedChernCup_above

#check @TopComb.CircleEuler.IsSphere.subsingleton_reducedBorel_succ

/-- info: 'TopComb.CircleEuler.IsSphere.subsingleton_reducedBorel_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.subsingleton_reducedBorel_succ

#check @TopComb.CircleEuler.IsSphere.bijective_baseAction

/-- info: 'TopComb.CircleEuler.IsSphere.bijective_baseAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.bijective_baseAction

#check @TopComb.CircleEuler.IsSphere.orientation

/-- info: 'TopComb.CircleEuler.IsSphere.orientation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.orientation

#check @TopComb.CircleEuler.IsSphere.degree

/-- info: 'TopComb.CircleEuler.IsSphere.degree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.degree

#check @TopComb.CircleEuler.IsSphere.degree_spec

/-- info: 'TopComb.CircleEuler.IsSphere.degree_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.degree_spec

#check @TopComb.CircleEuler.IsSphere.thom_natural

/-- info: 'TopComb.CircleEuler.IsSphere.thom_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleEuler.IsSphere.thom_natural

/-! ### `TopComb.ClassifyingSpaces.CircleActions.CharacterClasses` -/

#check @TopComb.JoinBorel.basePull_characterChern_eq_zero

/-- info: 'TopComb.JoinBorel.basePull_characterChern_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.basePull_characterChern_eq_zero

#check @TopComb.JoinBorel.basePull_characterChern_eq_zero_of_orbit

/-- info: 'TopComb.JoinBorel.basePull_characterChern_eq_zero_of_orbit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.basePull_characterChern_eq_zero_of_orbit

#check @TopComb.exists_character_trivial_on

/-- info: 'TopComb.exists_character_trivial_on' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_character_trivial_on

#check @TopComb.characterChern_circle_ne_zero

/-- info: 'TopComb.characterChern_circle_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterChern_circle_ne_zero

#check @TopComb.characterChern_ne_zero

/-- info: 'TopComb.characterChern_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterChern_ne_zero

#check @TopComb.torusCohomologyCommRing

/-- info: 'TopComb.torusCohomologyCommRing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.torusCohomologyCommRing

#check @TopComb.characterDenominators

/-- info: 'TopComb.characterDenominators' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.characterDenominators

#check @TopComb.cohomologyOf_cupProd_mem

/-- info: 'TopComb.cohomologyOf_cupProd_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyOf_cupProd_mem

#check @TopComb.ne_zero_of_mem_characterDenominators

/-- info: 'TopComb.ne_zero_of_mem_characterDenominators' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_zero_of_mem_characterDenominators

/-! ### `TopComb.ClassifyingSpaces.CircleActions.TorusLocalization` -/

#check @TopComb.TorusBorel.BaseRing

/-- info: 'TopComb.TorusBorel.BaseRing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.BaseRing

#check @TopComb.TorusBorel.BorelRing

/-- info: 'TopComb.TorusBorel.BorelRing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.BorelRing

#check @TopComb.TorusBorel.baseMap

/-- info: 'TopComb.TorusBorel.baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.baseMap

#check @TopComb.TorusBorel.commute_baseMap

/-- info: 'TopComb.TorusBorel.commute_baseMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.commute_baseMap

#check @TopComb.TorusBorel.baseAlgebra

/-- info: 'TopComb.TorusBorel.baseAlgebra' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.baseAlgebra

#check @TopComb.TorusBorel.baseAlgebra_smul_def

/-- info: 'TopComb.TorusBorel.baseAlgebra_smul_def' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.baseAlgebra_smul_def

#check @TopComb.TorusBorel.restriction

/-- info: 'TopComb.TorusBorel.restriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.restriction

#check @TopComb.TorusBorel.restriction_of

/-- info: 'TopComb.TorusBorel.restriction_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.restriction_of

#check @TopComb.TorusBorel.restriction_apply

/-- info: 'TopComb.TorusBorel.restriction_apply' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.restriction_apply

#check @TopComb.TorusBorel.IsLocalIso

/-- info: 'TopComb.TorusBorel.IsLocalIso' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.IsLocalIso

#check @TopComb.TorusBorel.IsLocalIso.bijective_map

/-- info: 'TopComb.TorusBorel.IsLocalIso.bijective_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.IsLocalIso.bijective_map

#check @TopComb.TorusBorel.isLocalIso_of_basePull_eq_zero

/-- info: 'TopComb.TorusBorel.isLocalIso_of_basePull_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.isLocalIso_of_basePull_eq_zero

#check @TopComb.TorusBorel.exists_denominator_eq_zero

/-- info: 'TopComb.TorusBorel.exists_denominator_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.exists_denominator_eq_zero

#check @TopComb.TorusBorel.isLocalIso_of_relGCWComplex

/-- info: 'TopComb.TorusBorel.isLocalIso_of_relGCWComplex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.isLocalIso_of_relGCWComplex

#check @TopComb.TorusBorel.relFixedSet

/-- info: 'TopComb.TorusBorel.relFixedSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.relFixedSet

#check @TopComb.TorusBorel.exists_denominator_eq_zero_of_complex

/-- info: 'TopComb.TorusBorel.exists_denominator_eq_zero_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.exists_denominator_eq_zero_of_complex

#check @TopComb.TorusBorel.isLocalIso_of_complex

/-- info: 'TopComb.TorusBorel.isLocalIso_of_complex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.isLocalIso_of_complex

/-! ### `TopComb.ClassifyingSpaces.CircleActions.TorusProducts` -/

#check @TopComb.sndPull

/-- info: 'TopComb.sndPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sndPull

#check @TopComb.fstPull

/-- info: 'TopComb.fstPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fstPull

#check @TopComb.HasTensorCohomology

/-- info: 'TopComb.HasTensorCohomology' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasTensorCohomology

#check @TopComb.cohomologyRingMap_square

/-- info: 'TopComb.cohomologyRingMap_square' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyRingMap_square

#check @TopComb.hasTensorCohomology_of_contractible

/-- info: 'TopComb.hasTensorCohomology_of_contractible' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTensorCohomology_of_contractible

#check @TopComb.HasTensorCohomology.of_homotopyEquiv

/-- info: 'TopComb.HasTensorCohomology.of_homotopyEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasTensorCohomology.of_homotopyEquiv

#check @TopComb.exists_tensorPolynomialEquiv

/-- info: 'TopComb.exists_tensorPolynomialEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tensorPolynomialEquiv

#check @TopComb.transport_tensorPolynomial

/-- info: 'TopComb.transport_tensorPolynomial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transport_tensorPolynomial

#check @TopComb.HasTensorCohomology.circle_prod

/-- info: 'TopComb.HasTensorCohomology.circle_prod' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasTensorCohomology.circle_prod

#check @TopComb.hasTensorCohomology_torus

/-- info: 'TopComb.hasTensorCohomology_torus' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasTensorCohomology_torus

/-! ### `TopComb.ClassifyingSpaces.CircleActions.TorusFixedPoints` -/

#check @TopComb.TorusBorel.trivialHomeomorph

/-- info: 'TopComb.TorusBorel.trivialHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.trivialHomeomorph

#check @TopComb.TorusBorel.trivialProjection

/-- info: 'TopComb.TorusBorel.trivialProjection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.trivialProjection

#check @TopComb.TorusBorel.exists_trivialTensorEquiv

/-- info: 'TopComb.TorusBorel.exists_trivialTensorEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.exists_trivialTensorEquiv

#check @TopComb.TorusBorel.fixedSet_smul

/-- info: 'TopComb.TorusBorel.fixedSet_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.fixedSet_smul

#check @TopComb.TorusBorel.IsLocalIso.exists_localizedTensorEquiv

/-- info: 'TopComb.TorusBorel.IsLocalIso.exists_localizedTensorEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.IsLocalIso.exists_localizedTensorEquiv

#check @TopComb.TorusBorel.exists_section_of_fixedPoint

/-- info: 'TopComb.TorusBorel.exists_section_of_fixedPoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.exists_section_of_fixedPoint

#check @TopComb.TorusBorel.injective_basePull_of_section

/-- info: 'TopComb.TorusBorel.injective_basePull_of_section' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.injective_basePull_of_section

#check @TopComb.TorusBorel.fixedPoint_section_injective

/-- info: 'TopComb.TorusBorel.fixedPoint_section_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusBorel.fixedPoint_section_injective
