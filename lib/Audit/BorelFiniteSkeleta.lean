module

import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeDoubling
import TopComb.ClassifyingSpaces.FiniteSkeleta.CoefficientGysin
import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin
import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicSpecializationRing

/-! Checks for the Gysin sequence of a pair of circle spaces with coefficients in a module, and for
the cohomology ring of the fixed point set of a cyclic group of prime order. -/

#check @TopComb.RelativeDouble.carrier

/-- info: 'TopComb.RelativeDouble.carrier' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.carrier

#check @TopComb.RelativeDouble.Double

/-- info: 'TopComb.RelativeDouble.Double' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.Double

#check @TopComb.RelativeDouble.height_mem

/-- info: 'TopComb.RelativeDouble.height_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.height_mem

#check @TopComb.RelativeDouble.lower

/-- info: 'TopComb.RelativeDouble.lower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.lower

#check @TopComb.RelativeDouble.upper

/-- info: 'TopComb.RelativeDouble.upper' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.upper

#check @TopComb.RelativeDouble.mem_of_mem_lower_of_mem_upper

/-- info: 'TopComb.RelativeDouble.mem_of_mem_lower_of_mem_upper' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.mem_of_mem_lower_of_mem_upper

#check @TopComb.RelativeDouble.isOpen_lower

/-- info: 'TopComb.RelativeDouble.isOpen_lower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.isOpen_lower

#check @TopComb.RelativeDouble.isOpen_upper

/-- info: 'TopComb.RelativeDouble.isOpen_upper' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.isOpen_upper

#check @TopComb.RelativeDouble.upper_union_lower

/-- info: 'TopComb.RelativeDouble.upper_union_lower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.upper_union_lower

#check @TopComb.RelativeDouble.fold

/-- info: 'TopComb.RelativeDouble.fold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fold

#check @TopComb.RelativeDouble.bottom

/-- info: 'TopComb.RelativeDouble.bottom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bottom

#check @TopComb.RelativeDouble.bottomLower

/-- info: 'TopComb.RelativeDouble.bottomLower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bottomLower

#check @TopComb.RelativeDouble.topUpper

/-- info: 'TopComb.RelativeDouble.topUpper' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.topUpper

#check @TopComb.RelativeDouble.lowerContraction

/-- info: 'TopComb.RelativeDouble.lowerContraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.lowerContraction

#check @TopComb.RelativeDouble.upperContraction

/-- info: 'TopComb.RelativeDouble.upperContraction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.upperContraction

#check @TopComb.RelativeDouble.lowerEquiv

/-- info: 'TopComb.RelativeDouble.lowerEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.lowerEquiv

#check @TopComb.RelativeDouble.upperEquiv

/-- info: 'TopComb.RelativeDouble.upperEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.upperEquiv

#check @TopComb.RelativeDouble.middle

/-- info: 'TopComb.RelativeDouble.middle' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.middle

#check @TopComb.RelativeDouble.middleEquiv

/-- info: 'TopComb.RelativeDouble.middleEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.middleEquiv

#check @TopComb.RelativeDouble.upperMap

/-- info: 'TopComb.RelativeDouble.upperMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.upperMap

#check @TopComb.RelativeDouble.map

/-- info: 'TopComb.RelativeDouble.map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.map

#check @TopComb.RelativeDouble.map_comp_bottom

/-- info: 'TopComb.RelativeDouble.map_comp_bottom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.map_comp_bottom

#check @TopComb.RelativeDouble.fold_comp_map

/-- info: 'TopComb.RelativeDouble.fold_comp_map' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fold_comp_map

#check @TopComb.RelativeDouble.pair

/-- info: 'TopComb.RelativeDouble.pair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.pair

#check @TopComb.RelativeDouble.doublePair

/-- info: 'TopComb.RelativeDouble.doublePair' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.doublePair

#check @TopComb.RelativeDouble.excise

/-- info: 'TopComb.RelativeDouble.excise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.excise

#check @TopComb.RelativeDouble.bijective_rel_excise

/-- info: 'TopComb.RelativeDouble.bijective_rel_excise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bijective_rel_excise

#check @TopComb.RelativeDouble.fst_upperMap

/-- info: 'TopComb.RelativeDouble.fst_upperMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fst_upperMap

#check @TopComb.RelativeDouble.snd_upperMap

/-- info: 'TopComb.RelativeDouble.snd_upperMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.snd_upperMap

#check @TopComb.RelativeDouble.fst_excise

/-- info: 'TopComb.RelativeDouble.fst_excise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fst_excise

#check @TopComb.RelativeDouble.bijective_rel_upperMap

/-- info: 'TopComb.RelativeDouble.bijective_rel_upperMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bijective_rel_upperMap

#check @TopComb.RelativeDouble.excisionEquiv

/-- info: 'TopComb.RelativeDouble.excisionEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.excisionEquiv

#check @TopComb.RelativeDouble.rel_excise_excisionEquiv

/-- info: 'TopComb.RelativeDouble.rel_excise_excisionEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.rel_excise_excisionEquiv

#check @TopComb.RelativeDouble.toBottom

/-- info: 'TopComb.RelativeDouble.toBottom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toBottom

#check @TopComb.RelativeDouble.ofFold

/-- info: 'TopComb.RelativeDouble.ofFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.ofFold

#check @TopComb.RelativeDouble.toDouble

/-- info: 'TopComb.RelativeDouble.toDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDouble

#check @TopComb.RelativeDouble.pull_pull

/-- info: 'TopComb.RelativeDouble.pull_pull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.pull_pull

#check @TopComb.RelativeDouble.toBottom_ofFold

/-- info: 'TopComb.RelativeDouble.toBottom_ofFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toBottom_ofFold

#check @TopComb.RelativeDouble.restrict_lower_eq_zero_iff

/-- info: 'TopComb.RelativeDouble.restrict_lower_eq_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.restrict_lower_eq_zero_iff

#check @TopComb.RelativeDouble.surjective_restrict_lower

/-- info: 'TopComb.RelativeDouble.surjective_restrict_lower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.surjective_restrict_lower

#check @TopComb.RelativeDouble.injective_toDouble

/-- info: 'TopComb.RelativeDouble.injective_toDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.injective_toDouble

#check @TopComb.RelativeDouble.exact_toDouble

/-- info: 'TopComb.RelativeDouble.exact_toDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.exact_toDouble

#check @TopComb.RelativeDouble.toBottom_toDouble

/-- info: 'TopComb.RelativeDouble.toBottom_toDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toBottom_toDouble

#check @TopComb.RelativeDouble.toDouble_eq

/-- info: 'TopComb.RelativeDouble.toDouble_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDouble_eq

#check @TopComb.RelativeDouble.rel_rel

/-- info: 'TopComb.RelativeDouble.rel_rel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.rel_rel

#check @TopComb.RelativeDouble.pairMap

/-- info: 'TopComb.RelativeDouble.pairMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.pairMap

#check @TopComb.RelativeDouble.toDouble_rel

/-- info: 'TopComb.RelativeDouble.toDouble_rel' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDouble_rel

#check @TopComb.RelativeDouble.toDouble_cup

/-- info: 'TopComb.RelativeDouble.toDouble_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.toDouble_cup

#check @TopComb.RelativeDouble.exists_preimage_of_split

/-- info: 'TopComb.RelativeDouble.exists_preimage_of_split' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.exists_preimage_of_split

#check @TopComb.cupRight_two_eq

/-- info: 'TopComb.cupRight_two_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cupRight_two_eq

#check @TopComb.CircleNumeration.moduleProj

/-- info: 'TopComb.CircleNumeration.moduleProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleProj

#check @TopComb.CircleNumeration.chern

/-- info: 'TopComb.CircleNumeration.chern' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.chern

#check @TopComb.CircleNumeration.bijective_thomMap_lineThom_module

/-- info: 'TopComb.CircleNumeration.bijective_thomMap_lineThom_module' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.bijective_thomMap_lineThom_module

#check @TopComb.CircleNumeration.moduleGysin

/-- info: 'TopComb.CircleNumeration.moduleGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleGysin

#check @TopComb.CircleNumeration.moduleGysin_homotopyPullback

/-- info: 'TopComb.CircleNumeration.moduleGysin_homotopyPullback' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleGysin_homotopyPullback

#check @TopComb.CircleNumeration.moduleProj_eq

/-- info: 'TopComb.CircleNumeration.moduleProj_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleProj_eq

#check @TopComb.CircleNumeration.exact_cup_moduleProj

/-- info: 'TopComb.CircleNumeration.exact_cup_moduleProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_cup_moduleProj

#check @TopComb.CircleNumeration.exact_moduleProj_moduleGysin

/-- info: 'TopComb.CircleNumeration.exact_moduleProj_moduleGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_moduleProj_moduleGysin

#check @TopComb.CircleNumeration.exact_moduleGysin_cup

/-- info: 'TopComb.CircleNumeration.exact_moduleGysin_cup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_moduleGysin_cup

#check @TopComb.CircleNumeration.injective_moduleProj

/-- info: 'TopComb.CircleNumeration.injective_moduleProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.injective_moduleProj

#check @TopComb.CircleNumeration.moduleGysin_natural

/-- info: 'TopComb.CircleNumeration.moduleGysin_natural' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleGysin_natural

#check @TopComb.RelativeDouble.doubleAction

/-- info: 'TopComb.RelativeDouble.doubleAction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.doubleAction

#check @TopComb.RelativeDouble.continuousSMul_double

/-- info: 'TopComb.RelativeDouble.continuousSMul_double' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.continuousSMul_double

#check @TopComb.RelativeDouble.fold_smul

/-- info: 'TopComb.RelativeDouble.fold_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fold_smul

#check @TopComb.RelativeDouble.bottom_smul

/-- info: 'TopComb.RelativeDouble.bottom_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.bottom_smul

#check @TopComb.RelativeDouble.orbitSet

/-- info: 'TopComb.RelativeDouble.orbitSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.orbitSet

#check @TopComb.RelativeDouble.mk_mem_orbitSet

/-- info: 'TopComb.RelativeDouble.mk_mem_orbitSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.mk_mem_orbitSet

#check @TopComb.RelativeDouble.mapsTo_orbitSet

/-- info: 'TopComb.RelativeDouble.mapsTo_orbitSet' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.mapsTo_orbitSet

#check @TopComb.RelativeDouble.orbitDouble

/-- info: 'TopComb.RelativeDouble.orbitDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.orbitDouble

#check @TopComb.RelativeDouble.orbitDouble_eq_iff

/-- info: 'TopComb.RelativeDouble.orbitDouble_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.orbitDouble_eq_iff

#check @TopComb.RelativeDouble.surjective_orbitDouble

/-- info: 'TopComb.RelativeDouble.surjective_orbitDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.surjective_orbitDouble

#check @TopComb.RelativeDouble.isOpenMap_orbitDouble

/-- info: 'TopComb.RelativeDouble.isOpenMap_orbitDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.isOpenMap_orbitDouble

#check @TopComb.RelativeDouble.orbitHomeomorph

/-- info: 'TopComb.RelativeDouble.orbitHomeomorph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.orbitHomeomorph

#check @TopComb.RelativeDouble.relCup

/-- info: 'TopComb.RelativeDouble.relCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.relCup

#check @TopComb.CircleNumeration.orbitToDouble

/-- info: 'TopComb.CircleNumeration.orbitToDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble

#check @TopComb.CircleNumeration.orbitToBottom

/-- info: 'TopComb.CircleNumeration.orbitToBottom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom

#check @TopComb.CircleNumeration.orbitOfFold

/-- info: 'TopComb.CircleNumeration.orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitOfFold

#check @TopComb.CircleNumeration.injective_orbitToDouble

/-- info: 'TopComb.CircleNumeration.injective_orbitToDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.injective_orbitToDouble

#check @TopComb.CircleNumeration.orbitToBottom_homotopyPullback

/-- info: 'TopComb.CircleNumeration.orbitToBottom_homotopyPullback' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_homotopyPullback

#check @TopComb.CircleNumeration.exact_orbitToDouble

/-- info: 'TopComb.CircleNumeration.exact_orbitToDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_orbitToDouble

#check @TopComb.CircleNumeration.orbitToBottom_orbitOfFold

/-- info: 'TopComb.CircleNumeration.orbitToBottom_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_orbitOfFold

#check @TopComb.CircleNumeration.doubleMap

/-- info: 'TopComb.CircleNumeration.doubleMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleMap

#check @TopComb.CircleNumeration.doubleMap_smul

/-- info: 'TopComb.CircleNumeration.doubleMap_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleMap_smul

#check @TopComb.CircleNumeration.orbitOfFold_chern

/-- info: 'TopComb.CircleNumeration.orbitOfFold_chern' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitOfFold_chern

#check @TopComb.CircleNumeration.orbitToDouble_relCup

/-- info: 'TopComb.CircleNumeration.orbitToDouble_relCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble_relCup

#check @TopComb.CircleNumeration.relProj

/-- info: 'TopComb.CircleNumeration.relProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.relProj

#check @TopComb.CircleNumeration.moduleProj_orbitToDouble

/-- info: 'TopComb.CircleNumeration.moduleProj_orbitToDouble' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleProj_orbitToDouble

#check @TopComb.CircleNumeration.toBottom_moduleProj

/-- info: 'TopComb.CircleNumeration.toBottom_moduleProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.toBottom_moduleProj

#check @TopComb.CircleNumeration.moduleProj_orbitOfFold

/-- info: 'TopComb.CircleNumeration.moduleProj_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.moduleProj_orbitOfFold

#check @TopComb.CircleNumeration.orbitToBottom_cupRight

/-- info: 'TopComb.CircleNumeration.orbitToBottom_cupRight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_cupRight

#check @TopComb.CircleNumeration.cupRight_orbitOfFold

/-- info: 'TopComb.CircleNumeration.cupRight_orbitOfFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.cupRight_orbitOfFold

#check @TopComb.CircleNumeration.doubleNumeration

/-- info: 'TopComb.CircleNumeration.doubleNumeration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleNumeration

#check @TopComb.CircleNumeration.doubleGysin

/-- info: 'TopComb.CircleNumeration.doubleGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleGysin

#check @TopComb.CircleNumeration.orbitToBottom_doubleGysin

/-- info: 'TopComb.CircleNumeration.orbitToBottom_doubleGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToBottom_doubleGysin

#check @TopComb.CircleNumeration.doubleGysin_ofFold

/-- info: 'TopComb.CircleNumeration.doubleGysin_ofFold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleGysin_ofFold

#check @TopComb.CircleNumeration.doubleGysin_mem

/-- info: 'TopComb.CircleNumeration.doubleGysin_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.doubleGysin_mem

#check @TopComb.CircleNumeration.relativeGysin

/-- info: 'TopComb.CircleNumeration.relativeGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.relativeGysin

#check @TopComb.CircleNumeration.orbitToDouble_relativeGysin

/-- info: 'TopComb.CircleNumeration.orbitToDouble_relativeGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.orbitToDouble_relativeGysin

#check @TopComb.CircleNumeration.exact_relCup_relProj

/-- info: 'TopComb.CircleNumeration.exact_relCup_relProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_relCup_relProj

#check @TopComb.CircleNumeration.exact_relProj_relativeGysin

/-- info: 'TopComb.CircleNumeration.exact_relProj_relativeGysin' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_relProj_relativeGysin

#check @TopComb.CircleNumeration.exact_relativeGysin_relCup

/-- info: 'TopComb.CircleNumeration.exact_relativeGysin_relCup' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.exact_relativeGysin_relCup

#check @TopComb.CircleNumeration.injective_relProj

/-- info: 'TopComb.CircleNumeration.injective_relProj' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleNumeration.injective_relProj

/-! The homomorphism onto the cohomology ring of the fixed point set, `G = ℤ/p`. -/

#check @TopComb.CyclicSpecialization.baseMap

/-- info: 'TopComb.CyclicSpecialization.baseMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.baseMap

#check @TopComb.CyclicSpecialization.toFiber

/-- info: 'TopComb.CyclicSpecialization.toFiber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.toFiber

#check @TopComb.CyclicSpecialization.fiberMap

/-- info: 'TopComb.CyclicSpecialization.fiberMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fiberMap

#check @TopComb.CyclicSpecialization.linearMap_ext

/-- info: 'TopComb.CyclicSpecialization.linearMap_ext' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.linearMap_ext

#check @TopComb.CyclicSpecialization.evaluation

/-- info: 'TopComb.CyclicSpecialization.evaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.evaluation

#check @TopComb.CyclicSpecialization.evaluation_mul_of

/-- info: 'TopComb.CyclicSpecialization.evaluation_mul_of' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.evaluation_mul_of

#check @TopComb.CyclicSpecialization.sign_smul_eta

/-- info: 'TopComb.CyclicSpecialization.sign_smul_eta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.sign_smul_eta

#check @TopComb.CyclicSpecialization.evaluation_mul

/-- info: 'TopComb.CyclicSpecialization.evaluation_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.evaluation_mul

#check @TopComb.CyclicSpecialization.evaluation_one

/-- info: 'TopComb.CyclicSpecialization.evaluation_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.evaluation_one

#check @TopComb.CyclicSpecialization.trivialEvaluation

/-- info: 'TopComb.CyclicSpecialization.trivialEvaluation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.trivialEvaluation

#check @TopComb.CyclicSpecialization.smul_fixed

/-- info: 'TopComb.CyclicSpecialization.smul_fixed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.smul_fixed

#check @TopComb.CyclicSpecialization.restriction

/-- info: 'TopComb.CyclicSpecialization.restriction' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.restriction

#check @TopComb.CyclicSpecialization.fixedSpecialization

/-- info: 'TopComb.CyclicSpecialization.fixedSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fixedSpecialization

#check @TopComb.CyclicSpecialization.fixedSpecialization_eq

/-- info: 'TopComb.CyclicSpecialization.fixedSpecialization_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fixedSpecialization_eq

#check @TopComb.CyclicSpecialization.fixedSpecialization_baseMap

/-- info: 'TopComb.CyclicSpecialization.fixedSpecialization_baseMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fixedSpecialization_baseMap

#check @TopComb.CyclicSpecialization.etaIdeal

/-- info: 'TopComb.CyclicSpecialization.etaIdeal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.etaIdeal

#check @TopComb.CyclicSpecialization.etaIdeal_le_ker

/-- info: 'TopComb.CyclicSpecialization.etaIdeal_le_ker' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.etaIdeal_le_ker

#check @TopComb.CyclicSpecialization.mem_etaIdeal_of_mem_balancing

/-- info: 'TopComb.CyclicSpecialization.mem_etaIdeal_of_mem_balancing' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.mem_etaIdeal_of_mem_balancing

#check @TopComb.CyclicSpecialization.surjective_fixedSpecialization

/-- info: 'TopComb.CyclicSpecialization.surjective_fixedSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.surjective_fixedSpecialization

#check @TopComb.CyclicSpecialization.ker_fixedSpecialization

/-- info: 'TopComb.CyclicSpecialization.ker_fixedSpecialization' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.ker_fixedSpecialization

#check @TopComb.CyclicSpecialization.mem_etaIdeal_iff

/-- info: 'TopComb.CyclicSpecialization.mem_etaIdeal_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.mem_etaIdeal_iff

#check @TopComb.CyclicSpecialization.fixedRingEquiv

/-- info: 'TopComb.CyclicSpecialization.fixedRingEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fixedRingEquiv

#check @TopComb.CyclicSpecialization.fixedRingEquiv_mk

/-- info: 'TopComb.CyclicSpecialization.fixedRingEquiv_mk' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fixedRingEquiv_mk

#check @TopComb.CyclicSpecialization.fixedSpecialization_parity

/-- info: 'TopComb.CyclicSpecialization.fixedSpecialization_parity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicSpecialization.fixedSpecialization_parity
