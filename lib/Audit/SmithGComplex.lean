module

import TopComb.Smith.GComplex
import TopComb.Smith.Chains
import TopComb.Smith.Realization

/-!
# Axiom audit for simplicial `G`-complexes and their chains

Regular actions and Proposition III.1.1 of Bredon's *Introduction to Compact Transformation
Groups* (`Smith/GComplex.lean`), relative and equivariant ordered chains (`Smith/Chains.lean`),
realizations of orbit and fixed complexes (`Smith/Realization.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.ConditionA
#check @TopComb.Smith.ConditionB
#check @TopComb.Smith.IsRegularAction
#check @TopComb.Smith.fixedComplex
#check @TopComb.Smith.preQuotient
#check @TopComb.Smith.relChainComplex
#check @TopComb.Smith.relChainComplexMap
#check @TopComb.Smith.chainRep
#check @TopComb.Smith.quotientChainComplexMap
#check @TopComb.Smith.fixedChainComplexMap
#check @TopComb.Smith.IsOrbitOrder
#check @TopComb.Smith.relChainComplexBotIso
#check @TopComb.Smith.realizationQuotientHomeomorph

/--
info: 'TopComb.Smith.conditionA_iff_conditionA'' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.conditionA_iff_conditionA'

/--
info: 'TopComb.Smith.ConditionB.conditionA'' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ConditionB.conditionA'

/--
info: 'TopComb.Smith.IsRegularAction.conditionA' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsRegularAction.conditionA

/--
info: 'TopComb.Smith.conditionB_iff_image' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.conditionB_iff_image

/--
info: 'TopComb.Smith.ConditionB.exists_smul_eq_of_image_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ConditionB.exists_smul_eq_of_image_eq

/--
info: 'TopComb.Smith.conditionA'_barycentricSubdivision' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.conditionA'_barycentricSubdivision

/--
info: 'TopComb.Smith.conditionA_barycentricSubdivision' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.conditionA_barycentricSubdivision

/--
info: 'TopComb.Smith.conditionB_barycentricSubdivision' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.conditionB_barycentricSubdivision

/--
info: 'TopComb.Smith.isRegularAction_barycentricSubdivision' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isRegularAction_barycentricSubdivision

/--
info: 'TopComb.Smith.isRegularAction_sd_sd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isRegularAction_sd_sd

/--
info: 'TopComb.Smith.image_mem_preQuotient_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_mem_preQuotient_iff

/--
info: 'TopComb.Smith.RelChain.boundary_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_boundary

/--
info: 'TopComb.Smith.RelChain.boundary_comp_map' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_comp_map

/--
info: 'TopComb.Smith.RelChain.map_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.map_comp

/--
info: 'TopComb.Smith.RelChain.map_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.map_id

/--
info: 'TopComb.Smith.strictMonoOn_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.strictMonoOn_smul

/--
info: 'TopComb.Smith.strictMonoOn_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.strictMonoOn_mk

/--
info: 'TopComb.Smith.isOrbitOrder_orbitLinearOrder' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isOrbitOrder_orbitLinearOrder

/--
info: 'TopComb.Smith.chainRep_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainRep_single

/--
info: 'TopComb.Smith.boundary_comp_chainRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_comp_chainRep

/--
info: 'TopComb.Smith.quotientChainMap_single' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainMap_single

/--
info: 'TopComb.Smith.quotientChainMap_comp_chainRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainMap_comp_chainRep

/--
info: 'TopComb.Smith.fixedChainMap_single' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedChainMap_single
/--
info: 'TopComb.Smith.quotientChainMap_single_of_regular' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainMap_single_of_regular

/--
info: 'TopComb.Smith.StandardSimplex.map_surjective_of_injOn' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.StandardSimplex.map_surjective_of_injOn

/--
info: 'TopComb.Smith.realizationOrbitMap_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.realizationOrbitMap_surjective

/--
info: 'TopComb.Smith.isQuotientMap_realizationOrbitMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isQuotientMap_realizationOrbitMap

/--
info: 'TopComb.Smith.realizationOrbitMap_eq_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.realizationOrbitMap_eq_iff

/--
info: 'TopComb.Smith.realizationQuotientMap_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.realizationQuotientMap_bijective

/--
info: 'TopComb.Smith.fixedRealizationMap_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedRealizationMap_injective

/--
info: 'TopComb.Smith.range_fixedRealizationMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.range_fixedRealizationMap

/--
info: 'TopComb.Smith.RelChain.incl_comp_boundary_bot' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.incl_comp_boundary_bot

/--
info: 'TopComb.Smith.relChainComplex_d_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplex_d_eq

/--
info: 'TopComb.Smith.ConditionB.of_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ConditionB.of_map

/--
info: 'TopComb.Smith.IsRegularAction.subgroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.IsRegularAction.subgroup
