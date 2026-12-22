module

import TopComb.TransformationGroups.NumerableCharts
import TopComb.TransformationGroups.ReductionHomotopy
import TopComb.TransformationGroups.ReductionHomotopyEquivalence
import TopComb.TransformationGroups.ReductionHomotopyCosets
import TopComb.TransformationGroups.ReductionHomotopyProduct

/-! # Axiom audit of the library: homotopies of reductions of the structure group

Prints the results of the modules on numerable principal bundles over paracompact bases and on
homotopies of reductions (Bredon, *Introduction to Compact Transformation Groups*, Section V.3:
the remark after Theorem V.3.1 and Theorem V.3.3) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ReductionHomotopy.lean`. -/

#check TopComb.Dold.exists_partition_of_paracompact
/-- info: 'TopComb.Dold.exists_partition_of_paracompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.exists_partition_of_paracompact

#check TopComb.Dold.exists_rankCoordinate
/-- info: 'TopComb.Dold.exists_rankCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.exists_rankCoordinate

#check TopComb.Dold.isNumerablePrincipal_of_partition
/-- info: 'TopComb.Dold.isNumerablePrincipal_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.isNumerablePrincipal_of_partition

#check TopComb.Dold.isNumerablePrincipal_of_paracompact
/-- info: 'TopComb.Dold.isNumerablePrincipal_of_paracompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.isNumerablePrincipal_of_paracompact

#check TopComb.Dold.exists_equivariantLift_of_paracompact
/-- info: 'TopComb.Dold.exists_equivariantLift_of_paracompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.exists_equivariantLift_of_paracompact

#check TopComb.Dold.balancedSwap
/-- info: 'TopComb.Dold.balancedSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.balancedSwap

#check TopComb.Dold.balancedSwap_mk
/-- info: 'TopComb.Dold.balancedSwap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.balancedSwap_mk

#check TopComb.Dold.balancedSwap_symm_mk
/-- info: 'TopComb.Dold.balancedSwap_symm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.balancedSwap_symm_mk

#check TopComb.Dold.projection_balancedSwap
/-- info: 'TopComb.Dold.projection_balancedSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.projection_balancedSwap

#check TopComb.Dold.exists_fiberHomotopyEquiv_of_contractible
/-- info: 'TopComb.Dold.exists_fiberHomotopyEquiv_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.exists_fiberHomotopyEquiv_of_contractible

#check TopComb.Dold.exists_section_of_contractible
/-- info: 'TopComb.Dold.exists_section_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.exists_section_of_contractible

#check TopComb.Dold.exists_sectionHomotopy_of_contractible
/-- info: 'TopComb.Dold.exists_sectionHomotopy_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dold.exists_sectionHomotopy_of_contractible

#check TopComb.raiseHomotopy
/-- info: 'TopComb.raiseHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.raiseHomotopy

#check TopComb.raiseHomotopy_apply
/-- info: 'TopComb.raiseHomotopy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.raiseHomotopy_apply

#check TopComb.exists_equivariantHomotopy_of_sectionHomotopy
/-- info: 'TopComb.exists_equivariantHomotopy_of_sectionHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopy_of_sectionHomotopy

#check TopComb.exists_reduction_of_contractible
/-- info: 'TopComb.exists_reduction_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_reduction_of_contractible

#check TopComb.exists_homotopy_areEquivalentReductions
/-- info: 'TopComb.exists_homotopy_areEquivalentReductions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_areEquivalentReductions

#check TopComb.twoSidedAction
/-- info: 'TopComb.twoSidedAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoSidedAction

#check TopComb.twoSidedActionSubgroup
/-- info: 'TopComb.twoSidedActionSubgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoSidedActionSubgroup

#check TopComb.continuousSMul_twoSidedAction
/-- info: 'TopComb.continuousSMul_twoSidedAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_twoSidedAction

#check TopComb.continuousSMul_twoSidedActionSubgroup
/-- info: 'TopComb.continuousSMul_twoSidedActionSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_twoSidedActionSubgroup

#check TopComb.familyHomotopyFun
/-- info: 'TopComb.familyHomotopyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyHomotopyFun

#check TopComb.mk_family_eq_of_smul
/-- info: 'TopComb.mk_family_eq_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_family_eq_of_smul

#check TopComb.familyHomotopyFun_mk
/-- info: 'TopComb.familyHomotopyFun_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyHomotopyFun_mk

#check TopComb.continuous_familyHomotopyFun
/-- info: 'TopComb.continuous_familyHomotopyFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_familyHomotopyFun

#check TopComb.familyHomotopy
/-- info: 'TopComb.familyHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyHomotopy

#check TopComb.familyHomotopy_mk
/-- info: 'TopComb.familyHomotopy_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyHomotopy_mk

#check TopComb.balancedProj_familyHomotopy
/-- info: 'TopComb.balancedProj_familyHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_familyHomotopy

#check TopComb.familyHomotopyAt
/-- info: 'TopComb.familyHomotopyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyHomotopyAt

#check TopComb.familyHomotopyAt_apply
/-- info: 'TopComb.familyHomotopyAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyHomotopyAt_apply

#check TopComb.familyOfMap_familyHomotopyAt
/-- info: 'TopComb.familyOfMap_familyHomotopyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyOfMap_familyHomotopyAt

#check TopComb.isGroupEquivalence_familyHomotopyAt
/-- info: 'TopComb.isGroupEquivalence_familyHomotopyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGroupEquivalence_familyHomotopyAt

#check TopComb.exists_equivariantHomotopy_mem_subgroup
/-- info: 'TopComb.exists_equivariantHomotopy_mem_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopy_mem_subgroup

#check TopComb.exists_homotopy_isGroupEquivalence
/-- info: 'TopComb.exists_homotopy_isGroupEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_isGroupEquivalence

#check TopComb.hasEquivariantCharts_cosetInv
/-- info: 'TopComb.hasEquivariantCharts_cosetInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEquivariantCharts_cosetInv

#check TopComb.contractibleSpace_of_homotopyEquiv
/-- info: 'TopComb.contractibleSpace_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_of_homotopyEquiv

#check TopComb.lowerHomotopy
/-- info: 'TopComb.lowerHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerHomotopy

#check TopComb.lowerHomotopy_apply
/-- info: 'TopComb.lowerHomotopy_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerHomotopy_apply

#check TopComb.exists_homeomorph_bottom_prod
/-- info: 'TopComb.exists_homeomorph_bottom_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_bottom_prod
