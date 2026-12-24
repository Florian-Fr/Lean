module

import TopComb.CompactLie.StructureAlgebra
import TopComb.CompactLie.StructureSubgroup
import TopComb.CompactLie.StructureCharacter
import TopComb.CompactLie.StructureProduct
import TopComb.CompactLie.StructureFactors
import TopComb.CompactLie.StructureOpen
import TopComb.CompactLie.StructureSimple
import TopComb.CompactLie.StructureTheorem

/-! # Axiom audit of the library: the structure of compact connected Lie groups

Prints the statements of `TopComb/CompactLie/Structure*.lean`, leading to Theorem 0.6.9 of
Bredon's *Introduction to Compact Transformation Groups* (p. 30), and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CompactLieStructure.lean`. -/

#check TopComb.CompactLieStructure.simpleIdeals
/-- info: 'TopComb.CompactLieStructure.simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleIdeals

#check TopComb.CompactLieStructure.lie_self_eq
/-- info: 'TopComb.CompactLieStructure.lie_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lie_self_eq

#check TopComb.CompactLieStructure.inf_eq_bot_of_ne
/-- info: 'TopComb.CompactLieStructure.inf_eq_bot_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.inf_eq_bot_of_ne

#check TopComb.CompactLieStructure.lie_eq_zero_of_ne
/-- info: 'TopComb.CompactLieStructure.lie_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lie_eq_zero_of_ne

#check TopComb.CompactLieStructure.IsAnisotropic
/-- info: 'TopComb.CompactLieStructure.IsAnisotropic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.IsAnisotropic

#check TopComb.CompactLieStructure.disjoint_orthogonal
/-- info: 'TopComb.CompactLieStructure.disjoint_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.disjoint_orthogonal

#check TopComb.CompactLieStructure.isCompl_orthogonal
/-- info: 'TopComb.CompactLieStructure.isCompl_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isCompl_orthogonal

#check TopComb.CompactLieStructure.sSup_atoms_le_eq
/-- info: 'TopComb.CompactLieStructure.sSup_atoms_le_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.sSup_atoms_le_eq

#check TopComb.CompactLieStructure.le_center_of_isLieAbelian
/-- info: 'TopComb.CompactLieStructure.le_center_of_isLieAbelian' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.le_center_of_isLieAbelian

#check TopComb.CompactLieStructure.center_sup_sSup_simpleIdeals
/-- info: 'TopComb.CompactLieStructure.center_sup_sSup_simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.center_sup_sSup_simpleIdeals

#check TopComb.CompactLieStructure.simpleIdeal_le_orthogonal_center
/-- info: 'TopComb.CompactLieStructure.simpleIdeal_le_orthogonal_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleIdeal_le_orthogonal_center

#check TopComb.CompactLieStructure.simpleIdeal_le_orthogonal
/-- info: 'TopComb.CompactLieStructure.simpleIdeal_le_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleIdeal_le_orthogonal

#check TopComb.CompactLieStructure.center_le_orthogonal
/-- info: 'TopComb.CompactLieStructure.center_le_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.center_le_orthogonal

#check TopComb.CompactLieStructure.disjoint_simpleIdeal_sup
/-- info: 'TopComb.CompactLieStructure.disjoint_simpleIdeal_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.disjoint_simpleIdeal_sup

#check TopComb.CompactLieStructure.disjoint_center_sSup_simpleIdeals
/-- info: 'TopComb.CompactLieStructure.disjoint_center_sSup_simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.disjoint_center_sSup_simpleIdeals

#check TopComb.CompactLieStructure.sSupIndep_simpleIdeals
/-- info: 'TopComb.CompactLieStructure.sSupIndep_simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.sSupIndep_simpleIdeals

#check TopComb.CompactLieStructure.finite_simpleIdeals
/-- info: 'TopComb.CompactLieStructure.finite_simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.finite_simpleIdeals

#check TopComb.CompactLieStructure.mem_center_of_forall_simpleIdeals
/-- info: 'TopComb.CompactLieStructure.mem_center_of_forall_simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_center_of_forall_simpleIdeals

#check TopComb.CompactLieStructure.mem_center_sup_iff
/-- info: 'TopComb.CompactLieStructure.mem_center_sup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_center_sup_iff

#check TopComb.CompactLieStructure.eq_zero_of_forall_lie_eq_zero
/-- info: 'TopComb.CompactLieStructure.eq_zero_of_forall_lie_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.eq_zero_of_forall_lie_eq_zero

#check TopComb.CompactLieStructure.identityComponent
/-- info: 'TopComb.CompactLieStructure.identityComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.identityComponent

#check TopComb.CompactLieStructure.coe_identityComponent
/-- info: 'TopComb.CompactLieStructure.coe_identityComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.coe_identityComponent

#check TopComb.CompactLieStructure.identityComponent_le
/-- info: 'TopComb.CompactLieStructure.identityComponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.identityComponent_le

#check TopComb.CompactLieStructure.isConnected_identityComponent
/-- info: 'TopComb.CompactLieStructure.isConnected_identityComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isConnected_identityComponent

#check TopComb.CompactLieStructure.isClosed_identityComponent
/-- info: 'TopComb.CompactLieStructure.isClosed_identityComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isClosed_identityComponent

#check TopComb.CompactLieStructure.subset_identityComponent
/-- info: 'TopComb.CompactLieStructure.subset_identityComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.subset_identityComponent

#check TopComb.CompactLieStructure.identityComponent_normal
/-- info: 'TopComb.CompactLieStructure.identityComponent_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.identityComponent_normal

#check TopComb.CompactLieStructure.finiteDimensional_lieAlgebra
/-- info: 'TopComb.CompactLieStructure.finiteDimensional_lieAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.finiteDimensional_lieAlgebra

#check TopComb.CompactLieStructure.continuous_lieExp_smul
/-- info: 'TopComb.CompactLieStructure.continuous_lieExp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.continuous_lieExp_smul

#check TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_identityComponent
/-- info: 'TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_identityComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_identityComponent

#check TopComb.CompactLieStructure.Ad_mem_of_mem
/-- info: 'TopComb.CompactLieStructure.Ad_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.Ad_mem_of_mem

#check TopComb.CompactLieStructure.adFix
/-- info: 'TopComb.CompactLieStructure.adFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.adFix

#check TopComb.CompactLieStructure.mem_adFix
/-- info: 'TopComb.CompactLieStructure.mem_adFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_adFix

#check TopComb.CompactLieStructure.isClosed_adFix
/-- info: 'TopComb.CompactLieStructure.isClosed_adFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isClosed_adFix

#check TopComb.CompactLieStructure.mem_lieSubalgebraOfSubgroup_adFix
/-- info: 'TopComb.CompactLieStructure.mem_lieSubalgebraOfSubgroup_adFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_lieSubalgebraOfSubgroup_adFix

#check TopComb.CompactLieStructure.adFix_normal
/-- info: 'TopComb.CompactLieStructure.adFix_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.adFix_normal

#check TopComb.CompactLieStructure.Ad_sub_mem_of_commutator_le
/-- info: 'TopComb.CompactLieStructure.Ad_sub_mem_of_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.Ad_sub_mem_of_commutator_le

#check TopComb.CompactLieStructure.lie_mem_of_commutator_le
/-- info: 'TopComb.CompactLieStructure.lie_mem_of_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lie_mem_of_commutator_le

#check TopComb.CompactLieStructure.Ad_apply_eq_self_of_mem_center
/-- info: 'TopComb.CompactLieStructure.Ad_apply_eq_self_of_mem_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.Ad_apply_eq_self_of_mem_center

#check TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_center
/-- info: 'TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_center

#check TopComb.CompactLieStructure.exp_mulVec_of_mulVec_eq
/-- info: 'TopComb.CompactLieStructure.exp_mulVec_of_mulVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exp_mulVec_of_mulVec_eq

#check TopComb.CompactLieStructure.exists_faithful_orthogonal
/-- info: 'TopComb.CompactLieStructure.exists_faithful_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_faithful_orthogonal

#check TopComb.CompactLieStructure.exists_skew_generator
/-- info: 'TopComb.CompactLieStructure.exists_skew_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_skew_generator

#check TopComb.CompactLieStructure.exists_det_character
/-- info: 'TopComb.CompactLieStructure.exists_det_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_det_character

#check TopComb.CompactLieStructure.exists_character_ne_one
/-- info: 'TopComb.CompactLieStructure.exists_character_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_character_ne_one

#check TopComb.CompactLieStructure.eq_zero_of_mem_center_of_mem_closure_commutator
/-- info: 'TopComb.CompactLieStructure.eq_zero_of_mem_center_of_mem_closure_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.eq_zero_of_mem_center_of_mem_closure_commutator

#check TopComb.CompactLieStructure.productHom
/-- info: 'TopComb.CompactLieStructure.productHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productHom

#check TopComb.CompactLieStructure.productHom_apply
/-- info: 'TopComb.CompactLieStructure.productHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productHom_apply

#check TopComb.CompactLieStructure.productHom_apply_eq_noncommProd
/-- info: 'TopComb.CompactLieStructure.productHom_apply_eq_noncommProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productHom_apply_eq_noncommProd

#check TopComb.CompactLieStructure.productHom_fst
/-- info: 'TopComb.CompactLieStructure.productHom_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productHom_fst

#check TopComb.CompactLieStructure.productHom_mulSingle
/-- info: 'TopComb.CompactLieStructure.productHom_mulSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productHom_mulSingle

#check TopComb.CompactLieStructure.continuous_productHom
/-- info: 'TopComb.CompactLieStructure.continuous_productHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.continuous_productHom

#check TopComb.CompactLieStructure.mem_center_of_mem_ker
/-- info: 'TopComb.CompactLieStructure.mem_center_of_mem_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_center_of_mem_ker

#check TopComb.CompactLieStructure.ker_productHom_le_center
/-- info: 'TopComb.CompactLieStructure.ker_productHom_le_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.ker_productHom_le_center

#check TopComb.CompactLieStructure.finite_ker_productHom
/-- info: 'TopComb.CompactLieStructure.finite_ker_productHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.finite_ker_productHom

#check TopComb.CompactLieStructure.productQuotientEquiv
/-- info: 'TopComb.CompactLieStructure.productQuotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productQuotientEquiv

#check TopComb.CompactLieStructure.productQuotientEquiv_mk
/-- info: 'TopComb.CompactLieStructure.productQuotientEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.productQuotientEquiv_mk

#check TopComb.CompactLieStructure.finite_of_lieSubalgebraOfSubgroup_eq_bot
/-- info: 'TopComb.CompactLieStructure.finite_of_lieSubalgebraOfSubgroup_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.finite_of_lieSubalgebraOfSubgroup_eq_bot

#check TopComb.CompactLieStructure.surjective_productHom
/-- info: 'TopComb.CompactLieStructure.surjective_productHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.surjective_productHom

#check TopComb.CompactLieStructure.exists_invariant_form
/-- info: 'TopComb.CompactLieStructure.exists_invariant_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_invariant_form

#check TopComb.CompactLieStructure.lie_mem_closure_commutator
/-- info: 'TopComb.CompactLieStructure.lie_mem_closure_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lie_mem_closure_commutator

#check TopComb.CompactLieStructure.le_lieSubalgebraOfSubgroup_closure_commutator
/-- info: 'TopComb.CompactLieStructure.le_lieSubalgebraOfSubgroup_closure_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.le_lieSubalgebraOfSubgroup_closure_commutator

#check TopComb.CompactLieStructure.simpleFactor
/-- info: 'TopComb.CompactLieStructure.simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleFactor

#check TopComb.CompactLieStructure.isClosed_simpleFactor
/-- info: 'TopComb.CompactLieStructure.isClosed_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isClosed_simpleFactor

#check TopComb.CompactLieStructure.isConnected_simpleFactor
/-- info: 'TopComb.CompactLieStructure.isConnected_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isConnected_simpleFactor

#check TopComb.CompactLieStructure.simpleFactor_normal
/-- info: 'TopComb.CompactLieStructure.simpleFactor_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleFactor_normal

#check TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_simpleFactor
/-- info: 'TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_simpleFactor

#check TopComb.CompactLieStructure.commute_of_mem_simpleFactor
/-- info: 'TopComb.CompactLieStructure.commute_of_mem_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.commute_of_mem_simpleFactor

#check TopComb.CompactLieStructure.finite_simpleFactor_inter_center
/-- info: 'TopComb.CompactLieStructure.finite_simpleFactor_inter_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.finite_simpleFactor_inter_center

#check TopComb.CompactLieStructure.centralTorus
/-- info: 'TopComb.CompactLieStructure.centralTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.centralTorus

#check TopComb.CompactLieStructure.centralTorus_le_center
/-- info: 'TopComb.CompactLieStructure.centralTorus_le_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.centralTorus_le_center

#check TopComb.CompactLieStructure.isClosed_centralTorus
/-- info: 'TopComb.CompactLieStructure.isClosed_centralTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isClosed_centralTorus

#check TopComb.CompactLieStructure.isConnected_centralTorus
/-- info: 'TopComb.CompactLieStructure.isConnected_centralTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isConnected_centralTorus

#check TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_centralTorus
/-- info: 'TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_centralTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_centralTorus

#check TopComb.CompactLieStructure.eq_top_of_le
/-- info: 'TopComb.CompactLieStructure.eq_top_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.eq_top_of_le

#check TopComb.CompactLieStructure.list_prod_ofFn_eq_of_forall_ne
/-- info: 'TopComb.CompactLieStructure.list_prod_ofFn_eq_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.list_prod_ofFn_eq_of_forall_ne

#check TopComb.CompactLieStructure.contMDiff_list_prod_ofFn
/-- info: 'TopComb.CompactLieStructure.contMDiff_list_prod_ofFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.contMDiff_list_prod_ofFn

#check TopComb.CompactLieStructure.eventually_exists_lieExp_eq
/-- info: 'TopComb.CompactLieStructure.eventually_exists_lieExp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.eventually_exists_lieExp_eq

#check TopComb.CompactLieStructure.exists_nhds_lieExp_eq_list_prod
/-- info: 'TopComb.CompactLieStructure.exists_nhds_lieExp_eq_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_nhds_lieExp_eq_list_prod

#check TopComb.CompactLieStructure.IsConnectedSimple
/-- info: 'TopComb.CompactLieStructure.IsConnectedSimple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.IsConnectedSimple

#check TopComb.CompactLieStructure.subsingleton_of_finite_of_isPreconnected
/-- info: 'TopComb.CompactLieStructure.subsingleton_of_finite_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.subsingleton_of_finite_of_isPreconnected

#check TopComb.CompactLieStructure.mem_center_of_forall_Ad_eq
/-- info: 'TopComb.CompactLieStructure.mem_center_of_forall_Ad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_center_of_forall_Ad_eq

#check TopComb.CompactLieStructure.mem_center_of_forall_commute
/-- info: 'TopComb.CompactLieStructure.mem_center_of_forall_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_center_of_forall_commute

#check TopComb.CompactLieStructure.mem_center_of_mem_simpleFactor
/-- info: 'TopComb.CompactLieStructure.mem_center_of_mem_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.mem_center_of_mem_simpleFactor

#check TopComb.CompactLieStructure.le_of_Ad_mem
/-- info: 'TopComb.CompactLieStructure.le_of_Ad_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.le_of_Ad_mem

#check TopComb.CompactLieStructure.simpleFactor_le_of_not_commute
/-- info: 'TopComb.CompactLieStructure.simpleFactor_le_of_not_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleFactor_le_of_not_commute

#check TopComb.CompactLieStructure.isConnectedSimple_simpleFactor
/-- info: 'TopComb.CompactLieStructure.isConnectedSimple_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.isConnectedSimple_simpleFactor

#check TopComb.CompactLieStructure.exists_eq_simpleFactor
/-- info: 'TopComb.CompactLieStructure.exists_eq_simpleFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_eq_simpleFactor

#check TopComb.CompactLieStructure.simpleFactor_injOn
/-- info: 'TopComb.CompactLieStructure.simpleFactor_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.simpleFactor_injOn

#check TopComb.CompactLieStructure.lieAlgebra_eq_center_sup_simpleIdeals
/-- info: 'TopComb.CompactLieStructure.lieAlgebra_eq_center_sup_simpleIdeals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.lieAlgebra_eq_center_sup_simpleIdeals

#check TopComb.CompactLieStructure.exists_structure
/-- info: 'TopComb.CompactLieStructure.exists_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactLieStructure.exists_structure
