module

import TopComb.LeraySchauder.FixedRows
import TopComb.LeraySchauder.IsolatedZeros
import TopComb.LeraySchauder.IsotropyModel
import TopComb.LeraySchauder.OrbitTypeZeros
import TopComb.LeraySchauder.OrbitTypeComparison
import TopComb.LeraySchauder.OrbitTypeProduct
import TopComb.LeraySchauder.OrbitTypeWinding
import TopComb.LeraySchauder.FixedWinding
import TopComb.LeraySchauder.TorusWinding

/-! # Winding numbers and several orbit types. Statements and transitive axioms -/

-- TopComb.LeraySchauder.FixedRows

#check TopComb.LeraySchauder.isotropyGroup
/--
info: 'TopComb.LeraySchauder.isotropyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isotropyGroup

#check TopComb.LeraySchauder.mem_isotropyGroup
/--
info: 'TopComb.LeraySchauder.mem_isotropyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.mem_isotropyGroup

#check TopComb.LeraySchauder.isotropyGroup_apply
/--
info: 'TopComb.LeraySchauder.isotropyGroup_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isotropyGroup_apply

#check TopComb.LeraySchauder.isotropyGroup_zero
/--
info: 'TopComb.LeraySchauder.isotropyGroup_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isotropyGroup_zero

#check TopComb.LeraySchauder.isotropyGroup_smul
/--
info: 'TopComb.LeraySchauder.isotropyGroup_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isotropyGroup_smul

#check TopComb.LeraySchauder.mem_fixedVec_iff_le_isotropyGroup
/--
info: 'TopComb.LeraySchauder.mem_fixedVec_iff_le_isotropyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.mem_fixedVec_iff_le_isotropyGroup

#check TopComb.LeraySchauder.map_mem_fixedVec
/--
info: 'TopComb.LeraySchauder.map_mem_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.map_mem_fixedVec

#check TopComb.LeraySchauder.apply_mem_fixedVec
/--
info: 'TopComb.LeraySchauder.apply_mem_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.apply_mem_fixedVec

#check TopComb.LeraySchauder.rowMap
/--
info: 'TopComb.LeraySchauder.rowMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowMap

#check TopComb.LeraySchauder.rowMap_eq_of_mem
/--
info: 'TopComb.LeraySchauder.rowMap_eq_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowMap_eq_of_mem

#check TopComb.LeraySchauder.rowMap_eq_zero_iff
/--
info: 'TopComb.LeraySchauder.rowMap_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowMap_eq_zero_iff

#check TopComb.LeraySchauder.continuousOn_rowMap
/--
info: 'TopComb.LeraySchauder.continuousOn_rowMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuousOn_rowMap

#check TopComb.LeraySchauder.continuousOn_rowMap_closure
/--
info: 'TopComb.LeraySchauder.continuousOn_rowMap_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuousOn_rowMap_closure

#check TopComb.LeraySchauder.isBounded_preimage_coe
/--
info: 'TopComb.LeraySchauder.isBounded_preimage_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isBounded_preimage_coe

#check TopComb.LeraySchauder.rowDegree
/--
info: 'TopComb.LeraySchauder.rowDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree

#check TopComb.LeraySchauder.rowDegree_congr
/--
info: 'TopComb.LeraySchauder.rowDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_congr

#check TopComb.LeraySchauder.isCompact_zeros_rowMap
/--
info: 'TopComb.LeraySchauder.isCompact_zeros_rowMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isCompact_zeros_rowMap

#check TopComb.LeraySchauder.rowDegree_congr_frontier
/--
info: 'TopComb.LeraySchauder.rowDegree_congr_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_congr_frontier

#check TopComb.LeraySchauder.rowDegree_eq_add
/--
info: 'TopComb.LeraySchauder.rowDegree_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_eq_add

#check TopComb.LeraySchauder.rowDegree_eq_zero_of_forall_ne
/--
info: 'TopComb.LeraySchauder.rowDegree_eq_zero_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_eq_zero_of_forall_ne

#check TopComb.LeraySchauder.rowDegree_eq_of_subset
/--
info: 'TopComb.LeraySchauder.rowDegree_eq_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_eq_of_subset

#check TopComb.LeraySchauder.rowDegree_biUnion
/--
info: 'TopComb.LeraySchauder.rowDegree_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_biUnion

-- TopComb.LeraySchauder.IsolatedZeros

#check TopComb.LeraySchauder.apply_mem_fixedVec_of_mem_normalizer
/--
info: 'TopComb.LeraySchauder.apply_mem_fixedVec_of_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.apply_mem_fixedVec_of_mem_normalizer

#check TopComb.LeraySchauder.normalizerRep
/--
info: 'TopComb.LeraySchauder.normalizerRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.normalizerRep

#check TopComb.LeraySchauder.coe_normalizerRep_apply
/--
info: 'TopComb.LeraySchauder.coe_normalizerRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.coe_normalizerRep_apply

#check TopComb.LeraySchauder.weylRep
/--
info: 'TopComb.LeraySchauder.weylRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.weylRep

#check TopComb.LeraySchauder.coe_weylRep_mk_apply
/--
info: 'TopComb.LeraySchauder.coe_weylRep_mk_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.coe_weylRep_mk_apply

#check TopComb.LeraySchauder.exists_equivariant_of_family
/--
info: 'TopComb.LeraySchauder.exists_equivariant_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_equivariant_of_family

#check TopComb.LeraySchauder.exists_equivariant_finite_zeros_of_finrank_le
/--
info: 'TopComb.LeraySchauder.exists_equivariant_finite_zeros_of_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_equivariant_finite_zeros_of_finrank_le

#check TopComb.LeraySchauder.exists_isolated_zeros_on_fixedVec
/--
info: 'TopComb.LeraySchauder.exists_isolated_zeros_on_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_isolated_zeros_on_fixedVec

-- TopComb.LeraySchauder.IsotropyModel

#check TopComb.LeraySchauder.brouwerDegree_comp_of_unique_zero
/--
info: 'TopComb.LeraySchauder.brouwerDegree_comp_of_unique_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.brouwerDegree_comp_of_unique_zero

#check TopComb.LeraySchauder.IsotropyModel
/--
info: 'TopComb.LeraySchauder.IsotropyModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel

#check TopComb.LeraySchauder.IsotropyModel.c_eq_zero_iff
/--
info: 'TopComb.LeraySchauder.IsotropyModel.c_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.c_eq_zero_iff

#check TopComb.LeraySchauder.IsotropyModel.translate
/--
info: 'TopComb.LeraySchauder.IsotropyModel.translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.translate

#check TopComb.LeraySchauder.IsotropyModel.continuous_translate
/--
info: 'TopComb.LeraySchauder.IsotropyModel.continuous_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.continuous_translate

#check TopComb.LeraySchauder.IsotropyModel.translate_eq_zero_iff
/--
info: 'TopComb.LeraySchauder.IsotropyModel.translate_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.translate_eq_zero_iff

#check TopComb.LeraySchauder.IsotropyModel.translate_mul
/--
info: 'TopComb.LeraySchauder.IsotropyModel.translate_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.translate_mul

#check TopComb.LeraySchauder.IsotropyModel.translate_smul
/--
info: 'TopComb.LeraySchauder.IsotropyModel.translate_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.translate_smul

#check TopComb.LeraySchauder.IsotropyModel.translate_mem_fixedVec
/--
info: 'TopComb.LeraySchauder.IsotropyModel.translate_mem_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.translate_mem_fixedVec

#check TopComb.LeraySchauder.IsotropyModel.orbitCoeff
/--
info: 'TopComb.LeraySchauder.IsotropyModel.orbitCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.orbitCoeff

#check TopComb.LeraySchauder.IsotropyModel.rowDegree_ball
/--
info: 'TopComb.LeraySchauder.IsotropyModel.rowDegree_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.rowDegree_ball

#check TopComb.LeraySchauder.exists_isotropyModel
/--
info: 'TopComb.LeraySchauder.exists_isotropyModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_isotropyModel

-- TopComb.LeraySchauder.OrbitTypeZeros

#check TopComb.LeraySchauder.map_conj_eq_of_le
/--
info: 'TopComb.LeraySchauder.map_conj_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.map_conj_eq_of_le

#check TopComb.LeraySchauder.map_conj_map_conj
/--
info: 'TopComb.LeraySchauder.map_conj_map_conj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.map_conj_map_conj

#check TopComb.LeraySchauder.map_conj_one
/--
info: 'TopComb.LeraySchauder.map_conj_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.map_conj_one

#check TopComb.LeraySchauder.finrank_fixedVec_map_conj
/--
info: 'TopComb.LeraySchauder.finrank_fixedVec_map_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.finrank_fixedVec_map_conj

#check TopComb.LeraySchauder.exists_extension_by_model
/--
info: 'TopComb.LeraySchauder.exists_extension_by_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_extension_by_model

#check TopComb.LeraySchauder.exists_remove_orbitType
/--
info: 'TopComb.LeraySchauder.exists_remove_orbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_remove_orbitType

#check TopComb.LeraySchauder.exists_rowDegree_eq_sum
/--
info: 'TopComb.LeraySchauder.exists_rowDegree_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_rowDegree_eq_sum

-- TopComb.LeraySchauder.OrbitTypeComparison

#check TopComb.LeraySchauder.exists_rowDegree_sub_eq_sum
/--
info: 'TopComb.LeraySchauder.exists_rowDegree_sub_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_rowDegree_sub_eq_sum

-- TopComb.LeraySchauder.OrbitTypeProduct

#check TopComb.LeraySchauder.withLp_prod_ext
/--
info: 'TopComb.LeraySchauder.withLp_prod_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.withLp_prod_ext

#check TopComb.LeraySchauder.continuous_toLp_prod
/--
info: 'TopComb.LeraySchauder.continuous_toLp_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuous_toLp_prod

#check TopComb.LeraySchauder.continuousOn_toLp_prod
/--
info: 'TopComb.LeraySchauder.continuousOn_toLp_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuousOn_toLp_prod

#check TopComb.LeraySchauder.continuous_withLp_fst
/--
info: 'TopComb.LeraySchauder.continuous_withLp_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuous_withLp_fst

#check TopComb.LeraySchauder.continuous_withLp_snd
/--
info: 'TopComb.LeraySchauder.continuous_withLp_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.continuous_withLp_snd

#check TopComb.LeraySchauder.prodRep
/--
info: 'TopComb.LeraySchauder.prodRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.prodRep

#check TopComb.LeraySchauder.prodRep_apply_fst
/--
info: 'TopComb.LeraySchauder.prodRep_apply_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.prodRep_apply_fst

#check TopComb.LeraySchauder.prodRep_apply_snd
/--
info: 'TopComb.LeraySchauder.prodRep_apply_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.prodRep_apply_snd

#check TopComb.LeraySchauder.mem_fixedVec_prodRep
/--
info: 'TopComb.LeraySchauder.mem_fixedVec_prodRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.mem_fixedVec_prodRep

#check TopComb.LeraySchauder.isotropyGroup_prodRep
/--
info: 'TopComb.LeraySchauder.isotropyGroup_prodRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isotropyGroup_prodRep

#check TopComb.LeraySchauder.fixedVecProd
/--
info: 'TopComb.LeraySchauder.fixedVecProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedVecProd

#check TopComb.LeraySchauder.prodFixed
/--
info: 'TopComb.LeraySchauder.prodFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.prodFixed

#check TopComb.LeraySchauder.finrank_fixedVec_prodRep
/--
info: 'TopComb.LeraySchauder.finrank_fixedVec_prodRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.finrank_fixedVec_prodRep

#check TopComb.LeraySchauder.brouwerDegree_univ_eq
/--
info: 'TopComb.LeraySchauder.brouwerDegree_univ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.brouwerDegree_univ_eq

#check TopComb.LeraySchauder.rowDegree_prod_eq
/--
info: 'TopComb.LeraySchauder.rowDegree_prod_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_prod_eq

#check TopComb.LeraySchauder.rowDegree_prod_id
/--
info: 'TopComb.LeraySchauder.rowDegree_prod_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowDegree_prod_id

#check TopComb.LeraySchauder.IsotropyModel.prodModel
/--
info: 'TopComb.LeraySchauder.IsotropyModel.prodModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.prodModel

#check TopComb.LeraySchauder.IsotropyModel.translate_prodModel
/--
info: 'TopComb.LeraySchauder.IsotropyModel.translate_prodModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.translate_prodModel

#check TopComb.LeraySchauder.IsotropyModel.orbitCoeff_prodModel
/--
info: 'TopComb.LeraySchauder.IsotropyModel.orbitCoeff_prodModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.orbitCoeff_prodModel

#check TopComb.LeraySchauder.IsotropyModel.dvd_orbitCoeff_bot
/--
info: 'TopComb.LeraySchauder.IsotropyModel.dvd_orbitCoeff_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsotropyModel.dvd_orbitCoeff_bot

-- TopComb.LeraySchauder.OrbitTypeWinding

#check TopComb.LeraySchauder.toSubmodule
/--
info: 'TopComb.LeraySchauder.toSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.toSubmodule

#check TopComb.LeraySchauder.toSubmodule_of_mem
/--
info: 'TopComb.LeraySchauder.toSubmodule_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.toSubmodule_of_mem

#check TopComb.LeraySchauder.coe_toSubmodule_of_mem
/--
info: 'TopComb.LeraySchauder.coe_toSubmodule_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.coe_toSubmodule_of_mem

#check TopComb.LeraySchauder.IsCompactMapOn.toSubmodule
/--
info: 'TopComb.LeraySchauder.IsCompactMapOn.toSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.IsCompactMapOn.toSubmodule

#check TopComb.LeraySchauder.isClosed_fixedVec
/--
info: 'TopComb.LeraySchauder.isClosed_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isClosed_fixedVec

#check TopComb.LeraySchauder.subRep
/--
info: 'TopComb.LeraySchauder.subRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.subRep

#check TopComb.LeraySchauder.coe_subRep_apply
/--
info: 'TopComb.LeraySchauder.coe_subRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.coe_subRep_apply

#check TopComb.LeraySchauder.orthogonalProjectionOnto_rep
/--
info: 'TopComb.LeraySchauder.orthogonalProjectionOnto_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.orthogonalProjectionOnto_rep

#check TopComb.LeraySchauder.exists_invariant_projection
/--
info: 'TopComb.LeraySchauder.exists_invariant_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_invariant_projection

#check TopComb.LeraySchauder.exists_pos_forall_le_norm_field
/--
info: 'TopComb.LeraySchauder.exists_pos_forall_le_norm_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_pos_forall_le_norm_field

#check TopComb.LeraySchauder.rowField
/--
info: 'TopComb.LeraySchauder.rowField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowField

#check TopComb.LeraySchauder.rowWinding
/--
info: 'TopComb.LeraySchauder.rowWinding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowWinding

#check TopComb.LeraySchauder.projectedField
/--
info: 'TopComb.LeraySchauder.projectedField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.projectedField

#check TopComb.LeraySchauder.rowWinding_eq_rowDegree
/--
info: 'TopComb.LeraySchauder.rowWinding_eq_rowDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowWinding_eq_rowDegree

#check TopComb.LeraySchauder.exists_rowWinding_sub_eq_sum
/--
info: 'TopComb.LeraySchauder.exists_rowWinding_sub_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_rowWinding_sub_eq_sum

#check TopComb.LeraySchauder.regionTypes
/--
info: 'TopComb.LeraySchauder.regionTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.regionTypes

#check TopComb.LeraySchauder.exists_isotropyGroup_add_smul_eq
/--
info: 'TopComb.LeraySchauder.exists_isotropyGroup_add_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_isotropyGroup_add_smul_eq

#check TopComb.LeraySchauder.nonempty_isotropyModel_of_mem_regionTypes
/--
info: 'TopComb.LeraySchauder.nonempty_isotropyModel_of_mem_regionTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.nonempty_isotropyModel_of_mem_regionTypes

#check TopComb.LeraySchauder.mem_fixedVec_bot
/--
info: 'TopComb.LeraySchauder.mem_fixedVec_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.mem_fixedVec_bot

#check TopComb.LeraySchauder.fixedVecBot
/--
info: 'TopComb.LeraySchauder.fixedVecBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedVecBot

#check TopComb.LeraySchauder.botEquiv
/--
info: 'TopComb.LeraySchauder.botEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.botEquiv

#check TopComb.LeraySchauder.rowWinding_bot
/--
info: 'TopComb.LeraySchauder.rowWinding_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.rowWinding_bot

#check TopComb.LeraySchauder.dvd_windingNumber_prod_sub
/--
info: 'TopComb.LeraySchauder.dvd_windingNumber_prod_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.dvd_windingNumber_prod_sub

-- TopComb.LeraySchauder.FixedWinding

#check TopComb.LeraySchauder.fixedWinding
/--
info: 'TopComb.LeraySchauder.fixedWinding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedWinding

#check TopComb.LeraySchauder.isCompactField_fixedVec
/--
info: 'TopComb.LeraySchauder.isCompactField_fixedVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.isCompactField_fixedVec

#check TopComb.LeraySchauder.toSubmodule_ne_zero
/--
info: 'TopComb.LeraySchauder.toSubmodule_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.toSubmodule_ne_zero

#check TopComb.LeraySchauder.fixedWinding_eq_one
/--
info: 'TopComb.LeraySchauder.fixedWinding_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedWinding_eq_one

#check TopComb.LeraySchauder.fixedWinding_bot
/--
info: 'TopComb.LeraySchauder.fixedWinding_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedWinding_bot

#check TopComb.LeraySchauder.exists_mem_frontier_isotropyGroup_eq
/--
info: 'TopComb.LeraySchauder.exists_mem_frontier_isotropyGroup_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_mem_frontier_isotropyGroup_eq

#check TopComb.LeraySchauder.exists_fixedWinding_eq_sum
/--
info: 'TopComb.LeraySchauder.exists_fixedWinding_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_fixedWinding_eq_sum

#check TopComb.LeraySchauder.dvd_fixedWinding_sub
/--
info: 'TopComb.LeraySchauder.dvd_fixedWinding_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.dvd_fixedWinding_sub

#check TopComb.LeraySchauder.dvd_windingNumber_sub_fixedWinding_top
/--
info: 'TopComb.LeraySchauder.dvd_windingNumber_sub_fixedWinding_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.dvd_windingNumber_sub_fixedWinding_top

-- TopComb.LeraySchauder.TorusWinding

#check TopComb.LeraySchauder.fixedWinding_congr
/--
info: 'TopComb.LeraySchauder.fixedWinding_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedWinding_congr

#check TopComb.LeraySchauder.fixedVec_comp_subtype_top
/--
info: 'TopComb.LeraySchauder.fixedVec_comp_subtype_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedVec_comp_subtype_top

#check TopComb.LeraySchauder.dvd_windingNumber_sub_of_isPGroup
/--
info: 'TopComb.LeraySchauder.dvd_windingNumber_sub_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.dvd_windingNumber_sub_of_isPGroup

#check TopComb.LeraySchauder.exists_fixedWinding_eq_of_monotone
/--
info: 'TopComb.LeraySchauder.exists_fixedWinding_eq_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.exists_fixedWinding_eq_of_monotone

#check TopComb.LeraySchauder.windingNumber_eq_fixedWinding_of_isTorus
/--
info: 'TopComb.LeraySchauder.windingNumber_eq_fixedWinding_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.windingNumber_eq_fixedWinding_of_isTorus

#check TopComb.LeraySchauder.fixedWinding_weylRep
/--
info: 'TopComb.LeraySchauder.fixedWinding_weylRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.fixedWinding_weylRep

#check TopComb.LeraySchauder.dvd_fixedWinding_sub_relIndex
/--
info: 'TopComb.LeraySchauder.dvd_fixedWinding_sub_relIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LeraySchauder.dvd_fixedWinding_sub_relIndex
