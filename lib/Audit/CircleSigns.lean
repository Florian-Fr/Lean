module

import TopComb.CircleSigns.GenusVanishing
import TopComb.CircleSigns.SignLemma

/-! # Axiom audit of the library: signs and genera of circle actions

Prints the statements of `TopComb.CircleSigns` and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CircleSigns.lean`.

They concern the contributions of the fixed components of a circle action to the equivariant
`Â`-genus, as rational functions with poles at roots of unity, the parity of the sum of the
rotation numbers of a null-homotopic loop of rotations, and the sign lemma for the fixed components
of a circle action on a manifold whose tangent bundle is stably trivial on the complement of a
point. -/

#check TopComb.CircleSigns.exists_eq_prod_X_add_C
/-- info: 'TopComb.CircleSigns.exists_eq_prod_X_add_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_eq_prod_X_add_C

#check TopComb.CircleSigns.powerSum_prod
/-- info: 'TopComb.CircleSigns.powerSum_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_prod

#check TopComb.CircleSigns.powerSum_map
/-- info: 'TopComb.CircleSigns.powerSum_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_map

#check TopComb.CircleSigns.powerSum_zero
/-- info: 'TopComb.CircleSigns.powerSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_zero

#check TopComb.CircleSigns.powerSum_one
/-- info: 'TopComb.CircleSigns.powerSum_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_one

#check TopComb.CircleSigns.powerSum_mul
/-- info: 'TopComb.CircleSigns.powerSum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_mul

#check TopComb.CircleSigns.powerSum_taylor
/-- info: 'TopComb.CircleSigns.powerSum_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.powerSum_taylor

#check TopComb.CircleSigns.prod_nilEval
/-- info: 'TopComb.CircleSigns.prod_nilEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.prod_nilEval

#check TopComb.CircleSigns.isNilpotent_powerSum
/-- info: 'TopComb.CircleSigns.isNilpotent_powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.isNilpotent_powerSum

#check TopComb.CircleSigns.eval_eq_exp
/-- info: 'TopComb.CircleSigns.eval_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.eval_eq_exp

#check TopComb.CircleSigns.map_classSeries_eq_prod
/-- info: 'TopComb.CircleSigns.map_classSeries_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.map_classSeries_eq_prod

#check TopComb.CircleSigns.map_classSeries
/-- info: 'TopComb.CircleSigns.map_classSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.map_classSeries

#check TopComb.CircleSigns.classSeries_mul_poly
/-- info: 'TopComb.CircleSigns.classSeries_mul_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.classSeries_mul_poly

#check TopComb.CircleSigns.classSeries_mul_series
/-- info: 'TopComb.CircleSigns.classSeries_mul_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.classSeries_mul_series

#check TopComb.CircleSigns.classSeries_one_add_X
/-- info: 'TopComb.CircleSigns.classSeries_one_add_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.classSeries_one_add_X

#check TopComb.CircleSigns.coeff_classSeries_mem
/-- info: 'TopComb.CircleSigns.coeff_classSeries_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.coeff_classSeries_mem

#check TopComb.CircleSigns.map_classValue_eq_prod
/-- info: 'TopComb.CircleSigns.map_classValue_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.map_classValue_eq_prod

#check TopComb.CircleSigns.map_classValue
/-- info: 'TopComb.CircleSigns.map_classValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.map_classValue

#check TopComb.CircleSigns.classValue_C_mul
/-- info: 'TopComb.CircleSigns.classValue_C_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.classValue_C_mul

#check TopComb.CircleSigns.map_contribution
/-- info: 'TopComb.CircleSigns.map_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.map_contribution

#check TopComb.CircleSigns.ratFunc_eq_zero
/-- info: 'TopComb.CircleSigns.ratFunc_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.ratFunc_eq_zero

#check TopComb.CircleSigns.contribution_mem_range
/-- info: 'TopComb.CircleSigns.contribution_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.contribution_mem_range

#check TopComb.CircleSigns.exists_contribution_laurentX
/-- info: 'TopComb.CircleSigns.exists_contribution_laurentX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_contribution_laurentX

#check TopComb.CircleSigns.laurentEval_ratContribution
/-- info: 'TopComb.CircleSigns.laurentEval_ratContribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.laurentEval_ratContribution

#check TopComb.CircleSigns.map_gradedEval
/-- info: 'TopComb.CircleSigns.map_gradedEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.map_gradedEval

#check TopComb.CircleSigns.localSeries_mul
/-- info: 'TopComb.CircleSigns.localSeries_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.localSeries_mul

#check TopComb.CircleSigns.gradedEval_extendedValue
/-- info: 'TopComb.CircleSigns.gradedEval_extendedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.gradedEval_extendedValue

#check TopComb.CircleSigns.laurentX_pow_mul_contribution
/-- info: 'TopComb.CircleSigns.laurentX_pow_mul_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.laurentX_pow_mul_contribution

#check TopComb.CircleSigns.FixedComponent.coeff_contribution
/-- info: 'TopComb.CircleSigns.FixedComponent.coeff_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.FixedComponent.coeff_contribution

#check TopComb.CircleSigns.sum_genus_eq_zero
/-- info: 'TopComb.CircleSigns.sum_genus_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.sum_genus_eq_zero

#check TopComb.CircleSigns.sum_localCoeff_one_eq_zero
/-- info: 'TopComb.CircleSigns.sum_localCoeff_one_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.sum_localCoeff_one_eq_zero

#check TopComb.CircleSigns.even_sum_of_rotation_homotopy
/-- info: 'TopComb.CircleSigns.even_sum_of_rotation_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.even_sum_of_rotation_homotopy

#check TopComb.CircleSigns.exists_intertwining_path
/-- info: 'TopComb.CircleSigns.exists_intertwining_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_intertwining_path

#check TopComb.CircleSigns.exists_path_of_idempotent
/-- info: 'TopComb.CircleSigns.exists_path_of_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_path_of_idempotent

#check TopComb.CircleSigns.exists_path_of_complex_block
/-- info: 'TopComb.CircleSigns.exists_path_of_complex_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_path_of_complex_block

#check TopComb.CircleSigns.exists_centralizer_path
/-- info: 'TopComb.CircleSigns.exists_centralizer_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_centralizer_path

#check TopComb.CircleSigns.IsWeightSquare.even_sum_iff
/-- info: 'TopComb.CircleSigns.IsWeightSquare.even_sum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.IsWeightSquare.even_sum_iff

#check TopComb.CircleSigns.TangentFraming.continuous_symm
/-- info: 'TopComb.CircleSigns.TangentFraming.continuous_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.TangentFraming.continuous_symm

#check TopComb.CircleSigns.exists_transport
/-- info: 'TopComb.CircleSigns.exists_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_transport

#check TopComb.CircleSigns.exists_weightSquare
/-- info: 'TopComb.CircleSigns.exists_weightSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_weightSquare

#check TopComb.CircleSigns.exists_tangentFraming_compl
/-- info: 'TopComb.CircleSigns.exists_tangentFraming_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_tangentFraming_compl

#check TopComb.CircleSigns.isPathConnected_compl_point
/-- info: 'TopComb.CircleSigns.isPathConnected_compl_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.isPathConnected_compl_point

#check TopComb.CircleSigns.exists_path_forall_smul_ne
/-- info: 'TopComb.CircleSigns.exists_path_forall_smul_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_path_forall_smul_ne

#check TopComb.CircleSigns.exists_minus_block
/-- info: 'TopComb.CircleSigns.exists_minus_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_minus_block

#check TopComb.CircleSigns.exists_minusIncl_eq
/-- info: 'TopComb.CircleSigns.exists_minusIncl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_minusIncl_eq

#check TopComb.CircleSigns.IsMinusFrame.exists_comp_eq
/-- info: 'TopComb.CircleSigns.IsMinusFrame.exists_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.IsMinusFrame.exists_comp_eq

#check TopComb.CircleSigns.det_pos_of_frame_paths
/-- info: 'TopComb.CircleSigns.det_pos_of_frame_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.det_pos_of_frame_paths

#check TopComb.CircleSigns.exists_odd_exp
/-- info: 'TopComb.CircleSigns.exists_odd_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_odd_exp

#check TopComb.CircleSigns.even_sum_of_minusOrientation
/-- info: 'TopComb.CircleSigns.even_sum_of_minusOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.even_sum_of_minusOrientation

#check TopComb.CircleSigns.prod_sign_eq
/-- info: 'TopComb.CircleSigns.prod_sign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.prod_sign_eq

#check TopComb.CircleSigns.joinedIn_frameSet_iff
/-- info: 'TopComb.CircleSigns.joinedIn_frameSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.joinedIn_frameSet_iff

#check TopComb.CircleSigns.exists_minusOrientation
/-- info: 'TopComb.CircleSigns.exists_minusOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleSigns.exists_minusOrientation
