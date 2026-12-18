import TopComb.CompactLie.ClassicalGroups

/-! # Axiom audit of the library: the matrix exponential and the classical groups

Prints the results of `TopComb/CompactLie/ClassicalGroups.lean` (Section 0.2 of Bredon's
*Introduction to Compact Transformation Groups*: the matrix exponential, Theorem 0.2.3 and the
local charts of the classical groups of Corollary 0.2.4) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ClassicalGroups.lean`. -/

#check TopComb.hasDerivAt_exp_smul_mulVec
/-- info: 'TopComb.hasDerivAt_exp_smul_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_exp_smul_mulVec

#check TopComb.deriv_exp_smul_mulVec_zero
/-- info: 'TopComb.deriv_exp_smul_mulVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deriv_exp_smul_mulVec_zero

#check TopComb.deriv_exp_smul_mulVec_eq_zero_iff
/-- info: 'TopComb.deriv_exp_smul_mulVec_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deriv_exp_smul_mulVec_eq_zero_iff

#check TopComb.coe_expPartialHomeomorph
/-- info: 'TopComb.coe_expPartialHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_expPartialHomeomorph

#check TopComb.zero_mem_expPartialHomeomorph_source
/-- info: 'TopComb.zero_mem_expPartialHomeomorph_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zero_mem_expPartialHomeomorph_source

#check TopComb.injOn_exp_source
/-- info: 'TopComb.injOn_exp_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_exp_source

#check TopComb.mem_complexOrthogonalGroup_iff
/-- info: 'TopComb.mem_complexOrthogonalGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_complexOrthogonalGroup_iff

#check TopComb.mem_complexOrthogonalGroup_iff'
/-- info: 'TopComb.mem_complexOrthogonalGroup_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_complexOrthogonalGroup_iff'

#check TopComb.mem_complexSpecialOrthogonalGroup_iff
/-- info: 'TopComb.mem_complexSpecialOrthogonalGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_complexSpecialOrthogonalGroup_iff

#check TopComb.exp_map_conj
/-- info: 'TopComb.exp_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_map_conj

#check TopComb.exp_map_ofReal
/-- info: 'TopComb.exp_map_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_map_ofReal

#check TopComb.map_conj_eq_self_iff
/-- info: 'TopComb.map_conj_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_eq_self_iff

#check TopComb.map_conj_eq_self_iff_exists
/-- info: 'TopComb.map_conj_eq_self_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_eq_self_iff_exists

#check TopComb.exp_map_conj_eq_self
/-- info: 'TopComb.exp_map_conj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_map_conj_eq_self

#check TopComb.exp_mem_complexOrthogonalGroup
/-- info: 'TopComb.exp_mem_complexOrthogonalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_mem_complexOrthogonalGroup

#check TopComb.exp_mem_unitaryGroup
/-- info: 'TopComb.exp_mem_unitaryGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_mem_unitaryGroup

#check TopComb.det_exp_eq_complexExp_trace
/-- info: 'TopComb.det_exp_eq_complexExp_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_exp_eq_complexExp_trace

#check TopComb.det_exp_eq_one
/-- info: 'TopComb.det_exp_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_exp_eq_one

#check TopComb.eq_zero_of_exp_eq_one_of_norm_lt
/-- info: 'TopComb.eq_zero_of_exp_eq_one_of_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_exp_eq_one_of_norm_lt

#check TopComb.exists_isOpen_exp_iff
/-- info: 'TopComb.exists_isOpen_exp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_exp_iff

#check TopComb.exists_homeomorph_exp_of_iff
/-- info: 'TopComb.exists_homeomorph_exp_of_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_exp_of_iff

#check TopComb.finrank_ker_traceLinearMap
/-- info: 'TopComb.finrank_ker_traceLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_ker_traceLinearMap

#check TopComb.mem_skewSymmetricSubmodule_iff
/-- info: 'TopComb.mem_skewSymmetricSubmodule_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skewSymmetricSubmodule_iff

#check TopComb.finrank_skewSymmetricSubmodule
/-- info: 'TopComb.finrank_skewSymmetricSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_skewSymmetricSubmodule

#check TopComb.card_fin_lt
/-- info: 'TopComb.card_fin_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fin_lt

#check TopComb.mem_skewHermitianSubmodule_iff
/-- info: 'TopComb.mem_skewHermitianSubmodule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skewHermitianSubmodule_iff

#check TopComb.finrank_skewHermitianSubmodule
/-- info: 'TopComb.finrank_skewHermitianSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_skewHermitianSubmodule

#check TopComb.mem_skewHermitianTraceZeroSubmodule_iff
/-- info: 'TopComb.mem_skewHermitianTraceZeroSubmodule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_skewHermitianTraceZeroSubmodule_iff

#check TopComb.re_trace_eq_zero
/-- info: 'TopComb.re_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.re_trace_eq_zero

#check TopComb.finrank_skewHermitianTraceZeroSubmodule
/-- info: 'TopComb.finrank_skewHermitianTraceZeroSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_skewHermitianTraceZeroSubmodule

#check TopComb.ofRealLinearMap_apply
/-- info: 'TopComb.ofRealLinearMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofRealLinearMap_apply

#check TopComb.ofRealLinearMap_injective
/-- info: 'TopComb.ofRealLinearMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofRealLinearMap_injective

#check TopComb.mem_image_ofReal_iff
/-- info: 'TopComb.mem_image_ofReal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_image_ofReal_iff

#check TopComb.mem_map_ofRealLinearMap_iff
/-- info: 'TopComb.mem_map_ofRealLinearMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_map_ofRealLinearMap_iff

#check TopComb.finrank_map_ofRealLinearMap
/-- info: 'TopComb.finrank_map_ofRealLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_map_ofRealLinearMap

#check TopComb.ofReal_mem_ker_trace_iff
/-- info: 'TopComb.ofReal_mem_ker_trace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_mem_ker_trace_iff

#check TopComb.ofReal_mem_skew_iff
/-- info: 'TopComb.ofReal_mem_skew_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_mem_skew_iff

#check TopComb.ofReal_mem_complexOrthogonalGroup_iff
/-- info: 'TopComb.ofReal_mem_complexOrthogonalGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_mem_complexOrthogonalGroup_iff

#check TopComb.ofReal_det_eq_one_iff
/-- info: 'TopComb.ofReal_det_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_det_eq_one_iff

#check TopComb.ofReal_isUnit_iff
/-- info: 'TopComb.ofReal_isUnit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_isUnit_iff

#check TopComb.ofReal_mem_complexSpecialOrthogonalGroup_iff
/-- info: 'TopComb.ofReal_mem_complexSpecialOrthogonalGroup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_mem_complexSpecialOrthogonalGroup_iff

#check TopComb.trace_eq_zero_of_transpose_eq_neg
/-- info: 'TopComb.trace_eq_zero_of_transpose_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_eq_zero_of_transpose_eq_neg

#check TopComb.isExpChart_of_forall
/-- info: 'TopComb.isExpChart_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExpChart_of_forall

#check TopComb.exists_isExpChart_generalLinear_complex
/-- info: 'TopComb.exists_isExpChart_generalLinear_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_generalLinear_complex

#check TopComb.exists_isExpChart_generalLinear_real
/-- info: 'TopComb.exists_isExpChart_generalLinear_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_generalLinear_real

#check TopComb.exists_isExpChart_specialLinear_complex
/-- info: 'TopComb.exists_isExpChart_specialLinear_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_specialLinear_complex

#check TopComb.exists_isExpChart_specialLinear_real
/-- info: 'TopComb.exists_isExpChart_specialLinear_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_specialLinear_real

#check TopComb.exists_isExpChart_unitary
/-- info: 'TopComb.exists_isExpChart_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_unitary

#check TopComb.exists_isExpChart_specialUnitary
/-- info: 'TopComb.exists_isExpChart_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_specialUnitary

#check TopComb.finrank_skewSymmetricSubmodule_complex
/-- info: 'TopComb.finrank_skewSymmetricSubmodule_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_skewSymmetricSubmodule_complex

#check TopComb.exists_isExpChart_orthogonal_complex
/-- info: 'TopComb.exists_isExpChart_orthogonal_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_orthogonal_complex

#check TopComb.exists_isExpChart_specialOrthogonal_complex
/-- info: 'TopComb.exists_isExpChart_specialOrthogonal_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_specialOrthogonal_complex

#check TopComb.exists_isExpChart_orthogonal_real
/-- info: 'TopComb.exists_isExpChart_orthogonal_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_orthogonal_real

#check TopComb.exists_isExpChart_specialOrthogonal_real
/-- info: 'TopComb.exists_isExpChart_specialOrthogonal_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isExpChart_specialOrthogonal_real
