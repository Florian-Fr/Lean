module

import TopComb.Smooth.WhitneyLine

/-! # Axiom audit of the library: Whitney's theorem on even functions

Prints the results of `TopComb.Smooth.WhitneyBorel`, `TopComb.Smooth.WhitneyEven`,
`TopComb.Smooth.WhitneyFlat`, `TopComb.Smooth.WhitneyTheorem`, `TopComb.Smooth.WhitneyFunctional`,
`TopComb.Smooth.WhitneyLift` and `TopComb.Smooth.WhitneyLine` (Section VI.5 and Exercises VI.1,
VI.2 of Bredon's *Introduction to Compact Transformation Groups*) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Whitney.lean`. -/

#check TopComb.Whitney.exists_bound_iteratedFDeriv
/-- info: 'TopComb.Whitney.exists_bound_iteratedFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_bound_iteratedFDeriv

#check TopComb.Whitney.norm_iteratedFDeriv_comp_le
/-- info: 'TopComb.Whitney.norm_iteratedFDeriv_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.norm_iteratedFDeriv_comp_le

#check TopComb.Whitney.norm_iteratedFDeriv_prod_smul_le
/-- info: 'TopComb.Whitney.norm_iteratedFDeriv_prod_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.norm_iteratedFDeriv_prod_smul_le

#check TopComb.Whitney.summable_bound
/-- info: 'TopComb.Whitney.summable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.summable_bound

#check TopComb.Whitney.contDiff_borelBump
/-- info: 'TopComb.Whitney.contDiff_borelBump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_borelBump

#check TopComb.Whitney.borelBump_eq_one
/-- info: 'TopComb.Whitney.borelBump_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.borelBump_eq_one

#check TopComb.Whitney.contDiff_borelProfile
/-- info: 'TopComb.Whitney.contDiff_borelProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_borelProfile

#check TopComb.Whitney.hasCompactSupport_borelProfile
/-- info: 'TopComb.Whitney.hasCompactSupport_borelProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.hasCompactSupport_borelProfile

#check TopComb.Whitney.contDiff_borelTerm
/-- info: 'TopComb.Whitney.contDiff_borelTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_borelTerm

#check TopComb.Whitney.borelTerm_eq
/-- info: 'TopComb.Whitney.borelTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.borelTerm_eq

#check TopComb.Whitney.iteratedDeriv_borelTerm
/-- info: 'TopComb.Whitney.iteratedDeriv_borelTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.iteratedDeriv_borelTerm

#check TopComb.Whitney.exists_borelProfile_bound
/-- info: 'TopComb.Whitney.exists_borelProfile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_borelProfile_bound

#check TopComb.Whitney.norm_iteratedDeriv_borelTerm_le
/-- info: 'TopComb.Whitney.norm_iteratedDeriv_borelTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.norm_iteratedDeriv_borelTerm_le

#check TopComb.Whitney.contDiff_paramCutoff
/-- info: 'TopComb.Whitney.contDiff_paramCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_paramCutoff

#check TopComb.Whitney.hasCompactSupport_paramCutoff
/-- info: 'TopComb.Whitney.hasCompactSupport_paramCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.hasCompactSupport_paramCutoff

#check TopComb.Whitney.paramCutoff_eq_one
/-- info: 'TopComb.Whitney.paramCutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.paramCutoff_eq_one

#check TopComb.Whitney.exists_cutoff_coeff_bound
/-- info: 'TopComb.Whitney.exists_cutoff_coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_cutoff_coeff_bound

#check TopComb.Whitney.BorelData.S_nonneg
/-- info: 'TopComb.Whitney.BorelData.S_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.S_nonneg

#check TopComb.Whitney.BorelData.C_nonneg
/-- info: 'TopComb.Whitney.BorelData.C_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.C_nonneg

#check TopComb.Whitney.BorelData.K_nonneg
/-- info: 'TopComb.Whitney.BorelData.K_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.K_nonneg

#check TopComb.Whitney.BorelData.C_le_K
/-- info: 'TopComb.Whitney.BorelData.C_le_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.C_le_K

#check TopComb.Whitney.BorelData.S_le_Ssum
/-- info: 'TopComb.Whitney.BorelData.S_le_Ssum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.S_le_Ssum

#check TopComb.Whitney.BorelData.Ssum_nonneg
/-- info: 'TopComb.Whitney.BorelData.Ssum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.Ssum_nonneg

#check TopComb.Whitney.BorelData.one_le_a
/-- info: 'TopComb.Whitney.BorelData.one_le_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.one_le_a

#check TopComb.Whitney.BorelData.a_pos
/-- info: 'TopComb.Whitney.BorelData.a_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.a_pos

#check TopComb.Whitney.BorelData.norm_iteratedDeriv_term_le
/-- info: 'TopComb.Whitney.BorelData.norm_iteratedDeriv_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.norm_iteratedDeriv_term_le

#check TopComb.Whitney.BorelData.cutTerm_eq_term
/-- info: 'TopComb.Whitney.BorelData.cutTerm_eq_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.cutTerm_eq_term

#check TopComb.Whitney.BorelData.term_add
/-- info: 'TopComb.Whitney.BorelData.term_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.term_add

#check TopComb.Whitney.BorelData.contDiff_cutTerm
/-- info: 'TopComb.Whitney.BorelData.contDiff_cutTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.contDiff_cutTerm

#check TopComb.Whitney.BorelData.contDiff_term
/-- info: 'TopComb.Whitney.BorelData.contDiff_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.contDiff_term

#check TopComb.Whitney.BorelData.norm_iteratedFDeriv_cutTerm_le
/-- info: 'TopComb.Whitney.BorelData.norm_iteratedFDeriv_cutTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.norm_iteratedFDeriv_cutTerm_le

#check TopComb.Whitney.BorelData.contDiff_tsum_cutTerm
/-- info: 'TopComb.Whitney.BorelData.contDiff_tsum_cutTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.contDiff_tsum_cutTerm

#check TopComb.Whitney.BorelData.summable_term
/-- info: 'TopComb.Whitney.BorelData.summable_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.summable_term

#check TopComb.Whitney.BorelData.contDiff_shifted
/-- info: 'TopComb.Whitney.BorelData.contDiff_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.contDiff_shifted

#check TopComb.Whitney.BorelData.shifted_zero_eq
/-- info: 'TopComb.Whitney.BorelData.shifted_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.BorelData.shifted_zero_eq

#check TopComb.Whitney.contDiff_bump_sub_one_div
/-- info: 'TopComb.Whitney.contDiff_bump_sub_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_bump_sub_one_div

#check TopComb.Whitney.pow_mul_bump_sub_one_div
/-- info: 'TopComb.Whitney.pow_mul_bump_sub_one_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.pow_mul_bump_sub_one_div

#check TopComb.Whitney.exists_contDiff_taylor_repr
/-- info: 'TopComb.Whitney.exists_contDiff_taylor_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_contDiff_taylor_repr

#check TopComb.Whitney.exists_iteratedDeriv_pow_smul
/-- info: 'TopComb.Whitney.exists_iteratedDeriv_pow_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_iteratedDeriv_pow_smul

#check TopComb.Whitney.iteratedDeriv_pow_smul_zero
/-- info: 'TopComb.Whitney.iteratedDeriv_pow_smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.iteratedDeriv_pow_smul_zero

#check TopComb.Whitney.exists_contDiff_iteratedDeriv_eq
/-- info: 'TopComb.Whitney.exists_contDiff_iteratedDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_contDiff_iteratedDeriv_eq

#check TopComb.Whitney.contDiff_partialX
/-- info: 'TopComb.Whitney.contDiff_partialX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_partialX

#check TopComb.Whitney.contDiff_hadamardQuot
/-- info: 'TopComb.Whitney.contDiff_hadamardQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_hadamardQuot

#check TopComb.Whitney.hadamardQuot_spec
/-- info: 'TopComb.Whitney.hadamardQuot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.hadamardQuot_spec

#check TopComb.Whitney.partialX_eq_zero_of_even
/-- info: 'TopComb.Whitney.partialX_eq_zero_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.partialX_eq_zero_of_even

#check TopComb.Whitney.contDiff_evenQuot
/-- info: 'TopComb.Whitney.contDiff_evenQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_evenQuot

#check TopComb.Whitney.evenQuot_spec
/-- info: 'TopComb.Whitney.evenQuot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.evenQuot_spec

#check TopComb.Whitney.evenQuot_even
/-- info: 'TopComb.Whitney.evenQuot_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.evenQuot_even

#check TopComb.Whitney.evenSeq_props
/-- info: 'TopComb.Whitney.evenSeq_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.evenSeq_props

#check TopComb.Whitney.even_taylor
/-- info: 'TopComb.Whitney.even_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.even_taylor

#check TopComb.Whitney.IsFlatHalf.eq_max
/-- info: 'TopComb.Whitney.IsFlatHalf.eq_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.eq_max

#check TopComb.Whitney.IsFlatHalf.continuous
/-- info: 'TopComb.Whitney.IsFlatHalf.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.continuous

#check TopComb.Whitney.IsFlatHalf.eq_zero_of_nonpos
/-- info: 'TopComb.Whitney.IsFlatHalf.eq_zero_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.eq_zero_of_nonpos

#check TopComb.Whitney.IsFlatHalf.eventuallyEq_of_pos
/-- info: 'TopComb.Whitney.IsFlatHalf.eventuallyEq_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.eventuallyEq_of_pos

#check TopComb.Whitney.IsFlatHalf.differentiableAt_of_pos
/-- info: 'TopComb.Whitney.IsFlatHalf.differentiableAt_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.differentiableAt_of_pos

#check TopComb.Whitney.IsFlatHalf.hasFDerivAt_zero_of_eq_zero
/-- info: 'TopComb.Whitney.IsFlatHalf.hasFDerivAt_zero_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.hasFDerivAt_zero_of_eq_zero

#check TopComb.Whitney.IsFlatHalf.hasFDerivAt
/-- info: 'TopComb.Whitney.IsFlatHalf.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.hasFDerivAt

#check TopComb.Whitney.IsFlatHalf.contDiff_derivQuot
/-- info: 'TopComb.Whitney.IsFlatHalf.contDiff_derivQuot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.contDiff_derivQuot

#check TopComb.Whitney.IsFlatHalf.deriv'_spec
/-- info: 'TopComb.Whitney.IsFlatHalf.deriv'_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.deriv'_spec

#check TopComb.Whitney.IsFlatHalf.deriv'_isFlatHalf
/-- info: 'TopComb.Whitney.IsFlatHalf.deriv'_isFlatHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.deriv'_isFlatHalf

#check TopComb.Whitney.IsFlatHalf.contDiff_nat
/-- info: 'TopComb.Whitney.IsFlatHalf.contDiff_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.contDiff_nat

#check TopComb.Whitney.IsFlatHalf.contDiff
/-- info: 'TopComb.Whitney.IsFlatHalf.contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.IsFlatHalf.contDiff

#check TopComb.Whitney.mem_halfSpace
/-- info: 'TopComb.Whitney.mem_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.mem_halfSpace

#check TopComb.Whitney.SmoothOnHalf.mono
/-- info: 'TopComb.Whitney.SmoothOnHalf.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.SmoothOnHalf.mono

#check TopComb.Whitney.smoothHalf_of_exists_contDiff
/-- info: 'TopComb.Whitney.smoothHalf_of_exists_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothHalf_of_exists_contDiff

#check TopComb.Whitney.SmoothOnHalf.contDiffOn
/-- info: 'TopComb.Whitney.SmoothOnHalf.contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.SmoothOnHalf.contDiffOn

#check TopComb.Whitney.SmoothHalf.contDiffOn
/-- info: 'TopComb.Whitney.SmoothHalf.contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.SmoothHalf.contDiffOn

#check TopComb.Whitney.contDiff_sqMap
/-- info: 'TopComb.Whitney.contDiff_sqMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_sqMap

#check TopComb.Whitney.sqMap_mem_halfSpace
/-- info: 'TopComb.Whitney.sqMap_mem_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.sqMap_mem_halfSpace

#check TopComb.Whitney.SmoothOnHalf.contDiffOn_comp
/-- info: 'TopComb.Whitney.SmoothOnHalf.contDiffOn_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.SmoothOnHalf.contDiffOn_comp

#check TopComb.Whitney.contDiff_normSqMap
/-- info: 'TopComb.Whitney.contDiff_normSqMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_normSqMap

#check TopComb.Whitney.normSqMap_nonneg
/-- info: 'TopComb.Whitney.normSqMap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.normSqMap_nonneg

#check TopComb.Whitney.exists_contDiff_eqOn_of_contDiff_sq
/-- info: 'TopComb.Whitney.exists_contDiff_eqOn_of_contDiff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_contDiff_eqOn_of_contDiff_sq

#check TopComb.Whitney.smoothHalf_of_contDiff_sq
/-- info: 'TopComb.Whitney.smoothHalf_of_contDiff_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothHalf_of_contDiff_sq

#check TopComb.Whitney.smoothHalf_iff_contDiffOn
/-- info: 'TopComb.Whitney.smoothHalf_iff_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothHalf_iff_contDiffOn

#check TopComb.Whitney.smoothHalf_iff_exists_contDiff
/-- info: 'TopComb.Whitney.smoothHalf_iff_exists_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothHalf_iff_exists_contDiff

#check TopComb.Whitney.smoothOnHalf_of_contDiffOn_sq
/-- info: 'TopComb.Whitney.smoothOnHalf_of_contDiffOn_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothOnHalf_of_contDiffOn_sq

#check TopComb.Whitney.smoothOnHalf_iff_contDiffOn_comp
/-- info: 'TopComb.Whitney.smoothOnHalf_iff_contDiffOn_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothOnHalf_iff_contDiffOn_comp

#check TopComb.Whitney.smoothHalf_iff_contDiff_comp
/-- info: 'TopComb.Whitney.smoothHalf_iff_contDiff_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothHalf_iff_contDiff_comp

#check TopComb.Whitney.FunctionalStructure.mem_coinduced
/-- info: 'TopComb.Whitney.FunctionalStructure.mem_coinduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.FunctionalStructure.mem_coinduced

#check TopComb.Whitney.FunctionalStructure.isMorphism_coinduced
/-- info: 'TopComb.Whitney.FunctionalStructure.isMorphism_coinduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.FunctionalStructure.isMorphism_coinduced

#check TopComb.Whitney.mem_smoothSubalgebra
/-- info: 'TopComb.Whitney.mem_smoothSubalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.mem_smoothSubalgebra

#check TopComb.Whitney.firstFactor_smul_def
/-- info: 'TopComb.Whitney.firstFactor_smul_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.firstFactor_smul_def

#check TopComb.Whitney.continuous_normSqHalf
/-- info: 'TopComb.Whitney.continuous_normSqHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.continuous_normSqHalf

#check TopComb.Whitney.normSqHalf_smul
/-- info: 'TopComb.Whitney.normSqHalf_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.normSqHalf_smul

#check TopComb.Whitney.norm_unitVec
/-- info: 'TopComb.Whitney.norm_unitVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.norm_unitVec

#check TopComb.Whitney.continuous_halfToOrbit
/-- info: 'TopComb.Whitney.continuous_halfToOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.continuous_halfToOrbit

#check TopComb.Whitney.halfToOrbit_mk
/-- info: 'TopComb.Whitney.halfToOrbit_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.halfToOrbit_mk

#check TopComb.Whitney.orbitHomeomorph_mk
/-- info: 'TopComb.Whitney.orbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.orbitHomeomorph_mk

#check TopComb.Whitney.isIso_orbitHomeomorph
/-- info: 'TopComb.Whitney.isIso_orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isIso_orbitHomeomorph

#check TopComb.Whitney.HalfDiffeo.FixesBoundary.symm
/-- info: 'TopComb.Whitney.HalfDiffeo.FixesBoundary.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.HalfDiffeo.FixesBoundary.symm

#check TopComb.Whitney.normSqMap_liftMap
/-- info: 'TopComb.Whitney.normSqMap_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.normSqMap_liftMap

#check TopComb.Whitney.liftMap_smul
/-- info: 'TopComb.Whitney.liftMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.liftMap_smul

#check TopComb.Whitney.liftMap_symm_liftMap
/-- info: 'TopComb.Whitney.liftMap_symm_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.liftMap_symm_liftMap

#check TopComb.Whitney.exists_quot_of_fixesBoundary
/-- info: 'TopComb.Whitney.exists_quot_of_fixesBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_quot_of_fixesBoundary

#check TopComb.Whitney.quot_pos
/-- info: 'TopComb.Whitney.quot_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.quot_pos

#check TopComb.Whitney.contDiff_liftMap
/-- info: 'TopComb.Whitney.contDiff_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_liftMap

#check TopComb.Whitney.coe_liftDiffeomorph
/-- info: 'TopComb.Whitney.coe_liftDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.coe_liftDiffeomorph

#check TopComb.Whitney.theorem_liftMap
/-- info: 'TopComb.Whitney.theorem_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.theorem_liftMap

#check TopComb.Whitney.iteratedDeriv_eq_rpow_of_eqOn
/-- info: 'TopComb.Whitney.iteratedDeriv_eq_rpow_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.iteratedDeriv_eq_rpow_of_eqOn

#check TopComb.Whitney.continuousAt_iteratedDeriv_of_contDiffAt
/-- info: 'TopComb.Whitney.continuousAt_iteratedDeriv_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.continuousAt_iteratedDeriv_of_contDiffAt

#check TopComb.Whitney.exists_nat_eq_of_contDiffAt
/-- info: 'TopComb.Whitney.exists_nat_eq_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_nat_eq_of_contDiffAt

#check TopComb.Whitney.iteratedDeriv_eq_factorial_of_contDiffAt
/-- info: 'TopComb.Whitney.iteratedDeriv_eq_factorial_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.iteratedDeriv_eq_factorial_of_contDiffAt

#check TopComb.Whitney.contDiff_divX
/-- info: 'TopComb.Whitney.contDiff_divX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_divX

#check TopComb.Whitney.divX_spec
/-- info: 'TopComb.Whitney.divX_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.divX_spec

#check TopComb.Whitney.units_smul_eq
/-- info: 'TopComb.Whitney.units_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.units_smul_eq

#check TopComb.Whitney.lineQuot_mk_eq_iff
/-- info: 'TopComb.Whitney.lineQuot_mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.lineQuot_mk_eq_iff

#check TopComb.Whitney.lineQuot_mk_abs
/-- info: 'TopComb.Whitney.lineQuot_mk_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.lineQuot_mk_abs

#check TopComb.Whitney.liftOdd_mk
/-- info: 'TopComb.Whitney.liftOdd_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.liftOdd_mk

#check TopComb.Whitney.continuous_liftOdd
/-- info: 'TopComb.Whitney.continuous_liftOdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.continuous_liftOdd

#check TopComb.Whitney.symm_odd
/-- info: 'TopComb.Whitney.symm_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.symm_odd

#check TopComb.Whitney.toHalf_of_nonneg
/-- info: 'TopComb.Whitney.toHalf_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.toHalf_of_nonneg

#check TopComb.Whitney.toHalf_val
/-- info: 'TopComb.Whitney.toHalf_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.toHalf_val

#check TopComb.Whitney.continuous_toHalf
/-- info: 'TopComb.Whitney.continuous_toHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.continuous_toHalf

#check TopComb.Whitney.halfUnit_ext
/-- info: 'TopComb.Whitney.halfUnit_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.halfUnit_ext

#check TopComb.Whitney.powHomeomorph_mk
/-- info: 'TopComb.Whitney.powHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.powHomeomorph_mk

#check TopComb.Whitney.powHomeomorph_symm_apply
/-- info: 'TopComb.Whitney.powHomeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.powHomeomorph_symm_apply

#check TopComb.Whitney.halfConj_nonneg
/-- info: 'TopComb.Whitney.halfConj_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.halfConj_nonneg

#check TopComb.Whitney.halfConj_liftOdd
/-- info: 'TopComb.Whitney.halfConj_liftOdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.halfConj_liftOdd

#check TopComb.Whitney.isMorphism_powStructure_iff
/-- info: 'TopComb.Whitney.isMorphism_powStructure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isMorphism_powStructure_iff

#check TopComb.Whitney.isIso_powStructure_iff
/-- info: 'TopComb.Whitney.isIso_powStructure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isIso_powStructure_iff

#check TopComb.Whitney.contDiff_diffeo
/-- info: 'TopComb.Whitney.contDiff_diffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_diffeo

#check TopComb.Whitney.deriv_diffeo_ne_zero
/-- info: 'TopComb.Whitney.deriv_diffeo_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.deriv_diffeo_ne_zero

#check TopComb.Whitney.odd_diffeo_divX
/-- info: 'TopComb.Whitney.odd_diffeo_divX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.odd_diffeo_divX

#check TopComb.Whitney.smoothHalf_halfConj_of_odd
/-- info: 'TopComb.Whitney.smoothHalf_halfConj_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.smoothHalf_halfConj_of_odd

#check TopComb.Whitney.cubeDiffeo_apply
/-- info: 'TopComb.Whitney.cubeDiffeo_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.cubeDiffeo_apply

#check TopComb.Whitney.cubeDiffeo_odd
/-- info: 'TopComb.Whitney.cubeDiffeo_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.cubeDiffeo_odd

#check TopComb.Whitney.exists_nat_of_isNatural
/-- info: 'TopComb.Whitney.exists_nat_of_isNatural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_nat_of_isNatural

#check TopComb.Whitney.isNatural_of_eq
/-- info: 'TopComb.Whitney.isNatural_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isNatural_of_eq

#check TopComb.Whitney.isNatural_iff
/-- info: 'TopComb.Whitney.isNatural_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isNatural_iff

#check TopComb.Whitney.isNatural_iff_int
/-- info: 'TopComb.Whitney.isNatural_iff_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isNatural_iff_int

#check TopComb.Whitney.halfHomeomorph_zero
/-- info: 'TopComb.Whitney.halfHomeomorph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.halfHomeomorph_zero

#check TopComb.Whitney.halfConj_eq
/-- info: 'TopComb.Whitney.halfConj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.halfConj_eq

#check TopComb.Whitney.isoHalfDiffeo_fixesBoundary
/-- info: 'TopComb.Whitney.isoHalfDiffeo_fixesBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isoHalfDiffeo_fixesBoundary

#check TopComb.Whitney.liftFun_spec
/-- info: 'TopComb.Whitney.liftFun_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.liftFun_spec

#check TopComb.Whitney.contDiff_liftFun
/-- info: 'TopComb.Whitney.contDiff_liftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.contDiff_liftFun

#check TopComb.Whitney.liftFun_odd
/-- info: 'TopComb.Whitney.liftFun_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.liftFun_odd

#check TopComb.Whitney.isLiftable_of_eq
/-- info: 'TopComb.Whitney.isLiftable_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isLiftable_of_eq

#check TopComb.Whitney.exists_nat_of_isLiftable
/-- info: 'TopComb.Whitney.exists_nat_of_isLiftable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.exists_nat_of_isLiftable

#check TopComb.Whitney.isLiftable_iff
/-- info: 'TopComb.Whitney.isLiftable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isLiftable_iff

#check TopComb.Whitney.isLiftable_iff_int
/-- info: 'TopComb.Whitney.isLiftable_iff_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Whitney.isLiftable_iff_int
