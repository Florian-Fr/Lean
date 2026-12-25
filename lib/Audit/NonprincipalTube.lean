module

import TopComb.TransformationGroups.NonprincipalTube.Tube

/-! # Axiom audit of the library: foliated tubes about the larger isotropy types

Prints the results of `TopComb.TransformationGroups.NonprincipalTube` (Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Lemmas 3.6, 3.7 and A, Remarks 3.2 and
3.3: the gradient flow of the product of the displacements, the convergence of its lines and the
continuity of the end point map) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/NonprincipalTube.lean`. -/

#check TopComb.NonprincipalTube.WeightedBound
/-- info: 'TopComb.NonprincipalTube.WeightedBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound

#check TopComb.NonprincipalTube.WeightedBound.of_le
/-- info: 'TopComb.NonprincipalTube.WeightedBound.of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.of_le

#check TopComb.NonprincipalTube.WeightedBound.norm_le
/-- info: 'TopComb.NonprincipalTube.WeightedBound.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.norm_le

#check TopComb.NonprincipalTube.weightedBound_zero
/-- info: 'TopComb.NonprincipalTube.weightedBound_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.weightedBound_zero

#check TopComb.NonprincipalTube.weightedBound_succ
/-- info: 'TopComb.NonprincipalTube.weightedBound_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.weightedBound_succ

#check TopComb.NonprincipalTube.WeightedBound.fderiv
/-- info: 'TopComb.NonprincipalTube.WeightedBound.fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.fderiv

#check TopComb.NonprincipalTube.WeightedBound.congr
/-- info: 'TopComb.NonprincipalTube.WeightedBound.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.congr

#check TopComb.NonprincipalTube.weightedBound_const_zero
/-- info: 'TopComb.NonprincipalTube.weightedBound_const_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.weightedBound_const_zero

#check TopComb.NonprincipalTube.WeightedBound.add
/-- info: 'TopComb.NonprincipalTube.WeightedBound.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.add

#check TopComb.NonprincipalTube.WeightedBound.sum
/-- info: 'TopComb.NonprincipalTube.WeightedBound.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.sum

#check TopComb.NonprincipalTube.WeightedBound.bilinear
/-- info: 'TopComb.NonprincipalTube.WeightedBound.bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.bilinear

#check TopComb.NonprincipalTube.WeightedBound.clm_comp
/-- info: 'TopComb.NonprincipalTube.WeightedBound.clm_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.clm_comp

#check TopComb.NonprincipalTube.WeightedBound.mono_order
/-- info: 'TopComb.NonprincipalTube.WeightedBound.mono_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.mono_order

#check TopComb.NonprincipalTube.WeightedBound.mono_weight
/-- info: 'TopComb.NonprincipalTube.WeightedBound.mono_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.mono_weight

#check TopComb.NonprincipalTube.exists_norm_iteratedFDeriv_le
/-- info: 'TopComb.NonprincipalTube.exists_norm_iteratedFDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_norm_iteratedFDeriv_le

#check TopComb.NonprincipalTube.weightedBound_of_contDiffOn
/-- info: 'TopComb.NonprincipalTube.weightedBound_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.weightedBound_of_contDiffOn

#check TopComb.NonprincipalTube.weightedBound_one_of_contDiffOn
/-- info: 'TopComb.NonprincipalTube.weightedBound_one_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.weightedBound_one_of_contDiffOn

#check TopComb.NonprincipalTube.WeightedBound.inv
/-- info: 'TopComb.NonprincipalTube.WeightedBound.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.WeightedBound.inv

#check TopComb.NonprincipalTube.flatCurve
/-- info: 'TopComb.NonprincipalTube.flatCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.flatCurve

#check TopComb.NonprincipalTube.flatCurve_of_nonpos
/-- info: 'TopComb.NonprincipalTube.flatCurve_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.flatCurve_of_nonpos

#check TopComb.NonprincipalTube.flatCurve_of_pos
/-- info: 'TopComb.NonprincipalTube.flatCurve_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.flatCurve_of_pos

#check TopComb.NonprincipalTube.flatTerm
/-- info: 'TopComb.NonprincipalTube.flatTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.flatTerm

#check TopComb.NonprincipalTube.tendsto_eval_mul_exp
/-- info: 'TopComb.NonprincipalTube.tendsto_eval_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.tendsto_eval_mul_exp

#check TopComb.NonprincipalTube.tendsto_flatTerm
/-- info: 'TopComb.NonprincipalTube.tendsto_flatTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.tendsto_flatTerm

#check TopComb.NonprincipalTube.hasDerivAt_flatTerm
/-- info: 'TopComb.NonprincipalTube.hasDerivAt_flatTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.hasDerivAt_flatTerm

#check TopComb.NonprincipalTube.contDiffOn_flatTerm
/-- info: 'TopComb.NonprincipalTube.contDiffOn_flatTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.contDiffOn_flatTerm

#check TopComb.NonprincipalTube.contDiffOn_flatCurve
/-- info: 'TopComb.NonprincipalTube.contDiffOn_flatCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.contDiffOn_flatCurve

#check TopComb.NonprincipalTube.exists_uniform_lipschitz
/-- info: 'TopComb.NonprincipalTube.exists_uniform_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_uniform_lipschitz

#check TopComb.NonprincipalTube.exists_norm_sub_le
/-- info: 'TopComb.NonprincipalTube.exists_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_norm_sub_le

#check TopComb.NonprincipalTube.exists_norm_sub_fderiv_le
/-- info: 'TopComb.NonprincipalTube.exists_norm_sub_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_norm_sub_fderiv_le

#check TopComb.NonprincipalTube.exists_scale
/-- info: 'TopComb.NonprincipalTube.exists_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_scale

#check TopComb.NonprincipalTube.exists_displacement_closure_le
/-- info: 'TopComb.NonprincipalTube.exists_displacement_closure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_displacement_closure_le

#check TopComb.NonprincipalTube.exists_sub_mean
/-- info: 'TopComb.NonprincipalTube.exists_sub_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_sub_mean

#check TopComb.NonprincipalTube.InvariantRetraction
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction

#check TopComb.NonprincipalTube.InvariantRetraction.smul_mem_base
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.smul_mem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.smul_mem_base

#check TopComb.NonprincipalTube.InvariantRetraction.differentiableAt
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.differentiableAt

#check TopComb.NonprincipalTube.InvariantRetraction.fderiv_equivariant
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.fderiv_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.fderiv_equivariant

#check TopComb.NonprincipalTube.InvariantRetraction.exists_direction
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.exists_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.exists_direction

#check TopComb.NonprincipalTube.disp
/-- info: 'TopComb.NonprincipalTube.disp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.disp

#check TopComb.NonprincipalTube.displacementProd
/-- info: 'TopComb.NonprincipalTube.displacementProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.displacementProd

#check TopComb.NonprincipalTube.logForm
/-- info: 'TopComb.NonprincipalTube.logForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.logForm

#check TopComb.NonprincipalTube.leastDisp
/-- info: 'TopComb.NonprincipalTube.leastDisp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.leastDisp

#check TopComb.NonprincipalTube.displacementProd_nonneg
/-- info: 'TopComb.NonprincipalTube.displacementProd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.displacementProd_nonneg

#check TopComb.NonprincipalTube.displacementProd_eq_zero_iff
/-- info: 'TopComb.NonprincipalTube.displacementProd_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.displacementProd_eq_zero_iff

#check TopComb.NonprincipalTube.displacementProd_pos_iff
/-- info: 'TopComb.NonprincipalTube.displacementProd_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.displacementProd_pos_iff

#check TopComb.NonprincipalTube.leastDisp_le_one
/-- info: 'TopComb.NonprincipalTube.leastDisp_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.leastDisp_le_one

#check TopComb.NonprincipalTube.leastDisp_le
/-- info: 'TopComb.NonprincipalTube.leastDisp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.leastDisp_le

#check TopComb.NonprincipalTube.leastDisp_nonneg
/-- info: 'TopComb.NonprincipalTube.leastDisp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.leastDisp_nonneg

#check TopComb.NonprincipalTube.leastDisp_pos
/-- info: 'TopComb.NonprincipalTube.leastDisp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.leastDisp_pos

#check TopComb.NonprincipalTube.exists_eq_leastDisp
/-- info: 'TopComb.NonprincipalTube.exists_eq_leastDisp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_eq_leastDisp

#check TopComb.NonprincipalTube.leastDisp_pow_le
/-- info: 'TopComb.NonprincipalTube.leastDisp_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.leastDisp_pow_le

#check TopComb.NonprincipalTube.disp_conj
/-- info: 'TopComb.NonprincipalTube.disp_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.disp_conj

#check TopComb.NonprincipalTube.sum_conj
/-- info: 'TopComb.NonprincipalTube.sum_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.sum_conj

#check TopComb.NonprincipalTube.prod_conj
/-- info: 'TopComb.NonprincipalTube.prod_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.prod_conj

#check TopComb.NonprincipalTube.rieszMap
/-- info: 'TopComb.NonprincipalTube.rieszMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.rieszMap

#check TopComb.NonprincipalTube.logGrad
/-- info: 'TopComb.NonprincipalTube.logGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.logGrad

#check TopComb.NonprincipalTube.eulerField
/-- info: 'TopComb.NonprincipalTube.eulerField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.eulerField

#check TopComb.NonprincipalTube.iterField
/-- info: 'TopComb.NonprincipalTube.iterField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.iterField

#check TopComb.NonprincipalTube.positiveSet
/-- info: 'TopComb.NonprincipalTube.positiveSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.positiveSet

#check TopComb.NonprincipalTube.regularSet
/-- info: 'TopComb.NonprincipalTube.regularSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.regularSet

#check TopComb.NonprincipalTube.inner_logGrad
/-- info: 'TopComb.NonprincipalTube.inner_logGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.inner_logGrad

#check TopComb.NonprincipalTube.norm_logGrad
/-- info: 'TopComb.NonprincipalTube.norm_logGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.norm_logGrad

#check TopComb.NonprincipalTube.iterField_one
/-- info: 'TopComb.NonprincipalTube.iterField_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.iterField_one

#check TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_disp
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_disp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_disp

#check TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_displacementProd
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_displacementProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_displacementProd

#check TopComb.NonprincipalTube.InvariantRetraction.fderiv_disp
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.fderiv_disp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.fderiv_disp

#check TopComb.NonprincipalTube.InvariantRetraction.isOpen_positiveSet
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.isOpen_positiveSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.isOpen_positiveSet

#check TopComb.NonprincipalTube.InvariantRetraction.disp_ne_zero
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.disp_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.disp_ne_zero

#check TopComb.NonprincipalTube.InvariantRetraction.hasFDerivAt_displacementProd
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.hasFDerivAt_displacementProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.hasFDerivAt_displacementProd

#check TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_logForm
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_logForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_logForm

#check TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_logGrad
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_logGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_logGrad

#check TopComb.NonprincipalTube.InvariantRetraction.isOpen_regularSet
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.isOpen_regularSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.isOpen_regularSet

#check TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_eulerField
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_eulerField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_eulerField

#check TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_iterField
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_iterField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.contDiffOn_iterField

#check TopComb.NonprincipalTube.InvariantRetraction.disp_of_mem
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.disp_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.disp_of_mem

#check TopComb.NonprincipalTube.InvariantRetraction.fderiv_fderiv
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.fderiv_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.fderiv_fderiv

#check TopComb.NonprincipalTube.InvariantRetraction.logForm_fderiv
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.logForm_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.logForm_fderiv

#check TopComb.NonprincipalTube.InvariantRetraction.logForm_eulerField
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.logForm_eulerField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.logForm_eulerField

#check TopComb.NonprincipalTube.InvariantRetraction.fderiv_eulerField
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.fderiv_eulerField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.fderiv_eulerField

#check TopComb.NonprincipalTube.InvariantRetraction.displacementProd_conj
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.displacementProd_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.displacementProd_conj

#check TopComb.NonprincipalTube.InvariantRetraction.inner_map_map
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.inner_map_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.inner_map_map

#check TopComb.NonprincipalTube.InvariantRetraction.logForm_conj
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.logForm_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.logForm_conj

#check TopComb.NonprincipalTube.InvariantRetraction.logGrad_conj
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.logGrad_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.logGrad_conj

#check TopComb.NonprincipalTube.InvariantRetraction.eulerField_conj
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.eulerField_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.eulerField_conj

#check TopComb.NonprincipalTube.InvariantRetraction.exists_le_norm_logForm
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.exists_le_norm_logForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.exists_le_norm_logForm

#check TopComb.NonprincipalTube.InvariantRetraction.weightedBound_logForm
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.weightedBound_logForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.weightedBound_logForm

#check TopComb.NonprincipalTube.InvariantRetraction.weightedBound_iterField
/-- info: 'TopComb.NonprincipalTube.InvariantRetraction.weightedBound_iterField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.InvariantRetraction.weightedBound_iterField

#check TopComb.NonprincipalTube.fixedBase
/-- info: 'TopComb.NonprincipalTube.fixedBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.fixedBase

#check TopComb.NonprincipalTube.IsRegularNear
/-- info: 'TopComb.NonprincipalTube.IsRegularNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsRegularNear

#check TopComb.NonprincipalTube.CutoffField
/-- info: 'TopComb.NonprincipalTube.CutoffField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField

#check TopComb.NonprincipalTube.mem_iff_conj_mem
/-- info: 'TopComb.NonprincipalTube.mem_iff_conj_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.mem_iff_conj_mem

#check TopComb.NonprincipalTube.smul_mem_fixedBase
/-- info: 'TopComb.NonprincipalTube.smul_mem_fixedBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.smul_mem_fixedBase

#check TopComb.NonprincipalTube.isClosed_fixedBase
/-- info: 'TopComb.NonprincipalTube.isClosed_fixedBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.isClosed_fixedBase

#check TopComb.NonprincipalTube.mem_regularSet
/-- info: 'TopComb.NonprincipalTube.mem_regularSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.mem_regularSet

#check TopComb.NonprincipalTube.exists_isRegularNear
/-- info: 'TopComb.NonprincipalTube.exists_isRegularNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_isRegularNear

#check TopComb.NonprincipalTube.exists_cutoffField
/-- info: 'TopComb.NonprincipalTube.exists_cutoffField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_cutoffField

#check TopComb.NonprincipalTube.CutoffField.flow
/-- info: 'TopComb.NonprincipalTube.CutoffField.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.flow

#check TopComb.NonprincipalTube.CutoffField.flow_zero
/-- info: 'TopComb.NonprincipalTube.CutoffField.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.flow_zero

#check TopComb.NonprincipalTube.CutoffField.hasDerivAt_flow
/-- info: 'TopComb.NonprincipalTube.CutoffField.hasDerivAt_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.hasDerivAt_flow

#check TopComb.NonprincipalTube.CutoffField.contDiff_flow
/-- info: 'TopComb.NonprincipalTube.CutoffField.contDiff_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.contDiff_flow

#check TopComb.NonprincipalTube.CutoffField.flow_smul
/-- info: 'TopComb.NonprincipalTube.CutoffField.flow_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.flow_smul

#check TopComb.NonprincipalTube.CutoffField.fderiv_toFun
/-- info: 'TopComb.NonprincipalTube.CutoffField.fderiv_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.fderiv_toFun

#check TopComb.NonprincipalTube.CutoffField.flow_mem
/-- info: 'TopComb.NonprincipalTube.CutoffField.flow_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.flow_mem

#check TopComb.NonprincipalTube.CutoffField.flow_mem_fixedBase
/-- info: 'TopComb.NonprincipalTube.CutoffField.flow_mem_fixedBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.flow_mem_fixedBase

#check TopComb.NonprincipalTube.CutoffField.hasDerivAt_displacementProd
/-- info: 'TopComb.NonprincipalTube.CutoffField.hasDerivAt_displacementProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.hasDerivAt_displacementProd

#check TopComb.NonprincipalTube.CutoffField.monotone_displacementProd
/-- info: 'TopComb.NonprincipalTube.CutoffField.monotone_displacementProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.monotone_displacementProd

#check TopComb.NonprincipalTube.CutoffField.antitone_displacementProd_mul_exp
/-- info: 'TopComb.NonprincipalTube.CutoffField.antitone_displacementProd_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.antitone_displacementProd_mul_exp

#check TopComb.NonprincipalTube.CutoffField.flow_spec
/-- info: 'TopComb.NonprincipalTube.CutoffField.flow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.flow_spec

#check TopComb.NonprincipalTube.mul_exp_mem_Icc
/-- info: 'TopComb.NonprincipalTube.mul_exp_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.mul_exp_mem_Icc

#check TopComb.NonprincipalTube.CutoffField.eq_flow
/-- info: 'TopComb.NonprincipalTube.CutoffField.eq_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.CutoffField.eq_flow

#check TopComb.NonprincipalTube.IsFlowLines
/-- info: 'TopComb.NonprincipalTube.IsFlowLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsFlowLines

#check TopComb.NonprincipalTube.exists_isFlowLines
/-- info: 'TopComb.NonprincipalTube.exists_isFlowLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_isFlowLines

#check TopComb.NonprincipalTube.exists_limit_of_exp_bound
/-- info: 'TopComb.NonprincipalTube.exists_limit_of_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_limit_of_exp_bound

#check TopComb.NonprincipalTube.IsEndPoint
/-- info: 'TopComb.NonprincipalTube.IsEndPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint

#check TopComb.NonprincipalTube.mul_exp_le_of_nonpos
/-- info: 'TopComb.NonprincipalTube.mul_exp_le_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.mul_exp_le_of_nonpos

#check TopComb.NonprincipalTube.exists_isEndPoint
/-- info: 'TopComb.NonprincipalTube.exists_isEndPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_isEndPoint

#check TopComb.NonprincipalTube.IsFlowLines.continuousWithinAt
/-- info: 'TopComb.NonprincipalTube.IsFlowLines.continuousWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsFlowLines.continuousWithinAt

#check TopComb.NonprincipalTube.IsEndPoint.tendsto
/-- info: 'TopComb.NonprincipalTube.IsEndPoint.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint.tendsto

#check TopComb.NonprincipalTube.IsEndPoint.mem
/-- info: 'TopComb.NonprincipalTube.IsEndPoint.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint.mem

#check TopComb.NonprincipalTube.IsEndPoint.flow
/-- info: 'TopComb.NonprincipalTube.IsEndPoint.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint.flow

#check TopComb.NonprincipalTube.IsEndPoint.smul
/-- info: 'TopComb.NonprincipalTube.IsEndPoint.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint.smul

#check TopComb.NonprincipalTube.IsEndPoint.continuousOn
/-- info: 'TopComb.NonprincipalTube.IsEndPoint.continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint.continuousOn

#check TopComb.NonprincipalTube.IsEndPoint.continuousOn_flatCurve
/-- info: 'TopComb.NonprincipalTube.IsEndPoint.continuousOn_flatCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsEndPoint.continuousOn_flatCurve

#check TopComb.NonprincipalTube.fixedLocus
/-- info: 'TopComb.NonprincipalTube.fixedLocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.fixedLocus

#check TopComb.NonprincipalTube.IsFoliatedTube
/-- info: 'TopComb.NonprincipalTube.IsFoliatedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.IsFoliatedTube

#check TopComb.NonprincipalTube.Realization
/-- info: 'TopComb.NonprincipalTube.Realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization

#check TopComb.NonprincipalTube.Realization.apply_retract
/-- info: 'TopComb.NonprincipalTube.Realization.apply_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization.apply_retract

#check TopComb.NonprincipalTube.Realization.mem_fixedBase_iff
/-- info: 'TopComb.NonprincipalTube.Realization.mem_fixedBase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization.mem_fixedBase_iff

#check TopComb.NonprincipalTube.Realization.retract_mem
/-- info: 'TopComb.NonprincipalTube.Realization.retract_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization.retract_mem

#check TopComb.NonprincipalTube.Realization.retract_smul
/-- info: 'TopComb.NonprincipalTube.Realization.retract_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization.retract_smul

#check TopComb.NonprincipalTube.Realization.contMDiffWithinAt_flow
/-- info: 'TopComb.NonprincipalTube.Realization.contMDiffWithinAt_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization.contMDiffWithinAt_flow

#check TopComb.NonprincipalTube.Realization.isFoliatedTube
/-- info: 'TopComb.NonprincipalTube.Realization.isFoliatedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.Realization.isFoliatedTube

#check TopComb.NonprincipalTube.exists_isFoliatedTube
/-- info: 'TopComb.NonprincipalTube.exists_isFoliatedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NonprincipalTube.exists_isFoliatedTube
