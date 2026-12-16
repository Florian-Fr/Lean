module

import TopComb.CompactLie.KernelOperator
import TopComb.CompactLie.RepresentativeCoeff
import TopComb.CompactLie.Approximation

/-! # Axiom audit of the library: approximation by representations

Prints the statements of `TopComb.CompactLie.KernelOperator`,
`TopComb.CompactLie.RepresentativeCoeff` and `TopComb.CompactLie.Approximation` (Lemma 0.4.1 and
Theorems 0.4.2 and 0.4.3 of Bredon's *Introduction to Compact Transformation Groups*) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/CompactLieApproximation.lean`. -/

#check TopComb.integrable_haarProb
/-- info: 'TopComb.integrable_haarProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integrable_haarProb

#check TopComb.kernelOperator
/-- info: 'TopComb.kernelOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperator

#check TopComb.kernelOperator_apply
/-- info: 'TopComb.kernelOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperator_apply

#check TopComb.kernelOperator_comp_mulRight
/-- info: 'TopComb.kernelOperator_comp_mulRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperator_comp_mulRight

#check TopComb.kernelOperator_comp_clm
/-- info: 'TopComb.kernelOperator_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperator_comp_clm

#check TopComb.kernelOperator_comp_mulLeft
/-- info: 'TopComb.kernelOperator_comp_mulLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperator_comp_mulLeft

#check TopComb.contRepresentationOfGL
/-- info: 'TopComb.contRepresentationOfGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepresentationOfGL

#check TopComb.contRepresentationOfGL_apply
/-- info: 'TopComb.contRepresentationOfGL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepresentationOfGL_apply

#check TopComb.continuous_toContinuousLinearMap_toLin'
/-- info: 'TopComb.continuous_toContinuousLinearMap_toLin'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_toContinuousLinearMap_toLin'

#check TopComb.continuous_contRepresentationOfGL
/-- info: 'TopComb.continuous_contRepresentationOfGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_contRepresentationOfGL

#check TopComb.glHomOfContRepresentation
/-- info: 'TopComb.glHomOfContRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glHomOfContRepresentation

#check TopComb.glHomOfContRepresentation_mulVec
/-- info: 'TopComb.glHomOfContRepresentation_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glHomOfContRepresentation_mulVec

#check TopComb.coe_glHomOfContRepresentation
/-- info: 'TopComb.coe_glHomOfContRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_glHomOfContRepresentation

#check TopComb.continuous_glHomOfContRepresentation
/-- info: 'TopComb.continuous_glHomOfContRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_glHomOfContRepresentation

#check TopComb.exists_glHom_of_contRepresentation
/-- info: 'TopComb.exists_glHom_of_contRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glHom_of_contRepresentation

#check TopComb.exists_intertwining_average
/-- info: 'TopComb.exists_intertwining_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_intertwining_average

#check TopComb.IsRepCoeff
/-- info: 'TopComb.IsRepCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRepCoeff

#check TopComb.contRepresentationProd
/-- info: 'TopComb.contRepresentationProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepresentationProd

#check TopComb.contRepresentationProd_apply
/-- info: 'TopComb.contRepresentationProd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepresentationProd_apply

#check TopComb.continuous_contRepresentationProd
/-- info: 'TopComb.continuous_contRepresentationProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_contRepresentationProd

#check TopComb.isRepCoeff_zero
/-- info: 'TopComb.isRepCoeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRepCoeff_zero

#check TopComb.IsRepCoeff.comp
/-- info: 'TopComb.IsRepCoeff.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRepCoeff.comp

#check TopComb.IsRepCoeff.add
/-- info: 'TopComb.IsRepCoeff.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRepCoeff.add

#check TopComb.IsRepCoeff.sum
/-- info: 'TopComb.IsRepCoeff.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRepCoeff.sum

#check TopComb.isRepCoeff_of_mem_representativeSubmodule
/-- info: 'TopComb.isRepCoeff_of_mem_representativeSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRepCoeff_of_mem_representativeSubmodule

#check TopComb.exists_isRepCoeff_dist_lt
/-- info: 'TopComb.exists_isRepCoeff_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isRepCoeff_dist_lt

#check TopComb.exists_contRepresentation_isotropy_subset
/-- info: 'TopComb.exists_contRepresentation_isotropy_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contRepresentation_isotropy_subset

#check TopComb.exists_glHom_isotropy_subset
/-- info: 'TopComb.exists_glHom_isotropy_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glHom_isotropy_subset

#check TopComb.exists_intertwining_dist_lt
/-- info: 'TopComb.exists_intertwining_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_intertwining_dist_lt

#check TopComb.exists_intertwining_surjective
/-- info: 'TopComb.exists_intertwining_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_intertwining_surjective

#check TopComb.exists_glHom_restrict_equiv
/-- info: 'TopComb.exists_glHom_restrict_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glHom_restrict_equiv
