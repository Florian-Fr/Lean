module

import TopComb.TransformationGroups.LinearCone

/-! # Axiom audit of the library: linear actions are conical

Prints the results of `TopComb.TransformationGroups.LinearCone` (the open cone structure of the
orbit space of a linear isometric action, metrizable orbit spaces, and Corollaries II.8.4 and II.8.5
of Bredon's *Introduction to Compact Transformation Groups*), and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/LinearCone.lean`. -/

#check TopComb.OpenCone.exists_radius_lt_subset
/-- info: 'TopComb.OpenCone.exists_radius_lt_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.exists_radius_lt_subset

#check TopComb.OpenCone.not_isOpen_singleton_mk_zero
/-- info: 'TopComb.OpenCone.not_isOpen_singleton_mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.not_isOpen_singleton_mk_zero

#check TopComb.OpenCone.isEmbedding_mk_one
/-- info: 'TopComb.OpenCone.isEmbedding_mk_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isEmbedding_mk_one

#check TopComb.OpenCone.metrizableSpace_of_homeomorph
/-- info: 'TopComb.OpenCone.metrizableSpace_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.metrizableSpace_of_homeomorph

#check TopComb.IsLinearIsometricAction.smul_zero
/-- info: 'TopComb.IsLinearIsometricAction.smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.smul_zero

#check TopComb.IsLinearIsometricAction.smul_ne_zero
/-- info: 'TopComb.IsLinearIsometricAction.smul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.smul_ne_zero

#check TopComb.IsLinearIsometricAction.mem_sphere_iff
/-- info: 'TopComb.IsLinearIsometricAction.mem_sphere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.mem_sphere_iff

#check TopComb.IsLinearIsometricAction.norm_coe_sphere
/-- info: 'TopComb.IsLinearIsometricAction.norm_coe_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.norm_coe_sphere

#check TopComb.IsLinearIsometricAction.inv_norm_smul_mem_sphere
/-- info: 'TopComb.IsLinearIsometricAction.inv_norm_smul_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.inv_norm_smul_mem_sphere

#check TopComb.IsLinearIsometricAction.coe_sphereProj
/-- info: 'TopComb.IsLinearIsometricAction.coe_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.coe_sphereProj

#check TopComb.IsLinearIsometricAction.norm_smul_sphereProj
/-- info: 'TopComb.IsLinearIsometricAction.norm_smul_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.norm_smul_sphereProj

#check TopComb.IsLinearIsometricAction.sphereProj_smul
/-- info: 'TopComb.IsLinearIsometricAction.sphereProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.sphereProj_smul

#check TopComb.IsLinearIsometricAction.sphereProj_coe_smul
/-- info: 'TopComb.IsLinearIsometricAction.sphereProj_coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.sphereProj_coe_smul

#check TopComb.IsLinearIsometricAction.continuousAt_sphereProj
/-- info: 'TopComb.IsLinearIsometricAction.continuousAt_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.continuousAt_sphereProj

#check TopComb.IsLinearIsometricAction.stabilizer_sphereProj
/-- info: 'TopComb.IsLinearIsometricAction.stabilizer_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.stabilizer_sphereProj

#check TopComb.IsLinearIsometricAction.radius_coneFun
/-- info: 'TopComb.IsLinearIsometricAction.radius_coneFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.radius_coneFun

#check TopComb.IsLinearIsometricAction.coneFun_smul
/-- info: 'TopComb.IsLinearIsometricAction.coneFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.coneFun_smul

#check TopComb.IsLinearIsometricAction.coneFun_coe_smul
/-- info: 'TopComb.IsLinearIsometricAction.coneFun_coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.coneFun_coe_smul

#check TopComb.IsLinearIsometricAction.coneMap_mk
/-- info: 'TopComb.IsLinearIsometricAction.coneMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.coneMap_mk

#check TopComb.IsLinearIsometricAction.coneMap_bijective
/-- info: 'TopComb.IsLinearIsometricAction.coneMap_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.coneMap_bijective

#check TopComb.IsLinearIsometricAction.metrizableSpace_sphereQuotient
/-- info: 'TopComb.IsLinearIsometricAction.metrizableSpace_sphereQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.metrizableSpace_sphereQuotient

#check TopComb.IsLinearIsometricAction.hereditarilyParacompact_sphereQuotient
/-- info: 'TopComb.IsLinearIsometricAction.hereditarilyParacompact_sphereQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.hereditarilyParacompact_sphereQuotient

#check TopComb.IsLinearIsometricAction.continuous_coneFun
/-- info: 'TopComb.IsLinearIsometricAction.continuous_coneFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.continuous_coneFun

#check TopComb.IsLinearIsometricAction.continuous_coneEquiv_symm
/-- info: 'TopComb.IsLinearIsometricAction.continuous_coneEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.continuous_coneEquiv_symm

#check TopComb.IsLinearIsometricAction.coneHomeomorph_mk
/-- info: 'TopComb.IsLinearIsometricAction.coneHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.coneHomeomorph_mk

#check TopComb.IsLinearIsometricAction.isConicalCollapse_coneHomeomorph
/-- info: 'TopComb.IsLinearIsometricAction.isConicalCollapse_coneHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.isConicalCollapse_coneHomeomorph

#check TopComb.isConicalCollapse_of_isConical
/-- info: 'TopComb.isConicalCollapse_of_isConical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConicalCollapse_of_isConical

#check TopComb.metrizableSpace_orbitRel_quotient
/-- info: 'TopComb.metrizableSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_orbitRel_quotient

#check TopComb.ballMap_apply
/-- info: 'TopComb.ballMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballMap_apply

#check TopComb.ballMap_zero
/-- info: 'TopComb.ballMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballMap_zero

#check TopComb.isOpenEmbedding_ballMap
/-- info: 'TopComb.isOpenEmbedding_ballMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_ballMap

#check TopComb.ballMap_mem_ball
/-- info: 'TopComb.ballMap_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballMap_mem_ball

#check TopComb.IsLinearIsometricAction.ballMap_smul
/-- info: 'TopComb.IsLinearIsometricAction.ballMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearIsometricAction.ballMap_smul

#check TopComb.exists_equivariantHomeomorph_of_isConical_of_chart
/-- info: 'TopComb.exists_equivariantHomeomorph_of_isConical_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_of_isConical_of_chart

#check TopComb.exists_homeomorph_of_isConical_of_contRepresentation
/-- info: 'TopComb.exists_homeomorph_of_isConical_of_contRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_isConical_of_contRepresentation

#check TopComb.IsConical.not_isOpen_singleton
/-- info: 'TopComb.IsConical.not_isOpen_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConical.not_isOpen_singleton

#check TopComb.IsConical.metrizableSpace
/-- info: 'TopComb.IsConical.metrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConical.metrizableSpace

#check TopComb.conjMulAction_smul
/-- info: 'TopComb.conjMulAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjMulAction_smul

#check TopComb.continuousSMul_conjMulAction
/-- info: 'TopComb.continuousSMul_conjMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_conjMulAction

#check TopComb.isLinearIsometricAction_conjMulAction
/-- info: 'TopComb.isLinearIsometricAction_conjMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearIsometricAction_conjMulAction

#check TopComb.conjMulAction_smul_centre
/-- info: 'TopComb.conjMulAction_smul_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjMulAction_smul_centre

#check TopComb.nonempty_equivariantHomeomorph_twistedProduct_of_isConical
/-- info: 'TopComb.nonempty_equivariantHomeomorph_twistedProduct_of_isConical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantHomeomorph_twistedProduct_of_isConical
