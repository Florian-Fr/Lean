module

import TopComb.BrieskornFibres.CollaredInterior
import TopComb.BrieskornFibres.CyclicForms
import TopComb.BrieskornFibres.SemifreeFamily

/-! # Axiom audit of the library: Brieskorn fibres with circle actions

Prints the results on the compact fibres of the polynomials `x³ + y^{6j - 1} + ∑ zᵢ²`, their index
and their circle actions, used for Section VI.9 of Bredon's *Introduction to Compact Transformation
Groups*, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/BrieskornFibres.lean`. -/

#check TopComb.BrieskornFibres.exists_collaredInterior
/-- info: 'TopComb.BrieskornFibres.exists_collaredInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_collaredInterior

#check TopComb.BrieskornFibres.dist_pushIn_pos
/-- info: 'TopComb.BrieskornFibres.dist_pushIn_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.dist_pushIn_pos

#check TopComb.BrieskornFibres.interiorEquiv
/-- info: 'TopComb.BrieskornFibres.interiorEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.interiorEquiv

#check TopComb.WeightedCone.rePos
/-- info: 'TopComb.WeightedCone.rePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.rePos

#check TopComb.WeightedCone.isOpen_rePos
/-- info: 'TopComb.WeightedCone.isOpen_rePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isOpen_rePos

#check TopComb.WeightedCone.homotopic_of_family
/-- info: 'TopComb.WeightedCone.homotopic_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.homotopic_of_family

#check TopComb.WeightedCone.halfPart
/-- info: 'TopComb.WeightedCone.halfPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.halfPart

#check TopComb.WeightedCone.mem_rePos_addPow_two
/-- info: 'TopComb.WeightedCone.mem_rePos_addPow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.mem_rePos_addPow_two

#check TopComb.WeightedCone.shifted_bounds
/-- info: 'TopComb.WeightedCone.shifted_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.shifted_bounds

#check TopComb.WeightedCone.contractibleSpace_halfPart
/-- info: 'TopComb.WeightedCone.contractibleSpace_halfPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.contractibleSpace_halfPart

#check TopComb.WeightedCone.midEquiv
/-- info: 'TopComb.WeightedCone.midEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.midEquiv

#check TopComb.WeightedCone.isConnBelow_rePos_addPow_two
/-- info: 'TopComb.WeightedCone.isConnBelow_rePos_addPow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConnBelow_rePos_addPow_two

#check TopComb.WeightedCone.mem_rePos_addPow
/-- info: 'TopComb.WeightedCone.mem_rePos_addPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.mem_rePos_addPow

#check TopComb.WeightedCone.isConnBelow_rePos_addPow
/-- info: 'TopComb.WeightedCone.isConnBelow_rePos_addPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConnBelow_rePos_addPow

#check TopComb.WeightedCone.rePosHomeomorph
/-- info: 'TopComb.WeightedCone.rePosHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.rePosHomeomorph

#check TopComb.WeightedCone.splitRePos
/-- info: 'TopComb.WeightedCone.splitRePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.splitRePos

#check TopComb.WeightedCone.nonempty_rePos_brieskorn
/-- info: 'TopComb.WeightedCone.nonempty_rePos_brieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.nonempty_rePos_brieskorn

#check TopComb.WeightedCone.isConnBelow_rePos_brieskorn
/-- info: 'TopComb.WeightedCone.isConnBelow_rePos_brieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConnBelow_rePos_brieskorn

#check TopComb.BrieskornFibres.contMDiff_sublevel_of_val
/-- info: 'TopComb.BrieskornFibres.contMDiff_sublevel_of_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_sublevel_of_val

#check TopComb.BrieskornFibres.contMDiff_sublevel_iff
/-- info: 'TopComb.BrieskornFibres.contMDiff_sublevel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_sublevel_iff

#check TopComb.BrieskornFibres.poly
/-- info: 'TopComb.BrieskornFibres.poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly

#check TopComb.BrieskornFibres.topExp
/-- info: 'TopComb.BrieskornFibres.topExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.topExp

#check TopComb.BrieskornFibres.fibreFun
/-- info: 'TopComb.BrieskornFibres.fibreFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fibreFun

#check TopComb.BrieskornFibres.openFibre
/-- info: 'TopComb.BrieskornFibres.openFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.openFibre

#check TopComb.BrieskornFibres.OpenFibre
/-- info: 'TopComb.BrieskornFibres.OpenFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.OpenFibre

#check TopComb.BrieskornFibres.Fibre
/-- info: 'TopComb.BrieskornFibres.Fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre

#check TopComb.BrieskornFibres.Fibre.val
/-- info: 'TopComb.BrieskornFibres.Fibre.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.val

#check TopComb.BrieskornFibres.Fibre.ext
/-- info: 'TopComb.BrieskornFibres.Fibre.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.ext

#check TopComb.BrieskornFibres.Fibre.continuous_val
/-- info: 'TopComb.BrieskornFibres.Fibre.continuous_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.continuous_val

#check TopComb.BrieskornFibres.Fibre.isEmbedding_val
/-- info: 'TopComb.BrieskornFibres.Fibre.isEmbedding_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.isEmbedding_val

#check TopComb.BrieskornFibres.mem_openFibre
/-- info: 'TopComb.BrieskornFibres.mem_openFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mem_openFibre

#check TopComb.BrieskornFibres.Fibre.poly_eq
/-- info: 'TopComb.BrieskornFibres.Fibre.poly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.poly_eq

#check TopComb.BrieskornFibres.Fibre.norm_sq_le
/-- info: 'TopComb.BrieskornFibres.Fibre.norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.norm_sq_le

#check TopComb.BrieskornFibres.Fibre.norm_le
/-- info: 'TopComb.BrieskornFibres.Fibre.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.norm_le

#check TopComb.BrieskornFibres.Fibre.mk
/-- info: 'TopComb.BrieskornFibres.Fibre.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.mk

#check TopComb.BrieskornFibres.Fibre.val_mk
/-- info: 'TopComb.BrieskornFibres.Fibre.val_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.val_mk

#check TopComb.BrieskornFibres.continuous_poly
/-- info: 'TopComb.BrieskornFibres.continuous_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_poly

#check TopComb.BrieskornFibres.isClosed_openFibre
/-- info: 'TopComb.BrieskornFibres.isClosed_openFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isClosed_openFibre

#check TopComb.BrieskornFibres.polyDeriv
/-- info: 'TopComb.BrieskornFibres.polyDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv

#check TopComb.BrieskornFibres.polyDeriv_apply
/-- info: 'TopComb.BrieskornFibres.polyDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_apply

#check TopComb.BrieskornFibres.hasFDerivAt_poly
/-- info: 'TopComb.BrieskornFibres.hasFDerivAt_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.hasFDerivAt_poly

#check TopComb.BrieskornFibres.radFactor
/-- info: 'TopComb.BrieskornFibres.radFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.radFactor

#check TopComb.BrieskornFibres.radDeriv
/-- info: 'TopComb.BrieskornFibres.radDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.radDeriv

#check TopComb.BrieskornFibres.radDeriv_apply
/-- info: 'TopComb.BrieskornFibres.radDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.radDeriv_apply

#check TopComb.BrieskornFibres.fibreDeriv
/-- info: 'TopComb.BrieskornFibres.fibreDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fibreDeriv

#check TopComb.BrieskornFibres.fibreDeriv_apply
/-- info: 'TopComb.BrieskornFibres.fibreDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fibreDeriv_apply

#check TopComb.BrieskornFibres.hasFDerivAt_fibreFun
/-- info: 'TopComb.BrieskornFibres.hasFDerivAt_fibreFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.hasFDerivAt_fibreFun

#check TopComb.BrieskornFibres.contDiff_poly
/-- info: 'TopComb.BrieskornFibres.contDiff_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contDiff_poly

#check TopComb.BrieskornFibres.contDiff_fibreFun
/-- info: 'TopComb.BrieskornFibres.contDiff_fibreFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contDiff_fibreFun

#check TopComb.BrieskornFibres.euler
/-- info: 'TopComb.BrieskornFibres.euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.euler

#check TopComb.BrieskornFibres.polyDeriv_euler
/-- info: 'TopComb.BrieskornFibres.polyDeriv_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_euler

#check TopComb.BrieskornFibres.topExp_pos
/-- info: 'TopComb.BrieskornFibres.topExp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.topExp_pos

#check TopComb.BrieskornFibres.le_topExp
/-- info: 'TopComb.BrieskornFibres.le_topExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.le_topExp

#check TopComb.BrieskornFibres.one_le_topExp_mul
/-- info: 'TopComb.BrieskornFibres.one_le_topExp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.one_le_topExp_mul

#check TopComb.BrieskornFibres.le_radDeriv_euler
/-- info: 'TopComb.BrieskornFibres.le_radDeriv_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.le_radDeriv_euler

#check TopComb.BrieskornFibres.surjective_polyDeriv
/-- info: 'TopComb.BrieskornFibres.surjective_polyDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.surjective_polyDeriv

#check TopComb.BrieskornFibres.ne_zero_of_mem_openFibre
/-- info: 'TopComb.BrieskornFibres.ne_zero_of_mem_openFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.ne_zero_of_mem_openFibre

#check TopComb.BrieskornFibres.surjective_fibreDeriv
/-- info: 'TopComb.BrieskornFibres.surjective_fibreDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.surjective_fibreDeriv

#check TopComb.BrieskornFibres.isRegularLevel_fibreFun
/-- info: 'TopComb.BrieskornFibres.isRegularLevel_fibreFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isRegularLevel_fibreFun

#check TopComb.BrieskornFibres.finrank_sub_finrank_complex
/-- info: 'TopComb.BrieskornFibres.finrank_sub_finrank_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.finrank_sub_finrank_complex

#check TopComb.BrieskornFibres.isRegularLevel
/-- info: 'TopComb.BrieskornFibres.isRegularLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isRegularLevel

#check TopComb.BrieskornFibres.contMDiff_coe_openFibre
/-- info: 'TopComb.BrieskornFibres.contMDiff_coe_openFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_coe_openFibre

#check TopComb.BrieskornFibres.contMDiff_openFibre_iff
/-- info: 'TopComb.BrieskornFibres.contMDiff_openFibre_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_openFibre_iff

#check TopComb.BrieskornFibres.injective_mfderiv_coe_and_range
/-- info: 'TopComb.BrieskornFibres.injective_mfderiv_coe_and_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.injective_mfderiv_coe_and_range

#check TopComb.BrieskornFibres.normSq
/-- info: 'TopComb.BrieskornFibres.normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.normSq

#check TopComb.BrieskornFibres.contMDiff_normSq
/-- info: 'TopComb.BrieskornFibres.contMDiff_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_normSq

#check TopComb.BrieskornFibres.mfderiv_normSq
/-- info: 'TopComb.BrieskornFibres.mfderiv_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mfderiv_normSq

#check TopComb.BrieskornFibres.surjective_of_apply_eq_one
/-- info: 'TopComb.BrieskornFibres.surjective_of_apply_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.surjective_of_apply_eq_one

#check TopComb.BrieskornFibres.isRegularValue_normSq
/-- info: 'TopComb.BrieskornFibres.isRegularValue_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isRegularValue_normSq

#check TopComb.BrieskornFibres.contMDiff_toOpenFibre
/-- info: 'TopComb.BrieskornFibres.contMDiff_toOpenFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_toOpenFibre

#check TopComb.BrieskornFibres.Fibre.contMDiff_val
/-- info: 'TopComb.BrieskornFibres.Fibre.contMDiff_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.contMDiff_val

#check TopComb.BrieskornFibres.Fibre.injective_mfderiv_val
/-- info: 'TopComb.BrieskornFibres.Fibre.injective_mfderiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.injective_mfderiv_val

#check TopComb.BrieskornFibres.fibreDeriv_mfderiv_val
/-- info: 'TopComb.BrieskornFibres.fibreDeriv_mfderiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fibreDeriv_mfderiv_val

#check TopComb.BrieskornFibres.contMDiff_fibre_iff
/-- info: 'TopComb.BrieskornFibres.contMDiff_fibre_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_fibre_iff

#check TopComb.BrieskornFibres.boundary_fibre
/-- info: 'TopComb.BrieskornFibres.boundary_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.boundary_fibre

#check TopComb.BrieskornFibres.mem_openFibre_of_mem_brieskornSet
/-- info: 'TopComb.BrieskornFibres.mem_openFibre_of_mem_brieskornSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mem_openFibre_of_mem_brieskornSet

#check TopComb.BrieskornFibres.boundaryIncl
/-- info: 'TopComb.BrieskornFibres.boundaryIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.boundaryIncl

#check TopComb.BrieskornFibres.val_boundaryIncl
/-- info: 'TopComb.BrieskornFibres.val_boundaryIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.val_boundaryIncl

#check TopComb.BrieskornFibres.mem_brieskornSet_of_norm
/-- info: 'TopComb.BrieskornFibres.mem_brieskornSet_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mem_brieskornSet_of_norm

#check TopComb.BrieskornFibres.contMDiff_boundaryIncl
/-- info: 'TopComb.BrieskornFibres.contMDiff_boundaryIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contMDiff_boundaryIncl

#check TopComb.BrieskornFibres.norm_sq_of_mem_boundary
/-- info: 'TopComb.BrieskornFibres.norm_sq_of_mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_sq_of_mem_boundary

#check TopComb.BrieskornFibres.boundaryIncl_mem_boundary
/-- info: 'TopComb.BrieskornFibres.boundaryIncl_mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.boundaryIncl_mem_boundary

#check TopComb.BrieskornFibres.boundaryEquiv
/-- info: 'TopComb.BrieskornFibres.boundaryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.boundaryEquiv

#check TopComb.BrieskornFibres.boundaryDiffeomorph
/-- info: 'TopComb.BrieskornFibres.boundaryDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.boundaryDiffeomorph

#check TopComb.BrieskornFibres.isSmoothEmbedding_boundaryIncl
/-- info: 'TopComb.BrieskornFibres.isSmoothEmbedding_boundaryIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isSmoothEmbedding_boundaryIncl

#check TopComb.BrieskornFibres.range_boundaryIncl
/-- info: 'TopComb.BrieskornFibres.range_boundaryIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.range_boundaryIncl

#check TopComb.BrieskornFibres.cone
/-- info: 'TopComb.BrieskornFibres.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cone

#check TopComb.BrieskornFibres.cone_scale_apply
/-- info: 'TopComb.BrieskornFibres.cone_scale_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cone_scale_apply

#check TopComb.BrieskornFibres.norm_sq_scale
/-- info: 'TopComb.BrieskornFibres.norm_sq_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_sq_scale

#check TopComb.BrieskornFibres.norm_sq_scale_le
/-- info: 'TopComb.BrieskornFibres.norm_sq_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_sq_scale_le

#check TopComb.BrieskornFibres.norm_sq_scale_lt
/-- info: 'TopComb.BrieskornFibres.norm_sq_scale_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_sq_scale_lt

#check TopComb.BrieskornFibres.scale_scale
/-- info: 'TopComb.BrieskornFibres.scale_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.scale_scale

#check TopComb.BrieskornFibres.level
/-- info: 'TopComb.BrieskornFibres.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.level

#check TopComb.BrieskornFibres.continuous_level
/-- info: 'TopComb.BrieskornFibres.continuous_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_level

#check TopComb.BrieskornFibres.level_lt
/-- info: 'TopComb.BrieskornFibres.level_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.level_lt

#check TopComb.BrieskornFibres.level_le
/-- info: 'TopComb.BrieskornFibres.level_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.level_le

#check TopComb.BrieskornFibres.exists_level_eq_one
/-- info: 'TopComb.BrieskornFibres.exists_level_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_level_eq_one

#check TopComb.BrieskornFibres.time
/-- info: 'TopComb.BrieskornFibres.time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.time

#check TopComb.BrieskornFibres.time_spec
/-- info: 'TopComb.BrieskornFibres.time_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.time_spec

#check TopComb.BrieskornFibres.time_eq
/-- info: 'TopComb.BrieskornFibres.time_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.time_eq

#check TopComb.BrieskornFibres.continuous_time
/-- info: 'TopComb.BrieskornFibres.continuous_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_time

#check TopComb.BrieskornFibres.poly_scale
/-- info: 'TopComb.BrieskornFibres.poly_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_scale

#check TopComb.BrieskornFibres.mem_openFibre_iff_level
/-- info: 'TopComb.BrieskornFibres.mem_openFibre_iff_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mem_openFibre_iff_level

#check TopComb.BrieskornFibres.Fibre.zero_le_re
/-- info: 'TopComb.BrieskornFibres.Fibre.zero_le_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.zero_le_re

#check TopComb.BrieskornFibres.Fibre.im_eq_zero
/-- info: 'TopComb.BrieskornFibres.Fibre.im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.im_eq_zero

#check TopComb.BrieskornFibres.Fibre.mem_posSet
/-- info: 'TopComb.BrieskornFibres.Fibre.mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Fibre.mem_posSet

#check TopComb.BrieskornFibres.fibreIncl
/-- info: 'TopComb.BrieskornFibres.fibreIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fibreIncl

#check TopComb.BrieskornFibres.scale_mem_posSet
/-- info: 'TopComb.BrieskornFibres.scale_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.scale_mem_posSet

#check TopComb.BrieskornFibres.scale_time_mem
/-- info: 'TopComb.BrieskornFibres.scale_time_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.scale_time_mem

#check TopComb.BrieskornFibres.norm_sq_scale_time_le
/-- info: 'TopComb.BrieskornFibres.norm_sq_scale_time_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_sq_scale_time_le

#check TopComb.BrieskornFibres.toFibre
/-- info: 'TopComb.BrieskornFibres.toFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toFibre

#check TopComb.BrieskornFibres.val_toFibre
/-- info: 'TopComb.BrieskornFibres.val_toFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.val_toFibre

#check TopComb.BrieskornFibres.time_val
/-- info: 'TopComb.BrieskornFibres.time_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.time_val

#check TopComb.BrieskornFibres.toFibre_fibreIncl
/-- info: 'TopComb.BrieskornFibres.toFibre_fibreIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toFibre_fibreIncl

#check TopComb.BrieskornFibres.time_scale
/-- info: 'TopComb.BrieskornFibres.time_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.time_scale

#check TopComb.BrieskornFibres.toFibre_scale
/-- info: 'TopComb.BrieskornFibres.toFibre_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toFibre_scale

#check TopComb.BrieskornFibres.convex_time_pos
/-- info: 'TopComb.BrieskornFibres.convex_time_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.convex_time_pos

#check TopComb.BrieskornFibres.scalingHomotopy
/-- info: 'TopComb.BrieskornFibres.scalingHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.scalingHomotopy

#check TopComb.BrieskornFibres.fibreEquivPosSet
/-- info: 'TopComb.BrieskornFibres.fibreEquivPosSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fibreEquivPosSet

#check TopComb.BrieskornFibres.divide
/-- info: 'TopComb.BrieskornFibres.divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.divide

#check TopComb.BrieskornFibres.poly_divide
/-- info: 'TopComb.BrieskornFibres.poly_divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_divide

#check TopComb.BrieskornFibres.divide_one
/-- info: 'TopComb.BrieskornFibres.divide_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.divide_one

#check TopComb.BrieskornFibres.divide_ofReal
/-- info: 'TopComb.BrieskornFibres.divide_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.divide_ofReal

#check TopComb.BrieskornFibres.inv_re_pos
/-- info: 'TopComb.BrieskornFibres.inv_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.inv_re_pos

#check TopComb.BrieskornFibres.continuous_divide
/-- info: 'TopComb.BrieskornFibres.continuous_divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_divide

#check TopComb.BrieskornFibres.quotient_re_pos
/-- info: 'TopComb.BrieskornFibres.quotient_re_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.quotient_re_pos

#check TopComb.BrieskornFibres.posFibre
/-- info: 'TopComb.BrieskornFibres.posFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.posFibre

#check TopComb.BrieskornFibres.retractPoint
/-- info: 'TopComb.BrieskornFibres.retractPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.retractPoint

#check TopComb.BrieskornFibres.poly_retractPoint
/-- info: 'TopComb.BrieskornFibres.poly_retractPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_retractPoint

#check TopComb.BrieskornFibres.continuous_retractPoint
/-- info: 'TopComb.BrieskornFibres.continuous_retractPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_retractPoint

#check TopComb.BrieskornFibres.posFibreIncl
/-- info: 'TopComb.BrieskornFibres.posFibreIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.posFibreIncl

#check TopComb.BrieskornFibres.toFibre_retractPoint_mem
/-- info: 'TopComb.BrieskornFibres.toFibre_retractPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toFibre_retractPoint_mem

#check TopComb.BrieskornFibres.rePosRetract
/-- info: 'TopComb.BrieskornFibres.rePosRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rePosRetract

#check TopComb.BrieskornFibres.posFibreEquiv
/-- info: 'TopComb.BrieskornFibres.posFibreEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.posFibreEquiv

#check TopComb.BrieskornFibres.isSmoothlyEmbedded_boundaryIncl
/-- info: 'TopComb.BrieskornFibres.isSmoothlyEmbedded_boundaryIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isSmoothlyEmbedded_boundaryIncl

#check TopComb.BrieskornFibres.mem_boundary_iff
/-- info: 'TopComb.BrieskornFibres.mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mem_boundary_iff

#check TopComb.BrieskornFibres.nonempty_fibreEquivRePos
/-- info: 'TopComb.BrieskornFibres.nonempty_fibreEquivRePos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.nonempty_fibreEquivRePos

#check TopComb.BrieskornFibres.isConnBelow_fibre
/-- info: 'TopComb.BrieskornFibres.isConnBelow_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isConnBelow_fibre

#check TopComb.BrieskornFibres.cechToAbs
/-- info: 'TopComb.BrieskornFibres.cechToAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cechToAbs

#check TopComb.BrieskornFibres.cechToAbs_naturality
/-- info: 'TopComb.BrieskornFibres.cechToAbs_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cechToAbs_naturality

#check TopComb.BrieskornFibres.bijective_cechToAbs_of_isOpen
/-- info: 'TopComb.BrieskornFibres.bijective_cechToAbs_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_cechToAbs_of_isOpen

#check TopComb.BrieskornFibres.bijective_cechToAbs
/-- info: 'TopComb.BrieskornFibres.bijective_cechToAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_cechToAbs

#check TopComb.BrieskornFibres.rootFamily
/-- info: 'TopComb.BrieskornFibres.rootFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootFamily

#check TopComb.BrieskornFibres.norm_rootFamily
/-- info: 'TopComb.BrieskornFibres.norm_rootFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_rootFamily

#check TopComb.BrieskornFibres.diagMul
/-- info: 'TopComb.BrieskornFibres.diagMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.diagMul

#check TopComb.BrieskornFibres.continuous_diagMul
/-- info: 'TopComb.BrieskornFibres.continuous_diagMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_diagMul

#check TopComb.BrieskornFibres.norm_diagMul
/-- info: 'TopComb.BrieskornFibres.norm_diagMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_diagMul

#check TopComb.BrieskornFibres.poly_diagMul
/-- info: 'TopComb.BrieskornFibres.poly_diagMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_diagMul

#check TopComb.BrieskornFibres.rootMap
/-- info: 'TopComb.BrieskornFibres.rootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootMap

#check TopComb.BrieskornFibres.val_rootMap
/-- info: 'TopComb.BrieskornFibres.val_rootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.val_rootMap

#check TopComb.BrieskornFibres.rootMap_comp
/-- info: 'TopComb.BrieskornFibres.rootMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootMap_comp

#check TopComb.BrieskornFibres.rootMap_one
/-- info: 'TopComb.BrieskornFibres.rootMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootMap_one

#check TopComb.BrieskornFibres.rootRep
/-- info: 'TopComb.BrieskornFibres.rootRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootRep

#check TopComb.BrieskornFibres.coordRoot
/-- info: 'TopComb.BrieskornFibres.coordRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.coordRoot

#check TopComb.BrieskornFibres.posToFibre
/-- info: 'TopComb.BrieskornFibres.posToFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.posToFibre

#check TopComb.BrieskornFibres.bijective_posToFibre
/-- info: 'TopComb.BrieskornFibres.bijective_posToFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_posToFibre

#check TopComb.BrieskornFibres.posToFibre_diagEnd
/-- info: 'TopComb.BrieskornFibres.posToFibre_diagEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.posToFibre_diagEnd

#check TopComb.BrieskornFibres.sum_rootRep_pow_eq_zero
/-- info: 'TopComb.BrieskornFibres.sum_rootRep_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_rootRep_pow_eq_zero

#check TopComb.WeightedCone.isConcentrated_brieskorn_three_of
/-- info: 'TopComb.WeightedCone.isConcentrated_brieskorn_three_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WeightedCone.isConcentrated_brieskorn_three_of

#check TopComb.BrieskornFibres.finrank_absH_fibre
/-- info: 'TopComb.BrieskornFibres.finrank_absH_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.finrank_absH_fibre

#check TopComb.BrieskornFibres.bijective_cechToAbs_of_chartedSpace
/-- info: 'TopComb.BrieskornFibres.bijective_cechToAbs_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_cechToAbs_of_chartedSpace

#check TopComb.BrieskornFibres.subsingleton_cohomology_of_homeomorph_sphere
/-- info: 'TopComb.BrieskornFibres.subsingleton_cohomology_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.subsingleton_cohomology_of_homeomorph_sphere

#check TopComb.BrieskornFibres.subsingleton_cohomology_of_quotient
/-- info: 'TopComb.BrieskornFibres.subsingleton_cohomology_of_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.subsingleton_cohomology_of_quotient

#check TopComb.BrieskornFibres.subsingleton_absH_brieskorn
/-- info: 'TopComb.BrieskornFibres.subsingleton_absH_brieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.subsingleton_absH_brieskorn

#check TopComb.BrieskornFibres.Coord
/-- info: 'TopComb.BrieskornFibres.Coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Coord

#check TopComb.BrieskornFibres.rot
/-- info: 'TopComb.BrieskornFibres.rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot

#check TopComb.BrieskornFibres.rot_inl
/-- info: 'TopComb.BrieskornFibres.rot_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot_inl

#check TopComb.BrieskornFibres.rot_inr_zero
/-- info: 'TopComb.BrieskornFibres.rot_inr_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot_inr_zero

#check TopComb.BrieskornFibres.rot_inr_one
/-- info: 'TopComb.BrieskornFibres.rot_inr_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot_inr_one

#check TopComb.BrieskornFibres.ext_coord
/-- info: 'TopComb.BrieskornFibres.ext_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.ext_coord

#check TopComb.BrieskornFibres.rot_one
/-- info: 'TopComb.BrieskornFibres.rot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot_one

#check TopComb.BrieskornFibres.rot_mul
/-- info: 'TopComb.BrieskornFibres.rot_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot_mul

#check TopComb.BrieskornFibres.contDiff_rot
/-- info: 'TopComb.BrieskornFibres.contDiff_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.contDiff_rot

#check TopComb.BrieskornFibres.sum_coord
/-- info: 'TopComb.BrieskornFibres.sum_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_coord

#check TopComb.BrieskornFibres.norm_rot
/-- info: 'TopComb.BrieskornFibres.norm_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_rot

#check TopComb.BrieskornFibres.pairExp
/-- info: 'TopComb.BrieskornFibres.pairExp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairExp

#check TopComb.BrieskornFibres.poly_rot
/-- info: 'TopComb.BrieskornFibres.poly_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_rot

#check TopComb.BrieskornFibres.eq_zero_of_rot_eq
/-- info: 'TopComb.BrieskornFibres.eq_zero_of_rot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_zero_of_rot_eq

#check TopComb.BrieskornFibres.rot_eq_self
/-- info: 'TopComb.BrieskornFibres.rot_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rot_eq_self

#check TopComb.BrieskornFibres.CircleFibre
/-- info: 'TopComb.BrieskornFibres.CircleFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre

#check TopComb.BrieskornFibres.CircleBoundary
/-- info: 'TopComb.BrieskornFibres.CircleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary

#check TopComb.BrieskornFibres.CircleFibre.val
/-- info: 'TopComb.BrieskornFibres.CircleFibre.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.val

#check TopComb.BrieskornFibres.CircleFibre.ext
/-- info: 'TopComb.BrieskornFibres.CircleFibre.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.ext

#check TopComb.BrieskornFibres.CircleFibre.isEmbedding_val
/-- info: 'TopComb.BrieskornFibres.CircleFibre.isEmbedding_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.isEmbedding_val

#check TopComb.BrieskornFibres.CircleFibre.val_smul
/-- info: 'TopComb.BrieskornFibres.CircleFibre.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.val_smul

#check TopComb.BrieskornFibres.CircleFibre.mem_fixedPoints_iff
/-- info: 'TopComb.BrieskornFibres.CircleFibre.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.mem_fixedPoints_iff

#check TopComb.BrieskornFibres.CircleFibre.eq_one_or_mem_fixedPoints
/-- info: 'TopComb.BrieskornFibres.CircleFibre.eq_one_or_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.eq_one_or_mem_fixedPoints

#check TopComb.BrieskornFibres.CircleBoundary.val
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.val

#check TopComb.BrieskornFibres.CircleBoundary.ext
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.ext

#check TopComb.BrieskornFibres.CircleBoundary.isEmbedding_val
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.isEmbedding_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.isEmbedding_val

#check TopComb.BrieskornFibres.CircleBoundary.val_smul
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.val_smul

#check TopComb.BrieskornFibres.CircleBoundary.mem_fixedPoints_iff
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.mem_fixedPoints_iff

#check TopComb.BrieskornFibres.CircleBoundary.eq_one_or_mem_fixedPoints
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.eq_one_or_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.eq_one_or_mem_fixedPoints

#check TopComb.BrieskornFibres.circleIncl
/-- info: 'TopComb.BrieskornFibres.circleIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.circleIncl

#check TopComb.BrieskornFibres.val_circleIncl
/-- info: 'TopComb.BrieskornFibres.val_circleIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.val_circleIncl

#check TopComb.BrieskornFibres.circleIncl_smul
/-- info: 'TopComb.BrieskornFibres.circleIncl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.circleIncl_smul

#check TopComb.BrieskornFibres.CircleFibre.contMDiff_val
/-- info: 'TopComb.BrieskornFibres.CircleFibre.contMDiff_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.contMDiff_val

#check TopComb.BrieskornFibres.CircleFibre.contMDiff_iff
/-- info: 'TopComb.BrieskornFibres.CircleFibre.contMDiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.contMDiff_iff

#check TopComb.BrieskornFibres.CircleBoundary.contMDiff_val
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.contMDiff_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.contMDiff_val

#check TopComb.BrieskornFibres.CircleBoundary.contMDiff_iff
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.contMDiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.contMDiff_iff

#check TopComb.BrieskornFibres.isSmoothEmbedding_circleIncl
/-- info: 'TopComb.BrieskornFibres.isSmoothEmbedding_circleIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isSmoothEmbedding_circleIncl

#check TopComb.BrieskornFibres.range_circleIncl
/-- info: 'TopComb.BrieskornFibres.range_circleIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.range_circleIncl

#check TopComb.BrieskornFibres.extendZero
/-- info: 'TopComb.BrieskornFibres.extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.extendZero

#check TopComb.BrieskornFibres.extendZero_inl
/-- info: 'TopComb.BrieskornFibres.extendZero_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.extendZero_inl

#check TopComb.BrieskornFibres.extendZero_inr
/-- info: 'TopComb.BrieskornFibres.extendZero_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.extendZero_inr

#check TopComb.BrieskornFibres.injective_extendZero
/-- info: 'TopComb.BrieskornFibres.injective_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.injective_extendZero

#check TopComb.BrieskornFibres.norm_extendZero
/-- info: 'TopComb.BrieskornFibres.norm_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.norm_extendZero

#check TopComb.BrieskornFibres.poly_extendZero
/-- info: 'TopComb.BrieskornFibres.poly_extendZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_extendZero

#check TopComb.BrieskornFibres.topExp_pairExp
/-- info: 'TopComb.BrieskornFibres.topExp_pairExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.topExp_pairExp

#check TopComb.BrieskornFibres.exists_extendZero_eq
/-- info: 'TopComb.BrieskornFibres.exists_extendZero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_extendZero_eq

#check TopComb.BrieskornFibres.CircleFibre.fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.fixedIncl

#check TopComb.BrieskornFibres.CircleFibre.val_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.val_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.val_fixedIncl

#check TopComb.BrieskornFibres.CircleFibre.injective_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.injective_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.injective_fixedIncl

#check TopComb.BrieskornFibres.CircleFibre.continuous_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.continuous_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.continuous_fixedIncl

#check TopComb.BrieskornFibres.CircleFibre.range_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.range_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.range_fixedIncl

#check TopComb.BrieskornFibres.CircleFibre.smul_eq_self
/-- info: 'TopComb.BrieskornFibres.CircleFibre.smul_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.smul_eq_self

#check TopComb.BrieskornFibres.CircleBoundary.fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.val_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.val_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.val_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.circleIncl_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.circleIncl_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.circleIncl_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.injective_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.injective_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.injective_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.continuous_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.continuous_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.continuous_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.range_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.range_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.range_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.smul_eq_self
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.smul_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.smul_eq_self

#check TopComb.BrieskornFibres.CircleFibre.contMDiff_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.contMDiff_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.contMDiff_fixedIncl

#check TopComb.BrieskornFibres.CircleFibre.injective_mfderiv_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleFibre.injective_mfderiv_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.injective_mfderiv_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.contMDiff_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.contMDiff_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.contMDiff_fixedIncl

#check TopComb.BrieskornFibres.CircleBoundary.isSmoothEmbedding_fixedIncl
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.isSmoothEmbedding_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.isSmoothEmbedding_fixedIncl

#check TopComb.BrieskornFibres.cyclicChar
/-- info: 'TopComb.BrieskornFibres.cyclicChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cyclicChar

#check TopComb.BrieskornFibres.cyclicChar_add
/-- info: 'TopComb.BrieskornFibres.cyclicChar_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cyclicChar_add

#check TopComb.BrieskornFibres.conj_stdAddChar
/-- info: 'TopComb.BrieskornFibres.conj_stdAddChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.conj_stdAddChar

#check TopComb.BrieskornFibres.conj_cyclicChar
/-- info: 'TopComb.BrieskornFibres.conj_cyclicChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.conj_cyclicChar

#check TopComb.BrieskornFibres.sum_stdAddChar_mul
/-- info: 'TopComb.BrieskornFibres.sum_stdAddChar_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_stdAddChar_mul

#check TopComb.BrieskornFibres.sum_cyclicChar_mul
/-- info: 'TopComb.BrieskornFibres.sum_cyclicChar_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_cyclicChar_mul

#check TopComb.BrieskornFibres.sum_conj_cyclicChar_mul
/-- info: 'TopComb.BrieskornFibres.sum_conj_cyclicChar_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_conj_cyclicChar_mul

#check TopComb.BrieskornFibres.charComb
/-- info: 'TopComb.BrieskornFibres.charComb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.charComb

#check TopComb.BrieskornFibres.sum_charComb_mul
/-- info: 'TopComb.BrieskornFibres.sum_charComb_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_charComb_mul

#check TopComb.BrieskornFibres.IsCyclicPairing
/-- info: 'TopComb.BrieskornFibres.IsCyclicPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.IsCyclicPairing

#check TopComb.BrieskornFibres.sum_zmod_three
/-- info: 'TopComb.BrieskornFibres.sum_zmod_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_zmod_three

#check TopComb.BrieskornFibres.IsCyclicPairing.sum_snd
/-- info: 'TopComb.BrieskornFibres.IsCyclicPairing.sum_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.IsCyclicPairing.sum_snd

#check TopComb.BrieskornFibres.IsCyclicPairing.values
/-- info: 'TopComb.BrieskornFibres.IsCyclicPairing.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.IsCyclicPairing.values

#check TopComb.BrieskornFibres.IsCyclicPairing.eq_zero_of_apply_one_one
/-- info: 'TopComb.BrieskornFibres.IsCyclicPairing.eq_zero_of_apply_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.IsCyclicPairing.eq_zero_of_apply_one_one

#check TopComb.BrieskornFibres.IsCyclicPairing.charSum_eq
/-- info: 'TopComb.BrieskornFibres.IsCyclicPairing.charSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.IsCyclicPairing.charSum_eq

#check TopComb.BrieskornFibres.sign_charSum
/-- info: 'TopComb.BrieskornFibres.sign_charSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sign_charSum

#check TopComb.BrieskornFibres.sum_sign_eq
/-- info: 'TopComb.BrieskornFibres.sum_sign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_sign_eq

#check TopComb.BrieskornFibres.charVector
/-- info: 'TopComb.BrieskornFibres.charVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.charVector

#check TopComb.BrieskornFibres.form_charVector
/-- info: 'TopComb.BrieskornFibres.form_charVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.form_charVector

#check TopComb.BrieskornFibres.quadIndex_eq_two_mul_sum
/-- info: 'TopComb.BrieskornFibres.quadIndex_eq_two_mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.quadIndex_eq_two_mul_sum

#check TopComb.BrieskornFibres.quadIndex_eq_of_cyclic
/-- info: 'TopComb.BrieskornFibres.quadIndex_eq_of_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.quadIndex_eq_of_cyclic

#check TopComb.BrieskornFibres.Punct
/-- info: 'TopComb.BrieskornFibres.Punct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.Punct

#check TopComb.BrieskornFibres.homotopic_of_segment
/-- info: 'TopComb.BrieskornFibres.homotopic_of_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.homotopic_of_segment

#check TopComb.BrieskornFibres.segment_ne_zero
/-- info: 'TopComb.BrieskornFibres.segment_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.segment_ne_zero

#check TopComb.BrieskornFibres.sectorVec
/-- info: 'TopComb.BrieskornFibres.sectorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sectorVec

#check TopComb.BrieskornFibres.sectorVec_apply
/-- info: 'TopComb.BrieskornFibres.sectorVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sectorVec_apply

#check TopComb.BrieskornFibres.continuous_sectorVec
/-- info: 'TopComb.BrieskornFibres.continuous_sectorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_sectorVec

#check TopComb.BrieskornFibres.exp_mul_poly_of_sectorVec_eq_zero
/-- info: 'TopComb.BrieskornFibres.exp_mul_poly_of_sectorVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exp_mul_poly_of_sectorVec_eq_zero

#check TopComb.BrieskornFibres.re_pos_of_sectorVec_eq_zero
/-- info: 'TopComb.BrieskornFibres.re_pos_of_sectorVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.re_pos_of_sectorVec_eq_zero

#check TopComb.BrieskornFibres.eq_two_pi_of_sectorVec_eq_zero
/-- info: 'TopComb.BrieskornFibres.eq_two_pi_of_sectorVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_two_pi_of_sectorVec_eq_zero

#check TopComb.BrieskornFibres.exists_lower_bound
/-- info: 'TopComb.BrieskornFibres.exists_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_lower_bound

#check TopComb.BrieskornFibres.lowerBound
/-- info: 'TopComb.BrieskornFibres.lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.lowerBound

#check TopComb.BrieskornFibres.lowerBound_pos
/-- info: 'TopComb.BrieskornFibres.lowerBound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.lowerBound_pos

#check TopComb.BrieskornFibres.lowerBound_le
/-- info: 'TopComb.BrieskornFibres.lowerBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.lowerBound_le

#check TopComb.BrieskornFibres.cutoff
/-- info: 'TopComb.BrieskornFibres.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cutoff

#check TopComb.BrieskornFibres.continuous_cutoff
/-- info: 'TopComb.BrieskornFibres.continuous_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_cutoff

#check TopComb.BrieskornFibres.cutoff_mem
/-- info: 'TopComb.BrieskornFibres.cutoff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cutoff_mem

#check TopComb.BrieskornFibres.cutoff_eq_one
/-- info: 'TopComb.BrieskornFibres.cutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cutoff_eq_one

#check TopComb.BrieskornFibres.sectorVec_cutoff_ne_zero
/-- info: 'TopComb.BrieskornFibres.sectorVec_cutoff_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sectorVec_cutoff_ne_zero

#check TopComb.BrieskornFibres.cutoffMap
/-- info: 'TopComb.BrieskornFibres.cutoffMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.cutoffMap

#check TopComb.BrieskornFibres.lowMap
/-- info: 'TopComb.BrieskornFibres.lowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.lowMap

#check TopComb.BrieskornFibres.baseMap
/-- info: 'TopComb.BrieskornFibres.baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.baseMap

#check TopComb.BrieskornFibres.homotopic_lowMap
/-- info: 'TopComb.BrieskornFibres.homotopic_lowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.homotopic_lowMap

#check TopComb.BrieskornFibres.val_baseMap
/-- info: 'TopComb.BrieskornFibres.val_baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.val_baseMap

#check TopComb.BrieskornFibres.val_lowMap
/-- info: 'TopComb.BrieskornFibres.val_lowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.val_lowMap

#check TopComb.BrieskornFibres.highMap
/-- info: 'TopComb.BrieskornFibres.highMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.highMap

#check TopComb.BrieskornFibres.lowMap_eq_highMap
/-- info: 'TopComb.BrieskornFibres.lowMap_eq_highMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.lowMap_eq_highMap

#check TopComb.BrieskornFibres.exists_phase_lowMap
/-- info: 'TopComb.BrieskornFibres.exists_phase_lowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_phase_lowMap

#check TopComb.BrieskornFibres.highMap_eq
/-- info: 'TopComb.BrieskornFibres.highMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.highMap_eq

#check TopComb.BrieskornFibres.armVec
/-- info: 'TopComb.BrieskornFibres.armVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.armVec

#check TopComb.BrieskornFibres.continuous_armVec
/-- info: 'TopComb.BrieskornFibres.continuous_armVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_armVec

#check TopComb.BrieskornFibres.poly_armVec
/-- info: 'TopComb.BrieskornFibres.poly_armVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.poly_armVec

#check TopComb.BrieskornFibres.armVec_mem_posSet
/-- info: 'TopComb.BrieskornFibres.armVec_mem_posSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.armVec_mem_posSet

#check TopComb.BrieskornFibres.sphereMap
/-- info: 'TopComb.BrieskornFibres.sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sphereMap

#check TopComb.BrieskornFibres.exists_baseMap_sphereMap
/-- info: 'TopComb.BrieskornFibres.exists_baseMap_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_baseMap_sphereMap

#check TopComb.BrieskornFibres.homotopic_baseMap_sphereMap
/-- info: 'TopComb.BrieskornFibres.homotopic_baseMap_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.homotopic_baseMap_sphereMap

#check TopComb.BrieskornFibres.toCircle_eq_exp
/-- info: 'TopComb.BrieskornFibres.toCircle_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toCircle_eq_exp

#check TopComb.BrieskornFibres.exists_int_of_phase
/-- info: 'TopComb.BrieskornFibres.exists_int_of_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_int_of_phase

#check TopComb.BrieskornFibres.int_bounds
/-- info: 'TopComb.BrieskornFibres.int_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.int_bounds

#check TopComb.BrieskornFibres.eq_zero_or_one_of_sectorArm
/-- info: 'TopComb.BrieskornFibres.eq_zero_or_one_of_sectorArm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_zero_or_one_of_sectorArm

#check TopComb.BrieskornFibres.toCircle_pow
/-- info: 'TopComb.BrieskornFibres.toCircle_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toCircle_pow

#check TopComb.BrieskornFibres.pairRoot
/-- info: 'TopComb.BrieskornFibres.pairRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairRoot

#check TopComb.BrieskornFibres.pairRoot_left
/-- info: 'TopComb.BrieskornFibres.pairRoot_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairRoot_left

#check TopComb.BrieskornFibres.pairRoot_right
/-- info: 'TopComb.BrieskornFibres.pairRoot_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairRoot_right

#check TopComb.BrieskornFibres.pairRoot_add
/-- info: 'TopComb.BrieskornFibres.pairRoot_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairRoot_add

#check TopComb.BrieskornFibres.pairRoot_zero
/-- info: 'TopComb.BrieskornFibres.pairRoot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairRoot_zero

#check TopComb.BrieskornFibres.bothPos
/-- info: 'TopComb.BrieskornFibres.bothPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bothPos

#check TopComb.BrieskornFibres.exists_int_of_phases
/-- info: 'TopComb.BrieskornFibres.exists_int_of_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_int_of_phases

#check TopComb.BrieskornFibres.baseMap_sphereMap_not_pos
/-- info: 'TopComb.BrieskornFibres.baseMap_sphereMap_not_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.baseMap_sphereMap_not_pos

#check TopComb.BrieskornFibres.pairVec
/-- info: 'TopComb.BrieskornFibres.pairVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairVec

#check TopComb.BrieskornFibres.offPair
/-- info: 'TopComb.BrieskornFibres.offPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.offPair

#check TopComb.BrieskornFibres.continuous_coord
/-- info: 'TopComb.BrieskornFibres.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_coord

#check TopComb.BrieskornFibres.continuous_offPair
/-- info: 'TopComb.BrieskornFibres.continuous_offPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_offPair

#check TopComb.BrieskornFibres.offPair_nonneg
/-- info: 'TopComb.BrieskornFibres.offPair_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.offPair_nonneg

#check TopComb.BrieskornFibres.offPair_smul_pairVec
/-- info: 'TopComb.BrieskornFibres.offPair_smul_pairVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.offPair_smul_pairVec

#check TopComb.BrieskornFibres.pairVec_ne_zero
/-- info: 'TopComb.BrieskornFibres.pairVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairVec_ne_zero

#check TopComb.BrieskornFibres.turned_ne_zero
/-- info: 'TopComb.BrieskornFibres.turned_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turned_ne_zero

#check TopComb.BrieskornFibres.turn
/-- info: 'TopComb.BrieskornFibres.turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turn

#check TopComb.BrieskornFibres.homotopic_turn
/-- info: 'TopComb.BrieskornFibres.homotopic_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.homotopic_turn

#check TopComb.BrieskornFibres.pairSum
/-- info: 'TopComb.BrieskornFibres.pairSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairSum

#check TopComb.BrieskornFibres.pairSum_turn_neg
/-- info: 'TopComb.BrieskornFibres.pairSum_turn_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairSum_turn_neg

#check TopComb.BrieskornFibres.absPull_eq_zero_of_not_bothPos
/-- info: 'TopComb.BrieskornFibres.absPull_eq_zero_of_not_bothPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.absPull_eq_zero_of_not_bothPos

#check TopComb.BrieskornFibres.vanishSet
/-- info: 'TopComb.BrieskornFibres.vanishSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.vanishSet

#check TopComb.BrieskornFibres.nearSet
/-- info: 'TopComb.BrieskornFibres.nearSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.nearSet

#check TopComb.BrieskornFibres.isOpen_nearSet
/-- info: 'TopComb.BrieskornFibres.isOpen_nearSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isOpen_nearSet

#check TopComb.BrieskornFibres.nearSet_subset
/-- info: 'TopComb.BrieskornFibres.nearSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.nearSet_subset

#check TopComb.BrieskornFibres.continuous_pairSum_turn
/-- info: 'TopComb.BrieskornFibres.continuous_pairSum_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_pairSum_turn

#check TopComb.BrieskornFibres.isOpen_vanishSet
/-- info: 'TopComb.BrieskornFibres.isOpen_vanishSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isOpen_vanishSet

#check TopComb.BrieskornFibres.exists_phase_of_notMem
/-- info: 'TopComb.BrieskornFibres.exists_phase_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_phase_of_notMem

#check TopComb.BrieskornFibres.exists_difference
/-- info: 'TopComb.BrieskornFibres.exists_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_difference

#check TopComb.BrieskornFibres.nontrivial_absH_punct
/-- info: 'TopComb.BrieskornFibres.nontrivial_absH_punct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.nontrivial_absH_punct

#check TopComb.BrieskornFibres.absPull_sphereMap_eq_zero
/-- info: 'TopComb.BrieskornFibres.absPull_sphereMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.absPull_sphereMap_eq_zero

#check TopComb.BrieskornFibres.absPull_sphereMap_baseMap
/-- info: 'TopComb.BrieskornFibres.absPull_sphereMap_baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.absPull_sphereMap_baseMap

#check TopComb.BrieskornFibres.natCast_sub_eq
/-- info: 'TopComb.BrieskornFibres.natCast_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.natCast_sub_eq

#check TopComb.BrieskornFibres.linearIndependent_rootRep
/-- info: 'TopComb.BrieskornFibres.linearIndependent_rootRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.linearIndependent_rootRep

#check TopComb.BrieskornFibres.bijective_add_one_of_pow_eq_one
/-- info: 'TopComb.BrieskornFibres.bijective_add_one_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_add_one_of_pow_eq_one

#check TopComb.BrieskornFibres.span_rootRep_eq_top
/-- info: 'TopComb.BrieskornFibres.span_rootRep_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.span_rootRep_eq_top

#check TopComb.BrieskornFibres.rootRep_coordRoot_neg_one
/-- info: 'TopComb.BrieskornFibres.rootRep_coordRoot_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootRep_coordRoot_neg_one

#check TopComb.BrieskornFibres.sign_mem_rootFamily
/-- info: 'TopComb.BrieskornFibres.sign_mem_rootFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sign_mem_rootFamily

#check TopComb.BrieskornFibres.rootRep_sign
/-- info: 'TopComb.BrieskornFibres.rootRep_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootRep_sign

#check TopComb.BrieskornFibres.turnRoot
/-- info: 'TopComb.BrieskornFibres.turnRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnRoot

#check TopComb.BrieskornFibres.rootRep_turnRoot
/-- info: 'TopComb.BrieskornFibres.rootRep_turnRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootRep_turnRoot

#check TopComb.BrieskornFibres.rootRep_pairRoot_pow
/-- info: 'TopComb.BrieskornFibres.rootRep_pairRoot_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootRep_pairRoot_pow

#check TopComb.BrieskornFibres.bijective_rootRep_turnRoot_sub_one
/-- info: 'TopComb.BrieskornFibres.bijective_rootRep_turnRoot_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_rootRep_turnRoot_sub_one

#check TopComb.BrieskornFibres.pairPull_connecting
/-- info: 'TopComb.BrieskornFibres.pairPull_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairPull_connecting

#check TopComb.BrieskornFibres.pairPull_eq_self_of_homotopic
/-- info: 'TopComb.BrieskornFibres.pairPull_eq_self_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairPull_eq_self_of_homotopic

#check TopComb.BrieskornFibres.pairCup_eq_zero_of_cover
/-- info: 'TopComb.BrieskornFibres.pairCup_eq_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairCup_eq_zero_of_cover

#check TopComb.BrieskornFibres.mapsTo_rootMap
/-- info: 'TopComb.BrieskornFibres.mapsTo_rootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.mapsTo_rootMap

#check TopComb.BrieskornFibres.pairPull_coordRoot_eq
/-- info: 'TopComb.BrieskornFibres.pairPull_coordRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairPull_coordRoot_eq

#check TopComb.BrieskornFibres.pairRoot_eq_mul
/-- info: 'TopComb.BrieskornFibres.pairRoot_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairRoot_eq_mul

#check TopComb.BrieskornFibres.pairPull_pairRoot_eq
/-- info: 'TopComb.BrieskornFibres.pairPull_pairRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairPull_pairRoot_eq

#check TopComb.BrieskornFibres.boundary_subset_nearSet
/-- info: 'TopComb.BrieskornFibres.boundary_subset_nearSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.boundary_subset_nearSet

#check TopComb.BrieskornFibres.pairCup_difference_eq_zero
/-- info: 'TopComb.BrieskornFibres.pairCup_difference_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairCup_difference_eq_zero

#check TopComb.BrieskornFibres.rootClass
/-- info: 'TopComb.BrieskornFibres.rootClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootClass

#check TopComb.BrieskornFibres.pairPull_rootClass
/-- info: 'TopComb.BrieskornFibres.pairPull_rootClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairPull_rootClass

#check TopComb.BrieskornFibres.pairCup_rootClass
/-- info: 'TopComb.BrieskornFibres.pairCup_rootClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairCup_rootClass

#check TopComb.BrieskornFibres.rootClass_zero
/-- info: 'TopComb.BrieskornFibres.rootClass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.rootClass_zero

#check TopComb.BrieskornFibres.toAbs_rootClass
/-- info: 'TopComb.BrieskornFibres.toAbs_rootClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.toAbs_rootClass

#check TopComb.BrieskornFibres.pairCup_comm_of_res
/-- info: 'TopComb.BrieskornFibres.pairCup_comm_of_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairCup_comm_of_res

#check TopComb.BrieskornFibres.sum_zmod_eq_sum_range
/-- info: 'TopComb.BrieskornFibres.sum_zmod_eq_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_zmod_eq_sum_range

#check TopComb.BrieskornFibres.sum_rootRep_pairRoot
/-- info: 'TopComb.BrieskornFibres.sum_rootRep_pairRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.sum_rootRep_pairRoot

#check TopComb.BrieskornFibres.subsingleton_absH_top
/-- info: 'TopComb.BrieskornFibres.subsingleton_absH_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.subsingleton_absH_top

#check TopComb.BrieskornFibres.coprime_left
/-- info: 'TopComb.BrieskornFibres.coprime_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.coprime_left

#check TopComb.BrieskornFibres.coprime_right
/-- info: 'TopComb.BrieskornFibres.coprime_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.coprime_right

#check TopComb.BrieskornFibres.pairIndex_fibre
/-- info: 'TopComb.BrieskornFibres.pairIndex_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairIndex_fibre

#check TopComb.BrieskornFibres.exists_orientation_of_isFundamentalClass
/-- info: 'TopComb.BrieskornFibres.exists_orientation_of_isFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_orientation_of_isFundamentalClass

#check TopComb.BrieskornFibres.isFundamentalClass_map_homeomorph
/-- info: 'TopComb.BrieskornFibres.isFundamentalClass_map_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isFundamentalClass_map_homeomorph

#check TopComb.BrieskornFibres.exists_class_of_orientation
/-- info: 'TopComb.BrieskornFibres.exists_class_of_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_class_of_orientation

#check TopComb.BrieskornFibres.isRelFundamentalClass_of_pairPush
/-- info: 'TopComb.BrieskornFibres.isRelFundamentalClass_of_pairPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isRelFundamentalClass_of_pairPush

#check TopComb.BrieskornFibres.exists_relFundamentalClass
/-- info: 'TopComb.BrieskornFibres.exists_relFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_relFundamentalClass

#check TopComb.BrieskornFibres.eq_zero_of_forall_pairEval
/-- info: 'TopComb.BrieskornFibres.eq_zero_of_forall_pairEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_zero_of_forall_pairEval

#check TopComb.BrieskornFibres.nonempty_brieskorn
/-- info: 'TopComb.BrieskornFibres.nonempty_brieskorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.nonempty_brieskorn

#check TopComb.BrieskornFibres.bijective_toAbs_boundary
/-- info: 'TopComb.BrieskornFibres.bijective_toAbs_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.bijective_toAbs_boundary

#check TopComb.BrieskornFibres.exists_fundamentalClass_fibre
/-- info: 'TopComb.BrieskornFibres.exists_fundamentalClass_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_fundamentalClass_fibre

#check TopComb.BrieskornFibres.gradVec
/-- info: 'TopComb.BrieskornFibres.gradVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.gradVec

#check TopComb.BrieskornFibres.polyDeriv_eq_inner
/-- info: 'TopComb.BrieskornFibres.polyDeriv_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_eq_inner

#check TopComb.BrieskornFibres.polyDeriv_gradVec
/-- info: 'TopComb.BrieskornFibres.polyDeriv_gradVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_gradVec

#check TopComb.BrieskornFibres.continuous_gradVec
/-- info: 'TopComb.BrieskornFibres.continuous_gradVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_gradVec

#check TopComb.BrieskornFibres.continuous_euler
/-- info: 'TopComb.BrieskornFibres.continuous_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_euler

#check TopComb.BrieskornFibres.gradVec_ne_zero
/-- info: 'TopComb.BrieskornFibres.gradVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.gradVec_ne_zero

#check TopComb.BrieskornFibres.liftVec
/-- info: 'TopComb.BrieskornFibres.liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftVec

#check TopComb.BrieskornFibres.liftNum
/-- info: 'TopComb.BrieskornFibres.liftNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftNum

#check TopComb.BrieskornFibres.polyDeriv_liftVec
/-- info: 'TopComb.BrieskornFibres.polyDeriv_liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_liftVec

#check TopComb.BrieskornFibres.liftNum_pos
/-- info: 'TopComb.BrieskornFibres.liftNum_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftNum_pos

#check TopComb.BrieskornFibres.liftNum_add_radDeriv_pos
/-- info: 'TopComb.BrieskornFibres.liftNum_add_radDeriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftNum_add_radDeriv_pos

#check TopComb.BrieskornFibres.liftMap
/-- info: 'TopComb.BrieskornFibres.liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftMap

#check TopComb.BrieskornFibres.polyDeriv_real_smul
/-- info: 'TopComb.BrieskornFibres.polyDeriv_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_real_smul

#check TopComb.BrieskornFibres.liftMap_add
/-- info: 'TopComb.BrieskornFibres.liftMap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftMap_add

#check TopComb.BrieskornFibres.liftMap_smul
/-- info: 'TopComb.BrieskornFibres.liftMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.liftMap_smul

#check TopComb.BrieskornFibres.polyDeriv_liftMap
/-- info: 'TopComb.BrieskornFibres.polyDeriv_liftMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_liftMap

#check TopComb.BrieskornFibres.eq_zero_of_liftMap_eq_zero
/-- info: 'TopComb.BrieskornFibres.eq_zero_of_liftMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_zero_of_liftMap_eq_zero

#check TopComb.BrieskornFibres.turnNum
/-- info: 'TopComb.BrieskornFibres.turnNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnNum

#check TopComb.BrieskornFibres.turnVec
/-- info: 'TopComb.BrieskornFibres.turnVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnVec

#check TopComb.BrieskornFibres.turnNum_ne_zero
/-- info: 'TopComb.BrieskornFibres.turnNum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnNum_ne_zero

#check TopComb.BrieskornFibres.polyDeriv_turnVec
/-- info: 'TopComb.BrieskornFibres.polyDeriv_turnVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.polyDeriv_turnVec

#check TopComb.BrieskornFibres.turnMap
/-- info: 'TopComb.BrieskornFibres.turnMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnMap

#check TopComb.BrieskornFibres.turnMap_add
/-- info: 'TopComb.BrieskornFibres.turnMap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnMap_add

#check TopComb.BrieskornFibres.turnMap_smul
/-- info: 'TopComb.BrieskornFibres.turnMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnMap_smul

#check TopComb.BrieskornFibres.turnMap_apply_self
/-- info: 'TopComb.BrieskornFibres.turnMap_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.turnMap_apply_self

#check TopComb.BrieskornFibres.eq_zero_of_turnMap_eq_zero
/-- info: 'TopComb.BrieskornFibres.eq_zero_of_turnMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_zero_of_turnMap_eq_zero

#check TopComb.BrieskornFibres.dropMap
/-- info: 'TopComb.BrieskornFibres.dropMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.dropMap

#check TopComb.BrieskornFibres.dropEquiv
/-- info: 'TopComb.BrieskornFibres.dropEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.dropEquiv

#check TopComb.BrieskornFibres.dropCoord
/-- info: 'TopComb.BrieskornFibres.dropCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.dropCoord

#check TopComb.BrieskornFibres.eq_zero_of_dropCoord_eq_zero
/-- info: 'TopComb.BrieskornFibres.eq_zero_of_dropCoord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_zero_of_dropCoord_eq_zero

#check TopComb.BrieskornFibres.trivMap
/-- info: 'TopComb.BrieskornFibres.trivMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.trivMap

#check TopComb.BrieskornFibres.continuous_trivMap
/-- info: 'TopComb.BrieskornFibres.continuous_trivMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_trivMap

#check TopComb.BrieskornFibres.continuous_trivMap_apply
/-- info: 'TopComb.BrieskornFibres.continuous_trivMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.continuous_trivMap_apply

#check TopComb.BrieskornFibres.isParallelizable_fibre
/-- info: 'TopComb.BrieskornFibres.isParallelizable_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isParallelizable_fibre

#check TopComb.BrieskornFibres.two_le_pairExp
/-- info: 'TopComb.BrieskornFibres.two_le_pairExp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.two_le_pairExp

#check TopComb.BrieskornFibres.pairExp_eq_two
/-- info: 'TopComb.BrieskornFibres.pairExp_eq_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.pairExp_eq_two

#check TopComb.BrieskornFibres.CircleFibre.isParallelizable
/-- info: 'TopComb.BrieskornFibres.CircleFibre.isParallelizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.isParallelizable

#check TopComb.BrieskornFibres.card_coord
/-- info: 'TopComb.BrieskornFibres.card_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.card_coord

#check TopComb.BrieskornFibres.CircleFibre.isConnBelow
/-- info: 'TopComb.BrieskornFibres.CircleFibre.isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleFibre.isConnBelow

#check TopComb.BrieskornFibres.CircleBoundary.nonempty
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.nonempty

#check TopComb.BrieskornFibres.CircleBoundary.nonempty_homeomorph_sphere
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.nonempty_homeomorph_sphere

#check TopComb.BrieskornFibres.exists_isCircleFilling
/-- info: 'TopComb.BrieskornFibres.exists_isCircleFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_isCircleFilling

#check TopComb.FramedManifolds.IsCircleFilling.neg
/-- info: 'TopComb.FramedManifolds.IsCircleFilling.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.IsCircleFilling.neg

#check TopComb.BrieskornFibres.fillingIndex_neg
/-- info: 'TopComb.BrieskornFibres.fillingIndex_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fillingIndex_neg

#check TopComb.BrieskornFibres.fillingIndex_eq_or_eq_neg
/-- info: 'TopComb.BrieskornFibres.fillingIndex_eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fillingIndex_eq_or_eq_neg

#check TopComb.BrieskornFibres.CircleBoundary.exists_smul_ne
/-- info: 'TopComb.BrieskornFibres.CircleBoundary.exists_smul_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.CircleBoundary.exists_smul_ne

#check TopComb.BrieskornFibres.familyExp
/-- info: 'TopComb.BrieskornFibres.familyExp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.familyExp

#check TopComb.BrieskornFibres.two_le_familyExp
/-- info: 'TopComb.BrieskornFibres.two_le_familyExp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.two_le_familyExp

#check TopComb.BrieskornFibres.fact_family
/-- info: 'TopComb.BrieskornFibres.fact_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.fact_family

#check TopComb.BrieskornFibres.exists_familyExp
/-- info: 'TopComb.BrieskornFibres.exists_familyExp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_familyExp

#check TopComb.BrieskornFibres.isParallelizable_family
/-- info: 'TopComb.BrieskornFibres.isParallelizable_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isParallelizable_family

#check TopComb.BrieskornFibres.isNConnected_family
/-- info: 'TopComb.BrieskornFibres.isNConnected_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.isNConnected_family

#check TopComb.BrieskornFibres.nonempty_homeomorph_sphere_family
/-- info: 'TopComb.BrieskornFibres.nonempty_homeomorph_sphere_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.nonempty_homeomorph_sphere_family

#check TopComb.BrieskornFibres.exists_isCircleFilling_family
/-- info: 'TopComb.BrieskornFibres.exists_isCircleFilling_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_isCircleFilling_family

#check TopComb.BrieskornFibres.exists_semifree_fillings
/-- info: 'TopComb.BrieskornFibres.exists_semifree_fillings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.exists_semifree_fillings

#check TopComb.BrieskornFibres.eq_of_equivariant_diffeomorph
/-- info: 'TopComb.BrieskornFibres.eq_of_equivariant_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.eq_of_equivariant_diffeomorph

#check TopComb.BrieskornFibres.semifree_actions_on_homotopy_spheres
/-- info: 'TopComb.BrieskornFibres.semifree_actions_on_homotopy_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BrieskornFibres.semifree_actions_on_homotopy_spheres
