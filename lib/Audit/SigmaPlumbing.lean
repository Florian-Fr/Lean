module

import TopComb.TransformationGroups.SigmaHomology.PlumbingHalfBall

/-! # Axiom audit of the library: the plumbing over the half ball

Checks that the statements of `TopComb/TransformationGroups/SigmaHomology/Plumbing*.lean`, on
Exercise V.5 of Bredon's *Introduction to Compact Transformation Groups*, depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SigmaPlumbing.lean`. -/

/-! ## `TopComb/TransformationGroups/SigmaHomology/PlumbingPlane.lean` -/

#check TopComb.PlumbingPlane.eq_zero_of_tau_eq_zero
/-- info: 'TopComb.PlumbingPlane.eq_zero_of_tau_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.eq_zero_of_tau_eq_zero

#check TopComb.PlumbingPlane.max_pos
/-- info: 'TopComb.PlumbingPlane.max_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.max_pos

#check TopComb.PlumbingPlane.tau_sq_le
/-- info: 'TopComb.PlumbingPlane.tau_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.tau_sq_le

#check TopComb.PlumbingPlane.fraction_mul
/-- info: 'TopComb.PlumbingPlane.fraction_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.fraction_mul

#check TopComb.PlumbingPlane.tau_sq_eq_iff
/-- info: 'TopComb.PlumbingPlane.tau_sq_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.tau_sq_eq_iff

#check TopComb.PlumbingPlane.cases
/-- info: 'TopComb.PlumbingPlane.cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.cases

#check TopComb.PlumbingPlane.injective_of_le
/-- info: 'TopComb.PlumbingPlane.injective_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.injective_of_le

#check TopComb.PlumbingPlane.sig_neg
/-- info: 'TopComb.PlumbingPlane.sig_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.sig_neg

#check TopComb.PlumbingPlane.half_add_le_sig_iff
/-- info: 'TopComb.PlumbingPlane.half_add_le_sig_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.half_add_le_sig_iff

#check TopComb.PlumbingPlane.tau_sq
/-- info: 'TopComb.PlumbingPlane.tau_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.tau_sq

#check TopComb.PlumbingPlane.injective
/-- info: 'TopComb.PlumbingPlane.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.injective

#check TopComb.PlumbingPlane.fraction_le_one
/-- info: 'TopComb.PlumbingPlane.fraction_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.fraction_le_one

#check TopComb.PlumbingPlane.sig_le
/-- info: 'TopComb.PlumbingPlane.sig_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.sig_le

#check TopComb.PlumbingPlane.fraction_nonneg
/-- info: 'TopComb.PlumbingPlane.fraction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.fraction_nonneg

#check TopComb.PlumbingPlane.exists_middle
/-- info: 'TopComb.PlumbingPlane.exists_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.exists_middle

#check TopComb.PlumbingPlane.tau_nonneg
/-- info: 'TopComb.PlumbingPlane.tau_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.tau_nonneg

/-! ## `TopComb/TransformationGroups/SigmaHomology/PlumbingCoordinates.lean` -/

#check TopComb.TangentDisk.len_nonneg
/-- info: 'TopComb.TangentDisk.len_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.len_nonneg

#check TopComb.TangentDisk.continuous_fraction_base
/-- info: 'TopComb.TangentDisk.continuous_fraction_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_fraction_base

#check TopComb.TangentDisk.len_smul
/-- info: 'TopComb.TangentDisk.len_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.len_smul

#check TopComb.TangentDisk.tau_smul
/-- info: 'TopComb.TangentDisk.tau_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.tau_smul

#check TopComb.Plumbing.continuous_pieceCoord
/-- info: 'TopComb.Plumbing.continuous_pieceCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.continuous_pieceCoord

#check TopComb.exists_ball_pair
/-- info: 'TopComb.exists_ball_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ball_pair

#check TopComb.TangentDisk.continuous_len
/-- info: 'TopComb.TangentDisk.continuous_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_len

#check TopComb.TangentDisk.sub_kappa_sq
/-- info: 'TopComb.TangentDisk.sub_kappa_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.sub_kappa_sq

#check TopComb.TangentDisk.fraction_chart
/-- info: 'TopComb.TangentDisk.fraction_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.fraction_chart

#check TopComb.TangentDisk.sigma_smul
/-- info: 'TopComb.TangentDisk.sigma_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.sigma_smul

#check TopComb.Plumbing.pieceCoord_eq_of_glue
/-- info: 'TopComb.Plumbing.pieceCoord_eq_of_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.pieceCoord_eq_of_glue

#check TopComb.TangentDisk.tau_chart
/-- info: 'TopComb.TangentDisk.tau_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.tau_chart

#check TopComb.TangentDisk.len_reflect
/-- info: 'TopComb.TangentDisk.len_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.len_reflect

#check TopComb.TangentDisk.isUnit_iff_len
/-- info: 'TopComb.TangentDisk.isUnit_iff_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.isUnit_iff_len

#check TopComb.TangentDisk.continuous_kappa
/-- info: 'TopComb.TangentDisk.continuous_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_kappa

#check TopComb.TangentDisk.abs_sigma_le
/-- info: 'TopComb.TangentDisk.abs_sigma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.abs_sigma_le

#check TopComb.TangentDisk.sigma_reflect
/-- info: 'TopComb.TangentDisk.sigma_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.sigma_reflect

#check TopComb.Plumbing.coord_mem
/-- info: 'TopComb.Plumbing.coord_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.coord_mem

#check TopComb.TangentDisk.exists_coordinates
/-- info: 'TopComb.TangentDisk.exists_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.exists_coordinates

#check TopComb.Plumbing.coord_mk
/-- info: 'TopComb.Plumbing.coord_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.coord_mk

#check TopComb.TangentDisk.tau_reflect
/-- info: 'TopComb.TangentDisk.tau_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.tau_reflect

#check TopComb.TangentDisk.norm_base_chart
/-- info: 'TopComb.TangentDisk.norm_base_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.norm_base_chart

#check TopComb.TangentDisk.exists_smul_eq
/-- info: 'TopComb.TangentDisk.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.exists_smul_eq

#check TopComb.Plumbing.exists_coord_eq
/-- info: 'TopComb.Plumbing.exists_coord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.exists_coord_eq

#check TopComb.TangentDisk.len_sq
/-- info: 'TopComb.TangentDisk.len_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.len_sq

#check TopComb.Plumbing.neg_one_pow_mul_sq
/-- info: 'TopComb.Plumbing.neg_one_pow_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.neg_one_pow_mul_sq

#check TopComb.TangentDisk.sigma_chart
/-- info: 'TopComb.TangentDisk.sigma_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.sigma_chart

#check TopComb.TangentDisk.gram_det
/-- info: 'TopComb.TangentDisk.gram_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.gram_det

#check TopComb.TangentDisk.kappa_sq_le
/-- info: 'TopComb.TangentDisk.kappa_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.kappa_sq_le

#check TopComb.Plumbing.exists_smul_eq
/-- info: 'TopComb.Plumbing.exists_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.exists_smul_eq

#check TopComb.TangentDisk.continuous_sigma
/-- info: 'TopComb.TangentDisk.continuous_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_sigma

#check TopComb.Plumbing.coord_smul
/-- info: 'TopComb.Plumbing.coord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.coord_smul

#check TopComb.TangentDisk.kappa_reflect
/-- info: 'TopComb.TangentDisk.kappa_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.kappa_reflect

#check TopComb.TangentDisk.len_chart
/-- info: 'TopComb.TangentDisk.len_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.len_chart

#check TopComb.TangentDisk.len_le_one
/-- info: 'TopComb.TangentDisk.len_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.len_le_one

#check TopComb.TangentDisk.continuous_tau
/-- info: 'TopComb.TangentDisk.continuous_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.continuous_tau

#check TopComb.TangentDisk.kappa_chart
/-- info: 'TopComb.TangentDisk.kappa_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.kappa_chart

#check TopComb.TangentDisk.kappa_smul
/-- info: 'TopComb.TangentDisk.kappa_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TangentDisk.kappa_smul

/-! ## `TopComb/TransformationGroups/SigmaHomology/PlumbingOrbitMap.lean` -/

#check TopComb.PlumbingPlane.continuous_weight
/-- info: 'TopComb.PlumbingPlane.continuous_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.continuous_weight

#check TopComb.Plumbing.orbitMap_mem_poles
/-- info: 'TopComb.Plumbing.orbitMap_mem_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.orbitMap_mem_poles

#check TopComb.Plumbing.width_mul
/-- info: 'TopComb.Plumbing.width_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.width_mul

#check TopComb.Plumbing.mem_fixedPoints_iff
/-- info: 'TopComb.Plumbing.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.mem_fixedPoints_iff

#check TopComb.Plumbing.surjective_orbitMap
/-- info: 'TopComb.Plumbing.surjective_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.surjective_orbitMap

#check TopComb.Plumbing.mk_mem_fixedPoints_iff
/-- info: 'TopComb.Plumbing.mk_mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.mk_mem_fixedPoints_iff

#check TopComb.PlumbingPlane.weight_mul_le
/-- info: 'TopComb.PlumbingPlane.weight_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.weight_mul_le

#check TopComb.Plumbing.rescale_mem_coord
/-- info: 'TopComb.Plumbing.rescale_mem_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.rescale_mem_coord

#check TopComb.Plumbing.poles_subset_cap
/-- info: 'TopComb.Plumbing.poles_subset_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.poles_subset_cap

#check TopComb.Plumbing.stabilizer_mk
/-- info: 'TopComb.Plumbing.stabilizer_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.stabilizer_mk

#check TopComb.PlumbingPlane.injOn_toHalf
/-- info: 'TopComb.PlumbingPlane.injOn_toHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.injOn_toHalf

#check TopComb.PlumbingPlane.sqNorm_toHalf
/-- info: 'TopComb.PlumbingPlane.sqNorm_toHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.sqNorm_toHalf

#check TopComb.Plumbing.rescale_mem
/-- info: 'TopComb.Plumbing.rescale_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.rescale_mem

#check TopComb.Plumbing.orbitMap_mem_flat
/-- info: 'TopComb.Plumbing.orbitMap_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.orbitMap_mem_flat

#check TopComb.PlumbingPlane.exists_toHalf_eq
/-- info: 'TopComb.PlumbingPlane.exists_toHalf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.exists_toHalf_eq

#check TopComb.Plumbing.finite_poles_and_ncard
/-- info: 'TopComb.Plumbing.finite_poles_and_ncard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.finite_poles_and_ncard

#check TopComb.PlumbingPlane.weight_pos
/-- info: 'TopComb.PlumbingPlane.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.weight_pos

#check TopComb.Plumbing.pos_of_mem_poles
/-- info: 'TopComb.Plumbing.pos_of_mem_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.pos_of_mem_poles

#check TopComb.Plumbing.width_pos
/-- info: 'TopComb.Plumbing.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.width_pos

#check TopComb.PlumbingPlane.continuous_toHalf
/-- info: 'TopComb.PlumbingPlane.continuous_toHalf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlumbingPlane.continuous_toHalf

#check TopComb.Plumbing.orbitMap_mem_cap
/-- info: 'TopComb.Plumbing.orbitMap_mem_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.orbitMap_mem_cap

#check TopComb.Plumbing.orbitMap_eq_iff
/-- info: 'TopComb.Plumbing.orbitMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.orbitMap_eq_iff

#check TopComb.Plumbing.orbitTypeOf_eq
/-- info: 'TopComb.Plumbing.orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.orbitTypeOf_eq

/-! ## `TopComb/TransformationGroups/SigmaHomology/PlumbingHalfBall.lean` -/

#check TopComb.HalfBall.isLocallySmoothWithBoundary_of_slices
/-- info: 'TopComb.HalfBall.isLocallySmoothWithBoundary_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.isLocallySmoothWithBoundary_of_slices

#check TopComb.exists_spaceOver_plumbing
/-- info: 'TopComb.exists_spaceOver_plumbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spaceOver_plumbing

#check TopComb.Plumbing.exists_isLinearSlice
/-- info: 'TopComb.Plumbing.exists_isLinearSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.exists_isLinearSlice

#check TopComb.exists_isOpenEmbedding_of_isOpen
/-- info: 'TopComb.exists_isOpenEmbedding_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenEmbedding_of_isOpen

#check TopComb.HalfBall.exists_isLinearSlice_of_notMem
/-- info: 'TopComb.HalfBall.exists_isLinearSlice_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfBall.exists_isLinearSlice_of_notMem

#check TopComb.Plumbing.exists_isLinearSlice_of_chart
/-- info: 'TopComb.Plumbing.exists_isLinearSlice_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Plumbing.exists_isLinearSlice_of_chart
