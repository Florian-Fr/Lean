import GHSpheres

/-! # Statement and axiom audit for arXiv:2301.00246v2 -/

-- Definition 1.1
#check GHSpheres.cnk_eq_sInf
/-- info: 'GHSpheres.cnk_eq_sInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_eq_sInf

-- Main Theorem
#check GHSpheres.main_theorem
/-- info: 'GHSpheres.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.main_theorem
#check GHSpheres.cnk_le_two_ghDist
/-- info: 'GHSpheres.cnk_le_two_ghDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_le_two_ghDist

-- Table 1 (lower bounds) and the limit in §1
#check GHSpheres.table_1_lower
/-- info: 'GHSpheres.table_1_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.table_1_lower
#check GHSpheres.table_1_one_two
/-- info: 'GHSpheres.table_1_one_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.table_1_one_two
#check GHSpheres.tendsto_two_ghDist
/-- info: 'GHSpheres.tendsto_two_ghDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.tendsto_two_ghDist
#check GHSpheres.two_ghDist_le_pi
/-- info: 'GHSpheres.two_ghDist_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.two_ghDist_le_pi

-- Theorem 1.2
#check GHSpheres.two_ghDist_le
/-- info: 'GHSpheres.two_ghDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.two_ghDist_le

-- Theorem 1.3
#check GHSpheres.cnk_le_modDisc
/-- info: 'GHSpheres.cnk_le_modDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_le_modDisc

-- Theorems 3.1–3.4 (cited)
#check GHSpheres.thm31
/-- info: 'GHSpheres.thm31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm31
#check GHSpheres.thm32
/-- info: 'GHSpheres.thm32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm32
#check GHSpheres.thm33
/-- info: 'GHSpheres.thm33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm33
#check GHSpheres.thm34
/-- info: 'GHSpheres.thm34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm34

-- §3: the Kalton–Ostrovskii formula and the codistortion (library)
#check TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion
/-- info: 'TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion
#check TopComb.dist_comp_lt_of_pairECodistortion_lt
/-- info: 'TopComb.dist_comp_lt_of_pairECodistortion_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_comp_lt_of_pairECodistortion_lt

-- Lemma 3.5
#check GHSpheres.lemma35
/-- info: 'GHSpheres.lemma35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma35
#check GHSpheres.lemma35_odd
/-- info: 'GHSpheres.lemma35_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma35_odd
#check GHSpheres.lemma35_extended
/-- info: 'GHSpheres.lemma35_extended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma35_extended
#check GHSpheres.lemma35_extended_odd
/-- info: 'GHSpheres.lemma35_extended_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma35_extended_odd

-- Lemma 4.1
#check GHSpheres.lemma41_all
/-- info: 'GHSpheres.lemma41_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma41_all

-- Remark 4.2
#check GHSpheres.remark42
/-- info: 'GHSpheres.remark42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark42

-- Theorem 4.3
#check GHSpheres.thm43_endpoint
/-- info: 'GHSpheres.thm43_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm43_endpoint
#check GHSpheres.thm43_bounded
/-- info: 'GHSpheres.thm43_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm43_bounded
#check GHSpheres.thm43_ghDist
/-- info: 'GHSpheres.thm43_ghDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm43_ghDist
#check GHSpheres.thm43_of_antipodal_model
/-- info: 'GHSpheres.thm43_of_antipodal_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm43_of_antipodal_model

-- §5: monotonicity and the strict convention
#check GHSpheres.cnk_mono
/-- info: 'GHSpheres.cnk_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_mono
#check GHSpheres.cnkStrict_eq_cnk
/-- info: 'GHSpheres.cnkStrict_eq_cnk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnkStrict_eq_cnk

-- §5: contractibility of `VR(Sⁿ; π)` and `c_{n,k} ≤ π`
#check GHSpheres.contractibleSpace_ripsComplex_pi
/-- info: 'GHSpheres.contractibleSpace_ripsComplex_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.contractibleSpace_ripsComplex_pi
#check GHSpheres.contractibleSpace_ripsComplex_of_forall_dist_le
/-- info: 'GHSpheres.contractibleSpace_ripsComplex_of_forall_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.contractibleSpace_ripsComplex_of_forall_dist_le
#check TopComb.Rips.cnk_le_pi
/-- info: 'TopComb.Rips.cnk_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.cnk_le_pi

-- Theorem 5.1 (full direct proof)
#check GHSpheres.thm51
/-- info: 'GHSpheres.thm51' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm51
#check GHSpheres.cnk_circle_odd
/-- info: 'GHSpheres.cnk_circle_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_circle_odd
#check GHSpheres.exists_odd_circle_modDisc_le
/-- info: 'GHSpheres.exists_odd_circle_modDisc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.exists_odd_circle_modDisc_le

-- Theorem 5.1 (even-degree formula and odd-degree lower bound)
#check GHSpheres.cnk_circle_even
/-- info: 'GHSpheres.cnk_circle_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_circle_even
#check GHSpheres.circleRadius_le_cnk_odd
/-- info: 'GHSpheres.circleRadius_le_cnk_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.circleRadius_le_cnk_odd

-- Theorem 5.1 (odd-degree upper bound, through Vietoris–Rips complexes of circle samples)
#check GHSpheres.cnk_circle_odd_le_circleSample
/-- info: 'GHSpheres.cnk_circle_odd_le_circleSample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_circle_odd_le_circleSample

-- Theorem 5.2 and basic critical scale values
#check GHSpheres.thm52
/-- info: 'GHSpheres.thm52' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.thm52
#check GHSpheres.cnk_succ_succ_eq_simplexAngle
/-- info: 'GHSpheres.cnk_succ_succ_eq_simplexAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_succ_succ_eq_simplexAngle
#check GHSpheres.cnk_eq_zero_iff
/-- info: 'GHSpheres.cnk_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_eq_zero_iff
#check GHSpheres.cnk_zero_target
/-- info: 'GHSpheres.cnk_zero_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_zero_target

-- Theorem 5.3
#check GHSpheres.pi_sub_two_covRP_le_cnk
/-- info: 'GHSpheres.pi_sub_two_covRP_le_cnk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.pi_sub_two_covRP_le_cnk
#check GHSpheres.tendsto_cnk
/-- info: 'GHSpheres.tendsto_cnk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.tendsto_cnk

-- Corollary 5.4
#check GHSpheres.tendsto_odd_distortion
/-- info: 'GHSpheres.tendsto_odd_distortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.tendsto_odd_distortion

-- Remark 5.5
#check GHSpheres.covRP_le_covS_succ
/-- info: 'GHSpheres.covRP_le_covS_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.covRP_le_covS_succ
#check GHSpheres.remark_5_5
/-- info: 'GHSpheres.remark_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_5
#check GHSpheres.remark_5_5_ghDist
/-- info: 'GHSpheres.remark_5_5_ghDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_5_ghDist
#check GHSpheres.remark_5_5_circle
/-- info: 'GHSpheres.remark_5_5_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_5_circle
#check GHSpheres.simplexAngle_one_lt_cnk
/-- info: 'GHSpheres.simplexAngle_one_lt_cnk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.simplexAngle_one_lt_cnk

-- Remark 5.6
#check GHSpheres.cnk_le_of_packed
/-- info: 'GHSpheres.cnk_le_of_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_le_of_packed
#check GHSpheres.cnk_lt_pi
/-- info: 'GHSpheres.cnk_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_lt_pi

-- Remark 5.8
#check GHSpheres.remark_5_8_face
/-- info: 'GHSpheres.remark_5_8_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_8_face
#check GHSpheres.covS_two_twelve_le
/-- info: 'GHSpheres.covS_two_twelve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.covS_two_twelve_le
#check GHSpheres.covRP_two_six_le
/-- info: 'GHSpheres.covRP_two_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.covRP_two_six_le
#check GHSpheres.remark_5_8
/-- info: 'GHSpheres.remark_5_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_8

-- Remark 5.9
#check GHSpheres.remark_5_9_vertices
/-- info: 'GHSpheres.remark_5_9_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_9_vertices
#check GHSpheres.remark_5_9_closest
/-- info: 'GHSpheres.remark_5_9_closest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_9_closest
#check GHSpheres.remark_5_9_cell
/-- info: 'GHSpheres.remark_5_9_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_9_cell
#check GHSpheres.covS_three_le
/-- info: 'GHSpheres.covS_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.covS_three_le
#check GHSpheres.covRP_three_le
/-- info: 'GHSpheres.covRP_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.covRP_three_le
#check GHSpheres.remark_5_9
/-- info: 'GHSpheres.remark_5_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_9
#check GHSpheres.remark_5_9_cell_centre
/-- info: 'GHSpheres.remark_5_9_cell_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_9_cell_centre

-- Lemma 6.1
#check GHSpheres.lemma61
/-- info: 'GHSpheres.lemma61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma61

-- Theorem 7.1
#check GHSpheres.simplexAngle_le_modDisc
/-- info: 'GHSpheres.simplexAngle_le_modDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.simplexAngle_le_modDisc
#check GHSpheres.dubinsSchwarz_attained_all
/-- info: 'GHSpheres.dubinsSchwarz_attained_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.dubinsSchwarz_attained_all

-- Corollary 7.2
#check GHSpheres.tendsto_odd_modDisc
/-- info: 'GHSpheres.tendsto_odd_modDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.tendsto_odd_modDisc

-- Remark 7.3
#check GHSpheres.modDisc_le_mapEDistortion
/-- info: 'GHSpheres.modDisc_le_mapEDistortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.modDisc_le_mapEDistortion

-- Lemma 7.4
#check GHSpheres.lemma74
/-- info: 'GHSpheres.lemma74' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma74

-- Remark 7.5
#check GHSpheres.remark75
/-- info: 'GHSpheres.remark75' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark75

-- Theorem 7.6
#check GHSpheres.exists_odd_modDisc_le
/-- info: 'GHSpheres.exists_odd_modDisc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.exists_odd_modDisc_le
#check GHSpheres.odd_modDisc_iInf_eq_cnk
/-- info: 'GHSpheres.odd_modDisc_iInf_eq_cnk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.odd_modDisc_iInf_eq_cnk

-- Lemma 7.7
#check GHSpheres.lemma77
/-- info: 'GHSpheres.lemma77' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma77
#check GHSpheres.lemma77_counterexample
/-- info: 'GHSpheres.lemma77_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma77_counterexample

-- Theorem 7.9
#check GHSpheres.cnk_le_modDisc_of_coindex
/-- info: 'GHSpheres.cnk_le_modDisc_of_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_le_modDisc_of_coindex
#check GHSpheres.cnk_le_modDisc_of_connected
/-- info: 'GHSpheres.cnk_le_modDisc_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.cnk_le_modDisc_of_connected

-- Lemma 7.10
#check GHSpheres.modDiscAt_comp_le
/-- info: 'GHSpheres.modDiscAt_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.modDiscAt_comp_le
#check GHSpheres.modDisc_comp_le
/-- info: 'GHSpheres.modDisc_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.modDisc_comp_le

-- Corollary 7.11 and Proposition 7.12
#check GHSpheres.two_sin_le_modDisc
/-- info: 'GHSpheres.two_sin_le_modDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.two_sin_le_modDisc
#check GHSpheres.two_sub_two_cos_le
/-- info: 'GHSpheres.two_sub_two_cos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.two_sub_two_cos_le

-- Lemma 7.13
#check GHSpheres.lemma713
/-- info: 'GHSpheres.lemma713' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.lemma713

-- Example 7.8 (exact modulus attainment)
#check GHSpheres.example78
/-- info: 'GHSpheres.example78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.example78

-- Identification of the two Gromov–Hausdorff distance definitions.
/-- info: 'GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist

/-! Remark 5.7 and the homotopy type of the Rips complex of the two-sphere. -/

-- GHSpheres/KatzApproximation.lean
#check GHSpheres.Katz.Approx.sampler
/--
info: 'GHSpheres.Katz.Approx.sampler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.sampler
#check GHSpheres.Katz.Approx.open_neighbors
/--
info: 'GHSpheres.Katz.Approx.open_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.open_neighbors
#check GHSpheres.Katz.Approx.sample_reconstruction
/--
info: 'GHSpheres.Katz.Approx.sample_reconstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.sample_reconstruction

-- GHSpheres/KatzBalanced.lean
#check GHSpheres.Katz.BalancedAt
/--
info: 'GHSpheres.Katz.BalancedAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.BalancedAt
#check GHSpheres.Katz.balanced_regular
/--
info: 'GHSpheres.Katz.balanced_regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.balanced_regular
#check GHSpheres.Katz.exists_unbalanced
/--
info: 'GHSpheres.Katz.exists_unbalanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.exists_unbalanced

-- GHSpheres/KatzBase.lean
#check GHSpheres.Katz.cutoff
/--
info: 'GHSpheres.Katz.cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cutoff
#check GHSpheres.Katz.cutoff_lt_half
/--
info: 'GHSpheres.Katz.cutoff_lt_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cutoff_lt_half
#check GHSpheres.Katz.Small
/--
info: 'GHSpheres.Katz.Small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Small
#check GHSpheres.Katz.Base
/--
info: 'GHSpheres.Katz.Base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Base
#check GHSpheres.Katz.Close
/--
info: 'GHSpheres.Katz.Close' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Close
#check GHSpheres.Katz.Small.half
/--
info: 'GHSpheres.Katz.Small.half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Small.half

-- GHSpheres/KatzBox.lean
#check GHSpheres.Katz.Box
/--
info: 'GHSpheres.Katz.Box' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box
#check GHSpheres.Katz.Box.pick
/--
info: 'GHSpheres.Katz.Box.pick' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.pick
#check GHSpheres.Katz.Box.Other
/--
info: 'GHSpheres.Katz.Box.Other' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.Other
#check GHSpheres.Katz.Box.other
/--
info: 'GHSpheres.Katz.Box.other' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.other
#check GHSpheres.Katz.Box.triangles
/--
info: 'GHSpheres.Katz.Box.triangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.triangles
#check GHSpheres.Katz.Box.other_small
/--
info: 'GHSpheres.Katz.Box.other_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.other_small
#check GHSpheres.Katz.Box.pick_shape
/--
info: 'GHSpheres.Katz.Box.pick_shape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.pick_shape
#check GHSpheres.Katz.Box.facets
/--
info: 'GHSpheres.Katz.Box.facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.facets
#check GHSpheres.Katz.Box.in_region
/--
info: 'GHSpheres.Katz.Box.in_region' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.in_region
#check GHSpheres.Katz.Box.Fits
/--
info: 'GHSpheres.Katz.Box.Fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.Fits
#check GHSpheres.Katz.Box.pick_fits
/--
info: 'GHSpheres.Katz.Box.pick_fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.pick_fits
#check GHSpheres.Katz.Box.update_fits
/--
info: 'GHSpheres.Katz.Box.update_fits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.update_fits
#check GHSpheres.Katz.Box.select
/--
info: 'GHSpheres.Katz.Box.select' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.select
#check GHSpheres.Katz.Box.homotopy
/--
info: 'GHSpheres.Katz.Box.homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Box.homotopy

-- GHSpheres/KatzCap.lean
#check GHSpheres.Katz.cap_good
/--
info: 'GHSpheres.Katz.cap_good' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cap_good
#check GHSpheres.Katz.cap_cover
/--
info: 'GHSpheres.Katz.cap_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cap_cover

-- GHSpheres/KatzCarrier.lean
#check GHSpheres.Katz.Carrier
/--
info: 'GHSpheres.Katz.Carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier
#check GHSpheres.Katz.Carrier.Carries
/--
info: 'GHSpheres.Katz.Carrier.Carries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.Carries
#check GHSpheres.Katz.Carrier.fill
/--
info: 'GHSpheres.Katz.Carrier.fill' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.fill
#check GHSpheres.Katz.Carrier.cut
/--
info: 'GHSpheres.Katz.Carrier.cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.cut
#check GHSpheres.Katz.Carrier.hep
/--
info: 'GHSpheres.Katz.Carrier.hep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.hep
#check GHSpheres.Katz.Carrier.simplex_le
/--
info: 'GHSpheres.Katz.Carrier.simplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.simplex_le
#check GHSpheres.Katz.Carrier.Piece
/--
info: 'GHSpheres.Katz.Carrier.Piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.Piece
#check GHSpheres.Katz.Carrier.self_piece
/--
info: 'GHSpheres.Katz.Carrier.self_piece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.self_piece
#check GHSpheres.Katz.Carrier.exists_map
/--
info: 'GHSpheres.Katz.Carrier.exists_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.exists_map
#check GHSpheres.Katz.Carrier.homotopic
/--
info: 'GHSpheres.Katz.Carrier.homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.homotopic

-- GHSpheres/KatzCentroid.lean
#check GHSpheres.Katz.centroid_independent
/--
info: 'GHSpheres.Katz.centroid_independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.centroid_independent

-- GHSpheres/KatzCharts.lean
#check GHSpheres.Katz.isOpenQuotientMap_forget
/--
info: 'GHSpheres.Katz.isOpenQuotientMap_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.isOpenQuotientMap_forget
#check GHSpheres.Katz.Compatible
/--
info: 'GHSpheres.Katz.Compatible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Compatible
#check GHSpheres.Katz.compatible_forget
/--
info: 'GHSpheres.Katz.compatible_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.compatible_forget
#check GHSpheres.Katz.compatible_self
/--
info: 'GHSpheres.Katz.compatible_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.compatible_self
#check GHSpheres.Katz.Compatible.symm
/--
info: 'GHSpheres.Katz.Compatible.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Compatible.symm
#check GHSpheres.Katz.isOpen_compatible
/--
info: 'GHSpheres.Katz.isOpen_compatible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.isOpen_compatible

-- GHSpheres/KatzClassification.lean
#check GHSpheres.Katz.compat_equiv
/--
info: 'GHSpheres.Katz.compat_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.compat_equiv
#check GHSpheres.Katz.upper_rotation
/--
info: 'GHSpheres.Katz.upper_rotation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.upper_rotation
#check GHSpheres.Katz.Gram.tetrahedralGroup
/--
info: 'GHSpheres.Katz.Gram.tetrahedralGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.tetrahedralGroup
#check GHSpheres.Katz.ModelSpace
/--
info: 'GHSpheres.Katz.ModelSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.ModelSpace
#check GHSpheres.Katz.classification_strict
/--
info: 'GHSpheres.Katz.classification_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.classification_strict
#check GHSpheres.Katz.classification
/--
info: 'GHSpheres.Katz.classification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.classification

-- GHSpheres/KatzCluster.lean
#check GHSpheres.Katz.Close.symm
/--
info: 'GHSpheres.Katz.Close.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Close.symm
#check GHSpheres.Katz.Small.close_self
/--
info: 'GHSpheres.Katz.Small.close_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Small.close_self
#check GHSpheres.Katz.Small.of_subset
/--
info: 'GHSpheres.Katz.Small.of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Small.of_subset
#check GHSpheres.Katz.Base.eq_of_close
/--
info: 'GHSpheres.Katz.Base.eq_of_close' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Base.eq_of_close
#check GHSpheres.Katz.base_replace
/--
info: 'GHSpheres.Katz.base_replace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.base_replace
#check GHSpheres.Katz.close_unique
/--
info: 'GHSpheres.Katz.close_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.close_unique
#check GHSpheres.Katz.close_trans
/--
info: 'GHSpheres.Katz.close_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.close_trans

-- GHSpheres/KatzCommon.lean
#check GHSpheres.Katz.contractible_common
/--
info: 'GHSpheres.Katz.contractible_common' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.contractible_common

-- GHSpheres/KatzComparison.lean
#check GHSpheres.Katz.flag_le
/--
info: 'GHSpheres.Katz.flag_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.flag_le
#check GHSpheres.Katz.flag_equivalence
/--
info: 'GHSpheres.Katz.flag_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.flag_equivalence

-- GHSpheres/KatzCompat.lean
#check GHSpheres.Katz.points_unit
/--
info: 'GHSpheres.Katz.points_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_unit
#check GHSpheres.Katz.points_zero
/--
info: 'GHSpheres.Katz.points_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_zero
#check GHSpheres.Katz.points_nonempty
/--
info: 'GHSpheres.Katz.points_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_nonempty
#check GHSpheres.Katz.points_card
/--
info: 'GHSpheres.Katz.points_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_card
#check GHSpheres.Katz.reflectOrdered
/--
info: 'GHSpheres.Katz.reflectOrdered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.reflectOrdered
#check GHSpheres.Katz.opposite
/--
info: 'GHSpheres.Katz.opposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.opposite
#check GHSpheres.Katz.opposite_involutive
/--
info: 'GHSpheres.Katz.opposite_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.opposite_involutive
#check GHSpheres.Katz.points_opposite
/--
info: 'GHSpheres.Katz.points_opposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_opposite
#check GHSpheres.Katz.compatGraph
/--
info: 'GHSpheres.Katz.compatGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.compatGraph
#check GHSpheres.Katz.compatRefl
/--
info: 'GHSpheres.Katz.compatRefl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.compatRefl

-- GHSpheres/KatzDecomposition.lean
#check GHSpheres.Katz.lowerPart
/--
info: 'GHSpheres.Katz.lowerPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.lowerPart
#check GHSpheres.Katz.upperPart
/--
info: 'GHSpheres.Katz.upperPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.upperPart
#check GHSpheres.Katz.mem_upper
/--
info: 'GHSpheres.Katz.mem_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.mem_upper
#check GHSpheres.Katz.lower_equiv
/--
info: 'GHSpheres.Katz.lower_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.lower_equiv
#check GHSpheres.Katz.split_of_cover
/--
info: 'GHSpheres.Katz.split_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.split_of_cover
#check GHSpheres.Katz.decomposition
/--
info: 'GHSpheres.Katz.decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.decomposition
#check GHSpheres.Katz.decomposition_vr
/--
info: 'GHSpheres.Katz.decomposition_vr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.decomposition_vr
#check GHSpheres.Katz.decomposition_strict
/--
info: 'GHSpheres.Katz.decomposition_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.decomposition_strict

-- GHSpheres/KatzDeficit.lean
#check GHSpheres.Katz.tetra_deficit
/--
info: 'GHSpheres.Katz.tetra_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.tetra_deficit

-- GHSpheres/KatzEdge.lean
#check GHSpheres.Katz.tetra_abs
/--
info: 'GHSpheres.Katz.tetra_abs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.tetra_abs

-- GHSpheres/KatzExchange.lean
#check GHSpheres.Katz.exchange
/--
info: 'GHSpheres.Katz.exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.exchange

-- GHSpheres/KatzFaceJoin.lean
#check GHSpheres.Katz.Split.low
/--
info: 'GHSpheres.Katz.Split.low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.low
#check GHSpheres.Katz.Split.face_inclusion
/--
info: 'GHSpheres.Katz.Split.face_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.face_inclusion
#check GHSpheres.Katz.Split.low_homeomorph
/--
info: 'GHSpheres.Katz.Split.low_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.low_homeomorph
#check GHSpheres.Katz.Split.face_join
/--
info: 'GHSpheres.Katz.Split.face_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.face_join

-- GHSpheres/KatzFiber.lean
#check GHSpheres.Katz.continuous_flip
/--
info: 'GHSpheres.Katz.continuous_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.continuous_flip
#check GHSpheres.Katz.flip_mapDomain
/--
info: 'GHSpheres.Katz.flip_mapDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.flip_mapDomain
#check GHSpheres.Katz.flip_apply
/--
info: 'GHSpheres.Katz.flip_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.flip_apply
#check GHSpheres.Katz.flip_involutive
/--
info: 'GHSpheres.Katz.flip_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.flip_involutive
#check GHSpheres.Katz.supp
/--
info: 'GHSpheres.Katz.supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.supp
#check GHSpheres.Katz.supp_unit
/--
info: 'GHSpheres.Katz.supp_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.supp_unit
#check GHSpheres.Katz.supp_dot
/--
info: 'GHSpheres.Katz.supp_dot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.supp_dot
#check GHSpheres.Katz.supp_zero
/--
info: 'GHSpheres.Katz.supp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.supp_zero
#check GHSpheres.Katz.supp_flip
/--
info: 'GHSpheres.Katz.supp_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.supp_flip
#check GHSpheres.Katz.isOpen_mem_supp
/--
info: 'GHSpheres.Katz.isOpen_mem_supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.isOpen_mem_supp
#check GHSpheres.Katz.isOpen_subsupp
/--
info: 'GHSpheres.Katz.isOpen_subsupp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.isOpen_subsupp
#check GHSpheres.Katz.partialVertex
/--
info: 'GHSpheres.Katz.partialVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.partialVertex
#check GHSpheres.Katz.part
/--
info: 'GHSpheres.Katz.part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.part
#check GHSpheres.Katz.part_flip
/--
info: 'GHSpheres.Katz.part_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.part_flip
#check GHSpheres.Katz.weights
/--
info: 'GHSpheres.Katz.weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.weights

-- GHSpheres/KatzFrame.lean
#check GHSpheres.Katz.FrameSpace
/--
info: 'GHSpheres.Katz.FrameSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameSpace
#check GHSpheres.Katz.FrameData.d₁
/--
info: 'GHSpheres.Katz.FrameData.d₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameData.d₁
#check GHSpheres.Katz.FrameData.d₂
/--
info: 'GHSpheres.Katz.FrameData.d₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameData.d₂
#check GHSpheres.Katz.FrameData.d₃
/--
info: 'GHSpheres.Katz.FrameData.d₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameData.d₃
#check GHSpheres.Katz.FrameData.xy
/--
info: 'GHSpheres.Katz.FrameData.xy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameData.xy
#check GHSpheres.Katz.FrameData.coeff
/--
info: 'GHSpheres.Katz.FrameData.coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameData.coeff
#check GHSpheres.Katz.FrameData.coord
/--
info: 'GHSpheres.Katz.FrameData.coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.FrameData.coord
#check GHSpheres.Katz.frame
/--
info: 'GHSpheres.Katz.frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.frame
#check GHSpheres.Katz.continuous_frame
/--
info: 'GHSpheres.Katz.continuous_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.continuous_frame
#check GHSpheres.Katz.frame_neg
/--
info: 'GHSpheres.Katz.frame_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.frame_neg
#check GHSpheres.Katz.frame_perm
/--
info: 'GHSpheres.Katz.frame_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.frame_perm
#check GHSpheres.Katz.frame_ne_zero
/--
info: 'GHSpheres.Katz.frame_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.frame_ne_zero

-- GHSpheres/KatzGale.lean
#check GHSpheres.Katz.gale_sort
/--
info: 'GHSpheres.Katz.gale_sort' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.gale_sort
#check GHSpheres.Katz.relation_unique_zero
/--
info: 'GHSpheres.Katz.relation_unique_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.relation_unique_zero

-- GHSpheres/KatzGlue.lean
#check GHSpheres.Katz.Marked
/--
info: 'GHSpheres.Katz.Marked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Marked
#check GHSpheres.Katz.Marked.mem
/--
info: 'GHSpheres.Katz.Marked.mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Marked.mem
#check GHSpheres.Katz.Marked.mono
/--
info: 'GHSpheres.Katz.Marked.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Marked.mono
#check GHSpheres.Katz.Marked.neg
/--
info: 'GHSpheres.Katz.Marked.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Marked.neg
#check GHSpheres.Katz.exists_marked
/--
info: 'GHSpheres.Katz.exists_marked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.exists_marked
#check GHSpheres.Katz.no_coindex_of_charts
/--
info: 'GHSpheres.Katz.no_coindex_of_charts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.no_coindex_of_charts

-- GHSpheres/KatzGram.lean
#check GHSpheres.Katz.Gram.p
/--
info: 'GHSpheres.Katz.Gram.p' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.p
#check GHSpheres.Katz.Gram.p_sum
/--
info: 'GHSpheres.Katz.Gram.p_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.p_sum
#check GHSpheres.Katz.Gram.p_ne_zero
/--
info: 'GHSpheres.Katz.Gram.p_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.p_ne_zero
#check GHSpheres.Katz.Gram.pairing
/--
info: 'GHSpheres.Katz.Gram.pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.pairing
#check GHSpheres.Katz.Gram.pairing_gram
/--
info: 'GHSpheres.Katz.Gram.pairing_gram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.pairing_gram
#check GHSpheres.Katz.Gram.pairing_pos
/--
info: 'GHSpheres.Katz.Gram.pairing_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.pairing_pos
#check GHSpheres.Katz.Gram.pairing_one
/--
info: 'GHSpheres.Katz.Gram.pairing_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.pairing_one
#check GHSpheres.Katz.Gram.Admissible
/--
info: 'GHSpheres.Katz.Gram.Admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.Admissible
#check GHSpheres.Katz.Gram.Weighted
/--
info: 'GHSpheres.Katz.Gram.Weighted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.Weighted
#check GHSpheres.Katz.Gram.admissible_one
/--
info: 'GHSpheres.Katz.Gram.admissible_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.admissible_one
#check GHSpheres.Katz.Gram.Admissible.segment
/--
info: 'GHSpheres.Katz.Gram.Admissible.segment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.Admissible.segment

-- GHSpheres/KatzHemisphere.lean
#check GHSpheres.Katz.cap
/--
info: 'GHSpheres.Katz.cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cap
#check GHSpheres.Katz.self_mem_cap
/--
info: 'GHSpheres.Katz.self_mem_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.self_mem_cap
#check GHSpheres.Katz.cap_nonempty
/--
info: 'GHSpheres.Katz.cap_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cap_nonempty
#check GHSpheres.Katz.cap_open
/--
info: 'GHSpheres.Katz.cap_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cap_open
#check GHSpheres.Katz.cap_all
/--
info: 'GHSpheres.Katz.cap_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cap_all
#check GHSpheres.Katz.hemi
/--
info: 'GHSpheres.Katz.hemi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.hemi
#check GHSpheres.Katz.mem_hemi
/--
info: 'GHSpheres.Katz.mem_hemi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.mem_hemi
#check GHSpheres.Katz.hemisphere_pole
/--
info: 'GHSpheres.Katz.hemisphere_pole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.hemisphere_pole
#check GHSpheres.Katz.notMem_hemi
/--
info: 'GHSpheres.Katz.notMem_hemi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.notMem_hemi
#check GHSpheres.Katz.AddsAcute
/--
info: 'GHSpheres.Katz.AddsAcute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.AddsAcute
#check GHSpheres.Katz.hemi_inclusion
/--
info: 'GHSpheres.Katz.hemi_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.hemi_inclusion
#check GHSpheres.Katz.addsAcute_vr
/--
info: 'GHSpheres.Katz.addsAcute_vr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.addsAcute_vr
#check GHSpheres.Katz.addsAcute_strict
/--
info: 'GHSpheres.Katz.addsAcute_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.addsAcute_strict

-- GHSpheres/KatzInclusion.lean
#check GHSpheres.Katz.inclusion_of_carriers
/--
info: 'GHSpheres.Katz.inclusion_of_carriers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.inclusion_of_carriers
#check GHSpheres.Katz.contractible_union
/--
info: 'GHSpheres.Katz.contractible_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.contractible_union

-- GHSpheres/KatzJoin.lean
#check GHSpheres.Katz.Join.equivalence
/--
info: 'GHSpheres.Katz.Join.equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.equivalence

-- GHSpheres/KatzJoinContinuity.lean
#check GHSpheres.Katz.Join.continuous_interpolate
/--
info: 'GHSpheres.Katz.Join.continuous_interpolate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.continuous_interpolate
#check GHSpheres.Katz.Join.continuous_test
/--
info: 'GHSpheres.Katz.Join.continuous_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.continuous_test
#check GHSpheres.Katz.Join.continuous_extract
/--
info: 'GHSpheres.Katz.Join.continuous_extract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.continuous_extract

-- GHSpheres/KatzJoinModel.lean
#check GHSpheres.Katz.join_of_upper
/--
info: 'GHSpheres.Katz.join_of_upper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.join_of_upper

-- GHSpheres/KatzJoinParameters.lean
#check GHSpheres.Katz.Join.total
/--
info: 'GHSpheres.Katz.Join.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.total
#check GHSpheres.Katz.Join.total_smul
/--
info: 'GHSpheres.Katz.Join.total_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.total_smul
#check GHSpheres.Katz.Join.total_sum
/--
info: 'GHSpheres.Katz.Join.total_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.total_sum
#check GHSpheres.Katz.Join.interpolate
/--
info: 'GHSpheres.Katz.Join.interpolate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.interpolate
#check GHSpheres.Katz.Join.representation
/--
info: 'GHSpheres.Katz.Join.representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.representation
#check GHSpheres.Katz.Join.interpolate_zero
/--
info: 'GHSpheres.Katz.Join.interpolate_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.interpolate_zero
#check GHSpheres.Katz.Join.interpolate_one
/--
info: 'GHSpheres.Katz.Join.interpolate_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.interpolate_one
#check GHSpheres.Katz.Join.unique
/--
info: 'GHSpheres.Katz.Join.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.unique
#check GHSpheres.Katz.Join.extract
/--
info: 'GHSpheres.Katz.Join.extract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.extract
#check GHSpheres.Katz.Join.extract_interpolate
/--
info: 'GHSpheres.Katz.Join.extract_interpolate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Join.extract_interpolate

-- GHSpheres/KatzLabel.lean
#check GHSpheres.Katz.points_small
/--
info: 'GHSpheres.Katz.points_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_small
#check GHSpheres.Katz.Compatible.small
/--
info: 'GHSpheres.Katz.Compatible.small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Compatible.small
#check GHSpheres.Katz.labeling
/--
info: 'GHSpheres.Katz.labeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.labeling
#check GHSpheres.Katz.labeling_forget
/--
info: 'GHSpheres.Katz.labeling_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.labeling_forget
#check GHSpheres.Katz.labeling_close
/--
info: 'GHSpheres.Katz.labeling_close' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.labeling_close

-- GHSpheres/KatzModel.lean
#check GHSpheres.Katz.Gram.direction
/--
info: 'GHSpheres.Katz.Gram.direction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.direction
#check GHSpheres.Katz.Gram.mass
/--
info: 'GHSpheres.Katz.Gram.mass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.mass
#check GHSpheres.Katz.Gram.mass_pos
/--
info: 'GHSpheres.Katz.Gram.mass_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.mass_pos
#check GHSpheres.Katz.Gram.norm_smul_direction
/--
info: 'GHSpheres.Katz.Gram.norm_smul_direction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.norm_smul_direction
#check GHSpheres.Katz.Gram.direction_shape
/--
info: 'GHSpheres.Katz.Gram.direction_shape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.direction_shape
#check GHSpheres.Katz.Gram.continuous_direction
/--
info: 'GHSpheres.Katz.Gram.continuous_direction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.continuous_direction
#check GHSpheres.Katz.Gram.continuous_mass
/--
info: 'GHSpheres.Katz.Gram.continuous_mass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.continuous_mass
#check GHSpheres.Katz.Gram.scaled
/--
info: 'GHSpheres.Katz.Gram.scaled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.scaled
#check GHSpheres.Katz.Gram.scaled_pos
/--
info: 'GHSpheres.Katz.Gram.scaled_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.scaled_pos
#check GHSpheres.Katz.Gram.vertices_scaled
/--
info: 'GHSpheres.Katz.Gram.vertices_scaled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices_scaled
#check GHSpheres.Katz.Gram.scaled_mem
/--
info: 'GHSpheres.Katz.Gram.scaled_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.scaled_mem
#check GHSpheres.Katz.Gram.scaled_continuous
/--
info: 'GHSpheres.Katz.Gram.scaled_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.scaled_continuous
#check GHSpheres.Katz.Gram.scaled_direction
/--
info: 'GHSpheres.Katz.Gram.scaled_direction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.scaled_direction
#check GHSpheres.Katz.Gram.norm_scaled
/--
info: 'GHSpheres.Katz.Gram.norm_scaled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.norm_scaled
#check GHSpheres.Katz.Gram.assemble_direction
/--
info: 'GHSpheres.Katz.Gram.assemble_direction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.assemble_direction
#check GHSpheres.Katz.Gram.assemble_mass
/--
info: 'GHSpheres.Katz.Gram.assemble_mass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.assemble_mass
#check GHSpheres.Katz.Gram.weightedModel
/--
info: 'GHSpheres.Katz.Gram.weightedModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedModel
#check GHSpheres.Katz.Gram.weightedModel_perm
/--
info: 'GHSpheres.Katz.Gram.weightedModel_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedModel_perm

-- GHSpheres/KatzMove.lean
#check GHSpheres.Katz.perturb_vertex
/--
info: 'GHSpheres.Katz.perturb_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.perturb_vertex

-- GHSpheres/KatzNeighborhood.lean
#check GHSpheres.Katz.neighbors
/--
info: 'GHSpheres.Katz.neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.neighbors
#check GHSpheres.Katz.neighborhood
/--
info: 'GHSpheres.Katz.neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.neighborhood
#check GHSpheres.Katz.neighborhood_antitone
/--
info: 'GHSpheres.Katz.neighborhood_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.neighborhood_antitone
#check GHSpheres.Katz.Cones
/--
info: 'GHSpheres.Katz.Cones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Cones
#check GHSpheres.Katz.cones_of_face
/--
info: 'GHSpheres.Katz.cones_of_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.cones_of_face
#check GHSpheres.Katz.contractible_neighborhood
/--
info: 'GHSpheres.Katz.contractible_neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.contractible_neighborhood

-- GHSpheres/KatzNerve.lean
#check GHSpheres.Katz.retract_full
/--
info: 'GHSpheres.Katz.retract_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.retract_full
#check GHSpheres.Katz.nerve_subcover
/--
info: 'GHSpheres.Katz.nerve_subcover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.nerve_subcover

-- GHSpheres/KatzOpenFlag.lean
#check GHSpheres.Katz.Approx.open_flag_metric
/--
info: 'GHSpheres.Katz.Approx.open_flag_metric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.open_flag_metric
#check GHSpheres.Katz.open_flag
/--
info: 'GHSpheres.Katz.open_flag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.open_flag

-- GHSpheres/KatzOrbit.lean
#check GHSpheres.Katz.Gram.regularOrbit
/--
info: 'GHSpheres.Katz.Gram.regularOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.regularOrbit
#check GHSpheres.Katz.Gram.rotationOrbit
/--
info: 'GHSpheres.Katz.Gram.rotationOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.rotationOrbit
#check GHSpheres.Katz.Gram.regularOrbitHomeomorph
/--
info: 'GHSpheres.Katz.Gram.regularOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.regularOrbitHomeomorph

-- GHSpheres/KatzPacking.lean
#check GHSpheres.Katz.five_lines
/--
info: 'GHSpheres.Katz.five_lines' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.five_lines
#check GHSpheres.Katz.pack
/--
info: 'GHSpheres.Katz.pack' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.pack

-- GHSpheres/KatzParametric.lean
#check GHSpheres.Katz.Carrier.homotopic_comp
/--
info: 'GHSpheres.Katz.Carrier.homotopic_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Carrier.homotopic_comp

-- GHSpheres/KatzPolar.lean
#check GHSpheres.Katz.Gram.polar
/--
info: 'GHSpheres.Katz.Gram.polar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polar
#check GHSpheres.Katz.Gram.deform
/--
info: 'GHSpheres.Katz.Gram.deform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform
#check GHSpheres.Katz.Gram.polar_mem
/--
info: 'GHSpheres.Katz.Gram.polar_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polar_mem
#check GHSpheres.Katz.Gram.polar_orthogonal
/--
info: 'GHSpheres.Katz.Gram.polar_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polar_orthogonal
#check GHSpheres.Katz.Gram.deform_zero
/--
info: 'GHSpheres.Katz.Gram.deform_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_zero
#check GHSpheres.Katz.Gram.deform_one
/--
info: 'GHSpheres.Katz.Gram.deform_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_one
#check GHSpheres.Katz.Gram.deform_orthogonal
/--
info: 'GHSpheres.Katz.Gram.deform_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_orthogonal
#check GHSpheres.Katz.Gram.deform_mem
/--
info: 'GHSpheres.Katz.Gram.deform_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_mem
#check GHSpheres.Katz.Gram.polar_mul_orthogonal
/--
info: 'GHSpheres.Katz.Gram.polar_mul_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polar_mul_orthogonal
#check GHSpheres.Katz.Gram.deform_mul_orthogonal
/--
info: 'GHSpheres.Katz.Gram.deform_mul_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_mul_orthogonal
#check GHSpheres.Katz.Gram.polar_continuous
/--
info: 'GHSpheres.Katz.Gram.polar_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polar_continuous
#check GHSpheres.Katz.Gram.deform_continuous
/--
info: 'GHSpheres.Katz.Gram.deform_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_continuous
#check GHSpheres.Katz.Gram.polarMap
/--
info: 'GHSpheres.Katz.Gram.polarMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polarMap
#check GHSpheres.Katz.Gram.regular_mem
/--
info: 'GHSpheres.Katz.Gram.regular_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.regular_mem
#check GHSpheres.Katz.Gram.regularMap
/--
info: 'GHSpheres.Katz.Gram.regularMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.regularMap
#check GHSpheres.Katz.Gram.deformation
/--
info: 'GHSpheres.Katz.Gram.deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deformation
#check GHSpheres.Katz.Gram.deform_start
/--
info: 'GHSpheres.Katz.Gram.deform_start' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_start
#check GHSpheres.Katz.Gram.deform_end
/--
info: 'GHSpheres.Katz.Gram.deform_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_end
#check GHSpheres.Katz.Gram.deform_fixed
/--
info: 'GHSpheres.Katz.Gram.deform_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.deform_fixed
#check GHSpheres.Katz.Gram.polar_regular
/--
info: 'GHSpheres.Katz.Gram.polar_regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.polar_regular
#check GHSpheres.Katz.Gram.weightedEquiv
/--
info: 'GHSpheres.Katz.Gram.weightedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedEquiv

-- GHSpheres/KatzPoset.lean
#check GHSpheres.Katz.Split.chains
/--
info: 'GHSpheres.Katz.Split.chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.chains
#check GHSpheres.Katz.Split.Under
/--
info: 'GHSpheres.Katz.Split.Under' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.Under
#check GHSpheres.Katz.Split.join
/--
info: 'GHSpheres.Katz.Split.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Split.join

-- GHSpheres/KatzQuotient.lean
#check GHSpheres.Katz.Gram.weightedRel
/--
info: 'GHSpheres.Katz.Gram.weightedRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedRel
#check GHSpheres.Katz.Gram.weightedOrbit
/--
info: 'GHSpheres.Katz.Gram.weightedOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedOrbit
#check GHSpheres.Katz.Gram.weightedMk
/--
info: 'GHSpheres.Katz.Gram.weightedMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedMk
#check GHSpheres.Katz.Gram.isQuotientMap_weightedMk
/--
info: 'GHSpheres.Katz.Gram.isQuotientMap_weightedMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.isQuotientMap_weightedMk
#check GHSpheres.Katz.Gram.weightedMk_eq
/--
info: 'GHSpheres.Katz.Gram.weightedMk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedMk_eq
#check GHSpheres.Katz.Gram.quotientPolar
/--
info: 'GHSpheres.Katz.Gram.quotientPolar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientPolar
#check GHSpheres.Katz.Gram.quotientRegular
/--
info: 'GHSpheres.Katz.Gram.quotientRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientRegular
#check GHSpheres.Katz.Gram.quotientDeformation
/--
info: 'GHSpheres.Katz.Gram.quotientDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientDeformation
#check GHSpheres.Katz.Gram.quotientDeformation_start
/--
info: 'GHSpheres.Katz.Gram.quotientDeformation_start' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientDeformation_start
#check GHSpheres.Katz.Gram.quotientDeformation_end
/--
info: 'GHSpheres.Katz.Gram.quotientDeformation_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientDeformation_end
#check GHSpheres.Katz.Gram.quotientDeformation_fixed
/--
info: 'GHSpheres.Katz.Gram.quotientDeformation_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientDeformation_fixed
#check GHSpheres.Katz.Gram.quotientPolar_regular
/--
info: 'GHSpheres.Katz.Gram.quotientPolar_regular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.quotientPolar_regular
#check GHSpheres.Katz.Gram.orbitEquiv
/--
info: 'GHSpheres.Katz.Gram.orbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.orbitEquiv
#check GHSpheres.Katz.Gram.weightedOrbitEquiv
/--
info: 'GHSpheres.Katz.Gram.weightedOrbitEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.weightedOrbitEquiv

-- GHSpheres/KatzRadius.lean
#check GHSpheres.Katz.Approx.width
/--
info: 'GHSpheres.Katz.Approx.width' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.width
#check GHSpheres.Katz.Approx.continuous_width
/--
info: 'GHSpheres.Katz.Approx.continuous_width' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.continuous_width
#check GHSpheres.Katz.Approx.width_nonneg
/--
info: 'GHSpheres.Katz.Approx.width_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.width_nonneg
#check GHSpheres.Katz.Approx.width_pos
/--
info: 'GHSpheres.Katz.Approx.width_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.width_pos
#check GHSpheres.Katz.Approx.mem_of_dist_lt
/--
info: 'GHSpheres.Katz.Approx.mem_of_dist_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.mem_of_dist_lt
#check GHSpheres.Katz.Approx.radius
/--
info: 'GHSpheres.Katz.Approx.radius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.radius
#check GHSpheres.Katz.Approx.size
/--
info: 'GHSpheres.Katz.Approx.size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.size
#check GHSpheres.Katz.Approx.size_continuous
/--
info: 'GHSpheres.Katz.Approx.size_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.size_continuous
#check GHSpheres.Katz.Approx.size_pos
/--
info: 'GHSpheres.Katz.Approx.size_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.size_pos
#check GHSpheres.Katz.Approx.relates
/--
info: 'GHSpheres.Katz.Approx.relates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.relates
#check GHSpheres.Katz.Approx.Params
/--
info: 'GHSpheres.Katz.Approx.Params' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.Params
#check GHSpheres.Katz.Approx.sample
/--
info: 'GHSpheres.Katz.Approx.sample' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Approx.sample

-- GHSpheres/KatzReplacement.lean
#check GHSpheres.Katz.Facets
/--
info: 'GHSpheres.Katz.Facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Facets
#check GHSpheres.Katz.region
/--
info: 'GHSpheres.Katz.region' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.region
#check GHSpheres.Katz.Facets.max_center
/--
info: 'GHSpheres.Katz.Facets.max_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Facets.max_center
#check GHSpheres.Katz.Facets.contractible_region
/--
info: 'GHSpheres.Katz.Facets.contractible_region' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Facets.contractible_region
#check GHSpheres.Katz.Facets.close_region
/--
info: 'GHSpheres.Katz.Facets.close_region' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Facets.close_region
#check GHSpheres.Katz.Facets.parametric
/--
info: 'GHSpheres.Katz.Facets.parametric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Facets.parametric

-- GHSpheres/KatzShape.lean
#check GHSpheres.Katz.Shape
/--
info: 'GHSpheres.Katz.Shape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape
#check GHSpheres.Katz.Ordered
/--
info: 'GHSpheres.Katz.Ordered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Ordered
#check GHSpheres.Katz.Shape.small
/--
info: 'GHSpheres.Katz.Shape.small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.small
#check GHSpheres.Katz.Shape.base
/--
info: 'GHSpheres.Katz.Shape.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.base
#check GHSpheres.Katz.Shape.injective
/--
info: 'GHSpheres.Katz.Shape.injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.injective
#check GHSpheres.Katz.Shape.independent
/--
info: 'GHSpheres.Katz.Shape.independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.independent
#check GHSpheres.Katz.Shape.exists_weights
/--
info: 'GHSpheres.Katz.Shape.exists_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.exists_weights
#check GHSpheres.Katz.augmentedMatrix
/--
info: 'GHSpheres.Katz.augmentedMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.augmentedMatrix
#check GHSpheres.Katz.continuous_augmentedMatrix
/--
info: 'GHSpheres.Katz.continuous_augmentedMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.continuous_augmentedMatrix
#check GHSpheres.Katz.Shape.augmentedMatrix_unit
/--
info: 'GHSpheres.Katz.Shape.augmentedMatrix_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.augmentedMatrix_unit
#check GHSpheres.Katz.zeroWeights
/--
info: 'GHSpheres.Katz.zeroWeights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.zeroWeights
#check GHSpheres.Katz.Shape.zeroWeights_eq
/--
info: 'GHSpheres.Katz.Shape.zeroWeights_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.zeroWeights_eq
#check GHSpheres.Katz.Shape.zeroWeights_spec
/--
info: 'GHSpheres.Katz.Shape.zeroWeights_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Shape.zeroWeights_spec
#check GHSpheres.Katz.continuous_zeroWeights
/--
info: 'GHSpheres.Katz.continuous_zeroWeights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.continuous_zeroWeights

-- GHSpheres/KatzStress.lean
#check GHSpheres.Katz.contact_separation
/--
info: 'GHSpheres.Katz.contact_separation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.contact_separation

-- GHSpheres/KatzStrict.lean
#check GHSpheres.Katz.strictVR
/--
info: 'GHSpheres.Katz.strictVR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.strictVR
#check GHSpheres.Katz.strict_le
/--
info: 'GHSpheres.Katz.strict_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.strict_le
#check GHSpheres.Katz.angle_lt_iff
/--
info: 'GHSpheres.Katz.angle_lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.angle_lt_iff
#check GHSpheres.Katz.angle_le_iff
/--
info: 'GHSpheres.Katz.angle_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.angle_le_iff
#check GHSpheres.Katz.strict_cones
/--
info: 'GHSpheres.Katz.strict_cones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.strict_cones
#check GHSpheres.Katz.strict_equivalence
/--
info: 'GHSpheres.Katz.strict_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.strict_equivalence

-- GHSpheres/KatzSubdivision.lean
#check GHSpheres.Katz.sd
/--
info: 'GHSpheres.Katz.sd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.sd
#check GHSpheres.Katz.baryHomeo
/--
info: 'GHSpheres.Katz.baryHomeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.baryHomeo
#check GHSpheres.Katz.bary_support
/--
info: 'GHSpheres.Katz.bary_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.bary_support
#check GHSpheres.Katz.antitoneCarrier
/--
info: 'GHSpheres.Katz.antitoneCarrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.antitoneCarrier
#check GHSpheres.Katz.pushFace
/--
info: 'GHSpheres.Katz.pushFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.pushFace
#check GHSpheres.Katz.sdMap
/--
info: 'GHSpheres.Katz.sdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.sdMap
#check GHSpheres.Katz.sdMap_val
/--
info: 'GHSpheres.Katz.sdMap_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.sdMap_val
#check GHSpheres.Katz.sdMap_support
/--
info: 'GHSpheres.Katz.sdMap_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.sdMap_support
#check GHSpheres.Katz.bary_sdMap
/--
info: 'GHSpheres.Katz.bary_sdMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.bary_sdMap

-- GHSpheres/KatzSymmetry.lean
#check GHSpheres.Katz.Gram.symmetries
/--
info: 'GHSpheres.Katz.Gram.symmetries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.symmetries
#check GHSpheres.Katz.Gram.symmetries_mulVec
/--
info: 'GHSpheres.Katz.Gram.symmetries_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.symmetries_mulVec
#check GHSpheres.Katz.Gram.symmetries_det
/--
info: 'GHSpheres.Katz.Gram.symmetries_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.symmetries_det
#check GHSpheres.Katz.Gram.symmetries_injective
/--
info: 'GHSpheres.Katz.Gram.symmetries_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.symmetries_injective
#check GHSpheres.Katz.Gram.rotations
/--
info: 'GHSpheres.Katz.Gram.rotations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.rotations
#check GHSpheres.Katz.Gram.rotations_val
/--
info: 'GHSpheres.Katz.Gram.rotations_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.rotations_val
#check GHSpheres.Katz.Gram.rotations_injective
/--
info: 'GHSpheres.Katz.Gram.rotations_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.rotations_injective

-- GHSpheres/KatzTetra.lean
#check GHSpheres.Katz.weight_mul_lt
/--
info: 'GHSpheres.Katz.weight_mul_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.weight_mul_lt
#check GHSpheres.Katz.four_le_card
/--
info: 'GHSpheres.Katz.four_le_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.four_le_card
#check GHSpheres.Katz.exists_tetra
/--
info: 'GHSpheres.Katz.exists_tetra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.exists_tetra
#check GHSpheres.Katz.tetra_independent
/--
info: 'GHSpheres.Katz.tetra_independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.tetra_independent
#check GHSpheres.Katz.tetra_weights
/--
info: 'GHSpheres.Katz.tetra_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.tetra_weights

-- GHSpheres/KatzUnordered.lean
#check GHSpheres.Katz.orderRel
/--
info: 'GHSpheres.Katz.orderRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.orderRel
#check GHSpheres.Katz.Unordered
/--
info: 'GHSpheres.Katz.Unordered' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Unordered
#check GHSpheres.Katz.forget
/--
info: 'GHSpheres.Katz.forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.forget
#check GHSpheres.Katz.forget_eq
/--
info: 'GHSpheres.Katz.forget_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.forget_eq
#check GHSpheres.Katz.isQuotientMap_forget
/--
info: 'GHSpheres.Katz.isQuotientMap_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.isQuotientMap_forget
#check GHSpheres.Katz.continuous_forget
/--
info: 'GHSpheres.Katz.continuous_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.continuous_forget
#check GHSpheres.Katz.forget_surjective
/--
info: 'GHSpheres.Katz.forget_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.forget_surjective
#check GHSpheres.Katz.reorder_range
/--
info: 'GHSpheres.Katz.reorder_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.reorder_range
#check GHSpheres.Katz.points
/--
info: 'GHSpheres.Katz.points' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points
#check GHSpheres.Katz.points_forget
/--
info: 'GHSpheres.Katz.points_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_forget
#check GHSpheres.Katz.points_injective
/--
info: 'GHSpheres.Katz.points_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.points_injective
#check GHSpheres.Katz.reorder
/--
info: 'GHSpheres.Katz.reorder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.reorder
#check GHSpheres.Katz.continuous_reorder
/--
info: 'GHSpheres.Katz.continuous_reorder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.continuous_reorder
#check GHSpheres.Katz.isOpenMap_forget
/--
info: 'GHSpheres.Katz.isOpenMap_forget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.isOpenMap_forget

-- GHSpheres/KatzUnorderedEquiv.lean
#check GHSpheres.Katz.unorderedScale
/--
info: 'GHSpheres.Katz.unorderedScale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.unorderedScale
#check GHSpheres.Katz.unorderedEquiv
/--
info: 'GHSpheres.Katz.unorderedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.unorderedEquiv

-- GHSpheres/KatzUpper.lean
#check GHSpheres.Katz.compatComplex
/--
info: 'GHSpheres.Katz.compatComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.compatComplex
#check GHSpheres.Katz.Upper.verts
/--
info: 'GHSpheres.Katz.Upper.verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.verts
#check GHSpheres.Katz.Upper.mem_verts
/--
info: 'GHSpheres.Katz.Upper.mem_verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.mem_verts
#check GHSpheres.Katz.Upper.image_verts
/--
info: 'GHSpheres.Katz.Upper.image_verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.image_verts
#check GHSpheres.Katz.Upper.verts_injective
/--
info: 'GHSpheres.Katz.Upper.verts_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.verts_injective
#check GHSpheres.Katz.Upper.within
/--
info: 'GHSpheres.Katz.Upper.within' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.within
#check GHSpheres.Katz.Upper.mem_within
/--
info: 'GHSpheres.Katz.Upper.mem_within' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.mem_within
#check GHSpheres.Katz.Upper.UpperFace
/--
info: 'GHSpheres.Katz.Upper.UpperFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Upper.UpperFace
#check GHSpheres.Katz.upper_equiv
/--
info: 'GHSpheres.Katz.upper_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.upper_equiv

-- GHSpheres/KatzVertices.lean
#check GHSpheres.Katz.Gram.vertices
/--
info: 'GHSpheres.Katz.Gram.vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices
#check GHSpheres.Katz.Gram.vertices_sum
/--
info: 'GHSpheres.Katz.Gram.vertices_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices_sum
#check GHSpheres.Katz.Gram.vertices_continuous
/--
info: 'GHSpheres.Katz.Gram.vertices_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices_continuous
#check GHSpheres.Katz.Gram.vertices_perm
/--
info: 'GHSpheres.Katz.Gram.vertices_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices_perm
#check GHSpheres.Katz.Gram.inner_vertices
/--
info: 'GHSpheres.Katz.Gram.inner_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.inner_vertices
#check GHSpheres.Katz.Gram.sqrt_pairing
/--
info: 'GHSpheres.Katz.Gram.sqrt_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.sqrt_pairing
#check GHSpheres.Katz.Gram.vertices_injective
/--
info: 'GHSpheres.Katz.Gram.vertices_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices_injective
#check GHSpheres.Katz.Gram.assemble
/--
info: 'GHSpheres.Katz.Gram.assemble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.assemble
#check GHSpheres.Katz.Gram.continuous_assemble
/--
info: 'GHSpheres.Katz.Gram.continuous_assemble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.continuous_assemble
#check GHSpheres.Katz.Gram.vertices_assemble
/--
info: 'GHSpheres.Katz.Gram.vertices_assemble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.vertices_assemble
#check GHSpheres.Katz.Gram.admissible_of_shape
/--
info: 'GHSpheres.Katz.Gram.admissible_of_shape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.admissible_of_shape
#check GHSpheres.Katz.Gram.admissible_perm
/--
info: 'GHSpheres.Katz.Gram.admissible_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.admissible_perm
#check GHSpheres.Katz.Gram.norm_vertices_pos
/--
info: 'GHSpheres.Katz.Gram.norm_vertices_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Gram.norm_vertices_pos

-- GHSpheres/KatzZero.lean
#check GHSpheres.Katz.bary
/--
info: 'GHSpheres.Katz.bary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.bary
#check GHSpheres.Katz.bary_odd
/--
info: 'GHSpheres.Katz.bary_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.bary_odd
#check GHSpheres.Katz.fiber
/--
info: 'GHSpheres.Katz.fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.fiber
#check GHSpheres.Katz.flip
/--
info: 'GHSpheres.Katz.flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.flip
#check GHSpheres.Katz.no_coindex_of_fiber
/--
info: 'GHSpheres.Katz.no_coindex_of_fiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.no_coindex_of_fiber

-- GHSpheres/Remark57.lean
#check GHSpheres.Katz.Marked.labels
/--
info: 'GHSpheres.Katz.Marked.labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Marked.labels
#check GHSpheres.Katz.Marked.align
/--
info: 'GHSpheres.Katz.Marked.align' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.Marked.align
#check GHSpheres.Katz.parts_independent
/--
info: 'GHSpheres.Katz.parts_independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.parts_independent
#check GHSpheres.Katz.parts_align
/--
info: 'GHSpheres.Katz.parts_align' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.parts_align
#check GHSpheres.Katz.no_coindex
/--
info: 'GHSpheres.Katz.no_coindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.Katz.no_coindex
#check GHSpheres.remark_5_7
/--
info: 'GHSpheres.remark_5_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_7
#check GHSpheres.remark_5_7_ghDist
/--
info: 'GHSpheres.remark_5_7_ghDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GHSpheres.remark_5_7_ghDist

namespace KatzTests

open GHSpheres GHSpheres.Katz TopComb.Rips

/-- A concrete radius strictly inside the classification interval. -/
example : simplexAngle 2 < Real.arccos (-2 / 5) ∧
    Real.arccos (-2 / 5) < Real.arccos (-1 / Real.sqrt 5) := by
  constructor
  · apply Real.arccos_lt_arccos <;> norm_num
  · have h₁ : 2 < Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have h₂ : Real.sqrt 5 < 5 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    apply Real.arccos_lt_arccos
    · exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    · exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    · norm_num

/-- Exactly twelve rotations occur in the denominator of the orbit space. -/
example : Nat.card Gram.rotations.range = 12 := by
  rw [← Nat.card_congr Gram.tetrahedralGroup.toEquiv, nat_card_alternatingGroup]
  norm_num [Nat.factorial]

/-- Relabeling a tetrahedron by a transposition preserves its odd frame. -/
example (v : Fin 4 → FrameSpace) : frame (v ∘ Equiv.swap 0 1) = frame v :=
  frame_perm v _

/-- The obstruction also applies to the discontinuity of odd maps. -/
example (f : GeoSphere 7 → GeoSphere 2) (hf : ∀ x, f (-x) = -f x) :
    ENNReal.ofReal (Real.arccos (-1 / Real.sqrt 5)) ≤ modDisc f :=
  (ENNReal.ofReal_le_ofReal remark_5_7).trans (GHSpheres.cnk_le_modDisc f hf)

end KatzTests
