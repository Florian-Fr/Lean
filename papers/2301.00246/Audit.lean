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
