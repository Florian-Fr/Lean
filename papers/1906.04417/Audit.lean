import NonlinearLL

/-! Exact axiom guards for the main results and the key analytic interfaces. -/

-- Theorem 1.1 (Hobby–Rice), restated from `TopComb.hobby_rice_sign`; the library's Hobby–Rice
-- results are guarded in `lib/Audit/HobbyRice.lean`.
#check NonlinearLL.theorem_1_1

/-- info: 'NonlinearLL.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.theorem_1_1

#check NonlinearLL.exists_bounded_sphere_map

/-- info: 'NonlinearLL.exists_bounded_sphere_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_bounded_sphere_map

#check NonlinearLL.exists_zero_w11_le_finrank

/-- info: 'NonlinearLL.exists_zero_w11_le_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_zero_w11_le_finrank

#check NonlinearLL.exists_zero_w11_le

/-- info: 'NonlinearLL.exists_zero_w11_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_zero_w11_le

#check NonlinearLL.lazarev_lieb

/-- info: 'NonlinearLL.lazarev_lieb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.lazarev_lieb

#check NonlinearLL.lazarev_lieb_unbounded

/-- info: 'NonlinearLL.lazarev_lieb_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.lazarev_lieb_unbounded

#check NonlinearLL.exists_forcing_family

/-- info: 'NonlinearLL.exists_forcing_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_forcing_family

#check NonlinearLL.coindex_Yn

/-- info: 'NonlinearLL.coindex_Yn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.coindex_Yn

#check NonlinearLL.w11_phase

/-- info: 'NonlinearLL.w11_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.w11_phase

#check NonlinearLL.uniformContinuous_pairing

/-- info: 'NonlinearLL.uniformContinuous_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.uniformContinuous_pairing

#check NonlinearLL.exists_angle_lift

/-- info: 'NonlinearLL.exists_angle_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_angle_lift

#check NonlinearLL.real_lazarev_lieb

/-- info: 'NonlinearLL.real_lazarev_lieb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.real_lazarev_lieb

#check NonlinearLL.proposition_2_1

/-- info: 'NonlinearLL.proposition_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.proposition_2_1

#check NonlinearLL.proposition_2_2

/-- info: 'NonlinearLL.proposition_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.proposition_2_2

#check NonlinearLL.proposition_2_3

/-- info: 'NonlinearLL.proposition_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.proposition_2_3

#check NonlinearLL.proposition_2_4

/-- info: 'NonlinearLL.proposition_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.proposition_2_4

#check NonlinearLL.diagram_Zinf_Zp

/-- info: 'NonlinearLL.diagram_Zinf_Zp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.diagram_Zinf_Zp

#check NonlinearLL.not_continuous_Zp_Zinf

/-- info: 'NonlinearLL.not_continuous_Zp_Zinf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.not_continuous_Zp_Zinf

#check NonlinearLL.diagram_Zpμ_Zqμ

/-- info: 'NonlinearLL.diagram_Zpμ_Zqμ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.diagram_Zpμ_Zqμ

#check NonlinearLL.diagram_Zp_Zpμ

/-- info: 'NonlinearLL.diagram_Zp_Zpμ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.diagram_Zp_Zpμ

#check NonlinearLL.diagram_Z0inf_Z1μ

/-- info: 'NonlinearLL.diagram_Z0inf_Z1μ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.diagram_Z0inf_Z1μ

#check NonlinearLL.Zp.uniformContinuous_equiv_of_ne_top

/-- info: 'NonlinearLL.Zp.uniformContinuous_equiv_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.Zp.uniformContinuous_equiv_of_ne_top

#check NonlinearLL.Zp.isometry_of_volume_one

/-- info: 'NonlinearLL.Zp.isometry_of_volume_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.Zp.isometry_of_volume_one

#check NonlinearLL.Zp
#check NonlinearLL.d0inf
#check NonlinearLL.Z0inf

#check NonlinearLL.exists_monotone_phase_zero
/--
info: 'NonlinearLL.exists_monotone_phase_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_monotone_phase_zero

#check NonlinearLL.exists_real_phase_w11_le
/--
info: 'NonlinearLL.exists_real_phase_w11_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NonlinearLL.exists_real_phase_w11_le
