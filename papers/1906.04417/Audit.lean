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

