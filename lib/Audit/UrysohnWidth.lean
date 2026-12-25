import TopComb.AntipodalCoincidence.UrysohnWidth

/-! # Axiom audit of the library: Urysohn widths of the unit sphere

Checks that the results listed here depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/UrysohnWidth.lean`. -/

-- Shchepin's theorem
#check TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two_iff

/--
info: 'TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two_iff

-- The width is 2 for k at most n/2
#check TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two

/--
info: 'TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.urysohnWidth_sphere_eq_two

-- The width is less than 2 for k greater than n/2
#check TopComb.AntipodalCoincidence.urysohnWidth_sphere_lt_two

/--
info: 'TopComb.AntipodalCoincidence.urysohnWidth_sphere_lt_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.urysohnWidth_sphere_lt_two

-- Sharpness of the antipodal coincidence theorem
#check TopComb.AntipodalCoincidence.exists_map_without_antipodal_coincidence

/--
info: 'TopComb.AntipodalCoincidence.exists_map_without_antipodal_coincidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalCoincidence.exists_map_without_antipodal_coincidence
