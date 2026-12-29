import TopComb.BorsukUlamBrouwerInterpolation

/-! # Axiom audit: Brouwer's fixed point theorem from the Borsuk–Ulam theorem by interpolation

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/BorsukUlamBrouwerInterpolation.lean`.

Source: F. E. Su, *Borsuk–Ulam implies Brouwer: a direct construction*, Amer. Math. Monthly 104
(1997), 855–859. -/

#check TopComb.BorsukUlam.interpolationMap
#check TopComb.BorsukUlam.interpolationMap_neg
#check TopComb.BorsukUlam.apply_interpolationMap_top_nonneg
#check TopComb.BorsukUlam.apply_interpolationMap_equator_pos
#check TopComb.BorsukUlam.coord_mul_interpolationMap_top_nonneg
#check TopComb.BorsukUlam.coord_mul_interpolationMap_equator_pos
#check TopComb.BorsukUlam.interpolationMap_ne_zero
#check TopComb.BorsukUlam.fixed_of_interpolationMap_eq_zero
#check TopComb.BorsukUlam.exists_odd_map_of_selfMap
#check TopComb.BorsukUlam.exists_odd_map_without_zeros
#check TopComb.BorsukUlam.antipodal_coincidence_prod
#check TopComb.BorsukUlam.fixedPoint_of_borsukUlam
#check TopComb.BorsukUlam.fixedPoint_of_borsukUlam_cube

/-- info: 'TopComb.BorsukUlam.interpolationMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.interpolationMap

/-- info: 'TopComb.BorsukUlam.interpolationMap_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.interpolationMap_neg

/-- info: 'TopComb.BorsukUlam.apply_interpolationMap_top_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.apply_interpolationMap_top_nonneg

/-- info: 'TopComb.BorsukUlam.apply_interpolationMap_equator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.apply_interpolationMap_equator_pos

/-- info: 'TopComb.BorsukUlam.coord_mul_interpolationMap_top_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.coord_mul_interpolationMap_top_nonneg

/-- info: 'TopComb.BorsukUlam.coord_mul_interpolationMap_equator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.coord_mul_interpolationMap_equator_pos

/-- info: 'TopComb.BorsukUlam.interpolationMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.interpolationMap_ne_zero

/-- info: 'TopComb.BorsukUlam.fixed_of_interpolationMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.fixed_of_interpolationMap_eq_zero

/-- info: 'TopComb.BorsukUlam.exists_odd_map_of_selfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_odd_map_of_selfMap

/-- info: 'TopComb.BorsukUlam.exists_odd_map_without_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_odd_map_without_zeros

/-- info: 'TopComb.BorsukUlam.antipodal_coincidence_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.antipodal_coincidence_prod

/-- info: 'TopComb.BorsukUlam.fixedPoint_of_borsukUlam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.fixedPoint_of_borsukUlam

/-- info: 'TopComb.BorsukUlam.fixedPoint_of_borsukUlam_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.fixedPoint_of_borsukUlam_cube
