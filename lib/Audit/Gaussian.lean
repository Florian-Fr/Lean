import TopComb.Gaussian.Quadrant

/-! # Axiom audit of the library: the Gaussian quadrant formula

Prints Sheppard's quadrant formula for the standard Gaussian (W. F. Sheppard, *Phil. Trans. R.
Soc. Lond. A* 192 (1899), 101–167), the sign-difference probability of Goemans and Williamson
(*J. ACM* 42 (1995), 1115–1145), the uniform argument of a standard Gaussian on `ℂ`, and the
linear images of the standard Gaussian they rest on, and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Gaussian.lean`. The file imports only the module of the
results it checks, not the root `TopComb`. -/

-- A coisometry maps the standard Gaussian to the standard Gaussian (Gaussian/Marginal.lean).
#check TopComb.Gaussian.stdGaussian_map_of_inner_eq

/-- info: 'TopComb.Gaussian.stdGaussian_map_of_inner_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.stdGaussian_map_of_inner_eq

-- The standard Gaussian of `ℝ` is `gaussianReal 0 1` (Gaussian/Marginal.lean).
#check TopComb.Gaussian.stdGaussian_real

/-- info: 'TopComb.Gaussian.stdGaussian_real' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.stdGaussian_real

-- The marginal along a unit vector is standard normal (Gaussian/Marginal.lean).
#check TopComb.Gaussian.stdGaussian_map_inner

/-- info: 'TopComb.Gaussian.stdGaussian_map_inner' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.stdGaussian_map_inner

-- Affine hyperplanes are null sets (Gaussian/Marginal.lean).
#check TopComb.Gaussian.stdGaussian_setOf_inner_eq

/-- info: 'TopComb.Gaussian.stdGaussian_setOf_inner_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.stdGaussian_setOf_inner_eq

-- A half-space through the origin has probability 1/2 (Gaussian/Marginal.lean).
#check TopComb.Gaussian.measureReal_stdGaussian_setOf_inner_pos

/-- info: 'TopComb.Gaussian.measureReal_stdGaussian_setOf_inner_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.measureReal_stdGaussian_setOf_inner_pos

-- An orthonormal pair gives a standard Gaussian on `ℂ` (Gaussian/Marginal.lean).
#check TopComb.Gaussian.stdGaussian_map_complex_of_orthonormal

/-- info: 'TopComb.Gaussian.stdGaussian_map_complex_of_orthonormal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.stdGaussian_map_complex_of_orthonormal

-- The argument of a standard Gaussian on `ℂ` is uniform (Gaussian/Quadrant.lean).
#check TopComb.Gaussian.stdGaussian_complex_arg_preimage

/-- info: 'TopComb.Gaussian.stdGaussian_complex_arg_preimage' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.stdGaussian_complex_arg_preimage

-- Sheppard's quadrant formula, `arcsin` form (Gaussian/Quadrant.lean).
#check TopComb.Gaussian.measureReal_stdGaussian_quadrant

/-- info: 'TopComb.Gaussian.measureReal_stdGaussian_quadrant' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.measureReal_stdGaussian_quadrant

-- Sheppard's quadrant formula, `arccos` form (Gaussian/Quadrant.lean).
#check TopComb.Gaussian.measureReal_stdGaussian_quadrant_arccos

/-- info: 'TopComb.Gaussian.measureReal_stdGaussian_quadrant_arccos' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.measureReal_stdGaussian_quadrant_arccos

-- Signs differ with probability `arccos ⟪u, v⟫ / π` (Gaussian/Quadrant.lean).
#check TopComb.Gaussian.measureReal_stdGaussian_inner_mul_inner_neg

/-- info: 'TopComb.Gaussian.measureReal_stdGaussian_inner_mul_inner_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gaussian.measureReal_stdGaussian_inner_mul_inner_neg
