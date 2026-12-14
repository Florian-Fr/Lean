import TopComb.Adams.Hopf
import TopComb.Adams.OddGL

/-! # Axiom audit of the library: odd families of invertible matrices

Prints Hopf's power-of-two theorem for odd continuous families `S^{q-1} → GL_q(ℝ)`, for maps
`S^{q-1} × S^{q-1} → ℝ^q ∖ 0` odd in each variable and for real bilinear maps without zero
divisors, and Adams's theorem that such families exist only for `q ∈ {1, 2, 4, 8}`, with its
corollaries for bilinear maps and odd tangent frames, and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Adams.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Odd continuous families of invertible matrices on a sphere (Adams/Hopf.lean).
#check TopComb.Adams.OddGL

-- Maps S^{q-1} × S^{q-1} → ℝ^q ∖ 0 odd in each variable force q = 2^t (Adams/Hopf.lean).
#check TopComb.Adams.exists_eq_two_pow_of_odd_odd

/--
info: 'TopComb.Adams.exists_eq_two_pow_of_odd_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.exists_eq_two_pow_of_odd_odd

-- H. Hopf (1941): odd families S^{q-1} → GL_q(ℝ) force q = 2^t (Adams/Hopf.lean).
#check TopComb.Adams.exists_eq_two_pow_of_oddGL

/--
info: 'TopComb.Adams.exists_eq_two_pow_of_oddGL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.exists_eq_two_pow_of_oddGL

-- Real bilinear maps ℝ^q × ℝ^q → ℝ^q without zero divisors force q = 2^t (Adams/Hopf.lean).
#check TopComb.Adams.exists_eq_two_pow_of_bilinear

/--
info: 'TopComb.Adams.exists_eq_two_pow_of_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.exists_eq_two_pow_of_bilinear

-- An odd family S^{2k+1} → GL_a(ℂ) forces 2ᵏ ∣ a (Adams/OddGL.lean).
#check @TopComb.Adams.two_pow_dvd_of_oddGL_complex

/--
info: 'TopComb.Adams.two_pow_dvd_of_oddGL_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.two_pow_dvd_of_oddGL_complex

-- Odd families S^{q-1} → GL_q(ℝ): q ∈ {1, 2, 4, 8} (Adams/OddGL.lean).
#check @TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL

/--
info: 'TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL

-- Bilinear maps without zero divisors (Adams/OddGL.lean).
#check @TopComb.Adams.eq_one_or_two_or_four_or_eight_of_bilinear

/--
info: 'TopComb.Adams.eq_one_or_two_or_four_or_eight_of_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.eq_one_or_two_or_four_or_eight_of_bilinear

-- Odd tangent frames on Sⁿ: n ∈ {0, 1, 3, 7} (Adams/OddGL.lean).
#check @TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame

/--
info: 'TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.eq_zero_or_one_or_three_or_seven_of_frame
