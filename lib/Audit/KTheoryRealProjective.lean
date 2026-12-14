import TopComb.KTheory.RealProjective

/-! # Axiom audit of the library: K-theory of odd-dimensional real projective spaces

Prints the main results on `ℝP^{2k+1}` as the circle bundle of `H²` over `ℂPᵏ` (the pullback of
`H` is `L_ℂ`, `[L_ℂ]² = 1`, `2ᵏ ([L_ℂ] - 1) = 0`, the kernel of the pullback from `ℂPᵏ` and the
Gysin sequence, the order `2ᵏ` of `[L_ℂ] - 1`) and the divisibility lemma of `ℤ[y]/(y^{k+1})`,
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). The theorem on odd families `S^{q-1} → GL_q(ℝ)` that they give
is checked in `Audit/Adams.lean`. Run with
`lake env lean -DwarningAsError=true Audit/KTheoryRealProjective.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- A line bundle is trivial on its sphere bundle (KTheory/RealProjective.lean).
#check @TopComb.KTheory.Proj.pull_sphereProj_toK_of_rankOne

/--
info: 'TopComb.KTheory.Proj.pull_sphereProj_toK_of_rankOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.Proj.pull_sphereProj_toK_of_rankOne

-- [H²] = [H]² (KTheory/RealProjective.lean).
#check @TopComb.KTheory.toK_cpLineSq

/--
info: 'TopComb.KTheory.toK_cpLineSq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.toK_cpLineSq

-- π^* [H] = [L_ℂ] (KTheory/RealProjective.lean).
#check @TopComb.KTheory.pull_rpToCP_cpLine

/--
info: 'TopComb.KTheory.pull_rpToCP_cpLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_rpToCP_cpLine

-- π^* y = [L_ℂ] - 1 (KTheory/RealProjective.lean).
#check @TopComb.KTheory.pull_rpToCP_cpY

/--
info: 'TopComb.KTheory.pull_rpToCP_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_rpToCP_cpY

-- [L_ℂ]² = 1 in K(ℝP^{2k+1}) (KTheory/RealProjective.lean).
#check @TopComb.KTheory.toK_rpLineC_sq

/--
info: 'TopComb.KTheory.toK_rpLineC_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.toK_rpLineC_sq

-- 2ᵏ ([L_ℂ] - 1) = 0 (KTheory/RealProjective.lean).
#check @TopComb.KTheory.two_pow_nsmul_rpLineC_sub_one

/--
info: 'TopComb.KTheory.two_pow_nsmul_rpLineC_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.two_pow_nsmul_rpLineC_sub_one

-- The order of [L_ℂ] - 1 divides 2ᵏ (KTheory/RealProjective.lean).
#check @TopComb.KTheory.addOrderOf_rpLineC_sub_one_dvd

/--
info: 'TopComb.KTheory.addOrderOf_rpLineC_sub_one_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_rpLineC_sub_one_dvd

-- The kernel of π^* is the image of K(D(H²), S(H²)) (KTheory/RealProjective.lean).
#check @TopComb.KTheory.pull_rpToCP_eq_zero_iff

/--
info: 'TopComb.KTheory.pull_rpToCP_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_rpToCP_eq_zero_iff

-- 1 - [H²] comes from K(D(H²), S(H²)) (KTheory/RealProjective.lean).
#check @TopComb.KTheory.exists_toKZero_eq_one_sub_cpLineSq

/--
info: 'TopComb.KTheory.exists_toKZero_eq_one_sub_cpLineSq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_toKZero_eq_one_sub_cpLineSq

-- Gysin, reduced form (KTheory/RealProjective.lean).
#check @TopComb.KTheory.exists_toKZero_eq_mul_cpY

/--
info: 'TopComb.KTheory.exists_toKZero_eq_mul_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_toKZero_eq_mul_cpY

-- Gysin, reduced form, for integers (KTheory/RealProjective.lean).
#check @TopComb.KTheory.exists_toKZero_eq_intCast_mul_cpY

/--
info: 'TopComb.KTheory.exists_toKZero_eq_intCast_mul_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_toKZero_eq_intCast_mul_cpY

-- n y a multiple of 2y + y² forces 2ᵏ ∣ n (KTheory/ProjectiveAlgebra.lean).
#check @TopComb.KTheory.two_pow_dvd_of_intCast_mul_eq

/--
info: 'TopComb.KTheory.two_pow_dvd_of_intCast_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.two_pow_dvd_of_intCast_mul_eq

-- The same in ℤ[y]/(y^{k+1}) (KTheory/ProjectiveAlgebra.lean).
#check @TopComb.KTheory.two_pow_dvd_of_intCast_mul_mem_span

/--
info: 'TopComb.KTheory.two_pow_dvd_of_intCast_mul_mem_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.two_pow_dvd_of_intCast_mul_mem_span

-- The same through a ring isomorphism (KTheory/ProjectiveAlgebra.lean).
#check @TopComb.KTheory.two_pow_dvd_of_intCast_mul_eq_of_ringEquiv

/--
info: 'TopComb.KTheory.two_pow_dvd_of_intCast_mul_eq_of_ringEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.two_pow_dvd_of_intCast_mul_eq_of_ringEquiv

-- An odd family S^{2k+1} → GL_a(ℂ) puts a y in the image of K(D(H²), S(H²))
-- (KTheory/RealProjective.lean).
#check @TopComb.Adams.OddGL.exists_toKZero_eq_natCast_mul_cpY

/--
info: 'TopComb.Adams.OddGL.exists_toKZero_eq_natCast_mul_cpY' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.exists_toKZero_eq_natCast_mul_cpY

-- The kernel of π^* is the ideal (2y + y²) (KTheory/RealProjective.lean).
#check @TopComb.KTheory.pull_rpToCP_eq_zero_iff_exists_mul

/--
info: 'TopComb.KTheory.pull_rpToCP_eq_zero_iff_exists_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_rpToCP_eq_zero_iff_exists_mul

-- Gysin: a ([L_ℂ] - 1) = 0 gives a y = (2y + y²) b (KTheory/RealProjective.lean).
#check @TopComb.KTheory.exists_mul_cpY_eq_of_mul_rpLineC_sub_one

/--
info: 'TopComb.KTheory.exists_mul_cpY_eq_of_mul_rpLineC_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_mul_cpY_eq_of_mul_rpLineC_sub_one

-- The same for odd families (KTheory/RealProjective.lean).
#check @TopComb.Adams.OddGL.exists_natCast_mul_cpY_eq

/--
info: 'TopComb.Adams.OddGL.exists_natCast_mul_cpY_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Adams.OddGL.exists_natCast_mul_cpY_eq

-- n ([L_ℂ] - 1) = 0 forces 2ᵏ ∣ n (KTheory/RealProjective.lean).
#check @TopComb.KTheory.two_pow_dvd_of_intCast_mul_rpLineC_sub_one

/--
info: 'TopComb.KTheory.two_pow_dvd_of_intCast_mul_rpLineC_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.two_pow_dvd_of_intCast_mul_rpLineC_sub_one

-- The order of [L_ℂ] - 1 is 2ᵏ (KTheory/RealProjective.lean).
#check @TopComb.KTheory.addOrderOf_rpLineC_sub_one

/--
info: 'TopComb.KTheory.addOrderOf_rpLineC_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.addOrderOf_rpLineC_sub_one
