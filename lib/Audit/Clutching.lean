import TopComb.KTheory.Clutching.Generation

/-! # Axiom audit of the library: K-theory of `X × S²`

Prints the generation theorem for `K(X × S²)` over `K(X)` (generators `1` and the Hopf class
`[H]`, with `([H] - 1)² = 0`) and the main steps of its proof (clutching, polynomial
approximation, linearization, Riesz projections), and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Clutching.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- The generation theorem: K(X × S²) = K(X) + K(X)[H] (Clutching/Generation.lean).
#check TopComb.KTheory.K_prod_sphere_generated

/--
info: 'TopComb.KTheory.K_prod_sphere_generated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.K_prod_sphere_generated

-- The relation ([H] - 1)² = 0 (Clutching/Product.lean).
#check TopComb.KTheory.bottK_sub_one_sq

/--
info: 'TopComb.KTheory.bottK_sub_one_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottK_sub_one_sq

-- [H] is pulled back from S² (Clutching/Generation.lean).
#check TopComb.KTheory.bottK_eq_pull

/--
info: 'TopComb.KTheory.bottK_eq_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.bottK_eq_pull

-- Every idempotent family on X × S² is clutched (Clutching/Construction.lean).
#check TopComb.KTheory.ClutchPath.exists_idem_eq

/--
info: 'TopComb.KTheory.ClutchPath.exists_idem_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ClutchPath.exists_idem_eq

-- Reduction of a clutching to a trivial bundle (Clutching/Construction.lean).
#check TopComb.KTheory.ClutchPath.equivalent_clutch_reduce

/--
info: 'TopComb.KTheory.ClutchPath.equivalent_clutch_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.ClutchPath.equivalent_clutch_reduce

-- zⁿ G is homotopic to a polynomial clutching function (Clutching/Laurent.lean).
#check TopComb.KTheory.exists_poly_homotopy

/--
info: 'TopComb.KTheory.exists_poly_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_poly_homotopy

-- [clutch (zⁿ G)] = [clutch G] [H]ⁿ (Clutching/Product.lean).
#check TopComb.KTheory.toK_clutch_pow_smul

/--
info: 'TopComb.KTheory.toK_clutch_pow_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.toK_clutch_pow_smul

-- Degree reduction of polynomial clutching functions (Clutching/Polynomial.lean).
#check TopComb.KTheory.exists_polyFun_reduce

/--
info: 'TopComb.KTheory.exists_polyFun_reduce' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_polyFun_reduce

-- Idempotency of the Riesz projection of a pencil (Clutching/Riesz.lean).
#check TopComb.KTheory.rieszProj_mul_rieszProj

/--
info: 'TopComb.KTheory.rieszProj_mul_rieszProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rieszProj_mul_rieszProj

-- The splitting homotopy has no zero divisors (Clutching/Riesz.lean).
#check TopComb.KTheory.rieszHomotopy_eq_zero

/--
info: 'TopComb.KTheory.rieszHomotopy_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.rieszHomotopy_eq_zero

-- The class of a linear clutching (Clutching/Linear.lean).
#check TopComb.KTheory.exists_toK_clutch_linear

/--
info: 'TopComb.KTheory.exists_toK_clutch_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_toK_clutch_linear
