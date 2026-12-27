import TopComb.PolynomialPlanks.ComplexSphere

/-! # Axiom audit for zeros of complex homogeneous polynomials on the unit sphere -/

#check @TopComb.PolynomialPlanks.eventually_prod_rpow_norm_eq_of_isLocalMax
/--
info: 'TopComb.PolynomialPlanks.eventually_prod_rpow_norm_eq_of_isLocalMax' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.eventually_prod_rpow_norm_eq_of_isLocalMax

#check @TopComb.PolynomialPlanks.prod_rpow_norm_le_of_forall_mem_frontier
/--
info: 'TopComb.PolynomialPlanks.prod_rpow_norm_le_of_forall_mem_frontier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.prod_rpow_norm_le_of_forall_mem_frontier

#check @TopComb.PolynomialPlanks.weight_le_of_forall_prod_le
/--
info: 'TopComb.PolynomialPlanks.weight_le_of_forall_prod_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.weight_le_of_forall_prod_le

#check @TopComb.PolynomialPlanks.sq_le_one_sub_norm_inner_sq
/--
info: 'TopComb.PolynomialPlanks.sq_le_one_sub_norm_inner_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.sq_le_one_sub_norm_inner_sq

#check @TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le
/--
info: 'TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le

#check @TopComb.PolynomialPlanks.le_dist_of_forall_prod_le
/--
info: 'TopComb.PolynomialPlanks.le_dist_of_forall_prod_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.le_dist_of_forall_prod_le

#check @TopComb.PolynomialPlanks.exists_norm_eq_one_forall_le_dist
/--
info: 'TopComb.PolynomialPlanks.exists_norm_eq_one_forall_le_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_norm_eq_one_forall_le_dist

#check @TopComb.PolynomialPlanks.exists_forall_le_norm_inner
/--
info: 'TopComb.PolynomialPlanks.exists_forall_le_norm_inner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.exists_forall_le_norm_inner

#check @TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le
/--
info: 'TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_forall_norm_eval_le

#check @TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_two_variables
/--
info: 'TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_two_variables' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.arcsin_one_div_sqrt_le_angle_of_two_variables

#check @TopComb.PolynomialPlanks.angle_rclikeToReal_eq_arccos_re_inner
/--
info: 'TopComb.PolynomialPlanks.angle_rclikeToReal_eq_arccos_re_inner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialPlanks.angle_rclikeToReal_eq_arccos_re_inner

/-! The weighted theorem with the hypothesis `0 < δ k` of the printed statement. -/

open MvPolynomial in
example {ι κ : Type*} [Fintype ι] [Fintype κ] {P : κ → MvPolynomial ι ℂ} {n : κ → ℕ}
    (hP : ∀ k, (P k).IsHomogeneous (n k)) (h0 : ∀ k, P k ≠ 0) {δ : κ → ℝ} (_hδ : ∀ k, 0 < δ k)
    (hsum : ∑ k, δ k ^ 2 * n k ≤ 1) {p : EuclideanSpace ℂ ι} (hp : ‖p‖ = 1)
    (hmax : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∏ k, ‖eval (fun i => x i) (P k)‖ ^ (δ k ^ 2) ≤
        ∏ k, ‖eval (fun i => p i) (P k)‖ ^ (δ k ^ 2))
    (k : κ) {q : EuclideanSpace ℂ ι} (hq : ‖q‖ = 1) (hz : eval (fun i => q i) (P k) = 0) :
    Real.arcsin (δ k) ≤ Real.arccos (Complex.re (inner ℂ p q)) :=
  TopComb.PolynomialPlanks.arcsin_le_angle_of_forall_prod_le hP h0 hsum hp hmax k hq hz
