import TopComb.Cohomology.DoubleCover.Characters
import TopComb.Cohomology.ModTwo.CupProducts
import TopComb.Cohomology.ModTwo.Monomials
import TopComb.Combinatorics.Binary
import TopComb.Combinatorics.Dickson
import TopComb.Combinatorics.MLVZ
import TopComb.Index.Products.Basic
import TopComb.Index.Products.Count
import TopComb.Index.Products.Hopf
import TopComb.Index.Products.HeightGE
import TopComb.Cohomology.ModTwo.CrossDetection
import TopComb.Index.Products.Ideal
import TopComb.Index.Products.Regular
import TopComb.Index.Products.Spheres
import TopComb.Index.Products.Stiefel

/-! # Axiom audit of the library: Borsuk–Ulam for products of spheres

Prints the Borsuk–Ulam theorem for `(ℤ/2)^k` acting on products of spheres with targets that are
sums of one-dimensional characters, its general form for free `ℤ/2`-spaces of given cup-heights,
its corollaries (Hopf's theorem for several factors, Ramos's mixed lemma), the counting and
cohomological statements it rests on, its ideal form (the Fadell–Husseini criterion), the
adapter for the reduced regular representation (Walsh transform), and the parity lemma of
Mani-Levitska–Vrećica–Živaljević for the product of all nonzero linear forms over `𝔽₂`, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Products.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Lucas's theorem for binomial coefficients: (a+b choose a) is odd iff a + b has no carry
-- (Combinatorics/Binary.lean).
#check TopComb.odd_choose_iff_disjointBits

/-- info: 'TopComb.odd_choose_iff_disjointBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.odd_choose_iff_disjointBits

-- Lucas's theorem for multinomial coefficients (Combinatorics/Binary.lean).
#check TopComb.odd_multinomial_iff

/-- info: 'TopComb.odd_multinomial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.odd_multinomial_iff

-- The count of choice functions is a coefficient of a product of linear forms
-- (Index/Products/Count.lean).
#check TopComb.choiceCount_eq_coeff

/-- info: 'TopComb.choiceCount_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choiceCount_eq_coeff

-- Full characters: the count is the multinomial coefficient (Index/Products/Count.lean).
#check TopComb.choiceCount_univ

/-- info: 'TopComb.choiceCount_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choiceCount_univ

-- Two factors with characters {0,1}, {0}, {1}: the count is a binomial coefficient
-- (Index/Products/Count.lean).
#check TopComb.choiceCount_two

/-- info: 'TopComb.choiceCount_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.choiceCount_two

-- Cover vanishing for products of different degree-one mod-2 classes
-- (Cohomology/ModTwo/CupProducts.lean).
#check TopComb.Height.prod_zero_of_cover

/-- info: 'TopComb.Height.prod_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.prod_zero_of_cover

-- The class of a character of (Z/2)^k restricts to zero where a function transforming by it has
-- no zero (Cohomology/DoubleCover/Characters.lean).
#check TopComb.Height.DoubleCover.res_charClass_eq_zero

/-- info: 'TopComb.Height.DoubleCover.res_charClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.res_charClass_eq_zero

-- Künneth over F₂: the top monomial on a finite product acts nontrivially
-- (Cohomology/ModTwo/Monomials.lean).
#check TopComb.Height.topMonomial_ne_zero

/-- info: 'TopComb.Height.topMonomial_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.topMonomial_ne_zero

-- The product of the character classes is nonzero when the count of choice functions is odd
-- (Cohomology/ModTwo/Monomials.lean).
#check TopComb.Height.prod_sum_pull_ne_zero

/-- info: 'TopComb.Height.prod_sum_pull_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.prod_sum_pull_ne_zero

-- Borsuk–Ulam for products of free Z/2-spaces of exact cup-heights with character targets
-- (Index/Products/Basic.lean).
#check TopComb.Products.exists_zero_of_heights

/-- info: 'TopComb.Products.exists_zero_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_of_heights

-- Borsuk–Ulam for (Z/2)^k acting on products of spheres with character targets
-- (Index/Products/Spheres.lean).
#check TopComb.Products.exists_zero_sphere

/-- info: 'TopComb.Products.exists_zero_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_sphere

-- The same with fewer coordinates, by restriction to equatorial subspheres
-- (Index/Products/Spheres.lean).
#check TopComb.Products.exists_zero_sphere_le

/-- info: 'TopComb.Products.exists_zero_sphere_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_sphere_le

-- Hopf for free Z/2-spaces of exact cup-heights with disjoint binary digits
-- (arXiv:2010.11996, Prop. 3.2; Index/Products/Hopf.lean).
#check TopComb.hopf_heights

/-- info: 'TopComb.hopf_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopf_heights

-- Hopf for k spheres with pairwise disjoint binary digits (Index/Products/Hopf.lean).
#check TopComb.hopf_multi

/-- info: 'TopComb.hopf_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopf_multi

-- Hopf for two spheres (arXiv:2109.05985, Lemma 6; Index/Products/Hopf.lean).
#check TopComb.hopf

/-- info: 'TopComb.hopf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopf

-- Hopf for three spheres (Index/Products/Hopf.lean).
#check TopComb.hopf3

/-- info: 'TopComb.hopf3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopf3

-- Borsuk–Ulam: an odd map S^m → R^m has a zero (Index/Products/Hopf.lean).
#check TopComb.oddSphere_zero

/-- info: 'TopComb.oddSphere_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddSphere_zero

-- Ramos's mixed lemma (arXiv:2010.11996, Lemma 3.3; arXiv:2107.09816, Lemma 4.2;
-- Index/Products/Hopf.lean).
#check TopComb.ramos_mixed

/-- info: 'TopComb.ramos_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ramos_mixed

-- Hopf on a configuration space (arXiv:2109.05985, Corollary 7; Index/Products/Hopf.lean).
#check TopComb.hopf_conf₂

/-- info: 'TopComb.hopf_conf₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopf_conf₂

-- The product of all nonzero linear forms over F_2 splits off a variable: D_{k+1} = D_k · L_k
-- (Combinatorics/Dickson.lean).
#check TopComb.Dickson.finSuccEquiv_nonzeroForms

/-- info: 'TopComb.Dickson.finSuccEquiv_nonzeroForms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.finSuccEquiv_nonzeroForms

-- The polynomial L_m of the translates of x by a subspace is additive
-- (Combinatorics/Dickson.lean).
#check TopComb.Dickson.linForms_eval_add

/-- info: 'TopComb.Dickson.linForms_eval_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.linForms_eval_add

-- The coefficients of L_m vanish off the powers of two (Combinatorics/Dickson.lean).
#check TopComb.Dickson.coeff_linForms_eq_zero

/-- info: 'TopComb.Dickson.coeff_linForms_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.coeff_linForms_eq_zero

-- The coefficient of x^(2^(t+m)+r) in L_m^(2^t+r) is D_m^r (Combinatorics/Dickson.lean).
#check TopComb.Dickson.coeff_linForms_pow

/-- info: 'TopComb.Dickson.coeff_linForms_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.coeff_linForms_pow

-- The parity lemma of arXiv:math/0310377 (Combinatorics/MLVZ.lean).
#check TopComb.Dickson.admissibleOdd_mlvz

/-- info: 'TopComb.Dickson.admissibleOdd_mlvz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.admissibleOdd_mlvz

-- The parity lemma for two variables (Combinatorics/MLVZ.lean).
#check TopComb.Dickson.admissibleOdd_two

/-- info: 'TopComb.Dickson.admissibleOdd_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.admissibleOdd_two

-- The parity lemma for j a power of two (Combinatorics/MLVZ.lean).
#check TopComb.Dickson.admissibleOdd_two_pow

/-- info: 'TopComb.Dickson.admissibleOdd_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dickson.admissibleOdd_two_pow

-- Membership in the ideal of powers of the variables (Index/Products/Ideal.lean).
#check TopComb.Products.not_mem_span_X_pow_iff

/-- info: 'TopComb.Products.not_mem_span_X_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.not_mem_span_X_pow_iff

-- The parity condition in ideal form (Index/Products/Ideal.lean).
#check TopComb.Products.not_mem_span_iff

/-- info: 'TopComb.Products.not_mem_span_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.not_mem_span_iff

-- Multiplying by a monomial shifts the ideal (Index/Products/Ideal.lean).
#check TopComb.Products.not_mem_span_mul_iff

/-- info: 'TopComb.Products.not_mem_span_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.not_mem_span_mul_iff

-- The Fadell-Husseini criterion for products of spheres (Index/Products/Ideal.lean).
#check TopComb.Products.exists_zero_of_not_mem_span

/-- info: 'TopComb.Products.exists_zero_of_not_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_of_not_mem_span

-- Walsh transform: translation acts by characters (Index/Products/Regular.lean).
#check TopComb.Products.walsh_translate

/-- info: 'TopComb.Products.walsh_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.walsh_translate

-- Walsh inversion: vanishing transform and sum imply zero (Index/Products/Regular.lean).
#check TopComb.Products.eq_zero_of_walsh

/-- info: 'TopComb.Products.eq_zero_of_walsh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.eq_zero_of_walsh

-- Products of spheres and the reduced regular representation of (Z/2)^k
-- (Index/Products/Regular.lean).
#check TopComb.Products.exists_zero_regular

/-- info: 'TopComb.Products.exists_zero_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_regular

-- The parity condition for D_k^j as AdmissibleOdd (Index/Products/Regular.lean).
#check TopComb.Products.admissibleOdd_iff_not_mem_span

/-- info: 'TopComb.Products.admissibleOdd_iff_not_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.admissibleOdd_iff_not_mem_span

-- The criterion of arXiv:math/0310377 for maps (S^d)^k to U_k^j
-- (Index/Products/Regular.lean).
#check TopComb.Products.exists_zero_regular_of_admissibleOdd

/-- info: 'TopComb.Products.exists_zero_regular_of_admissibleOdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_regular_of_admissibleOdd

-- The topological part of the bound of arXiv:math/0310377 (Index/Products/Regular.lean).
#check TopComb.Products.exists_zero_regular_mlvz

/-- info: 'TopComb.Products.exists_zero_regular_mlvz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_regular_mlvz

/-! ## Hopf's theorem for heights at least p and q -/

#check TopCat.exists_singularKronecker_singularCup_detect

/--
info: 'TopCat.exists_singularKronecker_singularCup_detect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopCat.exists_singularKronecker_singularCup_detect

#check TopComb.Height.binomial_mono_ne_zero

/--
info: 'TopComb.Height.binomial_mono_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.binomial_mono_ne_zero

#check TopComb.Products.exists_zero_of_prod_charClass_ne_zero

/--
info: 'TopComb.Products.exists_zero_of_prod_charClass_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_of_prod_charClass_ne_zero

#check TopComb.hopf_heightGE

/--
info: 'TopComb.hopf_heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopf_heightGE

-- Lemma 3.2 of arXiv:1902.00935 in ideal form: ∏_{i<j} (uᵢ + uⱼ) ∉ ⟨u_i^{i+1}⟩
-- (Index/Products/Stiefel.lean).
#check TopComb.Products.pairProd_not_mem_span

/--
info: 'TopComb.Products.pairProd_not_mem_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.pairProd_not_mem_span

-- Theorem 3.3 of arXiv:1902.00935 with the hypothesis in ideal form: zeros of (ℤ/2)^k-maps on
-- Stiefel manifolds (Index/Products/Stiefel.lean).
#check TopComb.Products.exists_zero_stiefel_of_not_mem_span

/--
info: 'TopComb.Products.exists_zero_stiefel_of_not_mem_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_stiefel_of_not_mem_span

-- Zeros on Stiefel manifolds with fewer coordinates (Index/Products/Stiefel.lean).
#check TopComb.Products.exists_zero_stiefel_le

/--
info: 'TopComb.Products.exists_zero_stiefel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_stiefel_le

-- Theorem 1.1 of arXiv:1902.00935: maps V_k(ℝ^n) → ℝ^{n-1} ⊕ ⋯ ⊕ ℝ^{n-k} have a zero
-- (Index/Products/Stiefel.lean).
#check TopComb.Products.exists_zero_stiefel

/--
info: 'TopComb.Products.exists_zero_stiefel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_stiefel

-- Fadell–Husseini (Theorem 3.1 of arXiv:1902.00935): maps V_k(ℝ^n) → (⊕ⱼ V_{εⱼ})^{⊕(n-k)} have a
-- zero (Index/Products/Stiefel.lean).
#check TopComb.Products.exists_zero_stiefel_fadellHusseini

/--
info: 'TopComb.Products.exists_zero_stiefel_fadellHusseini' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_stiefel_fadellHusseini
