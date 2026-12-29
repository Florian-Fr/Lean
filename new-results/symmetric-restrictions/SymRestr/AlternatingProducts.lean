module

public import SymRestr.Lib.Torus.Ideal
public import Mathlib.Algebra.Ring.Parity

/-!
# Products of linear forms with alternating coefficients

* `SymRestr.lemma_3_1`: Lemma 3.1 of the manuscript. The coefficients of a product of `b` factors
  `pX - qY` with `p, q > 0` alternate in sign and are not zero;
* `SymRestr.prod_weight_eq`: a product of linear forms `ux + vy` in which the weights `(u, v)` and
  `(u, -v)`, `u, v ≠ 0`, occur equally often is `c x^A y^A' f(x², y²)` with such a product `f`;
* `SymRestr.two_planes_not_mem`: if `A = A'`, then the product of the linear forms with
  `xy(x² - y²)` does not lie in the ideal `(xⁿ, yⁿ)` for `n ≥ A + b + 4`, and also not for
  `n = A + b + 3` if `b` is odd.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace SymRestr

/-! ### Lemma 3.1 -/

section Alternating

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The expansion of a product of factors `pX - qY` with `p, q > 0`, for elements `X, Y` of any
commutative algebra `R`. -/
theorem exists_alternating_expansion {ι : Type*} (t : Finset ι) (p q : ι → K)
    (hp : ∀ j ∈ t, 0 < p j) (hq : ∀ j ∈ t, 0 < q j) {R : Type*} [CommRing R] [Algebra K R]
    (x y : R) : ∃ a : ℕ → K, (∀ i ≤ #t, 0 < a i) ∧
      ∏ j ∈ t, (p j • x - q j • y) =
        ∑ i ∈ range (#t + 1), ((-1) ^ (#t - i) * a i) • (x ^ i * y ^ (#t - i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, fun _ _ ↦ one_pos, by simp⟩
  | insert j t hj ih =>
    obtain ⟨a, ha, h⟩ := ih (fun i hi ↦ hp i (mem_insert_of_mem hi))
      fun i hi ↦ hq i (mem_insert_of_mem hi)
    have hpj := hp j (mem_insert_self j t)
    have hqj := hq j (mem_insert_self j t)
    set b := #t
    -- the coefficients of the two parts of the product
    let a₁ (i : ℕ) : K := if i = 0 then 0 else p j * a (i - 1)
    let a₂ (i : ℕ) : K := if i ≤ b then q j * a i else 0
    refine ⟨fun i ↦ a₁ i + a₂ i, fun i hi ↦ ?_, ?_⟩
    · rw [card_insert_of_notMem hj] at hi
      by_cases h0 : i = 0
      · subst h0
        simpa [a₁, a₂] using mul_pos hqj (ha 0 (Nat.zero_le _))
      · have h1 : 0 < a₁ i := by
          simp only [a₁, h0, ite_false]
          exact mul_pos hpj (ha _ (by omega))
        have h2 : 0 ≤ a₂ i := by
          simp only [a₂]
          split_ifs with h3
          · exact (mul_pos hqj (ha i h3)).le
          · exact le_rfl
        exact add_pos_of_pos_of_nonneg h1 h2
    · rw [prod_insert hj, h, card_insert_of_notMem hj, sub_mul]
      have h1 : p j • x * ∑ i ∈ range (b + 1), ((-1) ^ (b - i) * a i) • (x ^ i * y ^ (b - i)) =
          ∑ i ∈ range (b + 1 + 1), ((-1) ^ (b + 1 - i) * a₁ i) • (x ^ i * y ^ (b + 1 - i)) := by
        rw [sum_range_succ' _ (b + 1), mul_sum]
        simp only [a₁, ite_true, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel,
          Nat.add_sub_add_right, Nat.succ_ne_zero, ite_false]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_smul_comm, pow_succ']
        congr 1 <;> ring
      have h2 : q j • y * ∑ i ∈ range (b + 1), ((-1) ^ (b - i) * a i) • (x ^ i * y ^ (b - i)) =
          -∑ i ∈ range (b + 1 + 1), ((-1) ^ (b + 1 - i) * a₂ i) • (x ^ i * y ^ (b + 1 - i)) := by
        rw [sum_range_succ _ (b + 1)]
        have h3 : ¬b + 1 ≤ b := by omega
        simp only [a₂, h3, ite_false, mul_zero, zero_smul, add_zero]
        rw [mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        have hi : i ≤ b := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [smul_mul_smul_comm, ← neg_smul, Nat.succ_sub hi, pow_succ, pow_succ]
        simp only [hi, ite_true]
        congr 1 <;> ring
      rw [h1, h2, sub_neg_eq_add, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, mul_add]

/-- **Lemma 3.1.** Let `f(X, Y) = ∏_{j=1}^b (p_j X - q_j Y)` with all `p_j, q_j > 0`. For
`0 ≤ i ≤ b` the coefficient of `X^i Y^{b-i}` in `f` is nonzero and has the sign `(-1)^{b-i}`. -/
theorem lemma_3_1 {b : ℕ} {p q : Fin b → K} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) {i : ℕ}
    (hi : i ≤ b) : 0 < (-1) ^ (b - i) *
      (∏ j, (C (p j) * X 0 - C (q j) * X 1) : MvPolynomial (Fin 2) K).coeff
        (Finsupp.single 0 i + Finsupp.single 1 (b - i)) := by
  classical
  obtain ⟨a, ha, h⟩ := exists_alternating_expansion univ p q (fun j _ ↦ hp j) (fun j _ ↦ hq j)
    (X 0 : MvPolynomial (Fin 2) K) (X 1)
  simp only [card_univ, Fintype.card_fin, smul_eq_C_mul] at h ha
  rw [h, coeff_sum, sum_eq_single i]
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, coeff_C_mul, coeff_monomial,
      ite_eq_left rfl, mul_one, mul_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
    exact ha i hi
  · intro k _ hk
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, coeff_C_mul, coeff_monomial,
      ite_eq_right, mul_zero]
    intro h'
    exact hk (by simpa using DFunLike.congr_fun h' 0)
  · intro h'
    exact absurd (mem_range.2 (by omega)) h'

/-- A coefficient of `x^A y^B ∏_j (p_j x² - q_j y²)`. -/
theorem coeff_mul_prod_sq_ne_zero {ι : Type*} (t : Finset ι) {p q : ι → K}
    (hp : ∀ j ∈ t, 0 < p j) (hq : ∀ j ∈ t, 0 < q j) (A B : ℕ) {i : ℕ} (hi : i ≤ #t) :
    (X 0 ^ A * X 1 ^ B * ∏ j ∈ t, (C (p j) * X 0 ^ 2 - C (q j) * X 1 ^ 2) :
      MvPolynomial (Fin 2) K).coeff
        (Finsupp.single 0 (A + 2 * i) + Finsupp.single 1 (B + 2 * (#t - i))) ≠ 0 := by
  classical
  obtain ⟨a, ha, h⟩ := exists_alternating_expansion t p q hp hq
    (X 0 ^ 2 : MvPolynomial (Fin 2) K) (X 1 ^ 2)
  simp only [smul_eq_C_mul] at h
  have key (k : ℕ) : (X 0 ^ A * X 1 ^ B * (C ((-1) ^ (#t - k) * a k) *
      ((X 0 ^ 2) ^ k * (X 1 ^ 2) ^ (#t - k))) : MvPolynomial (Fin 2) K) =
      monomial (Finsupp.single 0 (A + 2 * k) + Finsupp.single 1 (B + 2 * (#t - k)))
        ((-1) ^ (#t - k) * a k) := by
    have h1 : (X 0 ^ A * X 1 ^ B * (C ((-1) ^ (#t - k) * a k) *
        ((X 0 ^ 2) ^ k * (X 1 ^ 2) ^ (#t - k))) : MvPolynomial (Fin 2) K) =
        C ((-1) ^ (#t - k) * a k) * (X 0 ^ (A + 2 * k) * X 1 ^ (B + 2 * (#t - k))) := by ring
    rw [h1, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, mul_one,
      mul_one]
  rw [h, mul_sum, coeff_sum, sum_eq_single i]
  · rw [key, coeff_monomial, ite_eq_left rfl]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (ha i hi).ne'
  · intro k _ hk
    rw [key, coeff_monomial, ite_eq_right]
    intro h'
    have := DFunLike.congr_fun h' 0
    simp at this
    exact hk this
  · intro h'
    exact absurd (mem_range.2 (by omega)) h'

end Alternating

/-! ### Products of weights for two planes -/

theorem stiefelProd_two : stiefelProd 2 ℚ = X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2) := by
  have h1 : Ioi (0 : Fin 2) = {1} := by decide
  have h2 : Ioi (1 : Fin 2) = ∅ := by decide
  simp [stiefelProd, Fin.prod_univ_two, h1, h2]

/-- A symmetry of a family of weights `(u, v)` of the torus `T²` that exchanges `(u, v)` and
`(u, -v)` for `u ≠ 0`. -/
structure WeightReflection {ι : Type*} (w : ι → Fin 2 → ℤ) where
  /-- The map of the indices. -/
  map : ι → ι
  map_map : ∀ l, map (map l) = l
  weight_zero : ∀ l, w l 0 ≠ 0 → w (map l) 0 = w l 0
  weight_one : ∀ l, w l 0 ≠ 0 → w (map l) 1 = -w l 1

variable {ι : Type*} [Fintype ι] {w : ι → Fin 2 → ℤ}

/-- **The product (3.2).** Suppose that no weight `(u, v)` is zero and that `(u, v)` and `(u, -v)`
occur equally often if `u, v ≠ 0`. The product of the linear forms `ux + vy` is
`c x^A y^A' ∏ (u²x² - v²y²)` with `c ≠ 0`, where `A` and `A'` are the numbers of the weights on the
axes, and the last product is over the weights with `u ≠ 0` and `v > 0`. -/
theorem prod_weight_eq (σ : WeightReflection w) (hw : ∀ l, w l ≠ 0) : ∃ c : ℚ, c ≠ 0 ∧
    ∏ l, ∑ j, (w l j : ℚ) • (X j : MvPolynomial (Fin 2) ℚ) =
      C c * (X 0 ^ #{l | w l 1 = 0} * X 1 ^ #{l | w l 0 = 0} *
        ∏ l with w l 0 ≠ 0 ∧ 0 < w l 1,
          (C ((w l 0 : ℚ) ^ 2) * X 0 ^ 2 - C ((w l 1 : ℚ) ^ 2) * X 1 ^ 2)) := by
  classical
  have hw' (l : ι) (h : w l 0 = 0) : w l 1 ≠ 0 := fun h' ↦ hw l (by ext j; fin_cases j <;> simp_all)
  set L : ι → MvPolynomial (Fin 2) ℚ := fun l ↦ ∑ j, (w l j : ℚ) • X j with hL
  have hL' (l : ι) : L l = C (w l 0 : ℚ) * X 0 + C (w l 1 : ℚ) * X 1 := by
    simp [hL, Fin.sum_univ_two, smul_eq_C_mul]
  have h1 : ∏ l, L l = (∏ l with w l 1 = 0, L l) * ((∏ l with w l 0 = 0, L l) *
      ((∏ l with w l 0 ≠ 0 ∧ 0 < w l 1, L l) * ∏ l with w l 0 ≠ 0 ∧ w l 1 < 0, L l)) := by
    rw [← prod_union, ← prod_union, ← prod_union]
    · refine prod_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      omega
    · refine disjoint_left.2 fun l h h' ↦ ?_
      simp only [mem_univ, mem_union, mem_filter, true_and] at h h'
      have := hw' l
      omega
    · refine disjoint_left.2 fun l h h' ↦ ?_
      simp only [mem_univ, mem_union, mem_filter, true_and] at h h'
      omega
    · refine disjoint_left.2 fun l h h' ↦ ?_
      simp only [mem_univ, mem_filter, true_and] at h h'
      omega
  have h2 : ∏ l with w l 1 = 0, L l =
      C (∏ l with w l 1 = 0, (w l 0 : ℚ)) * X 0 ^ #{l | w l 1 = 0} := by
    rw [map_prod, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun l hl ↦ ?_
    rw [hL', (mem_filter.1 hl).2]
    simp
  have h3 : ∏ l with w l 0 = 0, L l =
      C (∏ l with w l 0 = 0, (w l 1 : ℚ)) * X 1 ^ #{l | w l 0 = 0} := by
    rw [map_prod, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun l hl ↦ ?_
    rw [hL', (mem_filter.1 hl).2]
    simp
  have h4 : ∏ l with w l 0 ≠ 0 ∧ w l 1 < 0, L l = ∏ l with w l 0 ≠ 0 ∧ 0 < w l 1, L (σ.map l) := by
    refine prod_nbij' σ.map σ.map (fun l hl ↦ ?_) (fun l hl ↦ ?_) (fun l _ ↦ σ.map_map l)
      (fun l _ ↦ σ.map_map l) fun l _ ↦ by rw [σ.map_map]
    all_goals
      have hl := (mem_filter.1 hl).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [σ.weight_zero l hl.1, σ.weight_one l hl.1]
      omega
  refine ⟨(∏ l with w l 1 = 0, (w l 0 : ℚ)) * ∏ l with w l 0 = 0, (w l 1 : ℚ), ?_, ?_⟩
  · refine mul_ne_zero (prod_ne_zero_iff.2 fun l hl ↦ ?_) (prod_ne_zero_iff.2 fun l hl ↦ ?_)
    · exact Int.cast_ne_zero.2 fun h ↦ hw' l h (mem_filter.1 hl).2
    · exact Int.cast_ne_zero.2 (hw' l (mem_filter.1 hl).2)
  · rw [h1, h2, h3, h4, ← prod_mul_distrib, C_mul]
    have h5 : ∏ l with w l 0 ≠ 0 ∧ 0 < w l 1, L l * L (σ.map l) =
        ∏ l with w l 0 ≠ 0 ∧ 0 < w l 1,
          (C ((w l 0 : ℚ) ^ 2) * X 0 ^ 2 - C ((w l 1 : ℚ) ^ 2) * X 1 ^ 2) := by
      refine prod_congr rfl fun l hl ↦ ?_
      have hl := (mem_filter.1 hl).2
      rw [hL', hL', σ.weight_zero l hl.1, σ.weight_one l hl.1, Int.cast_neg, C_neg, C_pow, C_pow]
      ring
    rw [h5]
    ring

omit [Fintype ι] in
/-- The weights `(u, v)` and `(u, -v)` are paired, so the number of weights is `A + A' + 2b`. -/
theorem card_weight_eq [Fintype ι] (σ : WeightReflection w) (hw : ∀ l, w l ≠ 0) :
    Fintype.card ι = #{l | w l 1 = 0} + #{l | w l 0 = 0} + 2 * #{l | w l 0 ≠ 0 ∧ 0 < w l 1} := by
  classical
  have hw' (l : ι) (h : w l 0 = 0) : w l 1 ≠ 0 := fun h' ↦ hw l (by ext j; fin_cases j <;> simp_all)
  have h4 : #{l | w l 0 ≠ 0 ∧ 0 < w l 1} = #{l | w l 0 ≠ 0 ∧ w l 1 < 0} := by
    refine card_nbij' σ.map σ.map (fun l hl ↦ ?_) (fun l hl ↦ ?_) (fun l _ ↦ σ.map_map l)
      fun l _ ↦ σ.map_map l
    all_goals
      have hl := (mem_filter.1 (mem_coe.1 hl)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [σ.weight_zero l hl.1, σ.weight_one l hl.1]
      omega
  rw [two_mul]
  nth_rw 2 [h4]
  rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← card_union_of_disjoint, ← card_univ]
  · refine congrArg card (Finset.ext fun l ↦ ?_)
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  · refine disjoint_left.2 fun l h h' ↦ ?_
    simp only [mem_univ, mem_union, mem_filter, true_and] at h h'
    have := hw' l
    omega
  · refine disjoint_left.2 fun l h h' ↦ ?_
    simp only [mem_univ, mem_filter, true_and] at h h'
    omega
  · refine disjoint_left.2 fun l h h' ↦ ?_
    simp only [mem_univ, mem_filter, true_and] at h h'
    have := hw' l
    omega

/-- **The criterion for two planes.** Suppose that no weight `(u, v)` is zero, that `(u, v)` and
`(u, -v)` occur equally often if `u, v ≠ 0`, that each axis contains `A` of the weights, and that
`b` of them satisfy `u ≠ 0` and `v > 0`. If `n ≥ A + b + 4`, or if `b` is odd and `n ≥ A + b + 3`,
then the product of the linear forms `ux + vy` and of `xy(x² - y²)` is not in the ideal
`(xⁿ, yⁿ)`. -/
theorem two_planes_not_mem (σ : WeightReflection w) (hw : ∀ l, w l ≠ 0) {n A b : ℕ}
    (hA : #{l | w l 1 = 0} = A) (hA' : #{l | w l 0 = 0} = A)
    (hb : #{l | w l 0 ≠ 0 ∧ 0 < w l 1} = b)
    (hn : Odd b ∧ A + b + 3 ≤ n ∨ A + b + 4 ≤ n) :
    (∏ l, ∑ j, (w l j : ℚ) • X j) * stiefelProd 2 ℚ ∉
      Ideal.span (Set.range fun j : Fin 2 ↦ (X j : MvPolynomial (Fin 2) ℚ) ^ n) := by
  classical
  obtain ⟨c, hc, h⟩ := prod_weight_eq σ hw
  set J : Finset ι := {l | w l 0 ≠ 0 ∧ 0 < w l 1}
  -- the factor `x² - y²` as a further factor of the product
  let p : Option ι → ℚ := fun l ↦ l.elim 1 fun l ↦ (w l 0 : ℚ) ^ 2
  let q : Option ι → ℚ := fun l ↦ l.elim 1 fun l ↦ (w l 1 : ℚ) ^ 2
  have hp : ∀ l ∈ insertNone J, 0 < p l := by
    rintro (_ | l) hl
    · exact one_pos
    · have := (mem_filter.1 (some_mem_insertNone.1 hl)).2.1
      exact sq_pos_of_ne_zero (Int.cast_ne_zero.2 this)
  have hq : ∀ l ∈ insertNone J, 0 < q l := by
    rintro (_ | l) hl
    · exact one_pos
    · have := (mem_filter.1 (some_mem_insertNone.1 hl)).2.2
      exact sq_pos_of_ne_zero (Int.cast_ne_zero.2 this.ne')
  have key : (∏ l, ∑ j, (w l j : ℚ) • X j) * stiefelProd 2 ℚ =
      C c * (X 0 ^ (A + 1) * X 1 ^ (A + 1) *
        ∏ l ∈ insertNone J, (C (p l) * X 0 ^ 2 - C (q l) * X 1 ^ 2)) := by
    rw [h, hA, hA', stiefelProd_two, prod_insertNone]
    simp only [p, q, Option.elim, C_1, one_mul]
    ring
  have hcard : #(insertNone J) = b + 1 := by rw [card_insertNone, hb]
  rw [key]
  refine (not_mem_powIdeal_iff n _).2 ⟨Finsupp.single 0 (A + 1 + 2 * ((b + 1) / 2)) +
    Finsupp.single 1 (A + 1 + 2 * (#(insertNone J) - (b + 1) / 2)), fun j ↦ ?_, ?_⟩
  · rw [hcard]
    have hn' : (b % 2 = 1 ∧ A + b + 3 ≤ n) ∨ A + b + 4 ≤ n := hn.imp_left (.imp_left Nat.odd_iff.1)
    fin_cases j <;> simp <;> omega
  · rw [coeff_C_mul]
    exact mul_ne_zero hc (coeff_mul_prod_sq_ne_zero _ hp hq _ _ (by rw [hcard]; omega))

end SymRestr
