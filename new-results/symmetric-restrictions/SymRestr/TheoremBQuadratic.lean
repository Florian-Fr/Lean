module

public import SymRestr.Lib.ConstantTerm
public import SymRestr.TheoremB

/-!
# Quadratic forms and the torus

Theorem B(iii). For `m` quadratic forms and `s ≥ 1` the number `n_{Tˢ}(2, …, 2)` is `(m + 1)s + 1`
if `m` is odd, and it lies between `(m + 1)s + 1` and `(m + 2)s` if `m` is even.

* `SymRestr.prod_weight_quadratic`: the product of the weights of the quadratic forms is
  `2ˢ ∏ xᵢ ∏_{i<j} (xᵢ² - xⱼ²)`;
* `SymRestr.coeff_vandermonde_ne_zero`: the coefficient of `∏ xᵢ^{2a(s-1)}` in
  `∏_{i<j} (xᵢ² - xⱼ²)^{2a}` is not zero, since up to sign it is a sum of squares;
* `SymRestr.theorem_B_iii_fields`: the upper bounds for continuous fields;
* `SymRestr.theorem_B_iii_lower`: the lower bound;
* `SymRestr.theorem_B_iii_odd`, `SymRestr.theorem_B_iii_even`: the values and bounds of
  `n_{Tˢ}(2, …, 2)`.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial

namespace SymRestr

variable {s : ℕ}

/-! ### The weights of quadratic forms -/

/-- The pairs of exponents of `zᵢ²`, and of `zᵢ zⱼ` and `zᵢ z̄ⱼ` for `i < j`. -/
def quadraticPair (s : ℕ) : Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s → ExpPair s :=
  Sum.elim (fun i => .single (.inl i) 1 + .single (.inl i) 1)
    (Sum.elim (fun p => .single (.inl p.1) 1 + .single (.inl p.2.1) 1)
      fun p => .single (.inl p.1) 1 + .single (.inr p.2.1) 1)

theorem degree_quadraticPair (q) : (quadraticPair s q).degree = 2 := by
  rcases q with i | p | p <;> simp [quadraticPair]

theorem weight_quadraticPair (q) : weight (quadraticPair s q) = equationWeight s q := by
  funext k
  rcases q with i | p | p
  · simp [quadraticPair, weight, equationWeight, Finsupp.single_apply, Pi.single_apply, eq_comm]
  · simp [quadraticPair, weight, equationWeight, Finsupp.single_apply, Pi.single_apply, eq_comm]
  · simp [quadraticPair, weight, equationWeight, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem isPos_equationWeight (q) : IsPos (equationWeight s q) := by
  rcases q with i | ⟨i, j, hj⟩ | ⟨i, j, hj⟩
  · exact ⟨i, by simp [equationWeight], fun k hk => by simp [equationWeight, hk.ne]⟩
  all_goals
    have hj : i < j := Finset.mem_Ioi.1 hj
    exact ⟨i, by simp [equationWeight, hj.ne], fun k hk => by
      simp [equationWeight, hk.ne, (hk.trans hj).ne]⟩

theorem quadraticPair_injective : Function.Injective (quadraticPair s) := by
  rintro (i | ⟨i, j, hj⟩ | ⟨i, j, hj⟩) (i' | ⟨i', j', hj'⟩ | ⟨i', j', hj'⟩) h
  all_goals
    have h1 (k : Fin s) := DFunLike.congr_fun h (.inl k)
    have h2 (k : Fin s) := DFunLike.congr_fun h (.inr k)
    simp only [quadraticPair, Sum.elim_inl, Sum.elim_inr, Finsupp.add_apply, Finsupp.single_apply,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, Fin.ext_iff] at h1 h2
    try rw [Finset.mem_Ioi, Fin.lt_def] at hj
    try rw [Finset.mem_Ioi, Fin.lt_def] at hj'
  · have := h1 i
    obtain rfl : i = i' := by
      refine Fin.ext ?_
      split_ifs at this
      · omega
      · omega
    rfl
  · have := h1 i
    split_ifs at this <;> omega
  · have := h2 j'
    split_ifs at this
    omega
  · have := h1 i'
    split_ifs at this <;> omega
  · have h3 := h1 i
    have h4 := h1 j
    obtain ⟨h5, h6⟩ : (i : ℕ) = i' ∧ (j : ℕ) = j' := by
      split_ifs at h3 h4 <;> omega
    obtain rfl := Fin.ext h5
    obtain rfl := Fin.ext h6
    rfl
  · have := h2 j'
    split_ifs at this
    omega
  · have := h2 j
    split_ifs at this
    omega
  · have := h2 j
    split_ifs at this
    omega
  · have h3 := h1 i
    have h4 := h2 j
    obtain ⟨h5, h6⟩ : (i : ℕ) = i' ∧ (j : ℕ) = j' := by
      split_ifs at h3 h4 <;> omega
    obtain rfl := Fin.ext h5
    obtain rfl := Fin.ext h6
    rfl

/-- `rk E₂ = 2s²`. -/
theorem torusRank_quadratic (s : ℕ) : torusRank 2 s = 2 * s ^ 2 := by
  have h := two_mul_choose_two (2 * s)
  have h1 : (2 * s + 1) * (2 * s) = 2 * (2 * s ^ 2 + s) := by ring
  rw [torusRank, ite_eq_left even_two, show 2 * s + 2 - 1 = 2 * s + 1 by omega,
    show s + 2 / 2 - 1 = s by omega, show 2 / 2 = 1 by rfl, Nat.choose_one_right]
  omega

theorem card_increasingPairs (s : ℕ) : 2 * Fintype.card (IncreasingPairs s) + s = s ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Fin.card_Ioi]
  rw [Finset.sum_fin_eq_sum_range]
  have h : ∑ i ∈ Finset.range s, (if h : i < s then s - 1 - i else 0) =
      ∑ i ∈ Finset.range s, i := by
    rw [← Finset.sum_range_reflect (fun i => i)]
    exact Finset.sum_congr rfl fun i hi => dite_eq_left (Finset.mem_range.1 hi)
  have h2 := Finset.sum_range_id_mul_two s
  rw [h, mul_comm, h2]
  rcases s with _ | s
  · rfl
  · rw [Nat.add_sub_cancel]
    ring

/-- The product of the linear forms of the weights of the quadratic forms on `ℂˢ`. -/
theorem prod_weight_quadratic (s : ℕ) :
    ∏ l : WeightIndex s 2, ∑ j, (weight l.1 j : ℚ) • (X j : MvPolynomial (Fin s) ℚ) =
      C (2 ^ s) * stiefelProd s ℚ := by
  let F (q : Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s) : WeightIndex s 2 :=
    ⟨quadraticPair s q, degree_quadraticPair q, weight_quadraticPair q ▸ isPos_equationWeight q⟩
  have hF : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).2
      ⟨fun q q' h => quadraticPair_injective (congrArg Subtype.val h), ?_⟩
    have h1 := two_mul_card_weightIndex s 2
    have h2 := card_increasingPairs s
    rw [torusRank_quadratic] at h1
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← prod_equationWeight]
  refine (Fintype.prod_bijective F hF _ _ fun q => ?_).symm
  rw [← weight_quadraticPair]

/-! ### The coefficient -/

/-- The product `∏_{i<j} (xᵢ² - xⱼ²)`. -/
def sqVandermonde (s : ℕ) : MvPolynomial (Fin s) ℚ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (X i ^ 2 - X j ^ 2)

theorem stiefelProd_eq (s : ℕ) : stiefelProd s ℚ = (∏ i, X i) * sqVandermonde s := rfl

theorem sqVandermonde_ne_zero (s : ℕ) : sqVandermonde s ≠ 0 :=
  right_ne_zero_of_mul (stiefelProd_eq s ▸ stiefelProd_ne_zero s ℚ)

/-- The exponent `(2(s - 1), …, 2(s - 1))`. -/
theorem sum_exponents (s : ℕ) (k : Fin s) : (∑ i : Fin s, ∑ j ∈ Finset.Ioi i,
    (Finsupp.single i 2 + Finsupp.single j 2 : Fin s →₀ ℕ)) k = 2 * (s - 1) := by
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Fin.card_Ioi, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_Ioi, mul_ite, mul_zero, Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h : (Finset.univ.filter fun i : Fin s => i < k).card = k := by
    rw [← Fin.card_Iio k]
    congr 1
    ext i
    simp
  rw [h]
  have := k.2
  omega

/-- The reflection of `∏_{i<j} (xᵢ² - xⱼ²)` is the same polynomial up to sign. -/
theorem reflects_sqVandermonde (s : ℕ) : ∃ c : ℚ, c ≠ 0 ∧
    Reflects (∑ i : Fin s, ∑ j ∈ Finset.Ioi i, (Finsupp.single i 2 + Finsupp.single j 2))
      (sqVandermonde s) (C c * sqVandermonde s) := by
  refine ⟨∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (-1), Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => neg_ne_zero.2 one_ne_zero, ?_⟩
  have h := Reflects.prod (R := ℚ) Finset.univ fun i _ =>
    Reflects.prod (Finset.Ioi (i : Fin s)) fun j _ => Reflects.X_pow_sub_X_pow i j 2
  convert h using 1
  · rfl
  rw [sqVandermonde, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [C_neg, C_1, neg_one_mul]

/-- The coefficient of `∏ xᵢ^{2a(s-1)}` in `∏_{i<j} (xᵢ² - xⱼ²)^{2a}` is not zero. With `ξᵢ = xᵢ²`
it is up to sign the constant term of `∏_{i≠j} (1 - ξᵢ/ξⱼ)^a`. -/
theorem coeff_vandermonde_ne_zero (s a : ℕ) : (sqVandermonde s ^ (2 * a)).coeff
    (a • ∑ i : Fin s, ∑ j ∈ Finset.Ioi i, (Finsupp.single i 2 + Finsupp.single j 2)) ≠ 0 := by
  obtain ⟨c, hc, h⟩ := reflects_sqVandermonde s
  have h1 := ((h.pow a).coeff_mul_pos (pow_ne_zero a (sqVandermonde_ne_zero s))).ne'
  rw [show sqVandermonde s ^ a * (C c * sqVandermonde s) ^ a =
    C (c ^ a) * sqVandermonde s ^ (2 * a) by rw [C_pow]; ring, coeff_C_mul] at h1
  exact right_ne_zero_of_mul h1

/-- The product `∏ xᵢ^b ∏_{i<j} (xᵢ² - xⱼ²)^{2a}` lies outside `(x₁ⁿ, …, xₛⁿ)` if
`b + 2a(s - 1) < n`. -/
theorem prod_mul_vandermonde_not_mem {n a b : ℕ} (hn : b + 2 * a * (s - 1) < n) {c : ℚ}
    (hc : c ≠ 0) : C c * ((∏ i, X i) ^ b * sqVandermonde s ^ (2 * a)) ∉
      Ideal.span (range fun j : Fin s => (X j : MvPolynomial (Fin s) ℚ) ^ n) := by
  classical
  set e : Fin s →₀ ℕ := ∑ i, Finsupp.single i b
  have he (k : Fin s) : e k = b := by simp [e, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h1 : (∏ i, X i : MvPolynomial (Fin s) ℚ) ^ b = monomial e 1 := by
    rw [← Finset.prod_pow, monomial_sum_one]
    exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial
  refine (not_mem_powIdeal_iff n _).2 ⟨e + a • ∑ i : Fin s, ∑ j ∈ Finset.Ioi i,
    (Finsupp.single i 2 + Finsupp.single j 2), fun k => ?_, ?_⟩
  · rw [Finsupp.add_apply, he, Finsupp.smul_apply, sum_exponents, smul_eq_mul]
    convert hn using 2
    ring
  · rw [coeff_C_mul, h1, coeff_monomial_mul, one_mul]
    exact mul_ne_zero hc (coeff_vandermonde_ne_zero s a)

/-! ### Theorem B(iii) -/

variable {n m : ℕ}

/-- **Theorem B(iii), upper bound for fields.** Let `s ≥ 1`. If `m` is odd and `n ≥ (m + 1)s + 1`,
or if `n ≥ (m + 2)s`, then any `m` continuous fields of quadratic forms over the oriented
`2s`-dimensional subspaces of `ℝⁿ` have a common `Tˢ`-symmetric restriction. -/
theorem theorem_B_iii_fields (hs : 1 ≤ s) (hn : Odd m ∧ (m + 1) * s + 1 ≤ n ∨ (m + 2) * s ≤ n)
    (o : Orientation ℝ (CSpace s) (Fin (2 * s)))
    (P : Fin m → FormField (EuclideanSpace ℝ (Fin n)) (2 * s) 2) :
    FormField.HasCommonRestriction (d := fun _ => 2) (torusGroup s) (finrank_cspace s) o P := by
  refine exists_torus_restriction (d := fun _ => 2) ?_ o P
  obtain ⟨c, hc, h1⟩ : ∃ c : ℚ, c ≠ 0 ∧
      (∏ l : Σ _ : Fin m, WeightIndex s 2, ∑ j, (weight l.2.1 j : ℚ) • X j) * stiefelProd s ℚ =
        C c * ((∏ i, X i) ^ (m + 1) * sqVandermonde s ^ (m + 1)) := by
    refine ⟨(2 ^ s) ^ m, by positivity, ?_⟩
    rw [Fintype.prod_sigma]
    simp only [prod_weight_quadratic]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, stiefelProd_eq, C_pow (2 ^ s) m]
    generalize (C (2 ^ s) : MvPolynomial (Fin s) ℚ) = c
    ring
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [h1]
  rcases Nat.even_or_odd' m with ⟨a, ha | ha⟩
  · -- for even `m` there is a further factor `∏_{i<j} (xᵢ² - xⱼ²)`
    have hn : (m + 2) * (s + 1) ≤ n := hn.resolve_left fun h => by
      have := h.1
      rw [ha] at this
      exact Nat.not_odd_iff_even.2 (even_two_mul a) this
    refine left_not_mem_of_mul_not_mem (Q := sqVandermonde (s + 1)) ?_
    have h2 := prod_mul_vandermonde_not_mem (s := s + 1) (n := n) (a := a + 1) (b := m + 1)
      (by rw [show 2 * (a + 1) = m + 2 by omega, Nat.add_sub_cancel]; linarith) hc
    rw [show 2 * (a + 1) = m + 1 + 1 by omega, pow_succ (sqVandermonde _) (m + 1)] at h2
    rwa [mul_assoc, mul_assoc]
  · have hn : (m + 1) * (s + 1) + 1 ≤ n := by
      rcases hn with h | h
      · exact h.2
      · linarith
    have h2 := prod_mul_vandermonde_not_mem (s := s + 1) (n := n) (a := a + 1) (b := m + 1)
      (by rw [show 2 * (a + 1) = m + 1 by omega, Nat.add_sub_cancel]; linarith) hc
    rwa [show 2 * (a + 1) = m + 1 by omega] at h2

/-- **Theorem B(iii), upper bound for forms.** -/
theorem theorem_B_iii_upper (hs : 1 ≤ s) (hn : Odd m ∧ (m + 1) * s + 1 ≤ n ∨ (m + 2) * s ≤ n) :
    AlwaysRestricts (torusGroup s) (fun _ : Fin m => 2) n :=
  alwaysRestricts_of_fields fun o P => theorem_B_iii_fields hs hn o P

/-- **Theorem B(iii), lower bound.** For `s ≥ 1` and `n ≤ (m + 1)s` the `m`-tuples of quadratic
forms on `ℝⁿ` without a common `Tˢ`-symmetric restriction form an open dense set. -/
theorem theorem_B_iii_lower (hs : 1 ≤ s) (hn : n ≤ (m + 1) * s) :
    IsOpen {P : Fin m → Form (EuclideanSpace ℝ (Fin n)) 2 |
        ¬HasCommonRestriction (d := fun _ => 2) (torusGroup s) P} ∧
      Dense {P : Fin m → Form (EuclideanSpace ℝ (Fin n)) 2 |
        ¬HasCommonRestriction (d := fun _ => 2) (torusGroup s) P} := by
  refine theorem_A_lower (d := fun _ => 2) ?_
  simp only [torusRank_quadratic, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have h1 : 2 * s * n ≤ 2 * s * ((m + 1) * s) := Nat.mul_le_mul_left _ hn
  have h2 : m * (2 * s ^ 2) + 2 * s * (s + 1) = 2 * s * ((m + 1) * s) + 2 * s := by ring
  omega

/-- **Theorem B(iii).** For odd `m` and `s ≥ 1`, `n_{Tˢ}(2, …, 2) = (m + 1)s + 1` for `m` quadratic
forms. -/
theorem theorem_B_iii_odd (hs : 1 ≤ s) (hm : Odd m) :
    threshold (torusGroup s) (fun _ : Fin m => 2) = (m + 1) * s + 1 := by
  have h := theorem_B_iii_upper (s := s) hs (.inl ⟨hm, le_rfl⟩)
  exact le_antisymm (threshold_le h)
    (lt_threshold h (not_alwaysRestricts_of_dense (theorem_B_iii_lower hs le_rfl).2))

/-- **Theorem B(iii).** For `s ≥ 1`, `(m + 1)s + 1 ≤ n_{Tˢ}(2, …, 2) ≤ (m + 2)s` for `m` quadratic
forms. For odd `m` the value is given by `theorem_B_iii_odd`; the bounds are the statement for even
`m`. -/
theorem theorem_B_iii_even (hs : 1 ≤ s) (m : ℕ) :
    (m + 1) * s + 1 ≤ threshold (torusGroup s) (fun _ : Fin m => 2) ∧
      threshold (torusGroup s) (fun _ : Fin m => 2) ≤ (m + 2) * s := by
  have h := theorem_B_iii_upper (s := s) (m := m) hs (.inr le_rfl)
  exact ⟨lt_threshold h (not_alwaysRestricts_of_dense (theorem_B_iii_lower hs le_rfl).2),
    threshold_le h⟩

end SymRestr
