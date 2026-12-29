module

public import SymRestr.CircleWeights
public import SymRestr.Lib.ConstantTerm

/-!
# Quadratic forms and one circle: Theorem C

Let `m, r ≥ 1`. The threshold of Theorem C is `n₀ = ⌈((m + 3)r + m + 1) / 2⌉`, so `n ≥ n₀` means
`(m + 3)r + m + 1 ≤ 2n`.

* `SymRestr.theorem_C_fields`: for odd `m` and `n ≥ n₀`, any continuous fields `q₁, …, qₘ` of
  quadratic forms over the oriented `2r`-dimensional subspaces of `ℝⁿ` have a common symmetric
  restriction for the circle of `ℂʳ`;
* `SymRestr.theorem_C_upper`: the same with a subspace `V` and an orthogonal complex structure `J`
  on `V` with `q_{i,V}(Jy) = q_{i,V}(y)`;
* `SymRestr.theorem_C_lower`: for all `m, r ≥ 1` and `n < n₀`, the `m`-tuples of quadratic forms on
  `ℝⁿ` without such `V` and `J` form an open dense set;
* `SymRestr.theorem_C`: for odd `m`, all `m`-tuples of quadratic forms on `ℝⁿ` have such `V` and `J`
  if and only if `n ≥ n₀`;
* `SymRestr.threshold_circle_quadratic`, `SymRestr.le_threshold_circle_quadratic`: the least `n` is
  `n₀` for odd `m`, and it is at least `n₀` for all `m`.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial

namespace SymRestr

variable {r : ℕ}

/-! ### The weights of quadratic forms -/

theorem exists_add_single {ι : Type*} {a : ι →₀ ℕ} {k : ℕ} (h : a.degree = k + 1) :
    ∃ (b : ι →₀ ℕ) (i : ι), b.degree = k ∧ a = b + Finsupp.single i 1 := by
  have h0 : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
  have h1 : a = a - Finsupp.single i 1 + Finsupp.single i 1 :=
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm
  refine ⟨a - Finsupp.single i 1, i, ?_, h1⟩
  rw [h1, map_add, Finsupp.degree_single] at h
  omega

theorem totalWeight_add (a b : ExpPair r) :
    totalWeight (a + b) = totalWeight a + totalWeight b := by
  simp only [totalWeight_eq, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  ring

theorem totalWeight_single_inl (i : Fin r) (c : ℕ) :
    totalWeight (Finsupp.single (.inl i) c) = c := by
  simp [totalWeight_eq, Finsupp.single_apply]

theorem totalWeight_single_inr (i : Fin r) (c : ℕ) :
    totalWeight (Finsupp.single (.inr i) c) = -c := by
  simp [totalWeight_eq, Finsupp.single_apply]

/-- The exponents of the monomial `z_i z_j`. -/
def quadPair (p : Fin r × Fin r) : ExpPair r :=
  Finsupp.single (.inl p.1) 1 + Finsupp.single (.inl p.2) 1

/-- The monomials of degree `2` with positive weight for the circle are the `z_i z_j`. -/
theorem exists_quadPair {a : ExpPair r} (h : a.degree = 2) (hpos : 0 < totalWeight a) :
    ∃ p : Fin r × Fin r, p.1 ≤ p.2 ∧ quadPair p = a := by
  obtain ⟨b, y, hb, rfl⟩ := exists_add_single (k := 1) h
  obtain ⟨c, x, hc, rfl⟩ := exists_add_single (k := 0) hb
  obtain rfl : c = 0 := (Finsupp.degree_eq_zero_iff c).1 hc
  rw [zero_add] at hpos ⊢
  rw [totalWeight_add] at hpos
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [totalWeight_single_inl, totalWeight_single_inr] at hpos <;> try omega
  rcases le_total i j with hij | hij
  · exact ⟨(i, j), hij, rfl⟩
  · exact ⟨(j, i), hij, add_comm _ _⟩

theorem sum_weight_quadPair (p : Fin r × Fin r) :
    ∑ j, (weight (quadPair p) j : ℚ) • (X j : MvPolynomial (Fin r) ℚ) = X p.1 + X p.2 := by
  simp [weight, quadPair, Finsupp.single_apply, add_smul, Finset.sum_add_distrib]

/-- The rank for quadratic forms is `r(r + 1)`. -/
theorem circleRank_two (r : ℕ) : circleRank 2 r = r * (r + 1) := by
  let F : (Fin r →₀ ℕ) → ExpPair r := Finsupp.mapDomain Sum.inl
  have hF : Function.Injective F := Finsupp.mapDomain_injective Sum.inl_injective
  have hs (i : Fin r) : F (Finsupp.single i 1) = Finsupp.single (.inl i) 1 :=
    Finsupp.mapDomain_single
  have h1 : {a : ExpPair r | a.degree = 2 ∧ 0 < totalWeight a} = F '' {a | a.degree = 2} := by
    ext a
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, -, rfl⟩ := exists_quadPair h1 h2
      refine ⟨Finsupp.single p.1 1 + Finsupp.single p.2 1, ?_, ?_⟩
      · change Finsupp.degree _ = 2
        rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      · exact Finsupp.mapDomain_add.trans (congrArg₂ (· + ·) (hs _) (hs _))
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, y, hb, rfl⟩ := exists_add_single (k := 1) ha
      obtain ⟨c, x, hc, rfl⟩ := exists_add_single (k := 0) hb
      obtain rfl : c = 0 := (Finsupp.degree_eq_zero_iff c).1 hc
      have h2 : F (0 + Finsupp.single x 1 + Finsupp.single y 1) =
          Finsupp.single (.inl x) 1 + Finsupp.single (.inl y) 1 := by
        rw [zero_add]
        exact Finsupp.mapDomain_add.trans (congrArg₂ (· + ·) (hs _) (hs _))
      rw [h2]
      refine ⟨?_, ?_⟩
      · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      · rw [totalWeight_add, totalWeight_single_inl, totalWeight_single_inl]
        norm_num
  have h2 : Fintype.card (CircleIndex r 2) = (r + 1).choose 2 := by
    rw [← Nat.card_eq_fintype_card]
    change {a : ExpPair r | a.degree = 2 ∧ 0 < totalWeight a}.ncard = _
    rw [h1, ncard_image_of_injective _ hF, ncard_degree_eq, Fintype.card_fin]
    rfl
  rw [circleRank, h2, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (r + 1),
    Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd]

/-! ### The product of the weights -/

section Products

open Finset

variable {ι : Type*} [Fintype ι]

theorem X_add_X_ne_zero (i j : Fin r) : (X i + X j : MvPolynomial (Fin r) ℚ) ≠ 0 := fun h => by
  have := congrArg (eval fun _ => (1 : ℚ)) h
  norm_num at this

theorem X_sub_X_ne_zero {i j : Fin r} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin r) ℚ) ≠ 0 :=
  sub_ne_zero.2 fun h' => h (X_injective h')

/-- The product `g = ∏_{i<j} (x_i + x_j)^{k+1} (x_i - x_j)`. -/
def halfProd (r k : ℕ) : MvPolynomial (Fin r) ℚ :=
  ∏ i, ∏ j ∈ Ioi i, ((X i + X j) ^ (k + 1) * (X i - X j))

theorem halfProd_ne_zero (r k : ℕ) : halfProd r k ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ hj =>
    mul_ne_zero (pow_ne_zero _ (X_add_X_ne_zero _ _)) (X_sub_X_ne_zero (mem_Ioi.1 hj).ne)

/-- The coefficient of `∏ x_i^{(k+2)(r-1)}` in `g²` is not zero: up to sign it is the sum of the
squares of the coefficients of `g`. -/
theorem coeff_halfProd_sq (r k : ℕ) :
    (halfProd r k ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ => (k + 2) * (r - 1)) ≠ 0 := by
  have h1 (i j : Fin r) : Reflects
      ((k + 2) • (Finsupp.single i 1 + Finsupp.single j 1))
      ((X i + X j) ^ (k + 1) * (X i - X j) : MvPolynomial (Fin r) ℚ)
      (-((X i + X j) ^ (k + 1) * (X i - X j))) := by
    have h := ((Reflects.X_add_X (R := ℚ) i j).pow (k + 1)).mul
      (Reflects.X_pow_sub_X_pow (R := ℚ) i j 1)
    rw [pow_one, pow_one, ← succ_nsmul, mul_neg] at h
    exact h
  have h2 := Reflects.prod univ fun i _ => Reflects.prod (Ioi i) fun j _ => h1 i j
  have he : ∑ i : Fin r, ∑ j ∈ Ioi i, (k + 2) • (Finsupp.single i 1 + Finsupp.single j 1) =
      Finsupp.equivFunOnFinite.symm fun _ => (k + 2) * (r - 1) := by
    ext t
    simp only [← smul_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.add_apply,
      Finsupp.single_apply, sum_add_distrib, sum_const, smul_eq_mul]
    change _ = (k + 2) * (r - 1)
    congr 1
    have h3 : ∑ i : Fin r, ∑ j ∈ Ioi i, (if j = t then 1 else 0) = #(Iio t) := by
      simp only [sum_ite_eq', Finset.mem_Ioi, sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp
    have h4 : ∑ i : Fin r, #(Ioi i) * (if i = t then 1 else 0) = #(Ioi t) := by simp
    rw [h3, h4, Fin.card_Ioi, Fin.card_Iio]
    omega
  rw [he] at h2
  have h3 : ∏ i : Fin r, ∏ j ∈ Ioi i, -((X i + X j) ^ (k + 1) * (X i - X j)) =
      (-1 : MvPolynomial (Fin r) ℚ) ^ (∑ i : Fin r, #(Ioi i)) * halfProd r k := by
    simp only [prod_neg, prod_mul_distrib, prod_pow_eq_pow_sum, halfProd]
  rw [h3] at h2
  have h4 := h2.coeff_mul_pos (halfProd_ne_zero r k)
  change 0 < (halfProd r k * _).coeff _ at h4
  intro h0
  rw [sq] at h0
  rcases neg_one_pow_eq_or (MvPolynomial (Fin r) ℚ) (∑ i : Fin r, #(Ioi i)) with h | h
  · rw [h, one_mul, h0] at h4
    exact h4.false
  · rw [h, neg_one_mul, mul_neg, coeff_neg, h0, neg_zero] at h4
    exact h4.false

theorem prod_le_eq (f : Fin r → Fin r → MvPolynomial (Fin r) ℚ) :
    ∏ p : {p : Fin r × Fin r // p.1 ≤ p.2}, f p.1.1 p.1.2 =
      (∏ i, f i i) * ∏ i, ∏ j ∈ Ioi i, f i j := by
  classical
  rw [← Finset.prod_subtype (univ.filter fun p : Fin r × Fin r => p.1 ≤ p.2) (by simp)
    fun p => f p.1 p.2, prod_filter, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  dsimp only
  rw [← prod_filter]
  have : univ.filter (fun j : Fin r => i ≤ j) = insert i (Finset.Ioi i) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [this, prod_insert (by simp)]

/-- The product of the weights of `m = 2k + 1` quadratic forms, with the factor of the Stiefel
manifold, is not in the ideal `(x₁ⁿ, …, xᵣⁿ)` for `n = (k + 2)r + k + 1`. -/
theorem quadratic_not_mem (r k : ℕ) :
    (∏ p : {p : Fin r × Fin r // p.1 ≤ p.2}, (X p.1.1 + X p.1.2)) ^ (2 * k + 1) *
      stiefelProd r ℚ ∉ powIdeal (Fin r) ℚ ((k + 2) * r + k + 1) := by
  refine left_not_mem_of_mul_not_mem (Q := ∏ i, ∏ j ∈ Ioi i, (X i - X j)) ?_
  have h : (∏ p : {p : Fin r × Fin r // p.1 ≤ p.2}, (X p.1.1 + X p.1.2)) ^ (2 * k + 1) *
      stiefelProd r ℚ * ∏ i, ∏ j ∈ Ioi i, (X i - X j) =
      monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin r => 2 * k + 2)
        ((2 : ℚ) ^ (r * (2 * k + 1))) * halfProd r k ^ 2 := by
    have h1 : monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin r => 2 * k + 2)
        ((2 : ℚ) ^ (r * (2 * k + 1))) =
        (∏ i : Fin r, (X i + X i)) ^ (2 * k + 1) * ∏ i, (X i : MvPolynomial (Fin r) ℚ) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      change _ * ∏ i, X i ^ (2 * k + 2) = _
      simp only [← two_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        Finset.prod_pow, mul_pow, ← pow_mul, map_pow]
      rw [show (C 2 : MvPolynomial (Fin r) ℚ) = 2 from map_ofNat C 2]
      ring
    have h2 : ∏ i : Fin r, ∏ j ∈ Ioi i, (X i ^ 2 - X j ^ 2 : MvPolynomial (Fin r) ℚ) =
        (∏ i, ∏ j ∈ Ioi i, (X i + X j)) * ∏ i, ∏ j ∈ Ioi i, (X i - X j) := by
      simp only [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
    have h3 : halfProd r k = (∏ i, ∏ j ∈ Ioi i, (X i + X j)) ^ (k + 1) *
        ∏ i, ∏ j ∈ Ioi i, (X i - X j) := by
      simp only [halfProd, prod_mul_distrib, Finset.prod_pow]
    rw [prod_le_eq (fun i j => X i + X j), stiefelProd, h1, h2, h3]
    ring
  rw [h, not_mem_powIdeal_iff]
  refine ⟨(Finsupp.equivFunOnFinite.symm fun _ : Fin r => 2 * k + 2) +
    Finsupp.equivFunOnFinite.symm fun _ => (k + 2) * (r - 1), fun j => ?_, ?_⟩
  · change 2 * k + 2 + (k + 2) * (r - 1) < _
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := j.isLt; omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · rw [coeff_monomial_mul]
    exact mul_ne_zero (by positivity) (coeff_halfProd_sq r k)

end Products

/-! ### The upper bound -/

/-- **Theorem C, upper bound for odd `m`, isometries.** Let `m` be odd and
`n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. Then any continuous fields `q₁, …, qₘ` of quadratic forms over the
oriented `2r`-dimensional subspaces of `ℝⁿ` have a common symmetric restriction for the circle of
`ℂʳ`, for each orientation of `ℂʳ`. -/
theorem theorem_C_fields {n m : ℕ} (hm : Odd m) (hn : (m + 3) * r + m + 1 ≤ 2 * n)
    (o : Orientation ℝ (CSpace r) (Fin (2 * r)))
    (q : Fin m → FormField (EuclideanSpace ℝ (Fin n)) (2 * r) 2) :
    FormField.HasCommonRestriction (circleGroup r) (finrank_cspace r) o q := by
  obtain ⟨k, rfl⟩ := hm
  have hn' : (k + 2) * r + k + 1 ≤ n := by nlinarith
  refine exists_circle_restriction
    (fun l : Fin (2 * k + 1) × {p : Fin r × Fin r // p.1 ≤ p.2} => l.1)
    (fun l => quadPair l.2.1) (fun i a ha hpos => ?_) ?_ o q
  · obtain ⟨p, hp, rfl⟩ := exists_quadPair ha hpos
    exact ⟨(i, ⟨p, hp⟩), rfl, rfl⟩
  · have h := not_mem_powIdeal_mono hn' (quadratic_not_mem r k)
    convert h using 2
    rw [Fintype.prod_prod_type]
    simp only [sum_weight_quadPair]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Theorem C, upper bound for odd `m`.** Let `m` be odd and `n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. Then
for any continuous fields `q₁, …, qₘ` of quadratic forms over the oriented `2r`-dimensional
subspaces of `ℝⁿ` there are a subspace `V` and an orthogonal complex structure `J` on `V` with
`q_{i,V}(Jy) = q_{i,V}(y)` for all `i` and all `y ∈ V`. -/
theorem theorem_C_upper {n m : ℕ} (hm : Odd m) (hn : (m + 3) * r + m + 1 ≤ 2 * n)
    (q : Fin m → FormField (EuclideanSpace ℝ (Fin n)) (2 * r) 2) :
    ∃ (V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) (2 * r)) (J : V.space →L[ℝ] V.space),
      IsOrthogonalComplexStructure J ∧ ∀ i y, (q i).form V (J y) = (q i).form V y := by
  obtain ⟨V, J, hJ, h⟩ := (theorem_C_fields hm hn
    (finBasisOfFinrankEq ℝ (CSpace r) (finrank_cspace r)).orientation q).exists_complexStructure
  refine ⟨V, J, hJ, fun i => ?_⟩
  exact (quadratic_invariant_iff hJ _).1 (h i)

/-- For quadratic forms on `ℝⁿ`, common symmetric restrictions for the circle of `ℂʳ` are the same
as subspaces `V` of dimension `2r` with an orthogonal complex structure `J` such that
`qᵢ(Jy) = qᵢ(y)` for `y ∈ V`. -/
theorem hasCommonRestriction_quadratic_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {q : Fin m → Form E 2} :
    HasCommonRestriction (circleGroup r) q ↔ ∃ (V : Submodule ℝ E) (J : V →L[ℝ] V),
      finrank ℝ V = 2 * r ∧ IsOrthogonalComplexStructure J ∧
        ∀ i, ∀ y : V, q i (J y) = q i y := by
  rw [hasCommonRestriction_circle_iff]
  refine exists_congr fun V => exists_congr fun J => and_congr_right fun _ =>
    and_congr_right fun hJ => forall_congr' fun i => ?_
  exact quadratic_invariant_iff hJ ((q i).comp V.subtypeL)

theorem alwaysRestricts_circle_quadratic {n m : ℕ} (hm : Odd m)
    (hn : (m + 3) * r + m + 1 ≤ 2 * n) :
    AlwaysRestricts (circleGroup r) (fun _ : Fin m => 2) n := by
  intro q
  obtain ⟨X, hX⟩ := theorem_C_fields hm hn
    (finBasisOfFinrankEq ℝ (CSpace r) (finrank_cspace r)).orientation
    fun i => FormField.ofForm (q i) (2 * r)
  exact ⟨X, hX⟩

/-! ### The lower bound -/

/-- **Theorem C, lower bound.** Let `m, r ≥ 1` and `n < ⌈((m + 3)r + m + 1) / 2⌉`. Then the
`m`-tuples of quadratic forms `q₁, …, qₘ` on `ℝⁿ` without a subspace `V` of dimension `2r` and an
orthogonal complex structure `J` on `V` with `qᵢ(Jy) = qᵢ(y)` for all `i` and `y ∈ V` form an open
dense set. -/
theorem theorem_C_lower {n m : ℕ} (hr : 0 < r) (hn : 2 * n < (m + 3) * r + m + 1) :
    IsOpen {q : Fin m → Form (EuclideanSpace ℝ (Fin n)) 2 |
        ¬∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 2 * r ∧
          IsOrthogonalComplexStructure J ∧ ∀ i, ∀ y : V, q i (J y) = q i y} ∧
      Dense {q : Fin m → Form (EuclideanSpace ℝ (Fin n)) 2 |
        ¬∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 2 * r ∧
          IsOrthogonalComplexStructure J ∧ ∀ i, ∀ y : V, q i (J y) = q i y} := by
  have h := isOpen_dense_no_circle (r := r) (n := n) (d := fun _ : Fin m => 2) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, circleRank_two, smul_eq_mul]
    nlinarith)
  simp only [← hasCommonRestriction_quadratic_iff]
  exact h

theorem not_alwaysRestricts_circle_quadratic {n m : ℕ} (hr : 0 < r)
    (hn : 2 * n < (m + 3) * r + m + 1) :
    ¬AlwaysRestricts (circleGroup r) (fun _ : Fin m => 2) n := fun h =>
  let ⟨q, hq⟩ := (theorem_C_lower (m := m) hr hn).2.nonempty
  hq (hasCommonRestriction_quadratic_iff.1 (h q))

/-- **Theorem C for odd `m`.** Any quadratic forms `q₁, …, qₘ` on `ℝⁿ` have a common subspace `V` of
dimension `2r` with an orthogonal complex structure `J` such that `qᵢ(Jy) = qᵢ(y)` for all `i` and
`y ∈ V` if and only if `n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. -/
theorem theorem_C {n m : ℕ} (hm : Odd m) (hr : 0 < r) :
    (∀ q : Fin m → Form (EuclideanSpace ℝ (Fin n)) 2,
      ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 2 * r ∧
        IsOrthogonalComplexStructure J ∧ ∀ i, ∀ y : V, q i (J y) = q i y) ↔
      ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ n := by
  have h1 : ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ n ↔ (m + 3) * r + m + 1 ≤ 2 * n := by
    rw [Nat.ceil_le, div_le_iff₀ two_pos]
    norm_cast
    rw [mul_comm n]
  rw [h1]
  refine ⟨fun h => not_lt.1 fun hn => not_alwaysRestricts_circle_quadratic (m := m) hr hn
    fun q => hasCommonRestriction_quadratic_iff.2 (h q), fun hn q => ?_⟩
  exact hasCommonRestriction_quadratic_iff.1 (alwaysRestricts_circle_quadratic hm hn q)

/-! ### The least dimension -/

/-- In high dimensions there are common symmetric restrictions for the circle. -/
theorem exists_alwaysRestricts_circle (r : ℕ) {m : ℕ} (d : Fin m → ℕ) :
    ∃ n, AlwaysRestricts (circleGroup r) d n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton (CSpace 0) := finrank_zero_iff.1 (finrank_cspace 0)
    exact ⟨0, fun P => ⟨⟨0, fun y => by rw [Subsingleton.elim y 0]; simp⟩, fun i g _ y => by
      rw [Subsingleton.elim (g y) y]⟩⟩
  · have : NeZero r := ⟨hr.ne'⟩
    refine ⟨2 * r + ∑ i, weightDegree (d i) r, fun P => ?_⟩
    obtain ⟨X, hX⟩ := theorem_A_upper (s := r) (d := d) le_rfl P
    exact ⟨X, fun i g hg => hX i g (circleGroup_le r hg)⟩

/-- **Theorem C, the bound from below for the least dimension.** For all `m, r ≥ 1`, the least `n`
such that any `m` quadratic forms on `ℝⁿ` have a common symmetric restriction for the circle of `ℂʳ`
is at least `⌈((m + 3)r + m + 1) / 2⌉`. -/
theorem le_threshold_circle_quadratic (m : ℕ) (hr : 0 < r) :
    ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ threshold (circleGroup r) (fun _ : Fin m => 2) := by
  obtain ⟨p, hp⟩ := exists_alwaysRestricts_circle r fun _ : Fin m => 2
  rw [Nat.ceil_le, div_le_iff₀ two_pos]
  norm_cast
  rw [mul_comm (threshold _ _)]
  refine not_lt.1 fun h => not_alwaysRestricts_circle_quadratic (m := m) hr h ?_
  exact (alwaysRestricts_iff hp).2 le_rfl

/-- **Theorem C, the least dimension for odd `m`.** It is `⌈((m + 3)r + m + 1) / 2⌉`. -/
theorem threshold_circle_quadratic {m : ℕ} (hm : Odd m) (hr : 0 < r) :
    threshold (circleGroup r) (fun _ : Fin m => 2) = ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ := by
  refine le_antisymm (threshold_le (alwaysRestricts_circle_quadratic hm ?_))
    (le_threshold_circle_quadratic m hr)
  have h := Nat.le_ceil ((((m + 3) * r + m + 1 : ℕ) : ℝ) / 2)
  rw [div_le_iff₀ two_pos] at h
  rw [mul_comm 2]
  exact_mod_cast h

end SymRestr
