module

public import TopComb.CompactLie.HarmonicWeights

/-!
# The largest fixed spaces of rotations on spherical harmonics

Let `m ≥ 1`. The largest dimension of the fixed space of a rotation `g ≠ 1` of `ℝ²ᵐ⁺¹` in the space
`H(2m + 1, l)` of the harmonic polynomials of degree `l` is

* `dim P(2m, l)`, the number of the monomials of degree `l` in `2m` variables, for even `l`;
* `∑ i ≤ l / 2, (2i + 1) dim H(2m - 1, l - 2i)` for odd `l`.

The first number belongs to the rotation with the eigenvalue `-1` of multiplicity `2m`, the second
to the half turns, with the eigenvalue `-1` of multiplicity `2`. This is the function `d(n, l)` of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, (5.21).

By the results of `TopComb.CompactLie.HarmonicWeights` the dimension of the fixed space is a number
of exponents `b ∈ ℕ²ᵐ` of degree `l` or `l - 1` with a condition on the weight. For even `l` the
exponents of weight `1` and degree `l - 1` are mapped injectively to exponents of degree `l` and
weight `≠ 1`. For odd `l` the exponents are counted by the differences `j` of the two entries of one
pair of coordinates: for given other entries `j` runs through an interval `[-q, q]`.

* `TopComb.Harmonic.maxFixedDim`: the closed formula;
* `TopComb.Harmonic.isGreatest_finrank_fixedHarmonics`: it is the largest dimension.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Harmonic

variable {m : ℕ}

/-! ### Counting integers in an interval -/

theorem card_even_Icc (q : ℕ) : #{j ∈ Icc (-q : ℤ) q | Even j} = 2 * (q / 2) + 1 := by
  have h : {j ∈ Icc (-q : ℤ) q | Even j} =
      (Icc (-(q / 2 : ℕ) : ℤ) (q / 2 : ℕ)).image fun i => 2 * i := by
    ext j
    simp only [mem_filter, mem_Icc, mem_image, even_iff_exists_two_mul]
    constructor
    · rintro ⟨h, i, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨by omega, i, rfl⟩
  rw [h, card_image_of_injective _ fun a b h => by simpa using h, Int.card_Icc]
  omega

theorem card_Icc_neg (q : ℕ) : #(Icc (-q : ℤ) q) = 2 * q + 1 := by
  rw [Int.card_Icc]
  omega

/-- If `z² ≠ 1`, then the number of the integers `j ∈ [-q, q]` with `a z^j = 1` is at most the
number of the even integers in this interval. -/
theorem card_zpow_le {z : ℂ} (hz : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (a : ℂ) (q : ℕ) :
    #{j ∈ Icc (-q : ℤ) q | a * z ^ j = 1} ≤ 2 * (q / 2) + 1 := by
  have hz1 : z ≠ 1 := fun h => hz2 (by rw [h, one_pow])
  have hle : #{j ∈ Icc (-q : ℤ) q | a * z ^ j = 1} ≤ #(Icc (0 : ℤ) (2 * q / 3 : ℕ)) := by
    refine card_le_card_of_injOn (fun j => (j + q) / 3) (fun j hj => ?_) fun i hi j hj hij => ?_
    · have h := mem_Icc.1 (mem_filter.1 hj).1
      simp only [coe_Icc, Set.mem_Icc]
      omega
    · have hi' := (mem_filter.1 hi).2
      have hj' := (mem_filter.1 hj).2
      have ha : a ≠ 0 := fun h => by simp [h] at hi'
      have h1 : z ^ i = z ^ j := mul_left_cancel₀ ha (hi'.trans hj'.symm)
      have key (n : ℤ) : z ^ (n + 1) ≠ z ^ n ∧ z ^ (n + 2) ≠ z ^ n := by
        have hn : z ^ n ≠ 0 := zpow_ne_zero _ hz
        constructor
        · rw [zpow_add₀ hz, zpow_one]
          exact fun h => hz1 (mul_left_cancel₀ hn (h.trans (mul_one _).symm))
        · rw [zpow_add₀ hz]
          exact fun h => hz2 (mul_left_cancel₀ hn (h.trans (mul_one _).symm))
      simp only at hij
      have h2 : i = j ∨ i = j + 1 ∨ i = j + 2 ∨ j = i + 1 ∨ j = i + 2 := by omega
      rcases h2 with h | h | h | h | h
      · exact h
      · exact absurd (h ▸ h1) (key j).1
      · exact absurd (h ▸ h1) (key j).2
      · exact absurd (h ▸ h1).symm (key i).1
      · exact absurd (h ▸ h1).symm (key i).2
  refine hle.trans ?_
  rw [Int.card_Icc]
  omega

/-! ### The exponents of one pair of coordinates -/

/-- The indices of the coordinates `y_i, z_i` with `i ≠ k`. -/
def otherPairs (k : Fin m) : Finset (Fin m × Bool) := {q | q.1 ≠ k}

/-- The exponents of degree at most `l` in the coordinates `y_i, z_i` with `i ≠ k`. -/
def otherExponents (k : Fin m) (l : ℕ) : Finset (Fin m × Bool →₀ ℕ) :=
  (range (l + 1)).biUnion fun s => (otherPairs k).finsuppAntidiag s

/-- The exponent with the entries `c` for `i ≠ k`, of degree `l` or `l - 1`, and with the difference
`j` of the entries at `y_k` and `z_k`. -/
def glueExponent (k : Fin m) (l : ℕ) (c : Fin m × Bool →₀ ℕ) (j : ℤ) : Fin m × Bool →₀ ℕ :=
  c + Finsupp.single (k, true) (((l - c.degree : ℕ) + j) / 2).toNat +
    Finsupp.single (k, false) (((l - c.degree : ℕ) - j) / 2).toNat

theorem mem_otherExponents {k : Fin m} {l : ℕ} {c : Fin m × Bool →₀ ℕ} :
    c ∈ otherExponents k l ↔ c.degree ≤ l ∧ ∀ b, c (k, b) = 0 := by
  have h : c.support ⊆ otherPairs k ↔ ∀ b, c (k, b) = 0 := by
    refine ⟨fun h b => by_contra fun hb => ?_, fun h q hq => ?_⟩
    · have := h (Finsupp.mem_support_iff.2 hb)
      simp [otherPairs] at this
    · refine mem_filter.2 ⟨mem_univ _, fun hk => ?_⟩
      obtain ⟨i, b⟩ := q
      obtain rfl : i = k := hk
      exact Finsupp.mem_support_iff.1 hq (h b)
  simp only [otherExponents, mem_biUnion, mem_finsuppAntidiag', mem_range]
  rw [← h]
  refine ⟨?_, fun h1 => ⟨c.degree, Nat.lt_succ_of_le h1.1, rfl, h1.2⟩⟩
  rintro ⟨s, hs, h1, h2⟩
  exact ⟨(show c.degree = s from h1).trans_le (Nat.le_of_lt_succ hs), h2⟩

/-- The entries of an exponent at the coordinates `y_i, z_i` with `i ≠ k`. -/
def eraseExponent (k : Fin m) (b : Fin m × Bool →₀ ℕ) : Fin m × Bool →₀ ℕ :=
  (b.erase (k, true)).erase (k, false)

theorem eraseExponent_add (k : Fin m) (b : Fin m × Bool →₀ ℕ) :
    eraseExponent k b + Finsupp.single (k, true) (b (k, true)) +
      Finsupp.single (k, false) (b (k, false)) = b := by
  ext ⟨i, a⟩
  by_cases h : i = k
  · subst h
    cases a <;> simp [eraseExponent]
  · have h1 (a' : Bool) : (i, a) ≠ (k, a') := fun h' => h (congrArg Prod.fst h')
    simp [eraseExponent, Finsupp.erase_ne (h1 _), h1 true, h1 false]

theorem eraseExponent_apply_self (k : Fin m) (b : Fin m × Bool →₀ ℕ) (a : Bool) :
    eraseExponent k b (k, a) = 0 := by
  cases a <;> simp [eraseExponent]

theorem eraseExponent_add_single {k : Fin m} {c : Fin m × Bool →₀ ℕ} (hc : ∀ a, c (k, a) = 0)
    (s t : ℕ) : eraseExponent k (c + Finsupp.single (k, true) s + Finsupp.single (k, false) t) =
      c := by
  ext ⟨i, a⟩
  by_cases h : i = k
  · subst h
    rw [eraseExponent_apply_self, hc]
  · have h1 (a' : Bool) : (i, a) ≠ (k, a') := fun h' => h (congrArg Prod.fst h')
    simp [eraseExponent, Finsupp.erase_ne (h1 _)]

/-- The exponents in `B(m, l)` with a given property `P`, counted by their entries at the
coordinates `y_i, z_i` with `i ≠ k` and by the differences of the entries at `y_k` and `z_k`. -/
theorem card_filter_exponents (k : Fin m) (l : ℕ) (P : (Fin m × Bool →₀ ℕ) → Prop)
    [DecidablePred P] : #{b ∈ exponents m l | P b} = ∑ c ∈ otherExponents k l,
      #{j ∈ Icc (-(l - c.degree : ℕ) : ℤ) (l - c.degree : ℕ) | P (glueExponent k l c j)} := by
  have hdeg (b : Fin m × Bool →₀ ℕ) :
      (eraseExponent k b).degree + b (k, true) + b (k, false) = b.degree := by
    conv_rhs => rw [← eraseExponent_add k b]
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
  have hmem {b : Fin m × Bool →₀ ℕ} (hb : b ∈ exponents m l) :
      eraseExponent k b ∈ otherExponents k l := by
    refine mem_otherExponents.2 ⟨?_, eraseExponent_apply_self k b⟩
    have h1 := hdeg b
    have h2 := mem_exponents.1 hb
    omega
  rw [card_eq_sum_card_fiberwise (f := eraseExponent k) (t := otherExponents k l)
    fun b hb => hmem (mem_filter.1 hb).1]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨hcl, hck⟩ := mem_otherExponents.1 hc
  have hglue {b : Fin m × Bool →₀ ℕ} (hb : b ∈ exponents m l) (hbc : eraseExponent k b = c) :
      glueExponent k l c ((b (k, true) : ℤ) - b (k, false)) = b := by
    have h1 := hdeg b
    have h2 := mem_exponents.1 hb
    rw [hbc] at h1
    conv_rhs => rw [← eraseExponent_add k b, hbc]
    rw [glueExponent]
    congr 3 <;> omega
  refine card_nbij' (fun b => (b (k, true) : ℤ) - b (k, false)) (glueExponent k l c)
    (fun b hb => ?_) (fun j hj => ?_) (fun b hb => ?_) fun j hj => ?_
  · obtain ⟨hb1, hbc⟩ := mem_filter.1 hb
    obtain ⟨hb1, hP⟩ := mem_filter.1 hb1
    refine mem_filter.2 ⟨mem_Icc.2 ?_, ?_⟩
    · have h1 := hdeg b
      have h2 := mem_exponents.1 hb1
      rw [hbc] at h1
      dsimp only
      omega
    · rwa [hglue hb1 hbc]
  · obtain ⟨hj1, hP⟩ := mem_filter.1 hj
    have hj2 := mem_Icc.1 hj1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_exponents.2 ?_, hP⟩, eraseExponent_add_single hck _ _⟩
    rw [glueExponent, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega
  · obtain ⟨hb1, hbc⟩ := mem_filter.1 hb
    exact hglue (mem_filter.1 hb1).1 hbc
  · have hj2 := mem_Icc.1 (mem_filter.1 hj).1
    simp only [glueExponent, Finsupp.add_apply, hck, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp)]
    push_cast
    omega

theorem weight_add_single (ζ : Fin m → ℂ) (q : Fin m × Bool) (n : ℕ) (b : Fin m × Bool →₀ ℕ) :
    weight ζ (b + Finsupp.single q n) = weight ζ b * eigenvalue ζ (some q) ^ n := by
  simp only [weight, Finsupp.add_apply, pow_add, prod_mul_distrib]
  congr 1
  rw [prod_eq_single q (fun p _ hp => by rw [Finsupp.single_eq_of_ne hp, pow_zero]) (by simp),
    Finsupp.single_eq_same]

theorem weight_glueExponent {ζ : Fin m → ℂ} {k : Fin m} (hζ : ζ k ≠ 0) {l : ℕ}
    {c : Fin m × Bool →₀ ℕ} {j : ℤ}
    (hj : j ∈ Icc (-(l - c.degree : ℕ) : ℤ) (l - c.degree : ℕ)) :
    weight ζ (glueExponent k l c j) = weight ζ c * ζ k ^ j := by
  have hj2 := mem_Icc.1 hj
  rw [glueExponent, weight_add_single, weight_add_single, mul_assoc]
  congr 1
  simp only [eigenvalue, ite_true, Bool.false_eq_true, ite_false]
  rw [← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add₀ hζ]
  congr 1
  omega

/-! ### Even degrees -/

/-- For every rotation with a rotation number `≠ 1`, the number of the exponents of degree `l` or
`l - 1` with weight `1` is at most the number of the exponents of degree `l`. -/
theorem card_weight_le_multichoose {ζ : Fin m → ℂ} (hζ : ζ ≠ 1) {l : ℕ}
    (hl : 0 < l) : #{b ∈ exponents m l | weight ζ b = 1} ≤ Nat.multichoose (2 * m) l := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hζ
  have h1 : #{b ∈ (univ : Finset (Fin m × Bool)).finsuppAntidiag (l - 1) | weight ζ b = 1} ≤
      #{b ∈ (univ : Finset (Fin m × Bool)).finsuppAntidiag l | ¬ weight ζ b = 1} := by
    refine card_le_card_of_injOn (fun b => b + Finsupp.single (k, true) 1) (fun b hb => ?_)
      fun a _ b _ h => add_right_cancel h
    obtain ⟨hb1, hw⟩ := mem_filter.1 hb
    refine mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] at hb1 ⊢
      refine ⟨?_, subset_univ _⟩
      rw [map_add, Finsupp.degree_single, hb1.1]
      omega
    · rw [weight_add_single, hw, one_mul, pow_one]
      exact hk
  have h2 : #{b ∈ exponents m l | weight ζ b = 1} ≤
      #{b ∈ (univ : Finset (Fin m × Bool)).finsuppAntidiag l | weight ζ b = 1} +
        #{b ∈ (univ : Finset (Fin m × Bool)).finsuppAntidiag (l - 1) | weight ζ b = 1} := by
    rw [exponents, filter_union]
    exact card_union_le _ _
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m × Bool)).finsuppAntidiag l)
    (fun b => weight ζ b = 1)
  rw [card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm] at h3
  omega

/-- For the half turn with all rotation numbers `-1` and even `l` there is equality. -/
theorem card_neg_one {l : ℕ} (hl : 0 < l) (he : Even l) :
    #{b ∈ exponents m l | ∏ q : Fin m × Bool, (-1 : ℤˣ) ^ b q = 1} =
      Nat.multichoose (2 * m) l := by
  have h : {b ∈ exponents m l | ∏ q : Fin m × Bool, (-1 : ℤˣ) ^ b q = 1} =
      univ.finsuppAntidiag l := by
    ext b
    rw [mem_filter, mem_exponents, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
      mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
    constructor
    · rintro ⟨h | h, h1⟩
      · exact ⟨h, subset_univ _⟩
      · rw [h, Odd.neg_one_pow (Nat.Even.sub_odd hl he odd_one)] at h1
        exact absurd h1 (by decide)
    · rintro ⟨h, -⟩
      exact ⟨Or.inl h, by rw [h, he.neg_one_pow]⟩
  rw [h, card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-! ### Odd degrees -/

/-- The number of the exponents in `B(m, l)` for which the difference of the entries at `y_k` and
`z_k` is even. -/
def halfTurnCount (k : Fin m) (l : ℕ) : ℕ :=
  ∑ c ∈ otherExponents k l, (2 * ((l - c.degree) / 2) + 1)

/-- If a rotation number `ζ_k` satisfies `ζ_k² ≠ 1`, then at most `halfTurnCount k l` exponents have
weight `1`. -/
theorem card_weight_le_of_sq_ne_one {ζ : Fin m → ℂ} {k : Fin m} (h0 : ζ k ≠ 0)
    (hk : ζ k ^ 2 ≠ 1) (l : ℕ) :
    #{b ∈ exponents m l | weight ζ b = 1} ≤ halfTurnCount k l := by
  rw [card_filter_exponents k]
  refine sum_le_sum fun c _ => ?_
  rw [filter_congr fun j hj => by rw [weight_glueExponent h0 hj]]
  exact card_zpow_le h0 hk _ _

theorem weight_sign_eq_one_iff (e : Fin m → ℤˣ) (b : Fin m × Bool →₀ ℕ) :
    weight (fun k => ((e k : ℤ) : ℂ)) b = 1 ↔ ∏ q, e q.1 ^ b q = 1 := by
  rw [weight_sign, Int.cast_eq_one, Units.val_eq_one]

theorem neg_one_zpow_eq_one_iff (j : ℤ) : (-1 : ℂ) ^ j = 1 ↔ Even j := by
  rcases Int.even_or_odd j with h | h
  · simp [h.neg_one_zpow, h]
  · rw [h.neg_one_zpow, ← Int.not_odd_iff_even]
    norm_num [h]

/-- The exponents with entries `c` for `i ≠ k` and weight `1`, for a half turn with `e_k = -1`. -/
theorem card_fibre_sign {e : Fin m → ℤˣ} {k : Fin m} (hk : e k = -1) {l : ℕ}
    (c : Fin m × Bool →₀ ℕ) :
    #{j ∈ Icc (-(l - c.degree : ℕ) : ℤ) (l - c.degree : ℕ) |
        ∏ q, e q.1 ^ glueExponent k l c j q = 1} =
      if ∏ q, e q.1 ^ c q = 1 then 2 * ((l - c.degree) / 2) + 1
      else 2 * (l - c.degree) - 2 * ((l - c.degree) / 2) := by
  have h1 : ∀ j ∈ Icc (-(l - c.degree : ℕ) : ℤ) (l - c.degree : ℕ),
      (∏ q, e q.1 ^ glueExponent k l c j q = 1 ↔
        weight (fun k => ((e k : ℤ) : ℂ)) c * (-1) ^ j = 1) := fun j hj => by
    rw [← weight_sign_eq_one_iff, weight_glueExponent (by simp [hk]) hj, hk]
    simp
  rw [filter_congr h1]
  split_ifs with h
  · simp only [(weight_sign_eq_one_iff e c).2 h, one_mul, neg_one_zpow_eq_one_iff]
    exact card_even_Icc _
  · have h2 : weight (fun k => ((e k : ℤ) : ℂ)) c = -1 := by
      rw [weight_sign, Int.units_ne_iff_eq_neg.1 h]
      simp
    have h3 (j : ℤ) : weight (fun k => ((e k : ℤ) : ℂ)) c * (-1) ^ j = 1 ↔ ¬ Even j := by
      rw [h2, ← neg_one_zpow_eq_one_iff]
      rcases Int.even_or_odd j with h | h <;> norm_num [h.neg_one_zpow]
    simp only [h3]
    have h4 := card_filter_add_card_filter_not (s := Icc (-(l - c.degree : ℕ) : ℤ)
      (l - c.degree : ℕ)) (fun j => Even j)
    rw [card_even_Icc, card_Icc_neg] at h4
    omega

/-- For the half turn in the coordinates `y_k, z_k` alone there are `halfTurnCount k l` exponents
with weight `1`. -/
theorem card_single_half_turn (k : Fin m) (l : ℕ) :
    #{b ∈ exponents m l | ∏ q, (Function.update 1 k (-1) : Fin m → ℤˣ) q.1 ^ b q = 1} =
      halfTurnCount k l := by
  rw [card_filter_exponents k]
  refine sum_congr rfl fun c hc => ?_
  rw [card_fibre_sign (by simp), ite_eq_left]
  refine prod_eq_one fun q _ => ?_
  obtain ⟨i, a⟩ := q
  by_cases h : i = k
  · rw [h, (mem_otherExponents.1 hc).2, pow_zero]
  · simp [Function.update_of_ne h]

/-- For odd `l` and a half turn with `e_k = -1`, the number of the exponents with weight `1` is at
most `halfTurnCount k l`. -/
theorem card_sign_le {e : Fin m → ℤˣ} {k : Fin m} (hk : e k = -1) {l : ℕ} (hl : Odd l) :
    #{b ∈ exponents m l | ∏ q, e q.1 ^ b q = 1} ≤ halfTurnCount k l := by
  rw [card_filter_exponents k, halfTurnCount]
  simp only [card_fibre_sign hk]
  -- the exponents `c` with sign `-1` and even degree are at most as many as those of odd degree
  have hinj : #{c ∈ otherExponents k l | ¬ ∏ q, e q.1 ^ c q = 1 ∧ Even c.degree} ≤
      #{c ∈ otherExponents k l | ¬ ∏ q, e q.1 ^ c q = 1 ∧ ¬ Even c.degree} := by
    by_cases he : ∃ i, e i = 1
    · obtain ⟨i, hi⟩ := he
      have hik : i ≠ k := fun h => by rw [h, hk] at hi; exact absurd hi (by decide)
      refine card_le_card_of_injOn (fun c => c + Finsupp.single (i, true) 1) (fun c hc => ?_)
        fun a _ b _ h => add_right_cancel h
      obtain ⟨hc1, hw, hev⟩ := mem_filter.1 hc
      obtain ⟨hcl, hck⟩ := mem_otherExponents.1 hc1
      refine mem_filter.2 ⟨mem_otherExponents.2 ⟨?_, fun a => ?_⟩, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]
        have : c.degree ≠ l := fun h => (Nat.not_even_iff_odd.2 hl) (h ▸ hev)
        omega
      · rw [Finsupp.add_apply, hck, zero_add, Finsupp.single_eq_of_ne]
        exact fun h => hik (congrArg Prod.fst h).symm
      · rw [← weight_sign_eq_one_iff] at hw ⊢
        rw [weight_add_single, eigenvalue_sign, hi]
        simpa using hw
      · rw [map_add, Finsupp.degree_single, Nat.not_even_iff_odd]
        exact hev.add_one
    · have h1 : e = fun _ => -1 := funext fun i =>
        Int.units_ne_iff_eq_neg.1 fun h => he ⟨i, h⟩
      have h2 : {c ∈ otherExponents k l | ¬ ∏ q, e q.1 ^ c q = 1 ∧ Even c.degree} = ∅ :=
        filter_eq_empty_iff.2 fun c _ h => h.1 (by
          rw [h1, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, h.2.neg_one_pow])
      rw [h2, card_empty]
      exact Nat.zero_le _
  have hsum : ∑ c ∈ otherExponents k l, (if ∏ q, e q.1 ^ c q = 1 then
      2 * ((l - c.degree) / 2) + 1 else 2 * (l - c.degree) - 2 * ((l - c.degree) / 2)) +
        #{c ∈ otherExponents k l | ¬ ∏ q, e q.1 ^ c q = 1 ∧ ¬ Even c.degree} =
      ∑ c ∈ otherExponents k l, (2 * ((l - c.degree) / 2) + 1) +
        #{c ∈ otherExponents k l | ¬ ∏ q, e q.1 ^ c q = 1 ∧ Even c.degree} := by
    rw [card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have hcl := (mem_otherExponents.1 hc).1
    by_cases h1 : ∏ q, e q.1 ^ c q = 1
    · simp [h1]
    · rw [Nat.odd_iff] at hl
      rcases Nat.even_or_odd c.degree with h2 | h2
      · have h3 := Nat.even_iff.1 h2
        simp only [h1, h2, ite_false, not_false_eq_true, not_true, and_true, and_false, ite_true]
        omega
      · have h3 := Nat.odd_iff.1 h2
        have h4 := Nat.not_even_iff_odd.2 h2
        simp only [h1, h4, ite_false, not_false_eq_true, and_true, and_false, ite_true]
        omega
  omega

/-! ### The closed formula -/

theorem halfTurnCount_eq_sum (k : Fin m) (l : ℕ) : halfTurnCount k l =
    ∑ s ∈ range (l + 1), Nat.multichoose (2 * (m - 1)) s * (2 * ((l - s) / 2) + 1) := by
  have hcard : #(otherPairs k) = 2 * (m - 1) := by
    have h : otherPairs k = (univ.erase k) ×ˢ (univ : Finset Bool) := by
      ext ⟨i, a⟩
      simp [otherPairs]
    rw [h, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin,
      Fintype.card_bool, mul_comm]
  have hdeg {s : ℕ} {c : Fin m × Bool →₀ ℕ} (hc : c ∈ (otherPairs k).finsuppAntidiag s) :
      c.degree = s := (mem_finsuppAntidiag'.1 hc).1
  rw [halfTurnCount, otherExponents, sum_biUnion fun s _ t _ hst =>
    Finset.disjoint_left.2 fun c h1 h2 => hst ((hdeg h1).symm.trans (hdeg h2))]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun c hc => by rw [hdeg hc], sum_const, smul_eq_mul,
    card_finsuppAntidiag_nat_eq_multichoose, hcard]

theorem sum_range_two_mul (f : ℕ → ℕ) (r : ℕ) :
    ∑ i ∈ range (2 * r), f i = ∑ i ∈ range r, (f (2 * i) + f (2 * i + 1)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- For odd `l` the number of the exponents fixed by a half turn in one pair of coordinates is
`∑ i ≤ l / 2, (2i + 1) dim H(2m - 1, l - 2i)`. -/
theorem halfTurnCount_of_odd (k : Fin m) {l : ℕ} (hl : Odd l) : halfTurnCount k l =
    ∑ i ∈ range (l / 2 + 1), (2 * i + 1) * #(exponents (m - 1) (l - 2 * i)) := by
  obtain ⟨r, rfl⟩ := hl
  rw [halfTurnCount_eq_sum, ← sum_range_reflect, show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
    sum_range_two_mul, show (2 * r + 1) / 2 + 1 = r + 1 by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [card_exponents (m - 1) (by omega), show 2 * (r + 1) - 1 - 2 * i = 2 * r + 1 - 2 * i by omega,
    show 2 * (r + 1) - 1 - (2 * i + 1) = 2 * r + 1 - 2 * i - 1 by omega,
    show (2 * r + 1 - (2 * r + 1 - 2 * i)) / 2 = i by omega,
    show (2 * r + 1 - (2 * r + 1 - 2 * i - 1)) / 2 = i by omega]
  ring

/-- The largest dimension of the fixed space of a rotation `≠ 1` of `ℝ²ᵐ⁺¹` in the space
`H(2m+1, l)` of the harmonic polynomials of degree `l`: it is `dim P(2m, l)` for even `l` and
`∑ i ≤ l / 2, (2i + 1) dim H(2m - 1, l - 2i)` for odd `l`; see
`isGreatest_finrank_fixedHarmonics`. -/
def maxFixedDim (m l : ℕ) : ℕ :=
  if Even l then Nat.multichoose (2 * m) l
  else ∑ i ∈ range (l / 2 + 1), (2 * i + 1) * #(exponents (m - 1) (l - 2 * i))

open Matrix in
/-- **The fixed spaces of the rotations on spherical harmonics.** For `m ≥ 1` the largest dimension
of the fixed space of a rotation `g ≠ 1` in the space of the harmonic polynomials of degree `l` in
`2m + 1` variables is `maxFixedDim m l`. It is attained by the rotation with the eigenvalue `-1` of
multiplicity `2m` for even `l`, and of multiplicity `2` for odd `l`. -/
theorem isGreatest_finrank_fixedHarmonics {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι ≃ Option (Fin m × Bool)) (hm : 0 < m) (l : ℕ) :
    IsGreatest {d | ∃ g : specialOrthogonalGroup ι ℝ, g ≠ 1 ∧
      finrank ℝ (fixedHarmonics l g) = d} (maxFixedDim m l) := by
  constructor
  · rcases Nat.even_or_odd l with hl | hl
    · refine ⟨BlockTorus.signRot σ fun _ => -1, BlockTorus.signRot_ne_one fun h =>
        absurd (congrFun h ⟨0, hm⟩) (show ¬ (-1 : ℤˣ) = 1 by decide), ?_⟩
      rw [finrank_fixedHarmonics_signRot, maxFixedDim, ite_eq_left hl]
      rcases Nat.eq_zero_or_pos l with rfl | h0
      · refine le_antisymm ((card_filter_le _ _).trans_eq ((card_exponents_zero m).trans
          (Nat.multichoose_zero_right _).symm)) ?_
        rw [Nat.multichoose_zero_right]
        exact card_pos.2 ⟨0, mem_filter.2 ⟨mem_exponents.2 (Or.inl (map_zero _)), by simp⟩⟩
      · exact card_neg_one h0 hl
    · have k : Fin m := ⟨0, hm⟩
      refine ⟨BlockTorus.signRot σ (Function.update 1 k (-1)),
        BlockTorus.signRot_ne_one fun h => ?_, ?_⟩
      · have h1 := congrFun h k
        rw [Function.update_self] at h1
        exact absurd h1 (show ¬ (-1 : ℤˣ) = 1 by decide)
      · rw [finrank_fixedHarmonics_signRot, card_single_half_turn, halfTurnCount_of_odd k hl,
          maxFixedDim, ite_eq_right (Nat.not_even_iff_odd.2 hl)]
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨ζ, A, hA, hζ⟩ := exists_isDiagonalization σ g
    have hζ1 : ζ ≠ 1 := fun h => hg (Subtype.ext (IsDiagonalization.eq_one (h ▸ hA)))
    refine (finrank_fixedHarmonics_le hA l).trans ?_
    rcases Nat.even_or_odd l with hl | hl
    · rw [maxFixedDim, ite_eq_left hl]
      rcases Nat.eq_zero_or_pos l with rfl | h0
      · exact (card_filter_le _ _).trans_eq ((card_exponents_zero m).trans
          (Nat.multichoose_zero_right _).symm)
      · exact card_weight_le_multichoose hζ1 h0
    · rw [maxFixedDim, ite_eq_right (Nat.not_even_iff_odd.2 hl)]
      by_cases h : ∃ k, ζ k ^ 2 ≠ 1
      · obtain ⟨k, hk⟩ := h
        rw [← halfTurnCount_of_odd k hl]
        exact card_weight_le_of_sq_ne_one (hζ k) hk l
      · push Not at h
        have h1 (k : Fin m) : ∃ e : ℤˣ, ζ k = ((e : ℤ) : ℂ) := by
          rcases mul_self_eq_one_iff.1 ((sq (ζ k)).symm.trans (h k)) with h2 | h2
          exacts [⟨1, by simp [h2]⟩, ⟨-1, by simp [h2]⟩]
        choose e he using h1
        obtain rfl : ζ = fun k => ((e k : ℤ) : ℂ) := funext he
        obtain ⟨k, hk⟩ : ∃ k, e k ≠ 1 := by
          by_contra h2
          push Not at h2
          exact hζ1 (funext fun k => by simp [h2 k])
        simp only [weight_sign_eq_one_iff]
        rw [← halfTurnCount_of_odd k hl]
        exact card_sign_le (Int.units_ne_iff_eq_neg.1 hk) hl

end TopComb.Harmonic
