module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
public import TopComb.Combinatorics.SunflowerFreeWords
public import TopComb.PolynomialMethod.DiagonalOnSubset

/-!
# Sets of words without a sunflower of `k` words

Let `β` be an alphabet with `D` letters. By a theorem of M. Bucić, F. He and H. Lee, a set of words
in `βⁿ` without a sunflower of `k ≥ 3` words has at most `(C_k D^{1 - 1/(k - 1)})ⁿ` elements, where
`C_k = (2 k)^{2/(k - 1)}`.

* `TopComb.card_le_of_wordSunflowerFree`: this theorem.

## Implementation notes

Let the letters be rational numbers. For a tuple `a` of `k` letters let `δ_i` be `1` if `a_i = a_0`
and `0` otherwise, and let `P_i` be the product of the numbers `(a_i - a_l) / (a_0 - a_l)` for
`0 < l < i`. The product `R` of the differences `δ_i - P_i`, `i > 0`, is nonzero if and only if the
letters are pairwise different, so that `∏ δ_i - R` is nonzero if and only if the letters are all
equal or pairwise different. The product of these numbers over all coordinates is diagonal on a
sunflower-free set. Moreover, `∏ δ_i - R` is a sum of `k - 1` terms, and the `i`-th term is a
polynomial of degree at most `k - 2` in `a_i`. In the expansion of the product over the coordinates
there is for each term an index `i > 0` such that the degree in the `i`-th word is at most `k - 2`
in at least `n / (k - 1)` coordinates.

## References

* M. Bucić, F. He, H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*, arXiv:2610.26686.
* E. Naslund, W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017) e15,
  arXiv:1606.09575.
-/

@[expose] public section

open Finset Module

namespace TopComb

/-! ### A function of the letters in one coordinate -/

section Letters

variable {m : ℕ}

/-- The indicator of `a_i = a_0`, for `i > 0`. -/
private def equalsFirst (a : Fin (m + 1) → ℚ) (i : Fin m) : ℚ := if a i.succ = a 0 then 1 else 0

/-- The product of the numbers `(a_i - a_l) / (a_0 - a_l)` for `0 < l < i`. -/
private def lagrangeFirst (a : Fin (m + 1) → ℚ) (i : Fin m) : ℚ :=
  ∏ l with l < i, (a i.succ - a l.succ) / (a 0 - a l.succ)

/-- The product of the differences is nonzero if and only if the letters are pairwise different. -/
private theorem prod_sub_ne_zero_iff (a : Fin (m + 1) → ℚ) :
    ∏ i, (equalsFirst a i - lagrangeFirst a i) ≠ 0 ↔ Function.Injective a := by
  rw [prod_ne_zero_iff]
  constructor
  · intro h
    by_contra hinj
    -- the first index with a letter that occurs before
    have h1 : ∃ i : Fin (m + 1), ∃ l < i, a l = a i := by
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hinj
      rcases hne.lt_or_gt with hlt | hlt
      · exact ⟨j, i, hlt, hij⟩
      · exact ⟨i, j, hlt, hij.symm⟩
    obtain ⟨i, ⟨l, hl, hla⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (m + 1)))
      {i | ∃ l < i, a l = a i} h1
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le l).trans_lt hl).ne'
    refine h i (mem_univ i) ?_
    by_cases h0 : a i.succ = a 0
    · rw [equalsFirst, lagrangeFirst, ite_eq_left h0, h0, prod_eq_one, sub_self]
      intro l hl
      refine div_self (sub_ne_zero.2 fun h => ?_)
      exact hmin l.succ ⟨0, Fin.succ_pos l, h⟩ (Fin.succ_lt_succ_iff.2 (mem_filter.1 hl).2)
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (show l ≠ 0 from fun h => h0 (by rw [← hla, h]))
      rw [equalsFirst, lagrangeFirst, ite_eq_right h0, prod_eq_zero (i := l), sub_self]
      · exact mem_filter.2 ⟨mem_univ _, Fin.succ_lt_succ_iff.1 hl⟩
      · rw [hla, sub_self, zero_div]
  · intro h i _
    rw [equalsFirst, ite_eq_right (h.ne (Fin.succ_ne_zero i)), zero_sub, neg_ne_zero, lagrangeFirst,
      prod_ne_zero_iff]
    intro l hl
    exact div_ne_zero (sub_ne_zero.2 (h.ne fun h =>
      (mem_filter.1 hl).2.ne' (Fin.succ_injective _ h)))
        (sub_ne_zero.2 (h.ne (Fin.succ_ne_zero l).symm))

/-- The `i`-th term of the function `∏ δ_i - ∏ (δ_i - P_i)`. -/
private def letterTerm (a : Fin (m + 1) → ℚ) (i : Fin m) : ℚ :=
  lagrangeFirst a i * (∏ j with j < i, (equalsFirst a j - lagrangeFirst a j)) *
    ∏ j with i < j, equalsFirst a j

/-- The sum of the terms is nonzero if and only if the letters are all equal or pairwise
different. -/
private theorem sum_letterTerm_ne_zero_iff (hm : 1 ≤ m) (a : Fin (m + 1) → ℚ) :
    ∑ i, letterTerm a i ≠ 0 ↔ (∀ i j, a i = a j) ∨ Function.Injective a := by
  have h1 : ∑ i, letterTerm a i =
      ∏ i, equalsFirst a i - ∏ i, (equalsFirst a i - lagrangeFirst a i) := by
    rw [prod_sub_ordered]
    simp [letterTerm]
  have h2 : ∏ i, equalsFirst a i ≠ 0 ↔ ∀ i j, a i = a j := by
    rw [prod_ne_zero_iff]
    constructor
    · intro h
      have h3 : ∀ i, a i = a 0 := by
        intro i
        refine Fin.cases rfl (fun i => ?_) i
        by_contra hne
        exact h i (mem_univ i) (ite_eq_right hne)
      exact fun i j => (h3 i).trans (h3 j).symm
    · intro h i _
      rw [equalsFirst, ite_eq_left (h _ _)]
      exact one_ne_zero
  have h3 : (∀ i j, a i = a j) → ¬ Function.Injective a := fun h h' =>
    Fin.succ_ne_zero (⟨0, hm⟩ : Fin m) (h' (h _ _))
  rw [h1, ← h2, ← prod_sub_ne_zero_iff]
  rw [← h2, ← prod_sub_ne_zero_iff] at h3
  by_cases h4 : ∏ i, equalsFirst a i = 0
  · simp [h4]
  · simp [not_not.1 (h3 h4), h4]

/-- The `i`-th term is a polynomial of degree less than `m` in the letter `a_i`. -/
private theorem exists_letterTerm_update (a : Fin (m + 1) → ℚ) (i : Fin m) :
    ∃ p : Polynomial ℚ, p.degree < m ∧
      ∀ b, letterTerm (Function.update a i.succ b) i = p.eval b := by
  classical
  have h0 : ∀ b, Function.update a i.succ b 0 = a 0 := fun b =>
    Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
  have h1 : ∀ b, ∀ l ≠ i, Function.update a i.succ b l.succ = a l.succ := fun b l hl =>
    Function.update_of_ne (fun h => hl (Fin.succ_injective _ h)) _ _
  let c : ℚ := (∏ j with j < i, (equalsFirst a j - lagrangeFirst a j)) *
    ∏ j with i < j, equalsFirst a j
  refine ⟨c • ∏ l with l < i,
    ((a 0 - a l.succ)⁻¹ • (Polynomial.X - Polynomial.C (a l.succ))), ?_, fun b => ?_⟩
  · refine (Polynomial.degree_smul_le _ _).trans_lt ((Polynomial.degree_prod_le _ _).trans_lt ?_)
    refine (sum_le_sum fun l _ => (Polynomial.degree_smul_le _ _).trans
      (Polynomial.degree_X_sub_C_le _)).trans_lt ?_
    rw [sum_const, nsmul_one, filter_gt_eq_Iio, Fin.card_Iio]
    exact_mod_cast i.2
  · have h2 : ∀ j, j ≠ i → equalsFirst (Function.update a i.succ b) j = equalsFirst a j :=
      fun j hj => by rw [equalsFirst, equalsFirst, h0, h1 b j hj]
    have h3 : ∀ j < i, lagrangeFirst (Function.update a i.succ b) j = lagrangeFirst a j := by
      intro j hj
      rw [lagrangeFirst, lagrangeFirst]
      refine prod_congr rfl fun l hl => ?_
      rw [h0, h1 b j hj.ne, h1 b l ((mem_filter.1 hl).2.trans hj).ne]
    have h4 : lagrangeFirst (Function.update a i.succ b) i =
        ∏ l with l < i, ((a 0 - a l.succ)⁻¹ * (b - a l.succ)) := by
      rw [lagrangeFirst]
      refine prod_congr rfl fun l hl => ?_
      rw [h0, h1 b l (mem_filter.1 hl).2.ne, Function.update_self, div_eq_inv_mul]
    have h5 : ∏ j with j < i, (equalsFirst (Function.update a i.succ b) j -
        lagrangeFirst (Function.update a i.succ b) j) =
          ∏ j with j < i, (equalsFirst a j - lagrangeFirst a j) :=
      prod_congr rfl fun j hj => by
        rw [h2 j (mem_filter.1 hj).2.ne, h3 j (mem_filter.1 hj).2]
    have h6 : ∏ j with i < j, equalsFirst (Function.update a i.succ b) j =
        ∏ j with i < j, equalsFirst a j :=
      prod_congr rfl fun j hj => h2 j (mem_filter.1 hj).2.ne'
    rw [letterTerm, h4, h5, h6, mul_assoc, mul_comm]
    simp [c, Polynomial.eval_prod]

end Letters

/-! ### Monomials with many small exponents -/

section Monomials

variable {ι β : Type*} [Fintype ι] {m D : ℕ}

/-- The exponents of the monomials for which at least a proportion of `1 / m` of the variables have
exponents less than `m`. -/
private def smallExponents (ι : Type*) [Fintype ι] [DecidableEq ι] (m D : ℕ) :
    Finset (ι → Fin D) :=
  {d | Fintype.card ι ≤ #{r | (d r : ℕ) < m} * m}

/-- The space spanned by these monomials. -/
private def smallExponentSpace [DecidableEq ι] (e : β → ℚ) (m D : ℕ) :
    Submodule ℚ ((ι → β) → ℚ) :=
  Submodule.span ℚ ((fun (d : ι → Fin D) (x : ι → β) => ∏ r, e (x r) ^ (d r : ℕ)) ''
    (smallExponents ι m D : Set (ι → Fin D)))

/-- A product of functions of the coordinates lies in the space if sufficiently many of the factors
are polynomials of degree less than `m`. -/
private theorem prod_mem_smallExponentSpace [DecidableEq ι] {e : β → ℚ} {S : Finset ι}
    (hS : Fintype.card ι ≤ #S * m) (f : ι → β → ℚ) (p : ι → Polynomial ℚ)
    (hp : ∀ r, (p r).degree < D) (hpS : ∀ r ∈ S, (p r).degree < m)
    (hf : ∀ r b, f r b = (p r).eval (e b)) :
    (fun x : ι → β => ∏ r, f r (x r)) ∈ smallExponentSpace e m D := by
  have h1 : (fun x : ι → β => ∏ r, f r (x r)) = ∑ d : ι → Fin D,
      (∏ r, (p r).coeff (d r)) • fun x : ι → β => ∏ r, e (x r) ^ (d r : ℕ) := by
    ext x
    have h2 : ∀ r, f r (x r) = ∑ d : Fin D, (p r).coeff d * e (x r) ^ (d : ℕ) := by
      intro r
      rw [hf]
      rcases eq_or_ne (p r) 0 with h0 | h0
      · simp [h0]
      · rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 (hp r)),
          Finset.sum_range]
    rw [prod_congr rfl fun r _ => h2 r, prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply]
    exact sum_congr rfl fun d _ => by rw [prod_mul_distrib, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  refine Submodule.sum_mem _ fun d _ => ?_
  by_cases hd : d ∈ smallExponents ι m D
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd, rfl⟩)
  · obtain ⟨r, hr, hrd⟩ : ∃ r ∈ S, m ≤ (d r : ℕ) := by
      by_contra! hcon
      refine hd (mem_filter.2 ⟨mem_univ _, hS.trans (Nat.mul_le_mul_right _ (card_le_card ?_))⟩)
      exact fun r hr => mem_filter.2 ⟨mem_univ _, hcon r hr⟩
    rw [prod_eq_zero (mem_univ r) (Polynomial.coeff_eq_zero_of_degree_lt
      ((hpS r hr).trans_le (by exact_mod_cast hrd))), zero_smul]
    exact Submodule.zero_mem _

private theorem finrank_smallExponentSpace_le [DecidableEq ι] (e : β → ℚ) :
    finrank ℚ (smallExponentSpace (ι := ι) e m D) ≤ #(smallExponents ι m D) := by
  classical
  rw [smallExponentSpace, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- **The number of the monomials**, by a weighted count: a small exponent has the weight
`D / m²`. -/
private theorem card_smallExponents_le [DecidableEq ι] (hm : 1 ≤ m) (hD : m ^ 2 ≤ D) :
    (#(smallExponents ι m D) : ℝ) ≤
      ((4 * m ^ 2 : ℝ) ^ (1 / m : ℝ) * D ^ (1 - 1 / m : ℝ)) ^ Fintype.card ι := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD' : (m : ℝ) ^ 2 ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := (by positivity : (0 : ℝ) < m ^ 2).trans_le hD'
  have hmD : m ≤ D := (Nat.le_self_pow two_ne_zero m).trans hD
  set z : ℝ := D / m ^ 2 with hz
  have hz1 : 1 ≤ z := (one_le_div (by positivity)).2 hD'
  have hz0 : 0 < z := by linarith
  -- the total weight of all exponents
  have h1 : ∑ d : Fin D, (if (d : ℕ) < m then z else 1) = m * z + (D - m) := by
    have h2 : ∀ d : Fin D, (if (d : ℕ) < m then z else 1) =
        1 + if (d : ℕ) < m then z - 1 else 0 := fun d => by split_ifs <;> ring
    rw [sum_congr rfl fun d _ => h2 d, sum_add_distrib, ← sum_filter, sum_const, sum_const,
      card_univ, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hmD, nsmul_eq_mul,
      nsmul_eq_mul]
    ring
  have h2 : ∀ d ∈ smallExponents ι m D,
      (z ^ (1 / m : ℝ)) ^ Fintype.card ι ≤ ∏ r, (if (d r : ℕ) < m then z else 1) := by
    intro d hd
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← Real.rpow_natCast (z ^ (1 / m : ℝ)),
      ← Real.rpow_mul hz0.le, ← Real.rpow_natCast z]
    refine Real.rpow_le_rpow_of_exponent_le hz1 ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
    exact_mod_cast (mem_filter.1 hd).2
  have h3 : (#(smallExponents ι m D) : ℝ) * (z ^ (1 / m : ℝ)) ^ Fintype.card ι ≤
      (m * z + (D - m)) ^ Fintype.card ι := by
    calc _ = ∑ d ∈ smallExponents ι m D, (z ^ (1 / m : ℝ)) ^ Fintype.card ι := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ smallExponents ι m D, ∏ r, (if (d r : ℕ) < m then z else 1) := sum_le_sum h2
      _ ≤ ∑ d : ι → Fin D, ∏ r, (if (d r : ℕ) < m then z else 1) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ =>
            prod_nonneg fun r _ => by split_ifs <;> linarith
      _ = (m * z + (D - m)) ^ Fintype.card ι := by
          rw [← h1, ← card_univ, ← prod_const, prod_univ_sum, Fintype.piFinset_univ]
  have h4 : (m * z + (D - m) : ℝ) ≤ 4 ^ (1 / m : ℝ) * D := by
    have h5 : (1 + 1 / m : ℝ) ≤ 4 ^ (1 / m : ℝ) := by
      calc (1 + 1 / m : ℝ) ≤ Real.exp (1 / m) := by linarith [Real.add_one_le_exp (1 / m : ℝ)]
        _ = Real.exp 1 ^ (1 / m : ℝ) := by rw [← Real.exp_mul, one_mul]
        _ ≤ 4 ^ (1 / m : ℝ) := Real.rpow_le_rpow (Real.exp_pos 1).le
            (by linarith [Real.exp_one_lt_d9]) (by positivity)
    have h6 : (m * z : ℝ) = 1 / m * D := by
      rw [hz]
      field_simp
    nlinarith
  have h7 : (4 : ℝ) ^ (1 / m : ℝ) * D =
      ((4 * m ^ 2 : ℝ) ^ (1 / m : ℝ) * D ^ (1 - 1 / m : ℝ)) * z ^ (1 / m : ℝ) := by
    rw [mul_right_comm, ← Real.mul_rpow (by positivity) hz0.le,
      show (4 * m ^ 2 : ℝ) * z = 4 * D by rw [hz]; field_simp,
      Real.mul_rpow (by norm_num) hD0.le, mul_assoc, ← Real.rpow_add hD0, add_sub_cancel,
      Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (z ^ (1 / m : ℝ)) ^ Fintype.card ι)
  rw [← mul_pow, ← h7]
  refine h3.trans (pow_le_pow_left₀ ?_ h4 _)
  have : (m : ℝ) ≤ D := by exact_mod_cast hmD
  nlinarith

end Monomials

/-! ### The theorem -/

section Main

variable {ι β : Type*} [Fintype ι] [Fintype β] {k : ℕ}

/-- The size of a sunflower-free set is at most the number of monomials with sufficiently many small
exponents. -/
private theorem card_le_card_smallExponents [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    (hmD : m ≤ Fintype.card β) {A : Finset (ι → β)} (hA : WordSunflowerFree (m + 1) A) :
    #A ≤ #(smallExponents ι m (Fintype.card β)) := by
  classical
  set D := Fintype.card β
  -- the letters as rational numbers
  let e : β → ℚ := fun b => ((Fintype.equivFin β b : ℕ) : ℚ)
  have he : Function.Injective e := fun b b' h =>
    (Fintype.equivFin β).injective (Fin.ext (Nat.cast_injective (R := ℚ) h))
  let g (σ : ι → Fin m) (x : Fin (m + 1) → ι → β) : ℚ :=
    ∏ r, letterTerm (fun i => e (x i r)) (σ r)
  have hsum : ∀ x, ∑ σ : ι → Fin m, g σ x = ∏ r, ∑ i, letterTerm (fun i => e (x i r)) i := by
    intro x
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have : FiniteDimensional ℚ (smallExponentSpace (ι := ι) e m D) :=
    .span_of_finite ℚ ((finite_toSet _).image _)
  refine (PolynomialMethod.card_le_finrank_of_diagonal (smallExponentSpace e m D) 0 univ g
    (fun σ _ => ?_) fun x hx => ?_).trans (finrank_smallExponentSpace_le e)
  · -- an index that occurs in many coordinates
    obtain ⟨i, hi⟩ : ∃ i, Fintype.card ι ≤ #{r | σ r = i} * m := by
      by_contra! hcon
      have h1 : Fintype.card ι = ∑ i, #{r | σ r = i} := card_eq_sum_card_fiberwise (by simp)
      have h2 : ∑ i : Fin m, #{r | σ r = i} * m < ∑ _i : Fin m, Fintype.card ι :=
        sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, mem_univ _⟩ fun i _ => hcon i
      rw [← sum_mul, ← h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at h2
      exact lt_irrefl _ h2
    refine ⟨i.succ, Fin.succ_ne_zero i, fun x => ?_⟩
    -- every factor is a polynomial in the letter of the `i`-th word
    have hp : ∀ r, ∃ p : Polynomial ℚ, p.degree < D ∧ (σ r = i → p.degree < m) ∧
        ∀ b, letterTerm (Function.update (fun j => e (x j r)) i.succ (e b)) (σ r) =
          p.eval (e b) := by
      intro r
      by_cases hr : σ r = i
      · obtain ⟨p, hp, hpe⟩ := exists_letterTerm_update (fun j => e (x j r)) i
        exact ⟨p, hp.trans_le (by exact_mod_cast hmD), fun _ => hp, fun b => hr ▸ hpe (e b)⟩
      · refine ⟨Lagrange.interpolate univ e fun b =>
          letterTerm (Function.update (fun j => e (x j r)) i.succ (e b)) (σ r), ?_,
          fun h => absurd h hr, fun b => ?_⟩
        · exact Lagrange.degree_interpolate_lt _ he.injOn
        · rw [Lagrange.eval_interpolate_at_node _ he.injOn (mem_univ b)]
    choose p hpD hpm hpe using hp
    have h1 := prod_mem_smallExponentSpace hi
      (fun r b => letterTerm (Function.update (fun j => e (x j r)) i.succ (e b)) (σ r)) p hpD
      (fun r hr => hpm r (mem_filter.1 hr).2) hpe
    convert h1 using 1
    ext y
    refine prod_congr rfl fun r _ => ?_
    congr 1
    ext j
    by_cases hj : j = i.succ
    · subst hj; simp
    · simp [hj]
  · -- the product is diagonal on `A`
    rw [hsum, prod_ne_zero_iff]
    simp only [mem_univ, true_imp_iff, sum_letterTerm_ne_zero_iff hm]
    constructor
    · intro h
      have h1 : ¬ Function.Injective x := fun hinj => by
        obtain ⟨r, hr, hr'⟩ := hA x hinj hx
        rcases h r with h2 | h2
        · exact hr fun i i' => he (h2 i i')
        · exact hr' fun i i' hii => h2 (congrArg e hii)
      obtain ⟨i, i', hii, hne⟩ := Function.not_injective_iff.1 h1
      have h2 : ∀ r, ∀ j j', e (x j r) = e (x j' r) := fun r =>
        (h r).resolve_right fun hinj => hne (hinj (by simp only [hii]))
      exact fun j j' => funext fun r => he (h2 r j j')
    · exact fun h r => .inl fun j j' => by rw [h j j']

/-- **Theorem 2 of M. Bucić, F. He and H. Lee**, *Proof of the Erdős–Szemerédi sunflower
conjecture*, arXiv:2610.26686. Let `k ≥ 3`. A set of words of length `n` over an alphabet with `D`
letters that contains no sunflower of `k` words has at most `(C_k D^{1 - 1/(k - 1)})ⁿ` elements,
where `C_k = (2 k)^{2/(k - 1)}`. A sunflower consists of `k` different words such that in every
coordinate their letters are all equal or pairwise different. -/
theorem card_le_of_wordSunflowerFree (hk : 3 ≤ k) {A : Finset (ι → β)}
    (hA : WordSunflowerFree k A) :
    (#A : ℝ) ≤ ((2 * k : ℝ) ^ (2 / (k - 1) : ℝ) *
      (Fintype.card β : ℝ) ^ (1 - 1 / (k - 1) : ℝ)) ^ Fintype.card ι := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hC : (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 / (((m + 1 : ℕ) : ℝ) - 1)) =
      (4 * (m + 1) ^ 2 : ℝ) ^ (1 / m : ℝ) := by
    rw [show (4 * (m + 1) ^ 2 : ℝ) = (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 : ℝ) by
      rw [Real.rpow_two]; push_cast; ring, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hC, show (((m + 1 : ℕ) : ℝ) - 1) = m by push_cast; ring]
  set D := Fintype.card β with hD
  rcases le_or_gt (4 * (m + 1) ^ 2) D with h | h
  · refine (Nat.cast_le.2 (card_le_card_smallExponents (by omega) (by nlinarith) hA)).trans
      ((card_smallExponents_le (by omega) (by nlinarith)).trans ?_)
    gcongr
    linarith
  · have h1 : (#A : ℝ) ≤ (D : ℝ) ^ Fintype.card ι := by
      exact_mod_cast (card_le_univ A).trans_eq (by simp [hD])
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero]
      positivity
    have h0' : (0 : ℝ) < D := by exact_mod_cast h0
    calc (D : ℝ) = (D : ℝ) ^ (1 / m : ℝ) * (D : ℝ) ^ (1 - 1 / m : ℝ) := by
          rw [← Real.rpow_add h0', add_sub_cancel, Real.rpow_one]
      _ ≤ _ := by
          gcongr
          exact_mod_cast h.le

end Main

end TopComb
