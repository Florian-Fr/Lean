module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TopComb.Pseudolines.ManyArrangements
public import TopComb.RealAlg.SignPatterns

/-!
# Most arrangements of pseudolines are not stretchable

Let the lines `y = a i x + b i` have decreasing slopes. For `i < j < k` the order of the crossings
of the line `i` with the lines `j` and `k` is given by the sign of the polynomial
`(b k - b i) (a i - a j) - (b j - b i) (a i - a k)` in the `2 n` coefficients. By the bound for the
number of sign patterns there are at most `n ^ (18 n)` isomorphism classes of arrangements of `n`
lines, simple or not. There are at least `2 ^ (n ^ 2 / 81)` classes of simple arrangements of
pseudolines. So the proportion of the stretchable classes tends to `0`.

## Main definitions

* `Pseudolines.stretchableClasses n`: the isomorphism classes of arrangements of `n` lines.

## Main results

* `Pseudolines.ncard_stretchableClasses_le`: **at most `n ^ (18 n)` classes of arrangements of
  lines**.
* `Pseudolines.tendsto_stretchable_simple`, `Pseudolines.tendsto_stretchable`: **the proportion of
  the stretchable classes**, among the simple arrangements and among all arrangements.
* `Pseudolines.exists_isSimple_not_isStretchable`: simple arrangements that are not stretchable.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function MvPolynomial Filter

namespace TopComb.Pseudolines

variable {n : ℕ} {ι : Type*} {i j k : ι}

/-- **The isomorphism classes of the stretchable arrangements** of `n` pseudolines, that is, of the
arrangements of `n` lines. -/
def stretchableClasses (n : ℕ) : Set (Fin n → Fin n → Fin n → Prop) :=
  {R | ∃ f : Fin n → ℝ → ℝ, IsPseudolineArrangement f ∧ IsStretchable f ∧ crossingOrder f = R}

theorem stretchableClasses_eq (n : ℕ) : stretchableClasses n =
    {R | ∃ a b : Fin n → ℝ, StrictAnti a ∧ crossingOrder (line a b) = R} := by
  ext R
  constructor
  · rintro ⟨f, -, ⟨a, b, h, h1⟩, rfl⟩
    exact ⟨a, b, isPseudolineArrangement_line_iff.1 h, h1.symm⟩
  · rintro ⟨a, b, h, rfl⟩
    have h1 := (isPseudolineArrangement_line_iff (b := b)).2 h
    exact ⟨_, h1, ⟨a, b, h1, .refl _⟩, rfl⟩

theorem stretchableClasses_subset (n : ℕ) : stretchableClasses n ⊆ isomorphismClasses n :=
  fun _ ⟨f, hf, _, h⟩ => ⟨f, hf, h⟩

/-- The polynomial in the coefficients of three lines whose sign gives the order of the crossings on
the first line. The variables are `inl i` for the slope and `inr i` for the constant of line `i`. -/
def triplePolynomial (t : ι × ι × ι) : MvPolynomial (ι ⊕ ι) ℝ :=
  (X (.inr t.2.2) - X (.inr t.1)) * (X (.inl t.1) - X (.inl t.2.1)) -
    (X (.inr t.2.1) - X (.inr t.1)) * (X (.inl t.1) - X (.inl t.2.2))

theorem totalDegree_triplePolynomial_le (t : ι × ι × ι) :
    (triplePolynomial t).totalDegree ≤ 2 := by
  have h1 : ∀ u v : ι ⊕ ι, (X u - X v : MvPolynomial (ι ⊕ ι) ℝ).totalDegree ≤ 1 := fun u v =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have h2 : ∀ p q : MvPolynomial (ι ⊕ ι) ℝ, p.totalDegree ≤ 1 → q.totalDegree ≤ 1 →
      (p * q).totalDegree ≤ 2 := fun p q hp hq =>
    (totalDegree_mul _ _).trans (add_le_add hp hq)
  exact (totalDegree_sub _ _).trans (max_le (h2 _ _ (h1 _ _) (h1 _ _)) (h2 _ _ (h1 _ _) (h1 _ _)))

/-- The sign of a triple of lines is the sign of `triplePolynomial`. -/
theorem tripleSign_line {a b : ι → ℝ} (hij : a j < a i) (hik : a k < a i) :
    tripleSign (line a b) i j k =
      SignType.sign (eval (Sum.elim a b) (triplePolynomial (i, j, k))) := by
  have h1 : 0 < a i - a j := sub_pos.2 hij
  have h2 : 0 < a i - a k := sub_pos.2 hik
  have h3 : eval (Sum.elim a b) (triplePolynomial (i, j, k)) =
      ((a i - a j) * (a i - a k)) *
        ((b k - b i) / (a i - a k) - (b j - b i) / (a i - a j)) := by
    simp only [triplePolynomial, map_sub, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr]
    field_simp
  rw [tripleSign, crossing_line hij, crossing_line hik, h3, sign_mul, sign_pos (mul_pos h1 h2),
    one_mul]

/-- The number of classes of line arrangements is at most the number of sign patterns of the
polynomials of the triples. -/
theorem ncard_stretchableClasses_le_signPatterns (n : ℕ) : (stretchableClasses n).ncard ≤
    (RealAlg.signPatterns (triplePolynomial : Fin n × Fin n × Fin n → _)).ncard := by
  rw [stretchableClasses_eq]
  have h : ∀ R ∈ {R | ∃ a b : Fin n → ℝ, StrictAnti a ∧ crossingOrder (line a b) = R},
      ∃ p : (Fin n → ℝ) × (Fin n → ℝ), StrictAnti p.1 ∧ crossingOrder (line p.1 p.2) = R :=
    fun R ⟨a, b, h⟩ => ⟨(a, b), h⟩
  choose! p hp hp' using h
  refine ncard_le_ncard_of_injOn
    (fun R => fun t => SignType.sign (eval (Sum.elim (p R).1 (p R).2) (triplePolynomial t)))
    (fun R _ => ⟨_, rfl⟩) (fun R hR R' hR' h => ?_) (toFinite _)
  rw [← hp' R hR, ← hp' R' hR']
  refine (affinelyIsomorphic_iff_tripleSign (isPseudolineArrangement_line_iff.2 (hp R hR))
    (isPseudolineArrangement_line_iff.2 (hp R' hR'))).2 fun i j k hij hjk => ?_
  rw [tripleSign_line (hp R hR hij) (hp R hR (hij.trans hjk)),
    tripleSign_line (hp R' hR' hij) (hp R' hR' (hij.trans hjk))]
  exact congrFun h (i, j, k)

/-- **The number of arrangements of lines**: there are at most `n ^ (18 n)` isomorphism classes of
arrangements of `n` lines. -/
theorem ncard_stretchableClasses_le (n : ℕ) : (stretchableClasses n).ncard ≤ n ^ (18 * n) := by
  rcases lt_or_ge n 2 with hn | hn
  · -- at most one line: there are no crossings
    have h1 : (stretchableClasses n).ncard ≤ 1 := by
      refine ncard_le_one_iff_subsingleton.2 ?_
      rintro _ ⟨f, -, -, rfl⟩ _ ⟨g, -, -, rfl⟩
      funext i j k
      have h2 : ¬j ≠ i := by
        have := i.2
        have := j.2
        simp only [ne_eq, not_not, Fin.ext_iff]
        omega
      simp only [crossingOrder, h2, false_and]
    refine h1.trans ?_
    interval_cases n <;> simp
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := RealAlg.ncard_signPatterns_le one_le_two
    (triplePolynomial : Fin n × Fin n × Fin n → _) totalDegree_triplePolynomial_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_left n (Nat.mul_le_mul hn hn)])
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h1
  have h2 : 32 * Real.exp 1 * (2 : ℕ) * ((n * (n * n) : ℕ) : ℝ) / ((n + n : ℕ) : ℝ) =
      32 * Real.exp 1 * n ^ 2 := by
    push_cast
    field_simp
    ring
  have h3 : 32 * Real.exp 1 ≤ (n : ℝ) ^ 7 := by
    have h4 : (2 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := by gcongr
    linarith [Real.exp_one_lt_d9]
  have h5 : ((stretchableClasses n).ncard : ℝ) ≤ (n : ℝ) ^ (18 * n) := by
    calc ((stretchableClasses n).ncard : ℝ)
        ≤ (32 * Real.exp 1 * n ^ 2) ^ (n + n) := by
          rw [← h2]
          exact le_trans (by exact_mod_cast ncard_stretchableClasses_le_signPatterns n) h1
      _ ≤ ((n : ℝ) ^ 7 * n ^ 2) ^ (n + n) := by gcongr
      _ = (n : ℝ) ^ (18 * n) := by
          rw [← pow_add, ← pow_mul]
          congr 1
          ring
  exact_mod_cast h5

/-- The quotient of the two bounds tends to `0`. -/
private theorem tendsto_bound :
    Tendsto (fun n : ℕ => ((n ^ (18 * n) : ℕ) : ℝ) / (2 : ℝ) ^ ((n : ℝ) ^ 2 / 81)) atTop
      (nhds 0) := by
  -- the logarithm is small compared with `n`
  have h1 : ∀ᶠ n : ℕ in atTop, 18 * Real.logb 2 n ≤ n / 162 := by
    have h2 := (Real.isLittleO_log_id_atTop.bound
      (show 0 < Real.log 2 / (18 * 162) by positivity)).natCast_atTop
    filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h3 : Real.log n ≤ Real.log 2 / (18 * 162) * n := by
      simpa [abs_of_nonneg (Real.log_nonneg hn1')] using hn
    have h4 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ h4]
    linarith
  have h2 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-(1 / 162) : ℝ)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h2
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h3 : ((n ^ (18 * n) : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 n * (18 * n)) := by
    rw [Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) (by linarith)]
    push_cast
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [h3, ← Real.rpow_sub two_pos,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 162) : ℝ)) n, ← Real.rpow_mul zero_le_two]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  nlinarith [mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ n by linarith)]

private theorem tendsto_ratio {S T : ℕ → ℕ} (hS : ∀ n, S n ≤ n ^ (18 * n))
    (hT : ∀ n : ℕ, 5 ≤ n → (2 : ℝ) ^ ((n : ℝ) ^ 2 / 81) ≤ T n) :
    Tendsto (fun n : ℕ => (S n : ℝ) / T n) atTop (nhds 0) := by
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ tendsto_bound
  filter_upwards [eventually_ge_atTop 5] with n hn
  exact div_le_div₀ (by positivity) (by exact_mod_cast hS n) (by positivity) (hT n hn)

/-- **Most simple arrangements of pseudolines are not stretchable**: the proportion of the
stretchable ones among the isomorphism classes of simple arrangements of `n` pseudolines tends
to `0`. -/
theorem tendsto_stretchable_simple :
    Tendsto (fun n => ((simpleClasses n ∩ stretchableClasses n).ncard : ℝ) /
      (simpleClasses n).ncard) atTop (nhds 0) :=
  tendsto_ratio (S := fun n => (simpleClasses n ∩ stretchableClasses n).ncard)
    (T := fun n => (simpleClasses n).ncard)
    (fun n => (ncard_le_ncard inter_subset_right (toFinite _)).trans
    (ncard_stretchableClasses_le n)) fun _ => two_rpow_le_ncard_simpleClasses

/-- **Most arrangements of pseudolines are not stretchable**, for arrangements that need not be
simple. -/
theorem tendsto_stretchable :
    Tendsto (fun n => ((stretchableClasses n).ncard : ℝ) / (isomorphismClasses n).ncard) atTop
      (nhds 0) :=
  tendsto_ratio (S := fun n => (stretchableClasses n).ncard)
    (T := fun n => (isomorphismClasses n).ncard) ncard_stretchableClasses_le fun n hn =>
    (two_rpow_le_ncard_simpleClasses hn).trans
      (Nat.cast_le.2 (ncard_le_ncard (simpleClasses_subset n) (toFinite _)))

/-- **For every large `n` there are simple arrangements of `n` pseudolines that are not
stretchable.** -/
theorem exists_isSimple_not_isStretchable : ∀ᶠ n : ℕ in atTop, ∃ f : Fin n → ℝ → ℝ,
    IsPseudolineArrangement f ∧ IsSimple f ∧ ¬IsStretchable f := by
  filter_upwards [tendsto_stretchable_simple.eventually_lt_const one_pos,
    eventually_ge_atTop 5] with n hn hn5
  by_contra! h
  have h1 : simpleClasses n ∩ stretchableClasses n = simpleClasses n := by
    refine inter_eq_left.2 ?_
    rintro _ ⟨f, hf, hs, rfl⟩
    exact ⟨f, hf, h f hf hs, rfl⟩
  have h2 : (0 : ℝ) < (simpleClasses n).ncard :=
    lt_of_lt_of_le (by positivity) (two_rpow_le_ncard_simpleClasses hn5)
  rw [h1, div_self h2.ne'] at hn
  exact lt_irrefl _ hn

end TopComb.Pseudolines
