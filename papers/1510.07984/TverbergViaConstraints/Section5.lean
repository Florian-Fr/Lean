module

public import TopComb.Tverberg.Number
public import TopComb.Tverberg.NumberLower

@[expose] public section

/-!
# Tverberg numbers and their growth: arXiv:1510.07984, §5

The least simplex dimension is the genuine minimum `TopComb.tverbergNumber`,
whose defining set is nonempty and upward closed. The join-power inequality is
proved in the shared library. This module gives the paper's numbered statements,
the integer-valued excess `beta`, and the linear lower bounds.

Conjecture 5.5 is recorded only as a proposition; no claim of its truth is made.
-/

noncomputable section

open TopComb

namespace TverbergViaConstraints

variable {r d q N k d₀ : ℕ}

/-- **Theorem 5.1.** Deleting `q-r` vertices from the prime-power Tverberg
simplex gives the upper bound `(q-1)d+r-1`. -/
theorem theorem_5_1 (hr : 2 ≤ r) (_hd : 1 ≤ d) (hq : IsPrimePow q) (hrq : r ≤ q) :
    TverbergAt r d ((q - 1) * d + r - 1) :=
  tverbergAt_of_le_isPrimePow (by omega) hq hrq

/-- **Lemma 5.2**, with the hypotheses and dimensions printed in the paper. -/
theorem lemma_5_2 (_hd : 1 ≤ d) (_hr : 2 ≤ r) (hk : 2 ≤ k)
    (_hN : (r - 1) * (d + 1) ≤ N)
    (h : TverbergAt r (k * (d + 1) - 1) (k * (N + 1) - 1)) : TverbergAt r d N :=
  tverbergAt_of_joinPower (by omega) h

/-- The excess over the classical Tverberg threshold, with subtraction in `ℤ`.
On the paper's range `r ≥ 2`, this is `N_r(d) - (r-1)(d+1)`. -/
def beta (r d : ℕ) : ℤ :=
  (tverbergNumber r d : ℤ) - ((r - 1 : ℕ) : ℤ) * ((d : ℤ) + 1)

/-- The nonnegativity asserted when `β_r(d)` is introduced in the paper. -/
theorem beta_nonneg (r d : ℕ) : 0 ≤ beta r d := by
  unfold beta
  exact sub_nonneg.mpr (by exact_mod_cast tverbergNumber_ge_affine r d)

/-- Prime powers have no excess over the classical Tverberg threshold. -/
theorem beta_eq_zero_of_isPrimePow (hpp : IsPrimePow r) (d : ℕ) : beta r d = 0 := by
  simp [beta, tverbergNumber_eq_of_isPrimePow hpp d]

/-- Positive join multiplicity removes the truncated subtraction in the target dimension. -/
theorem join_dimension_add_one (hk : 1 ≤ k) (d : ℕ) :
    k * (d + 1) - 1 + 1 = k * (d + 1) := by
  apply Nat.sub_add_cancel
  nlinarith

/-- The excess is supermultiplicative under the join-power change of dimension. -/
theorem mul_beta_le (hk : 1 ≤ k) :
    (k : ℤ) * beta r d ≤ beta r (k * (d + 1) - 1) := by
  have hN : (k : ℤ) * (tverbergNumber r d : ℤ) ≤
      (tverbergNumber r (k * (d + 1) - 1) : ℤ) := by
    exact_mod_cast (mul_tverbergNumber_le (r := r) (d := d) hk)
  have hdim : ((k * (d + 1) - 1 : ℕ) : ℤ) + 1 = (k : ℤ) * ((d : ℤ) + 1) := by
    exact_mod_cast join_dimension_add_one hk d
  unfold beta
  rw [hdim]
  nlinarith only [hN]

/-- **Corollary 5.3.** Both the Tverberg number and its excess grow at least
multiplicatively along join dimensions. -/
theorem corollary_5_3 (_hr : 2 ≤ r) (_hd : 1 ≤ d) (hk : 1 ≤ k) :
    k * tverbergNumber r d ≤ tverbergNumber r (k * (d + 1) - 1) ∧
      (k : ℤ) * beta r d ≤ beta r (k * (d + 1) - 1) :=
  ⟨mul_tverbergNumber_le hk, mul_beta_le hk⟩

/-- The linear form of Corollary 5.3; in fact valid also for `d₀ = 0`. -/
theorem corollary_5_3_linear (_hd₀ : 1 ≤ d₀) (hk : 1 ≤ k) :
    (beta r d₀ : ℝ) / ((d₀ : ℝ) + 1) *
        (((k * (d₀ + 1) - 1 : ℕ) : ℝ) + 1) ≤
      (beta r (k * (d₀ + 1) - 1) : ℝ) := by
  have hdim : ((k * (d₀ + 1) - 1 : ℕ) : ℝ) + 1 =
      (k : ℝ) * ((d₀ : ℝ) + 1) := by
    exact_mod_cast join_dimension_add_one hk d₀
  have hN : (k : ℝ) * (beta r d₀ : ℝ) ≤
      (beta r (k * (d₀ + 1) - 1) : ℝ) := by
    exact_mod_cast (mul_beta_le (r := r) (d := d₀) hk)
  rw [hdim]
  have hdpos : (d₀ : ℝ) + 1 ≠ 0 := by positivity
  convert hN using 1
  field_simp

/-- The arithmetic strengthening of Theorem 5.4: the restrictions on `α` and
`c` are unnecessary for the implication. -/
theorem linear_lower_bound {α c : ℝ}
    (h : α * ((d₀ : ℝ) + 1) + c ≤ (tverbergNumber r d₀ : ℝ)) (hk : 1 ≤ k) :
    (α + c / ((d₀ : ℝ) + 1)) *
        (((k * (d₀ + 1) - 1 : ℕ) : ℝ) + 1) ≤
      (tverbergNumber r (k * (d₀ + 1) - 1) : ℝ) := by
  have hdim : ((k * (d₀ + 1) - 1 : ℕ) : ℝ) + 1 =
      (k : ℝ) * ((d₀ : ℝ) + 1) := by
    exact_mod_cast join_dimension_add_one hk d₀
  have hN : (k : ℝ) * (tverbergNumber r d₀ : ℝ) ≤
      (tverbergNumber r (k * (d₀ + 1) - 1) : ℝ) := by
    exact_mod_cast (mul_tverbergNumber_le (r := r) (d := d₀) hk)
  have hh := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ k by positivity)
  rw [hdim]
  have hdpos : (d₀ : ℝ) + 1 ≠ 0 := by positivity
  have heq : (α + c / ((d₀ : ℝ) + 1)) * ((k : ℝ) * ((d₀ : ℝ) + 1)) =
      (k : ℝ) * (α * ((d₀ : ℝ) + 1) + c) := by
    field_simp
  rw [heq]
  exact hh.trans hN

/-- **Theorem 5.4**, with the printed assumptions retained. -/
theorem theorem_5_4 (_hr : 2 ≤ r) (_hd₀ : 1 ≤ d₀) {α c : ℝ}
    (_hα : (r : ℝ) - 1 ≤ α) (_hc : 0 ≤ c)
    (h : α * ((d₀ : ℝ) + 1) + c ≤ (tverbergNumber r d₀ : ℝ)) (hk : 1 ≤ k) :
    (α + c / ((d₀ : ℝ) + 1)) *
        (((k * (d₀ + 1) - 1 : ℕ) : ℝ) + 1) ≤
      (tverbergNumber r (k * (d₀ + 1) - 1) : ℝ) :=
  linear_lower_bound h hk

/-- **Conjecture 5.5.** This definition records the paper's conjecture, not a theorem. -/
def Conjecture_5_5 : Prop := ∀ r d : ℕ, 2 ≤ r → 1 ≤ d →
  tverbergNumber r d =
    if IsPrimePow r ∨ d ≤ r then (r - 1) * (d + 1) else r * (d + 1) - 1

end TverbergViaConstraints
