module

public import TopComb.Connectivity.IJoin
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# Connectivity of iterated joins

Lemma 4.1 and Remark 4.2 of arXiv:2005.05251 give sufficient connectivity of a complex for
its iterated join to reach the dimension needed by the equivariant obstruction.

The convention `IsConnBelow m` means `(m - 1)`-connected. The hypotheses of Lemma 4.1 use
integer arithmetic, and the asymptotic hypothesis of Remark 4.2 uses real arithmetic.
-/

noncomputable section

open TopComb TopologicalSpace

namespace BeyondPrimePowers

/-- Lemma 4.1 of arXiv:2005.05251, with its connectivity bound expressed in integers. -/
theorem lemma_4_1 {c d q n p m : ℕ} (hq : 1 ≤ q) (hn : q * (d + 1) ≤ n)
    (hp : (c : ℤ) * q + ((c : ℤ) - 2) * q ^ 2 * (d + 1) ≤ p)
    {A : Type} [Finite A] (S : AbstractSimplicialComplex A)
    (hS : IsConnBelow m S.Realization)
    (hm : (p : ℤ) ≤ (q : ℤ) * ((m : ℤ) - 1 + c)) :
    IsConnBelow (p * (d + 1) + 1)
      (iJoin fun _ : Fin (n + 1) => S).Realization := by
  apply (isConnBelow_iJoin_const (n := n) S hS).mono
  have hqpos : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn' : (q : ℤ) * (d + 1) ≤ n := by exact_mod_cast hn
  have hbase : (p : ℤ) * (d + 1) + 1 ≤
      ((q : ℤ) * (d + 1) + 1) * m + q * (d + 1) := by
    apply le_of_mul_le_mul_left (a := (q : ℤ)) _ hqpos
    have hmul := mul_le_mul_of_nonneg_left hm
      (show (0 : ℤ) ≤ (q : ℤ) * (d + 1) + 1 by positivity)
    nlinarith
  have hstep := mul_le_mul_of_nonneg_right hn'
    (show (0 : ℤ) ≤ (m : ℤ) + 1 by positivity)
  have h : (p : ℤ) * (d + 1) + 1 ≤ ((n : ℤ) + 1) * m + n := by nlinarith
  exact_mod_cast h

/-- Remark 4.2 of arXiv:2005.05251: a sublinear loss in the connectivity of each factor
gives the required connectivity of the iterated join for all sufficiently large `p`. -/
theorem remark_4_2 {q d n : ℕ} (hq : 1 ≤ q) (hn : q * (d + 1) ≤ n) {e : ℕ → ℝ}
    (he : e =o[Filter.atTop] fun p => (p : ℝ)) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ {A : Type} [Finite A]
      (S : AbstractSimplicialComplex A) (m : ℕ),
      IsConnBelow m S.Realization → (p : ℝ) / q - e p ≤ (m : ℝ) - 1 →
      IsConnBelow (p * (d + 1) + 1)
        (iJoin fun _ : Fin (n + 1) => S).Realization := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let a : ℝ := (q : ℝ) * ((q : ℝ) * (d + 1) + 1)
  have hapos : 0 < a := by dsimp [a]; positivity
  have he' := he.bound (one_div_pos.mpr hapos)
  filter_upwards [he'] with p hep
  intro A _ S m hS hm
  apply (isConnBelow_iJoin_const (n := n) S hS).mono
  have hep' : e p ≤ (p : ℝ) / a := by
    calc
      e p ≤ ‖e p‖ := Real.le_norm_self _
      _ ≤ (p : ℝ) / a := by
        simpa only [Real.norm_natCast, div_eq_mul_inv, one_mul, mul_comm] using hep
  have heMul : e p * a ≤ (p : ℝ) := (le_div_iff₀ hapos).mp hep'
  have hm' : (p : ℝ) ≤ (q : ℝ) * ((m : ℝ) - 1 + e p) := by
    rw [mul_comm]
    apply (div_le_iff₀ hqpos).mp
    linarith
  have hn' : (q : ℝ) * (d + 1) ≤ n := by exact_mod_cast hn
  have hbase : (p : ℝ) * (d + 1) + 1 ≤
      ((q : ℝ) * (d + 1) + 1) * m + q * (d + 1) := by
    apply le_of_mul_le_mul_left (a := (q : ℝ)) _ hqpos
    have hmul := mul_le_mul_of_nonneg_left hm'
      (show (0 : ℝ) ≤ (q : ℝ) * (d + 1) + 1 by positivity)
    have hnonneg : (0 : ℝ) ≤ (q : ℝ) ^ 2 * (d + 1) := by positivity
    dsimp [a] at heMul
    nlinarith
  have hstep := mul_le_mul_of_nonneg_right hn'
    (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
  have h : (p : ℝ) * (d + 1) + 1 ≤ ((n : ℝ) + 1) * m + n := by nlinarith
  exact_mod_cast h

end BeyondPrimePowers
