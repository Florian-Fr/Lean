module

public import TopComb.ChainOpt.Parity

/-!
# Balanced integer vectors minimize squared norm

The secant through the adjacent integer points q and q+1 on the parabola
lies below every integer point. Summing these inequalities supplies a
lower bound with an explicit equality criterion.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem secant (q x : ℕ) : (2*q+1)*x ≤ x^2 + q*(q+1) := by
  rcases le_or_gt x q with h|h
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le (v^2),Nat.zero_le v]
  obtain ⟨v,he⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ x from h)
  rw [he]
  nlinarith only [Nat.zero_le (v^2),Nat.zero_le v]

theorem secant_eq (q x : ℕ) : (2*q+1)*x = x^2 + q*(q+1) ↔ x = q ∨ x = q+1 := by
  constructor
  · intro he
    rcases le_or_gt x q with h|h
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      left
      nlinarith only [he,Nat.zero_le (v^2),Nat.zero_le v]
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ x from h)
    right
    nlinarith only [he,Nat.zero_le (v^2),Nat.zero_le v]
  rintro (rfl|rfl) <;> ring

/-- Number of squares relative to a uniform integer lower endpoint. -/
def charge (b : ℕ → ℕ) (t q : ℕ) :=
  (∑ i ∈ range t, b i ^ 2) + t * (q*(q+1))

theorem secant_sum (b : ℕ → ℕ) (t q : ℕ) :
    (2*q+1)*(∑ i ∈ range t, b i) ≤ charge b t q := by
  have h := sum_le_sum (s := range t) fun i _ => secant q (b i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  exact h

theorem charge_eq (b : ℕ → ℕ) (t q : ℕ) :
    (2*q+1)*(∑ i ∈ range t, b i) = charge b t q ↔
      ∀ i < t, b i = q ∨ b i = q+1 := by
  have h := sum_eq_sum_iff_of_le (s := range t) fun i _ => secant q (b i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  simp only [mem_range,secant_eq] at h
  exact h

theorem pure (b : ℕ → ℕ) (q t : ℕ) (h : ∀ i < t, b i = q ∨ b i = q+1)
    (hm : (∑ i ∈ range t, b i) = t*q) : ∀ i < t, b i = q := by
  have hl (i : ℕ) (hi : i ∈ range t) : q ≤ b i := by
    rcases h i (mem_range.mp hi) with he|he <;> omega
  intro i hi
  exact ((sum_eq_sum_iff_of_le hl).mp
    (by simp [hm]) i (mem_range.mpr hi)).symm

/-- A vector agreeing with the secant at every degree. -/
def spread (m k i : ℕ) : ℕ :=
  m/(k+1) + if i < m%(k+1) then 1 else 0

theorem spread_close (m k i : ℕ) :
    spread m k i = m/(k+1) ∨ spread m k i = m/(k+1) + 1 := by
  unfold spread
  split <;> omega

theorem spread_sum (m k : ℕ) : (∑ i ∈ range (k+1), spread m k i) = m := by
  have hf : (range (k+1)).filter (fun i => i < m%(k+1)) = range (m%(k+1)) := by
    ext i
    have := Nat.mod_lt m (show 0 < k+1 by omega)
    simp only [mem_filter,mem_range]
    omega
  unfold spread
  rw [sum_add_distrib,← sum_filter,hf,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,add_comm]
  exact Nat.mod_add_div m (k+1)

end TopComb.ChainOpt
