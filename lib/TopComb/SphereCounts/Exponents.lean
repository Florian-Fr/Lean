module

public import TopComb.SphereCounts.Labels
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Absorbing the cost of vertex labels

For any fixed positive denominator `C` and exponent `s ≥ 2`, a bound
`2^⌊N^s/C⌋` for labeled complexes gives a bound `2^⌊N^s/(2*C)⌋` for types
at an explicit threshold. The estimate uses only natural numbers.
-/

@[expose] public section

namespace TopComb.SphereCounts

variable {N C s : ℕ}

/-- An elementary substitute for `log(N!) = o(N²)`. -/
theorem factorial_bound (hc : 0 < C) (hs : 2 ≤ s) (hn : (8*C+2)*(2*C) ≤ N) :
    N.factorial ≤ 2 ^ (N ^ s / (2*C)) := by
  have hd : 0 < 2*C := by omega
  let k := N / (2*C)
  have hk : 8*C+2 ≤ k := (Nat.le_div_iff_mul_le hd).mpr hn
  have hpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by omega) hd) hn
  have hsmall : N ≤ 2 ^ k := by
    have hlt : N < 2*C * (k+1) := Nat.lt_mul_div_succ N hd
    refine le_trans ?_ (Nat.choose_le_two_pow k 2)
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have h₁ : 8*C ≤ k-1 := by omega
    have h₂ : 4*C * (k+1) ≤ 8*C*k := by nlinarith [show 1 ≤ k by omega]
    nlinarith only [hlt, h₂, Nat.mul_le_mul_left k h₁]
  calc
    N.factorial ≤ N ^ N := Nat.factorial_le_pow _
    _ ≤ (2 ^ k) ^ N := Nat.pow_le_pow_left hsmall _
    _ = 2 ^ (k * N) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right N (Nat.div_mul_le_self N (2*C))).trans
        (by rw [← pow_two]; exact Nat.pow_le_pow_right hpos hs)

/-- Passage from a labeled count to combinatorial types. -/
theorem types_lower (hc : 0 < C) (hs : 2 ≤ s) (hn : (8*C+2)*(2*C) ≤ N)
    {S : Set (PreAbstractSimplicialComplex ℕ)} (hfin : S.Finite)
    (h : 2 ^ (N ^ s / C) ≤ S.ncard) : 2 ^ (N ^ s / (2*C)) ≤ types N S := by
  have hdouble : N ^ s / (2*C) + N ^ s / (2*C) ≤ N ^ s / C := by
    rw [mul_comm 2 C, ← Nat.div_div_eq_div_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos N)
  calc
    _ ≤ 2 ^ (N ^ s / (2*C)) * 2 ^ (N ^ s / (2*C)) :=
      Nat.mul_le_mul_left _ (factorial_bound hc hs hn)
    _ ≤ 2 ^ (N ^ s / C) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hdouble
    _ ≤ S.ncard := h
    _ ≤ _ := labeled_le N hfin

end TopComb.SphereCounts
