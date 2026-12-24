module

public import TopComb.HomPlus.ColoringsEuler

/-!
# Chapter 20, Section 5: the Euler characteristic of `Hom(C_m, K_n)`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 20.5, p. 368.

`ColoringSpace m n` is the space of the complex `Hom(C_m, K_n)`, `TauCeti.eulerChar` is the Euler
characteristic of a space, and the reduced Euler characteristic `χ̃` is this number minus `1`.
-/

@[expose] public section

open TopComb TopComb.HomComplex

namespace CombinatorialAlgebraicTopology

/-- **Corollary 20.25**, display (20.14) (p. 368): `χ̃(Hom(C_m, K_n)) = (-1)^{nk-m}` if
`m = 3 k ± 1`, and `χ̃(Hom(C_m, K_n)) = (-1)^{nk-m} (2^n - 3)` if `m = 3 k`. This holds for `m ≥ 3`
and `n ≥ 4`; in the book `m ≥ 5`. -/
theorem corollary_20_25 {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (k : ℕ) :
    (m + 1 = 3 * k ∨ m = 3 * k + 1 →
      TauCeti.eulerChar (ColoringSpace m n) - 1 = (-1) ^ (n * k - m)) ∧
    (m = 3 * k → TauCeti.eulerChar (ColoringSpace m n) - 1 = (-1) ^ (n * k - m) * (2 ^ n - 3)) := by
  have h := eulerChar_coloringSpace hm hn
  have h₅ : 3 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) hn)
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [h, show (m + 1) / 3 = k by omega, JoinComplex.lastRank, ite_eq_right (by omega),
      Nat.cast_one, mul_one]
  · rw [h, show (m + 1) / 3 = k by omega, JoinComplex.lastRank, ite_eq_left ⟨k, hk⟩]
    push_cast [h₅]
    rfl

/-- **Corollary 20.25** (p. 368) for `m ≥ 3` and all `n ≥ 1`. The exponent is written as `n k + m`,
because `n k` can be smaller than `m` for `n ≤ 3`. -/
theorem corollary_20_25_all {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    (m + 1 = 3 * k ∨ m = 3 * k + 1 →
      TauCeti.eulerChar (ColoringSpace m n) - 1 = (-1) ^ (n * k + m)) ∧
    (m = 3 * k → TauCeti.eulerChar (ColoringSpace m n) - 1 = (-1) ^ (n * k + m) * (2 ^ n - 3)) := by
  have h := eulerChar_coloringSpace_of_one_le hm hn
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [h, show (m + 1) / 3 = k by omega, ite_eq_right (by omega), mul_one]
  · rw [h, show (m + 1) / 3 = k by omega, ite_eq_left ⟨k, hk⟩]

end CombinatorialAlgebraicTopology
