module

public import RamosCounterexamples.Corollaries
public import RamosCounterexamples.ExactValues
public import TopComb.MassPartition.TwoHyperplanes

/-!
# The sharp counts of Corollary 5.1

The lower bounds of Corollary 5.1 of arXiv:2609.26723 come from equation (5) and the bounds
`Δ(2^{k+1},2) ≤ 3·2^k` and `Δ(2^{k+1}+1,2) ≤ 3·2^k+2` of Blagojević, Frick, Haase and Ziegler
(Theorem 1.5(ii)–(iii) of arXiv:1509.02959; arXiv:1502.02975, Theorem 5.1), proved in the library as
`TopComb.MassPartition.equipartProp_two_pow` and
`TopComb.MassPartition.equipartProp_two_pow_add_one`.
With the upper bounds of `RamosCounterexamples.Corollaries` they give
`p₊(2^k+1) = 2^{k+1}+1` and `p₊(2^k+2) = 2^{k+1}+2`, in particular `p₊(4) = 6`.
-/

@[expose] public section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval

/-- The lower bound `p₊(2^k+1) ≥ 2^{k+1}+1` of Corollary 5.1 of arXiv:2609.26723: equation (5)
with `(m, r) = (2^{k+1}, 2^k+1)` and `Δ(2^{k+1},2) ≤ 3·2^k`. It holds for every `k ≥ 0`. -/
theorem corollary_5_1_odd_lower (k : ℕ) : 2 ^ (k + 1) + 1 ≤ pPlus (2 ^ k + 1) := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h := equipartProp_two_pow (s := k + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact equation_5 (m := 2 ^ (k + 1)) (r := 2 ^ k + 1) Nat.one_le_two_pow
    ⟨3 * 2 ^ k, by omega, h⟩

/-- The lower bound `p₊(2^k+2) ≥ 2^{k+1}+2` of Corollary 5.1 of arXiv:2609.26723: equation (5)
with `(m, r) = (2^{k+1}+1, 2^k+2)` and `Δ(2^{k+1}+1,2) ≤ 3·2^k+2`. -/
theorem corollary_5_1_even_lower (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k + 1) + 2 ≤ pPlus (2 ^ k + 2) := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h := equipartProp_two_pow_add_one (s := k + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact equation_5 (m := 2 ^ (k + 1) + 1) (r := 2 ^ k + 2) (by omega)
    ⟨3 * 2 ^ k + 2, by omega, h⟩

/-- `p₊(2^k+1) = 2^{k+1}+1` (Corollary 5.1 of arXiv:2609.26723). It holds for every `k ≥ 0`. -/
theorem corollary_5_1_odd (k : ℕ) : pPlus (2 ^ k + 1) = 2 ^ (k + 1) + 1 :=
  le_antisymm (corollary_5_1_odd_upper k) (corollary_5_1_odd_lower k)

/-- `p₊(2^k+2) = 2^{k+1}+2` for `k ≥ 1` (Corollary 5.1 of arXiv:2609.26723). -/
theorem corollary_5_1_even (k : ℕ) (hk : 1 ≤ k) : pPlus (2 ^ k + 2) = 2 ^ (k + 1) + 2 :=
  le_antisymm (corollary_5_1_even_upper k hk) (corollary_5_1_even_lower k hk)

/-- **Corollary 5.1 of arXiv:2609.26723**: `p₊(2^k+1) = 2^{k+1}+1` and `p₊(2^k+2) = 2^{k+1}+2`
for every `k ≥ 1`. The minima are attained by positive definite measurements
(`corollary_5_1_odd_posDef`, `corollary_5_1_even_posDef`). -/
theorem corollary_5_1 {k : ℕ} (hk : 1 ≤ k) :
    pPlus (2 ^ k + 1) = 2 ^ (k + 1) + 1 ∧ pPlus (2 ^ k + 2) = 2 ^ (k + 1) + 2 :=
  ⟨corollary_5_1_odd k, corollary_5_1_even k hk⟩

/-- `p₊(4) = 6` (arXiv:2609.26723, Section 5): Corollary 5.1 with `k = 1`. The lower bound
rests on `Δ(5,2) ≤ 8`. -/
theorem pPlus_four : pPlus 4 = 6 :=
  corollary_5_1_even 1 le_rfl

end RamosCounterexamples
