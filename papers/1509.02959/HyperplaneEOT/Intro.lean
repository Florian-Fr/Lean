module

public import TopComb.MassPartition.Masses

@[expose] public section

/-!
# arXiv:1509.02959, Section 1: two hyperplanes

Theorem 1.5: for every `t ≥ 1` and masses in `ℝ^d`,
`Δ(2^t − 1, 2) = 3 · 2^{t−1} − 1`, `Δ(2^t, 2) = 3 · 2^{t−1}` and `Δ(2^t + 1, 2) = 3 · 2^{t−1} + 2`.
Here `Δ(j, k)` is `TopComb.MassPartition.massDelta j k`, the least `d` such that any `j` masses
in `ℝ^d` (finite measures vanishing on affine hyperplanes) are equiparted by `k` affine
hyperplanes.
-/

namespace HyperplaneEOT

open TopComb.MassPartition

private theorem two_pow_eq (t : ℕ) (ht : 1 ≤ t) : 2 ^ t = 2 * 2 ^ (t - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- Theorem 1.5(i) of arXiv:1509.02959: `Δ(2^t − 1, 2) = 3 · 2^{t−1} − 1` for `t ≥ 1`. -/
theorem theorem_1_5_i {t : ℕ} (ht : 1 ≤ t) : massDelta (2 ^ t - 1) 2 = 3 * 2 ^ (t - 1) - 1 := by
  have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
  rw [massDelta_two_pow_sub_one ht, ramosBound_two, two_pow_eq t ht]
  omega

/-- Theorem 1.5(ii) of arXiv:1509.02959: `Δ(2^t, 2) = 3 · 2^{t−1}` for `t ≥ 1`. -/
theorem theorem_1_5_ii {t : ℕ} (ht : 1 ≤ t) : massDelta (2 ^ t) 2 = 3 * 2 ^ (t - 1) := by
  rw [massDelta_two_pow, ramosBound_two, two_pow_eq t ht]
  omega

/-- Theorem 1.5(iii) of arXiv:1509.02959: `Δ(2^t + 1, 2) = 3 · 2^{t−1} + 2` for `t ≥ 1`. -/
theorem theorem_1_5_iii {t : ℕ} (ht : 1 ≤ t) : massDelta (2 ^ t + 1) 2 = 3 * 2 ^ (t - 1) + 2 := by
  rw [massDelta_two_pow_add_one, ramosBound_two, two_pow_eq t ht]
  omega

end HyperplaneEOT
