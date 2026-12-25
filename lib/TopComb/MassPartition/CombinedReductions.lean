module

public import TopComb.MassPartition.DimensionDrop
public import TopComb.MassPartition.Reductions

/-!
# Combining the two reductions for equipartitions by hyperplanes

`massDelta j k` is the least dimension `d` in which any `j` masses are equipartitioned by some `k`
hyperplanes. B. Matschke, *A note on masspartitions by hyperplanes* (arXiv:1001.0193), combines the
reductions `Δ(j, k + 1) ≤ Δ(2j, k)` (`massDelta_succ_le_two_mul`) and `Δ(j, k) + 1 ≤ Δ(j + 1, k)`
(`massDelta_add_one_le_succ`). In these inequalities `j` is the number of the masses and `k` the
number of the hyperplanes; the paper writes `Δ(k, j)`.

* `massDelta_add_le_mul_two_pow`: `Δ(j, k + i) ≤ Δ(2^i j, k)`.
* `massDelta_add_le_massDelta_two_pow`: for `k ≤ h` and `r ≤ 2^q`,
  `Δ(2^q + r, h) + 2^{h-k} (2^q - r) ≤ Δ(2^{q+1+(h-k)}, k)`.

The second inequality is the computation of Corollary 3.1 of the paper: an upper bound
`Δ(2^{x+1}, 5) ≤ 15 · 2^x` gives `Δ(2^q + r, h) ≤ 2^{h-5} (14 · 2^q + r)` for `h ≥ 5`.
-/

@[expose] public section

namespace TopComb.MassPartition

/-- The reduction of the number of hyperplanes, iterated (Lemma 2.1 of arXiv:1001.0193):
`Δ(j, k + i) ≤ Δ(2^i j, k)`. -/
theorem massDelta_add_le_mul_two_pow (j : ℕ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    massDelta j (k + i) ≤ massDelta (2 ^ i * j) k := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    refine (massDelta_succ_le_two_mul j (by omega : 1 ≤ k + i)).trans ((ih (2 * j)).trans_eq ?_)
    rw [pow_succ, mul_assoc]

/-- The combination of the two reductions of arXiv:1001.0193 behind Corollary 3.1: for
`1 ≤ k ≤ h` and `r ≤ 2^q`, `Δ(2^q + r, h) + 2^{h-k} (2^q - r) ≤ Δ(2^{q+1+(h-k)}, k)`. -/
theorem massDelta_add_le_massDelta_two_pow {k h q r : ℕ} (hk : 1 ≤ k) (hkh : k ≤ h)
    (hr : r ≤ 2 ^ q) :
    massDelta (2 ^ q + r) h + 2 ^ (h - k) * (2 ^ q - r) ≤ massDelta (2 ^ (q + 1 + (h - k))) k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkh
  rw [Nat.add_sub_cancel_left]
  have hj : 1 ≤ 2 ^ i * (2 ^ q + r) :=
    Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by positivity) (by positivity))
  calc massDelta (2 ^ q + r) (k + i) + 2 ^ i * (2 ^ q - r)
      ≤ massDelta (2 ^ i * (2 ^ q + r)) k + 2 ^ i * (2 ^ q - r) :=
        Nat.add_le_add_right (massDelta_add_le_mul_two_pow _ hk i) _
    _ ≤ massDelta (2 ^ i * (2 ^ q + r) + 2 ^ i * (2 ^ q - r)) k := massDelta_add_le hj hk _
    _ = massDelta (2 ^ (q + 1 + i)) k := by
        rw [← mul_add, show 2 ^ q + r + (2 ^ q - r) = 2 ^ (q + 1) by rw [pow_succ]; omega,
          ← pow_add, add_comm i]

end TopComb.MassPartition
