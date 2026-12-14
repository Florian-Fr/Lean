module

public import SignRank.ChainHeight
public import SignRank.Hadamard
public import SignRank.Random

@[expose] public section

/-!
# Index upper bounds for random matrices and the Hadamard matrix

The applications of Theorem 27 in Section 6.1 of arXiv:2604.01510.

* `theorem_32` (Theorem 32): `n − 1 ≤ ind(S(H)) ≤ 2n + 1` for the Hadamard matrix of size `2^n`,
  the upper bound from Lemma 31 (`h(H) = n + 1`) and Theorem 27.
* `theorem_29_index` (Theorem 29 with its index bound): there is `C > 0` such that with
  probability `1 − o(1)` a random `N × N` sign matrix has `h(A) ≤ C log₂ N` and
  `ind(S(A)) ≤ 2C log₂ N`.
-/

noncomputable section
open Finset Filter Topology

namespace SignRank
open TopComb TopologicalFLM

/-- **Theorem 32** of arXiv:2604.01510: `n − 1 ≤ ind(S(H)) ≤ 2n + 1` for the Hadamard matrix `H`
of size `2^n`. -/
theorem theorem_32 (n : ℕ) :
    (((n : ℝ) - 1 : ℝ) : WithTop ℝ) ≤ index (Sign.neg (hadamard n)) ∧
      index (Sign.neg (hadamard n)) ≤ ((2 * n + 1 : ℝ) : WithTop ℝ) := by
  refine ⟨theorem_32_lower n, ?_⟩
  have h := theorem_27 (hadamard n)
  rw [lemma_31] at h
  refine h.trans (WithTop.coe_le_coe.mpr (le_of_eq ?_))
  push_cast
  ring

/-- **Theorem 29** of arXiv:2604.01510: there is `C > 0` such that a random `N × N` sign matrix
has height `h(A) ≤ C log₂ N`, and hence `ind(S(A)) ≤ 2C log₂ N`, with probability `1 − o(1)`. -/
theorem theorem_29_index : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun N : ℕ => ((univ.filter fun A : Fin N → Fin N → Bool =>
      ¬ ((height (toSign A) : ℝ) ≤ C * Real.logb 2 N ∧
        index (Sign.neg (toSign A)) ≤ ((2 * C * Real.logb 2 N : ℝ) : WithTop ℝ))).card : ℝ) /
      2 ^ (N * N)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hlim⟩ := theorem_29
  refine ⟨C, hC, ?_⟩
  refine hlim.congr fun N => ?_
  congr 3
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h h'
    exact absurd h'.1 (not_le.mpr h)
  · intro h
    by_contra h'
    refine h ⟨not_lt.mp h', (theorem_27 (toSign A)).trans (WithTop.coe_le_coe.mpr ?_)⟩
    linarith [not_lt.mp h']

end SignRank
