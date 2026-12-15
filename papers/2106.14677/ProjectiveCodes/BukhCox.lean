module

public import ProjectiveCodes.Thickening
public import TopComb.OddMaps.BukhCox.Bound

@[expose] public section

/-!
# The Bukh–Cox bound and the dimensions in Corollary 3.2

Theorem 6 of arXiv:2106.14677 is the bound `p_{d−1+k}(ℝP^{d−1}) ≥ arccos((1 + o(1)) 2√(k+1)/d)`
of Bukh–Cox (arXiv:1803.02949). The error term is a function `ε` of `d` with `ε(d) → 0`. The
proof (`TopComb.OddMaps.BukhCox.exists_projective_bound`) builds `2^{2m−1} + 1` real mutually
unbiased bases of `ℝ^{4^m}` from a Kerdock set over `GF(2^{2m−1})`, turns them into codes by
the Gram-matrix construction of Bukh–Cox, and takes the least `m ≥ 1` with `k ≤ 4^m + 1`.

The second sentence of Corollary 3.2 follows with Theorem 2: once
`δ ≥ π − arccos((1 + ε(d+1)) 2√(k+2)/(d+1))`, there is a continuous odd map
`S^{d+k} → S^d_δ`.
-/

noncomputable section

open Real Filter Topology TopComb TopComb.Rips TopComb.OddMaps

namespace ProjectiveCodes

/-- **Theorem 6** of arXiv:2106.14677 (Bukh–Cox): for `k ≥ 1`,
`p_{d−1+k}(ℝP^{d−1}) ≥ arccos((1 + ε(d)) 2√(k+1)/d)` for all `d ≥ 1`, with `ε(d) → 0`. -/
theorem theorem_6 {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d →
      arccos ((1 + ε d) * (2 * √((k : ℝ) + 1)) / d) ≤ projCode (d - 1) (d - 1 + k) :=
  BukhCox.exists_projective_bound hk

/-- **Corollary 3.2**, second sentence, of arXiv:2106.14677: there is `ε` with `ε(d) → 0`
such that there is a continuous odd map `S^{d+k} → S^d_δ` whenever `d ≥ 1` and
`δ ≥ π − arccos((1 + ε(d+1)) 2√(k+2)/(d+1))`. -/
theorem corollary_3_2_second (k : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ,
      π - arccos ((1 + ε (d + 1)) * (2 * √((k : ℝ) + 2)) / ((d : ℝ) + 1)) ≤ δ →
        CoindexGE (sphereInv d δ) (d + k) := by
  obtain ⟨ε, hε, h⟩ := theorem_6 (k := k + 1) (by omega)
  refine ⟨ε, hε, fun d hd δ hδ => theorem_2 hd (by omega) ?_⟩
  have h' := h (d + 1) (by omega)
  rw [Nat.add_sub_cancel, show d + (k + 1) = d + k + 1 by omega] at h'
  push_cast at h'
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring] at h'
  linarith

end ProjectiveCodes
