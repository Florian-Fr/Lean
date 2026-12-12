module

public import ProjectiveCodes.Thickening
public import TopComb.OddMaps.BlockSimplex

@[expose] public section

/-!
# High coindex of sphere thickenings

Corollary 3.2 of arXiv:2106.14677: for `k ≥ 1` and `δ > π/2` there is a continuous odd map
`S^{d+k} → S^d_δ` for all sufficiently large `d`. Theorem 2 reduces this to
`p_{d+k+1}(ℝP^d) ≥ π − δ`. The block-simplex code (`TopComb.OddMaps.arccos_inv_le_projCode`)
gives `p_{d+1+k}(ℝP^d) ≥ arccos (1/b)` when `k b ≤ d + 1`, and `arccos (1/b) ≥ π − δ` once
`1/b ≤ −cos δ`. This gives the explicit range `k ⌈−1/cos δ⌉ ≤ d + 1`.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.OddMaps

namespace ProjectiveCodes

/-- Corollary 3.2 of arXiv:2106.14677 with an explicit range of dimensions: for `k ≥ 1`,
`δ > π/2`, `d ≥ 1` and `k ⌈−1/cos δ⌉ ≤ d + 1` there is a continuous odd map `S^{d+k} → S^d_δ`. -/
theorem corollary_3_2_explicit {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {δ : ℝ} (hδ : π / 2 < δ)
    (hkd : k * ⌈-1 / cos δ⌉₊ ≤ d + 1) : CoindexGE (sphereInv d δ) (d + k) := by
  apply theorem_2 hd (by omega)
  rw [show d + k + 1 = d + 1 + k by omega]
  by_cases hpi : π ≤ δ
  · linarith [projCode_nonneg d (d + 1 + k)]
  push Not at hpi
  have hcos : cos δ < 0 := cos_neg_of_pi_div_two_lt_of_lt hδ (by linarith [pi_pos])
  set b := ⌈-1 / cos δ⌉₊ with hb_def
  have hc : 0 < -1 / cos δ := div_pos_of_neg_of_neg (by norm_num) hcos
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc).ne'
  have hbc : -1 / cos δ ≤ b := Nat.le_ceil _
  have hinv : 1 / (b : ℝ) ≤ -cos δ := by
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hbpos]
    have h1 : -1 / cos δ * -cos δ = 1 := by field_simp; exact div_self hcos.ne
    nlinarith
  have harc : π - δ ≤ arccos (1 / b) := by
    have h := arccos_le_arccos hinv
    rwa [arccos_neg, arccos_cos (by linarith [pi_pos]) hpi.le] at h
  linarith [arccos_inv_le_projCode hk hb hkd]

/-- Corollary 3.2 of arXiv:2106.14677, first sentence: for `k ≥ 1` and `δ > π/2` there is, for
every sufficiently large `d`, a continuous odd map `S^{d+k} → S^d_δ`. -/
theorem corollary_3_2 {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : π / 2 < δ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, CoindexGE (sphereInv d δ) (d + k) :=
  ⟨max 1 (k * ⌈-1 / cos δ⌉₊), fun d hd =>
    corollary_3_2_explicit hk (le_of_max_le_left hd) hδ
      ((le_of_max_le_right hd).trans (Nat.le_succ d))⟩

end ProjectiveCodes
