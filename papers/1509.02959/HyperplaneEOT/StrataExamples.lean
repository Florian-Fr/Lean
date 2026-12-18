module

public import HyperplaneEOT.StrataModel

@[expose] public section

/-!
# arXiv:1509.02959, Examples 3.9, 3.10 and 3.12

* Example 3.9 (`d = 0`, `k = 2`): the 32 symbols and their cones in `ℝ^{1×2} = ℝ²`
  (`ex39_…`; the coordinates of `x` are `x_1 = x 0 0`, `x_2 = x 1 0`), and `ex39_family`:
  the family `𝒞'` has exactly the 17 members `ex39Cone` (8 of dimension 2, 8 of dimension 1, and
  the origin; `ex39_dim`).
* Example 3.10 (`d = 2`, `k = 4`): the cone of the symbol `(2143 | 2,3,1,4 | +,−,+,−)` and
  `C^{+,−,+,−}_{2,3,1,4}(2143) = C^{+,−,−,+}_{2,3,1,4}(2134)`.
* Example 3.12: the stratum `θ = D^{+,…,+}_{ℓ+1,1,…,1}(id)` (`ex312Theta`) is given by
  `0 <_{ℓ+1} x_1 <_1 x_2 <_1 ⋯ <_1 x_k` (`ex312Theta_cone`), has dimension `N₁ − ℓ`
  (`ex312Theta_dim`), and its boundary lies in the union of the linear subspaces `V_1, …, V_k`
  (`ex312Theta_boundary`). The strata `γ_1, γ_2, …` of its walls satisfy the set identities
  `γ_2 = ε_1 · γ_1`, `γ_{2r} = τ_{r−1,r} · γ_{2r−1}`, `γ_4 = ε_2 · γ_3` (`γ_{31}` for `ℓ = 1`) and,
  for `ℓ = 1`, `γ_{33} = τ_{1,2} ε_1 · γ_3 = ε_2 τ_{1,2} · γ_3`, and lie in the subspaces `V_i`.
  Under the action of Theorem 3.11 the element `ε_1 τ_{1,2}` (first `τ_{1,2}`, then `ε_1`) maps
  `γ_3` to `D^{+,−,+,…,+}_{ℓ+1,2,1,…,1}(2,1,3,…,k)` (`ex312_flip_perm_image`), not to `γ_{33}`. The
  boundary formulas for the cellular chains are in `Boundary.lean`.

Columns and coordinates are numbered from `0` in Lean: the paper's `x_{t,r}` is `x (r − 1) (t − 1)`,
the permutation `(σ_1 … σ_k)` is `t ↦ σ_{t+1} − 1`, and the signs `+`, `−` are `0`, `1 : ℤ/2`.
-/

noncomputable section

open Set TopComb.MassPartition
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree)

namespace HyperplaneEOT.Strata

/-! ### Example 3.9 -/

theorem amb02_eq_zero (x : Amb 0 2) : x = 0 ↔ x 0 0 = 0 ∧ x 1 0 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    funext r
    ext j
    fin_cases r <;> fin_cases j <;> simp [h0, h1]

/-- The point `(a, b)` of `ℝ^{1×2}`. -/
def pt02 (a b : ℝ) : Amb 0 2 := ![WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]]

theorem isSymbol_02 (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 2) (hj : 1 ≤ j ∧ j ≤ 2) :
    IsSymbol 0 (![i, j] : Fin 2 → ℕ) := by
  intro t
  fin_cases t <;> simpa using ‹_›

theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

/-- Unfolds a cone of `ℝ^{1×2}` and compares it with a set given by (in)equalities. -/
macro "ex39_tac" : tactic => `(tactic| (
  ext x
  simp [cone, LexPos, chain, Fin.forall_fin_two, signFlip, amb02_eq_zero]
  try (first
    | (intro h; constructor <;> intro h' <;> linarith)
    | (constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith))))

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{1,1}(12)`. -/
theorem ex39_11_pp_12 :
    cone (d := 0) (k := 2) 1 ![1, 1] ![0, 0] =
      {x | 0 < x 0 0 ∧ x 0 0 < x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{1,1}(12)`. -/
theorem ex39_11_pm_12 :
    cone (d := 0) (k := 2) 1 ![1, 1] ![0, 1] =
      {x | 0 < x 0 0 ∧ x 0 0 < -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{1,1}(12)`. -/
theorem ex39_11_mp_12 :
    cone (d := 0) (k := 2) 1 ![1, 1] ![1, 0] =
      {x | 0 < -x 0 0 ∧ -x 0 0 < x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{1,1}(12)`. -/
theorem ex39_11_mm_12 :
    cone (d := 0) (k := 2) 1 ![1, 1] ![1, 1] =
      {x | 0 < -x 0 0 ∧ -x 0 0 < -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{1,2}(12)`. -/
theorem ex39_12_pp_12 :
    cone (d := 0) (k := 2) 1 ![1, 2] ![0, 0] =
      {x | 0 < x 0 0 ∧ x 0 0 = x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{1,2}(12)`. -/
theorem ex39_12_pm_12 :
    cone (d := 0) (k := 2) 1 ![1, 2] ![0, 1] =
      {x | 0 < x 0 0 ∧ x 0 0 = -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{1,2}(12)`. -/
theorem ex39_12_mp_12 :
    cone (d := 0) (k := 2) 1 ![1, 2] ![1, 0] =
      {x | 0 < -x 0 0 ∧ -x 0 0 = x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{1,2}(12)`. -/
theorem ex39_12_mm_12 :
    cone (d := 0) (k := 2) 1 ![1, 2] ![1, 1] =
      {x | 0 < -x 0 0 ∧ -x 0 0 = -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{2,1}(12)`. -/
theorem ex39_21_pp_12 :
    cone (d := 0) (k := 2) 1 ![2, 1] ![0, 0] =
      {x | 0 = x 0 0 ∧ x 0 0 < x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{2,1}(12)`. -/
theorem ex39_21_pm_12 :
    cone (d := 0) (k := 2) 1 ![2, 1] ![0, 1] =
      {x | 0 = x 0 0 ∧ x 0 0 < -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{2,1}(12)`. -/
theorem ex39_21_mp_12 :
    cone (d := 0) (k := 2) 1 ![2, 1] ![1, 0] =
      {x | 0 = x 0 0 ∧ x 0 0 < x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{2,1}(12)`. -/
theorem ex39_21_mm_12 :
    cone (d := 0) (k := 2) 1 ![2, 1] ![1, 1] =
      {x | 0 = x 0 0 ∧ x 0 0 < -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{2,2}(12)`. -/
theorem ex39_22_pp_12 :
    cone (d := 0) (k := 2) 1 ![2, 2] ![0, 0] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{2,2}(12)`. -/
theorem ex39_22_pm_12 :
    cone (d := 0) (k := 2) 1 ![2, 2] ![0, 1] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{2,2}(12)`. -/
theorem ex39_22_mp_12 :
    cone (d := 0) (k := 2) 1 ![2, 2] ![1, 0] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{2,2}(12)`. -/
theorem ex39_22_mm_12 :
    cone (d := 0) (k := 2) 1 ![2, 2] ![1, 1] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{1,1}(21)`. -/
theorem ex39_11_pp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 1] ![0, 0] =
      {x | 0 < x 1 0 ∧ x 1 0 < x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{1,1}(21)`. -/
theorem ex39_11_pm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 1] ![0, 1] =
      {x | 0 < x 1 0 ∧ x 1 0 < -x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{1,1}(21)`. -/
theorem ex39_11_mp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 1] ![1, 0] =
      {x | 0 < -x 1 0 ∧ -x 1 0 < x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{1,1}(21)`. -/
theorem ex39_11_mm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 1] ![1, 1] =
      {x | 0 < -x 1 0 ∧ -x 1 0 < -x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{1,2}(21)`. -/
theorem ex39_12_pp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 2] ![0, 0] =
      {x | 0 < x 0 0 ∧ x 0 0 = x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{1,2}(21)`. -/
theorem ex39_12_pm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 2] ![0, 1] =
      {x | 0 < -x 0 0 ∧ -x 0 0 = x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{1,2}(21)`. -/
theorem ex39_12_mp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 2] ![1, 0] =
      {x | 0 < x 0 0 ∧ x 0 0 = -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{1,2}(21)`. -/
theorem ex39_12_mm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![1, 2] ![1, 1] =
      {x | 0 < -x 0 0 ∧ -x 0 0 = -x 1 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{2,1}(21)`. -/
theorem ex39_21_pp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 1] ![0, 0] =
      {x | 0 = x 1 0 ∧ x 1 0 < x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{2,1}(21)`. -/
theorem ex39_21_pm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 1] ![0, 1] =
      {x | 0 = x 1 0 ∧ x 1 0 < -x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{2,1}(21)`. -/
theorem ex39_21_mp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 1] ![1, 0] =
      {x | 0 = x 1 0 ∧ x 1 0 < x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{2,1}(21)`. -/
theorem ex39_21_mm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 1] ![1, 1] =
      {x | 0 = x 1 0 ∧ x 1 0 < -x 0 0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,+}_{2,2}(21)`. -/
theorem ex39_22_pp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 2] ![0, 0] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{+,−}_{2,2}(21)`. -/
theorem ex39_22_pm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 2] ![0, 1] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,+}_{2,2}(21)`. -/
theorem ex39_22_mp_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 2] ![1, 0] =
      {0} := by
  ex39_tac

/-- Example 3.9 of arXiv:1509.02959: `C^{−,−}_{2,2}(21)`. -/
theorem ex39_22_mm_21 :
    cone (d := 0) (k := 2) (Equiv.swap 0 1) ![2, 2] ![1, 1] =
      {0} := by
  ex39_tac

/-- The 17 cones of Example 3.9 (`d = 0`, `k = 2`). -/
def ex39Cone : Fin 17 → Set (Amb 0 2) := ![{x | 0 < x 0 0 ∧ x 0 0 < x 1 0},
  {x | 0 < -x 0 0 ∧ -x 0 0 < x 1 0},
  {x | 0 < x 0 0 ∧ x 0 0 < -x 1 0},
  {x | 0 < -x 0 0 ∧ -x 0 0 < -x 1 0},
  {x | 0 < x 1 0 ∧ x 1 0 < x 0 0},
  {x | 0 < -x 1 0 ∧ -x 1 0 < x 0 0},
  {x | 0 < x 1 0 ∧ x 1 0 < -x 0 0},
  {x | 0 < -x 1 0 ∧ -x 1 0 < -x 0 0},
  {x | 0 < x 0 0 ∧ x 0 0 = x 1 0},
  {x | 0 < -x 0 0 ∧ -x 0 0 = x 1 0},
  {x | 0 < x 0 0 ∧ x 0 0 = -x 1 0},
  {x | 0 < -x 0 0 ∧ -x 0 0 = -x 1 0},
  {x | 0 = x 0 0 ∧ x 0 0 < x 1 0},
  {x | 0 = x 0 0 ∧ x 0 0 < -x 1 0},
  {x | 0 = x 1 0 ∧ x 1 0 < x 0 0},
  {x | 0 = x 1 0 ∧ x 1 0 < -x 0 0},
  {0}]

/-- A point in each of the 17 cones. -/
def ex39Pt : Fin 17 → Amb 0 2 := ![pt02 (1) (2),
  pt02 (-1) (2),
  pt02 (1) (-2),
  pt02 (-1) (-2),
  pt02 (2) (1),
  pt02 (2) (-1),
  pt02 (-2) (1),
  pt02 (-2) (-1),
  pt02 (1) (1),
  pt02 (-1) (1),
  pt02 (1) (-1),
  pt02 (-1) (-1),
  pt02 (0) (1),
  pt02 (0) (-1),
  pt02 (1) (0),
  pt02 (-1) (0),
  pt02 (0) (0)]

theorem ex39Cone_mem (j : Fin 17) : ex39Cone j ∈ coneFamily 0 2 := by
  fin_cases j
  · exact ⟨1, ![1, 1], ![0, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_pp_12.symm⟩
  · exact ⟨1, ![1, 1], ![1, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_mp_12.symm⟩
  · exact ⟨1, ![1, 1], ![0, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_pm_12.symm⟩
  · exact ⟨1, ![1, 1], ![1, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_mm_12.symm⟩
  · exact ⟨(Equiv.swap 0 1), ![1, 1], ![0, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_pp_21.symm⟩
  · exact ⟨(Equiv.swap 0 1), ![1, 1], ![1, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_mp_21.symm⟩
  · exact ⟨(Equiv.swap 0 1), ![1, 1], ![0, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_pm_21.symm⟩
  · exact ⟨(Equiv.swap 0 1), ![1, 1], ![1, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_11_mm_21.symm⟩
  · exact ⟨1, ![1, 2], ![0, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_12_pp_12.symm⟩
  · exact ⟨1, ![1, 2], ![1, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_12_mp_12.symm⟩
  · exact ⟨1, ![1, 2], ![0, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_12_pm_12.symm⟩
  · exact ⟨1, ![1, 2], ![1, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_12_mm_12.symm⟩
  · exact ⟨1, ![2, 1], ![0, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_21_pp_12.symm⟩
  · exact ⟨1, ![2, 1], ![0, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_21_pm_12.symm⟩
  · exact ⟨(Equiv.swap 0 1), ![2, 1], ![0, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_21_pp_21.symm⟩
  · exact ⟨(Equiv.swap 0 1), ![2, 1], ![0, 1], isSymbol_02 _ _ (by decide) (by decide),
      ex39_21_pm_21.symm⟩
  · exact ⟨1, ![2, 2], ![0, 0], isSymbol_02 _ _ (by decide) (by decide),
      ex39_22_pp_12.symm⟩

theorem ex39Pt_mem_0 (j : Fin 17) : ex39Pt 0 ∈ ex39Cone j ↔ 0 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_1 (j : Fin 17) : ex39Pt 1 ∈ ex39Cone j ↔ 1 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_2 (j : Fin 17) : ex39Pt 2 ∈ ex39Cone j ↔ 2 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_3 (j : Fin 17) : ex39Pt 3 ∈ ex39Cone j ↔ 3 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_4 (j : Fin 17) : ex39Pt 4 ∈ ex39Cone j ↔ 4 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_5 (j : Fin 17) : ex39Pt 5 ∈ ex39Cone j ↔ 5 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_6 (j : Fin 17) : ex39Pt 6 ∈ ex39Cone j ↔ 6 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_7 (j : Fin 17) : ex39Pt 7 ∈ ex39Cone j ↔ 7 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_8 (j : Fin 17) : ex39Pt 8 ∈ ex39Cone j ↔ 8 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_9 (j : Fin 17) : ex39Pt 9 ∈ ex39Cone j ↔ 9 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_10 (j : Fin 17) : ex39Pt 10 ∈ ex39Cone j ↔ 10 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_11 (j : Fin 17) : ex39Pt 11 ∈ ex39Cone j ↔ 11 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_12 (j : Fin 17) : ex39Pt 12 ∈ ex39Cone j ↔ 12 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_13 (j : Fin 17) : ex39Pt 13 ∈ ex39Cone j ↔ 13 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_14 (j : Fin 17) : ex39Pt 14 ∈ ex39Cone j ↔ 14 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_mem_15 (j : Fin 17) : ex39Pt 15 ∈ ex39Cone j ↔ 15 = j := by
  fin_cases j <;> norm_num [ex39Pt, ex39Cone, pt02]

theorem ex39Pt_16_eq : ex39Pt 16 = 0 := by
  rw [amb02_eq_zero]; simp [ex39Pt, pt02]

theorem ex39Pt_mem_16 (j : Fin 17) : ex39Pt 16 ∈ ex39Cone j ↔ 16 = j := by
  rw [ex39Pt_16_eq]
  fin_cases j <;> norm_num [ex39Cone]

theorem ex39Pt_mem (i j : Fin 17) : ex39Pt i ∈ ex39Cone j ↔ i = j := by
  fin_cases i
  · exact ex39Pt_mem_0 j
  · exact ex39Pt_mem_1 j
  · exact ex39Pt_mem_2 j
  · exact ex39Pt_mem_3 j
  · exact ex39Pt_mem_4 j
  · exact ex39Pt_mem_5 j
  · exact ex39Pt_mem_6 j
  · exact ex39Pt_mem_7 j
  · exact ex39Pt_mem_8 j
  · exact ex39Pt_mem_9 j
  · exact ex39Pt_mem_10 j
  · exact ex39Pt_mem_11 j
  · exact ex39Pt_mem_12 j
  · exact ex39Pt_mem_13 j
  · exact ex39Pt_mem_14 j
  · exact ex39Pt_mem_15 j
  · exact ex39Pt_mem_16 j

theorem coneFamily_02_subset : coneFamily 0 2 ⊆ range ex39Cone := by
  rintro _ ⟨σ, I, S, hI, rfl⟩
  obtain ⟨i1, i2, rfl⟩ : ∃ a b, I = ![a, b] :=
    ⟨I 0, I 1, by funext t; fin_cases t <;> rfl⟩
  obtain ⟨s1, s2, rfl⟩ : ∃ a b, S = ![a, b] :=
    ⟨S 0, S 1, by funext t; fin_cases t <;> rfl⟩
  have h1 : i1 = 1 ∨ i1 = 2 := by
    have := hI 0; simp only [mem_Icc] at this; simp at this; omega
  have h2 : i2 = 1 ∨ i2 = 2 := by
    have := hI 1; simp only [mem_Icc] at this; simp at this; omega
  rcases perm_fin_two σ with rfl | rfl
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨0, by rw [ex39_11_pp_12]; rfl⟩
          · exact ⟨2, by rw [ex39_11_pm_12]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨1, by rw [ex39_11_mp_12]; rfl⟩
          · exact ⟨3, by rw [ex39_11_mm_12]; rfl⟩
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨8, by rw [ex39_12_pp_12]; rfl⟩
          · exact ⟨10, by rw [ex39_12_pm_12]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨9, by rw [ex39_12_mp_12]; rfl⟩
          · exact ⟨11, by rw [ex39_12_mm_12]; rfl⟩
    · rcases h2 with rfl | rfl
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨12, by rw [ex39_21_pp_12]; rfl⟩
          · exact ⟨13, by rw [ex39_21_pm_12]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨12, by rw [ex39_21_mp_12]; rfl⟩
          · exact ⟨13, by rw [ex39_21_mm_12]; rfl⟩
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨16, by rw [ex39_22_pp_12]; rfl⟩
          · exact ⟨16, by rw [ex39_22_pm_12]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨16, by rw [ex39_22_mp_12]; rfl⟩
          · exact ⟨16, by rw [ex39_22_mm_12]; rfl⟩
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨4, by rw [ex39_11_pp_21]; rfl⟩
          · exact ⟨6, by rw [ex39_11_pm_21]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨5, by rw [ex39_11_mp_21]; rfl⟩
          · exact ⟨7, by rw [ex39_11_mm_21]; rfl⟩
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨8, by rw [ex39_12_pp_21]; rfl⟩
          · exact ⟨9, by rw [ex39_12_pm_21]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨10, by rw [ex39_12_mp_21]; rfl⟩
          · exact ⟨11, by rw [ex39_12_mm_21]; rfl⟩
    · rcases h2 with rfl | rfl
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨14, by rw [ex39_21_pp_21]; rfl⟩
          · exact ⟨15, by rw [ex39_21_pm_21]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨14, by rw [ex39_21_mp_21]; rfl⟩
          · exact ⟨15, by rw [ex39_21_mm_21]; rfl⟩
      · rcases zmod2_cases s1 with rfl | rfl
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨16, by rw [ex39_22_pp_21]; rfl⟩
          · exact ⟨16, by rw [ex39_22_pm_21]; rfl⟩
        · rcases zmod2_cases s2 with rfl | rfl
          · exact ⟨16, by rw [ex39_22_mp_21]; rfl⟩
          · exact ⟨16, by rw [ex39_22_mm_21]; rfl⟩

/-- **Example 3.9** of arXiv:1509.02959: for `d = 0` and `k = 2` the family `𝒞'` of the cones
`C^S_I(σ)` consists of exactly the 17 cones `ex39Cone`. -/
theorem ex39_family : coneFamily 0 2 = range ex39Cone ∧ (coneFamily 0 2).ncard = 17 := by
  have h : coneFamily 0 2 = range ex39Cone :=
    Subset.antisymm coneFamily_02_subset (range_subset_iff.2 ex39Cone_mem)
  refine ⟨h, ?_⟩
  have hinj : Function.Injective ex39Cone := by
    intro i j hij
    have := (ex39Pt_mem i i).2 rfl
    rw [hij, ex39Pt_mem] at this
    exact this
  rw [h, ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The dimensions in Example 3.9: the cones with `I = (1, 1)` have dimension 2, those with
`I = (1, 2)` or `I = (2, 1)` dimension 1, and `I = (2, 2)` gives the origin. -/
theorem ex39_dim (σ : Equiv.Perm (Fin 2)) (S : Fin 2 → ZMod 2) :
    coneDim (cone (d := 0) σ ![1, 1] S) = 2 ∧ coneDim (cone (d := 0) σ ![1, 2] S) = 1 ∧
      coneDim (cone (d := 0) σ ![2, 1] S) = 1 ∧ coneDim (cone (d := 0) σ ![2, 2] S) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [coneDim_cone σ S (isSymbol_02 _ _ (by decide) (by decide))] <;> simp

/-! ### Example 3.10 -/

/-- The permutation `(2143)`. -/
def perm2143 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- **Example 3.10** of arXiv:1509.02959: the stratum of the symbol
`(2143 | 2,3,1,4 | +,−,+,−)` for `d = 2`, `k = 4`. -/
theorem ex310_cone : cone (d := 2) (k := 4) perm2143 ![2, 3, 1, 4] ![0, 1, 0, 1] =
    {x | 0 = x 1 0 ∧ x 1 0 = -x 0 0 ∧ -x 0 0 < x 3 0 ∧ x 3 0 = -x 2 0 ∧
      0 < x 1 1 ∧ x 1 1 = -x 0 1 ∧ x 3 1 = -x 2 1 ∧
      x 1 2 < -x 0 2 ∧ x 3 2 = -x 2 2} := by
  ext x
  simp [cone, LexPos, chain, Fin.forall_fin_succ, signFlip, perm2143,
    Equiv.swap_apply_of_ne_of_ne]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, h6, h7, h8, h9⟩
    exact ⟨by linarith, by linarith, h6, by linarith, h2, by linarith, by linarith, h5,
      by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨by linarith, h5⟩, ⟨⟨by linarith, by linarith⟩, h8⟩, h3, by linarith, by linarith,
      by linarith⟩

/-- **Example 3.10** of arXiv:1509.02959:
`C^{+,−,+,−}_{2,3,1,4}(2143) = C^{+,−,−,+}_{2,3,1,4}(2134)`. -/
theorem ex310_eq : cone (d := 2) (k := 4) perm2143 ![2, 3, 1, 4] ![0, 1, 0, 1] =
    cone (Equiv.swap 0 1) ![2, 3, 1, 4] ![0, 1, 1, 0] := by
  rw [ex310_cone]
  ext x
  simp [cone, LexPos, chain, Fin.forall_fin_succ, signFlip, Equiv.swap_apply_of_ne_of_ne]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨⟨by linarith, h5⟩, ⟨⟨by linarith, by linarith⟩, h8⟩, by linarith, by linarith,
      by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, h6, h7, h8, h9⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, h2, by linarith, by linarith, h5,
      by linarith⟩

/-! ### Example 3.12 -/

section Example312

variable {d k : ℕ}

/-- The column `r − 1` left of the column `r` (and `0` for `r = 0`). -/
def prevCol (r : Fin k) : Fin k := ⟨r - 1, by omega⟩

theorem prevCol_succ {r : Fin k} (hr : (r : ℕ) ≠ 0) : ((prevCol r : ℕ) + 1) = r := by
  simp only [prevCol]
  omega

theorem chain_one_coe (S : Fin k → ZMod 2) (x : Amb d k) (t : Fin k) :
    chain 1 S x t = if (t : ℕ) = 0 then 0 else signFlip (S (prevCol t)) (x (prevCol t)) := by
  split_ifs with h
  · rw [h, chain_zero]
  · rw [← prevCol_succ h, chain_succ]
    rfl

/-- The cones of the identity permutation: `0 <_{i_1} s_1 x_1 <_{i_2} ⋯ <_{i_k} s_k x_k`. -/
theorem mem_cone_one {I : Fin k → ℕ} {S : Fin k → ZMod 2} {x : Amb d k} :
    x ∈ cone 1 I S ↔ ∀ t : Fin k, LexPos (I t) ⇑(signFlip (S t) (x t) -
      if (t : ℕ) = 0 then 0 else signFlip (S (prevCol t)) (x (prevCol t))) := by
  simp only [cone, mem_ofPred_eq]
  refine forall_congr' fun t => ?_
  rw [chain_succ, chain_one_coe]
  rfl

/-- The index `(ℓ + 1, 1, …, 1)` of the stratum `θ` of Example 3.12. -/
def ex312ThetaIdx (ℓ : ℕ) : Fin k → ℕ := fun t => if (t : ℕ) = 0 then ℓ + 1 else 1

/-- The index `(ℓ + 2, 1, …, 1)` of the strata `γ_1`, `γ_2` of Example 3.12. -/
def ex312Idx₁ (ℓ : ℕ) : Fin k → ℕ := fun t => if (t : ℕ) = 0 then ℓ + 2 else 1

/-- The index `(ℓ + 1, 1, …, 1, 2, 1, …, 1)` with `2` at the (`0`-based) position `r ≠ 0`, of
the strata `γ_{2r+1}`, `γ_{2r+2}` of Example 3.12 (the paper's position `r + 1`). -/
def ex312Idx (ℓ : ℕ) (r : Fin k) : Fin k → ℕ :=
  fun t => if (t : ℕ) = 0 then ℓ + 1 else if t = r then 2 else 1

/-- The stratum `θ = D^{+,…,+}_{ℓ+1,1,…,1}(id)` of Example 3.12. -/
def ex312Theta (d ℓ : ℕ) : Set (Amb d k) := cell 1 (ex312ThetaIdx ℓ) 0

/-- The linear subspace `V_1 = {x_{1,1} = ⋯ = x_{ℓ+1,1} = 0}` of Example 3.12. -/
def ex312V₁ (d k ℓ : ℕ) [NeZero k] : Submodule ℝ (Amb d k) where
  carrier := {x | ∀ j : Fin (d + 1), (j : ℕ) ≤ ℓ → x 0 j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := by simp
  smul_mem' c x hx j hj := by simp [hx j hj]

/-- The linear subspace `V_{r+1} = {x_{1,1} = ⋯ = x_{ℓ,1} = 0, x_{1,r} = x_{1,r+1}}` of
Example 3.12, for the (`0`-based) column `r ≠ 0`. -/
def ex312V (d k ℓ : ℕ) [NeZero k] (r : Fin k) : Submodule ℝ (Amb d k) where
  carrier := {x | (∀ j : Fin (d + 1), (j : ℕ) < ℓ → x 0 j = 0) ∧ x (prevCol r) 0 = x r 0}
  add_mem' ha hb := ⟨fun j hj => by simp [ha.1 j hj, hb.1 j hj], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun j _ => by simp, by simp⟩
  smul_mem' c x hx := ⟨fun j hj => by simp [hx.1 j hj], by simp [hx.2]⟩

theorem isSymbol_ex312ThetaIdx {ℓ : ℕ} (hℓ : ℓ ≤ d + 1) :
    IsSymbol d (ex312ThetaIdx (k := k) ℓ) :=
  fun t => by unfold ex312ThetaIdx; split_ifs <;> simp; omega

/-- Example 3.12: `θ` has dimension `N₁ − ℓ`. -/
theorem ex312Theta_dim {ℓ : ℕ} (hℓ : ℓ ≤ d + 1) [NeZero k] :
    cellDim (d := d) (k := k) 1 (ex312ThetaIdx ℓ) 0 = N₁ d k - ℓ := by
  rw [cellDim_eq _ _ (isSymbol_ex312ThetaIdx hℓ), N₁]
  have : ∑ t : Fin k, (ex312ThetaIdx ℓ t - 1) = ℓ := by
    rw [Finset.sum_eq_single (0 : Fin k)]
    · simp [ex312ThetaIdx]
    · intro t _ ht
      have : (t : ℕ) ≠ 0 := fun h => ht (Fin.ext (by simpa using h))
      simp [ex312ThetaIdx, this]
    · simp
  rw [this]

/-- Example 3.12: `θ` is given by `0 <_{ℓ+1} x_1 <_1 x_2 <_1 ⋯ <_1 x_k`. -/
theorem ex312Theta_cone (ℓ : ℕ) [NeZero k] :
    cone (d := d) (k := k) 1 (ex312ThetaIdx ℓ) 0 =
      {x : Amb d k | LexPos (ℓ + 1) ⇑(x 0) ∧
        ∀ r : Fin k, (r : ℕ) ≠ 0 → LexPos 1 ⇑(x r - x (prevCol r))} := by
  ext x
  rw [mem_cone_one]
  simp only [mem_ofPred_eq, Pi.zero_apply, signFlip_zero]
  constructor
  · intro h
    refine ⟨by simpa [ex312ThetaIdx] using h 0, fun r hr => ?_⟩
    simpa [ex312ThetaIdx, hr] using h r
  · rintro ⟨h0, h⟩ t
    by_cases ht : (t : ℕ) = 0
    · have : t = 0 := Fin.ext (by simpa using ht)
      subst this
      simpa [ex312ThetaIdx] using h0
    · simpa [ex312ThetaIdx, ht] using h t ht


theorem isClosed_joinSphere : IsClosed (joinSphere d k) :=
  isClosed_eq TopComb.Hyperoctahedral.continuous_jnK continuous_const

/-- Example 3.12: the boundary of `θ` lies in the union of the linear subspaces `V_1, …, V_k`. -/
theorem ex312Theta_boundary (ℓ : ℕ) [NeZero k] :
    closure (ex312Theta (k := k) d ℓ) \ ex312Theta d ℓ ⊆
      (ex312V₁ d k ℓ : Set (Amb d k)) ∪ ⋃ r : Fin k, ⋃ (_ : (r : ℕ) ≠ 0), (ex312V d k ℓ r : Set _)
    := by
  rintro x ⟨hx, hnot⟩
  have hK : closure (ex312Theta (k := k) d ℓ) ⊆ joinSphere d k ∩
      ({x : Amb d k | ∀ j : Fin (d + 1), (j : ℕ) < ℓ → x 0 j = 0} ∩
        {x | ∀ j : Fin (d + 1), (j : ℕ) = ℓ → 0 ≤ x 0 j} ∩
        {x | ∀ r : Fin k, (r : ℕ) ≠ 0 → x (prevCol r) 0 ≤ x r 0}) := by
    apply closure_minimal
    · rintro y ⟨hy, hs⟩
      rw [ex312Theta_cone] at hy
      obtain ⟨h0, h⟩ := hy
      refine ⟨hs, ⟨fun j hj => h0.1 j (by omega), fun j hj => (h0.2 j (by omega)).le⟩,
        fun r hr => ?_⟩
      have := (h r hr).2 0 (by simp)
      simp only [PiLp.sub_apply] at this
      linarith
    · refine isClosed_joinSphere.inter ((IsClosed.inter ?_ ?_).inter ?_)
      · simp only [ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (by fun_prop) continuous_const
      · simp only [ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (by fun_prop)
      · simp only [ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨hs, ⟨h1, h2⟩, h3⟩ := hK hx
  by_contra hV
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hV
  apply hnot
  refine ⟨?_, hs⟩
  rw [ex312Theta_cone]
  refine ⟨⟨fun j hj => h1 j (by omega), fun j hj => (h2 j (by omega)).lt_of_ne fun h => ?_⟩,
    fun r hr => ⟨fun j hj => by omega, fun j hj => ?_⟩⟩
  · apply hV.1
    intro j' hj'
    rcases hj'.lt_or_eq with hj' | hj'
    · exact h1 j' hj'
    · rw [show j' = j from Fin.ext (by omega)]
      exact h.symm
  · have hj0 : j = 0 := Fin.ext (by simp at hj; omega)
    subst hj0
    simp only [PiLp.sub_apply, sub_pos]
    exact (h3 r hr).lt_of_ne fun h => hV.2 r hr ⟨h1, h⟩

/-- The stratum `γ_1 = D^{+,…,+}_{ℓ+2,1,…,1}(id)` of Example 3.12. -/
def ex312γ₁ (d ℓ : ℕ) : Set (Amb d k) := cell 1 (ex312Idx₁ ℓ) 0

/-- The stratum `γ_2 = D^{−,+,…,+}_{ℓ+2,1,…,1}(id)` of Example 3.12. -/
def ex312γ₂ (d ℓ : ℕ) [NeZero k] : Set (Amb d k) := cell 1 (ex312Idx₁ ℓ) (Pi.single 0 1)

/-- The stratum `γ_{2r+1} = D^{+,…,+}_{ℓ+1,1,…,1,2,1,…,1}(id)` of Example 3.12 (`2` at the
`0`-based position `r`). -/
def ex312γOdd (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) := cell 1 (ex312Idx ℓ r) 0

/-- The stratum `γ_{2r+2} = D^{+,…,+}_{ℓ+1,1,…,1,2,1,…,1}(1, …, r+1, r, …, k)` of Example 3.12
(`2` at the `0`-based position `r`). -/
def ex312γEven (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) :=
  cell (Equiv.swap (prevCol r) r) (ex312Idx ℓ r) 0

/-- The stratum `D^{+,−,+,…,+}_{ℓ+1,2,1,…,1}(id)` of Example 3.12 (`γ_4` for `ℓ ≥ 2`, `γ_{31}`
for `ℓ = 1`), for the column `r = 1` (`0`-based). -/
def ex312γSign (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) := cell 1 (ex312Idx ℓ r) (Pi.single r 1)

/-- The stratum `γ_{33} = D^{−,+,…,+}_{2,2,1,…,1}(2,1,3,…,k)` of Example 3.12 (for `ℓ = 1`),
for the column `r = 1` (`0`-based). -/
def ex312γ₃₃ (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) :=
  cell (Equiv.swap (prevCol r) r) (ex312Idx ℓ r) (Pi.single (prevCol r) 1)

theorem image_wkAct_image (g h : Wk k) (s : Set (Amb d k)) :
    wkAct g '' (wkAct h '' s) = wkAct (g * h) '' s := by
  rw [image_image]
  exact image_congr fun x _ => (isGroupAct_wkAct.mul g h x).symm

theorem prevCol_eq_zero {r : Fin k} [NeZero k] (hr : (r : ℕ) = 1) : prevCol r = 0 :=
  Fin.ext (by simp [prevCol, hr])

/-- Example 3.12: `γ_2 = ε_1 · γ_1`. -/
theorem ex312γ₂_eq (d ℓ : ℕ) [NeZero k] :
    wkAct (Wk.flip 0) '' ex312γ₁ (k := k) d ℓ = ex312γ₂ d ℓ := by
  rw [ex312γ₁, wkAct_flip_image_cell_one, zero_add]
  rfl

/-- Example 3.12: `γ_{2r+2} = τ_{r,r+1} · γ_{2r+1}` (`0`-based columns `r − 1`, `r`). -/
theorem ex312γEven_eq (d ℓ : ℕ) (r : Fin k) :
    wkAct (Wk.perm (Equiv.swap (prevCol r) r)) '' ex312γOdd d ℓ r = ex312γEven d ℓ r := by
  rw [ex312γOdd, wkAct_perm_image_cell, mul_one]
  rfl

/-- Example 3.12: `γ_4 = ε_2 · γ_3` (and `γ_{31} = ε_2 · γ_3` for `ℓ = 1`). -/
theorem ex312γSign_eq (d ℓ : ℕ) (r : Fin k) :
    wkAct (Wk.flip r) '' ex312γOdd d ℓ r = ex312γSign d ℓ r := by
  rw [ex312γOdd, wkAct_flip_image_cell_one, zero_add]
  rfl

/-- Example 3.12: `γ_{33}` is the image of `γ_3` under `τ_{1,2} ε_1 = ε_2 τ_{1,2}` (first `ε_1`,
then `τ_{1,2}`). -/
theorem ex312γ₃₃_eq (d ℓ : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) = 1) :
    wkAct (Wk.perm (Equiv.swap 0 r) * Wk.flip 0) '' ex312γOdd d ℓ r = ex312γ₃₃ d ℓ r ∧
      wkAct (Wk.flip r * Wk.perm (Equiv.swap 0 r)) '' ex312γOdd d ℓ r = ex312γ₃₃ d ℓ r := by
  have h0 := prevCol_eq_zero hr
  constructor
  · rw [← image_wkAct_image, ex312γOdd, wkAct_flip_image_cell_one, wkAct_perm_image_cell,
      mul_one, zero_add, ex312γ₃₃, h0]
  · rw [← image_wkAct_image, ex312γOdd, wkAct_perm_image_cell, wkAct_flip_image_cell, mul_one,
      zero_add, ex312γ₃₃, h0, Equiv.symm_swap, Equiv.swap_apply_right]

/-- The image of `γ_3` under `ε_1 τ_{1,2}` (first `τ_{1,2}`, then `ε_1`) is
`D^{+,−,+,…,+}_{ℓ+1,2,1,…,1}(2,1,3,…,k)`. -/
theorem ex312_flip_perm_image (d ℓ : ℕ) [NeZero k] (r : Fin k) :
    wkAct (Wk.flip 0 * Wk.perm (Equiv.swap 0 r)) '' ex312γOdd d ℓ r =
      cell (Equiv.swap 0 r) (ex312Idx ℓ r) (Pi.single r 1) := by
  rw [← image_wkAct_image, ex312γOdd, wkAct_perm_image_cell, wkAct_flip_image_cell, mul_one,
    zero_add, Equiv.symm_swap, Equiv.swap_apply_left]

theorem ex312γ₁_subset (d ℓ : ℕ) [NeZero k] (S : Fin k → ZMod 2) :
    cell (d := d) 1 (ex312Idx₁ ℓ) S ⊆ ex312V₁ d k ℓ := by
  rintro x ⟨hx, -⟩ j hj
  have := ((mem_cone_one.1 hx 0).1 j (by simp [ex312Idx₁]; omega))
  rcases zmod2_cases (S 0) with h | h <;> simpa [h, signFlip] using this

theorem ex312γOdd_subset (d ℓ : ℕ) [NeZero k] (S : Fin k → ZMod 2) {r : Fin k}
    (hr : (r : ℕ) ≠ 0) (hS : S r = S (prevCol r)) :
    cell (d := d) 1 (ex312Idx ℓ r) S ⊆ ex312V d k ℓ r := by
  rintro x ⟨hx, -⟩
  have h0 := (mem_cone_one.1 hx 0).1
  have hr' := (mem_cone_one.1 hx r).1 0 (by simp [ex312Idx, hr])
  simp only [ex312Idx, Fin.val_zero, ↓reduceIte, hr] at h0 hr'
  constructor
  · intro j hj
    have := h0 j (by omega)
    rcases zmod2_cases (S 0) with h | h <;> simpa [h, signFlip] using this
  · rw [hS] at hr'
    rcases zmod2_cases (S (prevCol r)) with h | h <;> simp [h, signFlip] at hr' <;> linarith

theorem ex312γEven_subset (d ℓ : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) ≠ 0)
    (hℓ : ℓ ≤ 1 ∨ 2 ≤ (r : ℕ)) : ex312γEven d ℓ r ⊆ ex312V d k ℓ r := by
  rw [← ex312γEven_eq]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hy0, hyr⟩ := ex312γOdd_subset d ℓ 0 hr rfl hy
  have hp : (prevCol r : ℕ) = r - 1 := rfl
  rw [wkAct_perm, Equiv.symm_swap]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [Function.comp_apply]
    rcases hℓ with hℓ | hℓ
    · have hj0 : j = 0 := Fin.ext (by rw [show (j : ℕ) = 0 by omega]; rfl)
      have hl : ℓ = 1 := by omega
      subst hj0 hl
      by_cases h0 : (0 : Fin k) = prevCol r
      · rw [h0, Equiv.swap_apply_left, ← hyr, ← h0]
        exact hy0 0 hj
      · have h1 : (0 : Fin k) ≠ r := fun h => hr (by simp [← h])
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        exact hy0 0 hj
    · have h0 : (0 : Fin k) ≠ prevCol r := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have h1 : (0 : Fin k) ≠ r := fun h => hr (by simp [← h])
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      exact hy0 j hj
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hyr.symm

theorem wkAct_flip_mem_ex312V {ℓ : ℕ} [NeZero k] {r : Fin k} (hr : (r : ℕ) = 1) (hℓ : 1 ≤ ℓ)
    {y : Amb d k} (hy : y ∈ ex312V d k ℓ r) : wkAct (Wk.flip r) y ∈ ex312V d k ℓ r := by
  obtain ⟨hy0, hyr⟩ := hy
  have h0 := prevCol_eq_zero hr
  have hr0 : (0 : Fin k) ≠ r := fun h => by simp [← h] at hr
  have hy00 : y 0 0 = 0 := hy0 0 (by simp; omega)
  rw [h0, hy00] at hyr
  rw [wkAct_flip]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [Function.update_of_ne hr0]
    exact hy0 j hj
  · rw [h0, Function.update_of_ne hr0, Function.update_self, hy00]
    simp [← hyr]

theorem ex312γSign_subset (d ℓ : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) = 1) (hℓ : 1 ≤ ℓ) :
    ex312γSign d ℓ r ⊆ ex312V d k ℓ r := by
  rw [← ex312γSign_eq]
  rintro _ ⟨y, hy, rfl⟩
  exact wkAct_flip_mem_ex312V hr hℓ (ex312γOdd_subset d ℓ 0 (by omega) rfl hy)

theorem ex312γ₃₃_subset (d : ℕ) [NeZero k] {r : Fin k} (hr : (r : ℕ) = 1) :
    ex312γ₃₃ d 1 r ⊆ ex312V d k 1 r := by
  have h0 := prevCol_eq_zero hr
  rw [← (ex312γ₃₃_eq d 1 hr).2, ← image_wkAct_image, ← h0, ex312γEven_eq]
  rintro _ ⟨y, hy, rfl⟩
  exact wkAct_flip_mem_ex312V hr le_rfl (ex312γEven_subset d 1 (by omega) (Or.inl le_rfl) hy)

end Example312

end HyperplaneEOT.Strata
