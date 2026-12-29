module

public import TopComb.DenseRips.Threshold
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Limiting and one-dimensional lattice scales

At fixed positive dimension the finite-exponent bounds tend to the exact
threshold of the sup norm. In dimension one that threshold is independent
of the exponent.
-/

@[expose] public section
noncomputable section

open Filter TopComb.Nerve
open scoped ENNReal Topology

namespace TopComb.DenseRips

theorem tendsto_root (x : ℝ) (hx : 0 < x) :
    Tendsto (fun q : ℝ => x ^ q⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := x)).rpow tendsto_inv_atTop_zero (Or.inl hx.ne')

/-- Limit of (1) for fixed positive dimension. -/
theorem tendsto_lpBound (n : ℕ) [NeZero n] :
    Tendsto (fun q : ℝ => lpBound q n) atTop (𝓝 (1 / 2)) := by
  have hn := NeZero.pos n
  have hf := tendsto_root ((n : ℝ) / (n + 1) / 2) (by positivity)
  have hg := (tendsto_root n (by positivity)).div_const 2
  refine ((show min (1 : ℝ) (1/2) = 1/2 by norm_num) ▸ hf.min hg : Tendsto
    (fun q : ℝ => min (((n : ℝ) / (n + 1) / 2) ^ q⁻¹) ((n : ℝ) ^ q⁻¹ / 2)) atTop
    (𝓝 (1 / 2))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  simp only [lpBound, powerBound, momentFactor, min_eq_right (show 1 ≤ q-1 by linarith),
    Real.rpow_one]

/-- The finite-p scales (2) tend to one as p tends to infinity. -/
theorem tendsto_lpScale (n : ℕ) [NeZero n] :
    Tendsto (fun q : ℝ => lpScale q n) atTop (𝓝 1) := by
  have hn := NeZero.pos n
  have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_lpBound n)).const_mul 2
  have h := (tendsto_root n (by positivity)).div hd (by norm_num)
  norm_num [lpScale, one_div] at h ⊢
  exact h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {δ r : ℝ}

/-- **Corollary 20 of arXiv:2406.08664**, finite exponents. -/
theorem open_lp (hp : p ≠ ∞) {Y : Set (Space p n)} (h : Covers Y δ)
    (hr : δ / (1 - lpBound p.toReal n) < r) :
    ContractibleSpace (Poly (vietorisRipsLt Y r)) :=
  open_contractible h ((div_le_div_of_nonneg_left h.nonneg
    (sub_pos.mpr (lpBound_lt_one hp n)) (sub_le_sub_left (jung_lp hp n) _)).trans_lt hr)

/-- **Corollary 20 of arXiv:2406.08664**, sup norm. -/
theorem open_top [NeZero n] {Y : Set (Space ∞ n)} (h : Covers Y δ) (hr : 2 * δ < r) :
    ContractibleSpace (Poly (vietorisRipsLt Y r)) := by
  apply open_contractible h
  rw [jung_top, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
  linarith

/-- **Corollary 29 of arXiv:2406.08664**, dimension one. -/
theorem grid_line (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) :
    (ContractibleSpace (Poly (vietorisRipsLt (grid p 1) r)) ↔ 1 < r) ∧
    (ContractibleSpace (Poly (vietorisRipsLe (grid p 1) r)) ↔ 1 ≤ r) := by
  by_cases hp : p = ∞
  · subst p
    exact grid_top _ _
  have h : Covers (grid p 1) (1 / 2) := by simpa using covers_grid hp 1
  refine ⟨⟨open_necessary, fun hr => open_dimension h ?_⟩, ⟨closed_necessary, fun hr =>
    closed_dimension h (grid_locallyFinite _ _) ?_⟩⟩ <;> norm_num [rank_space] <;> linarith

end TopComb.DenseRips
