module

public import TopComb.KSets.MiddleLevel
public import TopComb.KSets.TothConstruction
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Chapter 11: Sets with `n e^(c √(log n))` halving edges

J. Matoušek, *Lectures on Discrete Geometry*, Section 11.2, pp. 274–276: the construction of
G. Tóth.

An arrangement of lines in `ℝ² = EuclideanSpace ℝ (Fin 2)` is given by affine forms `f i`, the line
with the index `i` is the set `f i = 0`. The second coordinate is the height, and `IsNonvertical`
means that no line is vertical. A point `v` is a vertex if two of the lines contain it, that is, if
the set `zeroIndices f v` has two elements. The number `level f (up 1) v` counts the lines strictly
below `v`, and the middle level of `n` lines, `n` even, is the level `n / 2 - 1`. The number
`maxHalvingFacets 2 n` is `HFAC_2(n)`, the largest number of halving edges of `n` points in general
position in the plane. The logarithm is the natural logarithm. The number `m.choose 2` is
`1 + 2 + ⋯ + (m - 1)`.
-/

public section

open Finset EuclideanSpace TopComb TopComb.AffineArrangement TopComb.KSets TopComb.Vertical
open Filter Asymptotics

namespace LecturesOnDiscreteGeometry

/-- **The construction of Tóth** (pp. 274–276). For every `m` there are
`n_m = 2 · 6^m · 8^(1 + 2 + ⋯ + (m - 1))` nonvertical lines in general position in the plane and a
set `V` of `f_m = 8^m · 8^(1 + 2 + ⋯ + (m - 1))` vertices of the middle level, that is, the level
`n_m / 2 - 1`, such that every line contains at most `D_m = 8^m` points of `V`. -/
theorem page_276_lines (m : ℕ) :
    ∃ (f : Fin (2 * 6 ^ m * 8 ^ m.choose 2) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
      (V : Set (EuclideanSpace ℝ (Fin 2))),
      AffineArrangement.IsNonvertical f (up 1) ∧ IsGeneralPosition f ∧
      (∀ v ∈ V, #(zeroIndices f v) = 2 ∧ level f (up 1) v = 6 ^ m * 8 ^ m.choose 2 - 1) ∧
      V.ncard = 8 ^ m * 8 ^ m.choose 2 ∧ ∀ i, {v ∈ V | f i v = 0}.ncard ≤ 8 ^ m := by
  obtain ⟨l, E, hl, hE, hf, hD⟩ := exists_lines_toth m
  have hk : Fintype.card (Fin (2 * 6 ^ m * 8 ^ m.choose 2)) =
      2 * (6 ^ m * 8 ^ m.choose 2 - 1) + (1 + 1) := by
    have : 0 < 6 ^ m * 8 ^ m.choose 2 := by positivity
    rw [Fintype.card_fin, mul_assoc]
    omega
  have h := bijOn_zeroIndices_halvingFacets hl.inGeneralPosition
    (inGeneralPosition_projection hl.1) hk
  set f := dualForms fun i => pointOfLine (l i)
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {v | (#(zeroIndices f v) = 2 ∧
    level f (up 1) v = 6 ^ m * 8 ^ m.choose 2 - 1) ∧ zeroIndices f v ∈ E}
  have hV : Set.InjOn (zeroIndices f) V := h.injOn.mono fun v hv => hv.1
  refine ⟨f, V, isNonvertical_verticalForm (d := 1) _,
    linesInGeneralPosition_iff_isGeneralPosition.1 hl, fun v hv => hv.1, ?_, fun i => ?_⟩
  · have h1 : zeroIndices f '' V = E := by
      refine Set.Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hv.2) fun e he => ?_
      obtain ⟨v, hv, rfl⟩ := h.surjOn (hE he)
      exact ⟨v, ⟨hv, he⟩, rfl⟩
    rw [← hV.ncard_image, h1, Set.ncard_coe_finset, hf]
  · refine le_trans ?_ (hD i)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn (zeroIndices f)
      (fun v hv => mem_coe.2 (mem_filter.2 ⟨hv.1.2, (mem_zeroIndices).2 hv.2⟩))
      (hV.mono fun v hv => hv.1) (Set.toFinite _)

/-- **Sets with `n e^(c √(log n))` halving edges** (pp. 274–276). For the numbers
`n = 2 · 6^m · 8^(1 + 2 + ⋯ + (m - 1))` of the construction there are `n` points in general position
in the plane with at least `(n / 2) (4 / 3)^m` halving edges. For every even `n` there are `n`
points in general position in the plane with at least `n e^(√(log n) / 5) / 8` halving edges. -/
theorem page_276_halving_edges :
    (∀ m : ℕ, ∃ p : Fin (2 * 6 ^ m * 8 ^ m.choose 2) → EuclideanSpace ℝ (Fin 2),
      InGeneralPosition p ∧
        ((2 * 6 ^ m * 8 ^ m.choose 2 : ℕ) : ℝ) / 2 * (4 / 3) ^ m ≤ (halvingFacets p).ncard) ∧
    ∀ n : ℕ, Even n → ∃ p : Fin n → EuclideanSpace ℝ (Fin 2), InGeneralPosition p ∧
      n * Real.exp (Real.sqrt (Real.log n) / 5) / 8 ≤ (halvingFacets p).ncard := by
  refine ⟨fun m => ?_, fun n hn => ?_⟩
  · obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq 2 (2 * 6 ^ m * 8 ^ m.choose 2)
    refine ⟨p, hp, ?_⟩
    have h1 : ((8 ^ m * 8 ^ m.choose 2 : ℕ) : ℝ) ≤ (halvingFacets p).ncard :=
      Nat.cast_le.2 (h ▸ pow_mul_pow_le_maxHalvingFacets m)
    have h2 : (6 : ℝ) ^ m * (4 / 3) ^ m = 8 ^ m := by
      rw [← mul_pow]
      norm_num
    refine le_trans (le_of_eq ?_) h1
    push_cast
    rw [← h2]
    ring
  · obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq 2 n
    refine ⟨p, hp, ?_⟩
    rw [h, div_le_iff₀ (by norm_num), mul_comm _ (8 : ℝ)]
    exact mul_exp_sqrt_log_le hn

/-- **The lower bound for `HFAC_2(n)`** (p. 274): there is a constant `c > 0` such that
`HFAC_2(n) ≥ n e^(c √(log n))` for all sufficiently large even `n`. -/
theorem page_274_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    n * Real.exp (c * Real.sqrt (Real.log n)) ≤ maxHalvingFacets 2 n := by
  refine ⟨1 / 10, by norm_num, eventually_mul_exp_sqrt_log_le.mono fun n h hn => ?_⟩
  rw [one_div_mul_eq_div]
  exact h hn

/-- **The size of the bound** (p. 274): for every `c > 0` the number `n e^(c √(log n))` is of
smaller order than `n^(1 + δ)` for every `δ > 0`, and of larger order than `n (log n)^C` for every
`C`. -/
theorem page_274_growth {c : ℝ} (hc : 0 < c) :
    (∀ δ : ℝ, 0 < δ → (fun n : ℕ => n * Real.exp (c * Real.sqrt (Real.log n))) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 + δ)) ∧
    ∀ C : ℝ, (fun n : ℕ => n * Real.log n ^ C) =o[atTop]
      fun n : ℕ => n * Real.exp (c * Real.sqrt (Real.log n)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt := Real.tendsto_sqrt_atTop.comp hlog
  refine ⟨fun δ hδ => ?_, fun C => ?_⟩
  · have h1 : (fun n : ℕ => (n : ℝ) ^ (1 + δ)) =ᶠ[atTop]
        fun n : ℕ => n * Real.exp (δ * Real.log n) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [Real.rpow_add hn, Real.rpow_one, Real.rpow_def_of_pos hn, mul_comm δ]
    refine IsLittleO.trans_eventuallyEq ((isBigO_refl _ _).mul_isLittleO ?_) h1.symm
    rw [Real.isLittleO_exp_comp_exp_comp]
    have h2 : Tendsto (fun t : ℝ => t * (δ * t - c)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀
        (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hδ))
    refine (h2.comp hsqrt).congr fun n => ?_
    have h3 := Real.mul_self_sqrt (Real.log_natCast_nonneg n)
    simp only [Function.comp_apply]
    linear_combination δ * h3
  · refine (isBigO_refl _ _).mul_isLittleO ?_
    have h1 := (isLittleO_rpow_exp_pos_mul_atTop (2 * C) hc).comp_tendsto hsqrt
    refine h1.congr (fun n => ?_) fun n => rfl
    have h3 := Real.sq_sqrt (Real.log_natCast_nonneg n)
    simp only [Function.comp_apply]
    rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, h3]

end LecturesOnDiscreteGeometry
