module

public import TopComb.Convex.MiddleHyperplanes
public import TopComb.PosetSorting.BalancedComparison
import Mathlib.Tactic

/-!
# Chapter 12: The constant of the efficient comparison theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3, pp. 303–308.

An ordering of a finite set `X` is a relation `r : X → X → Prop`. `linearExtensions r` is the finite
set of its linear extensions, `addPair r a b` is the ordering `r + (a, b)`, and `height r a` is the
mean of the positions of `a` in the linear extensions of `r`. A sorting procedure is a
`ComparisonTree`. -/

public section

open Finset MeasureTheory TopComb.PosetSorting

namespace LecturesOnDiscreteGeometry

variable {X : Type*} [Fintype X]

/-- **Theorem 12.3.1** (p. 303) with the constant `δ = 1 / (2e) ≈ 0.184` of the proof in the book.
If the partial ordering `r` of a finite set is not linear, then there are elements `a` and `b` with
`δ ≤ e(r + (a, b)) / e(r) ≤ 1 - δ`. -/
theorem theorem_12_3_1_constant (r : X → X → Prop) [IsPartialOrder X r] (hr : ¬ IsLinearOrder X r) :
    ∃ a b,
      1 / (2 * Real.exp 1) ≤ (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∧
      (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ≤
        1 - 1 / (2 * Real.exp 1) := by
  obtain ⟨a, b, -, -, h⟩ := exists_card_addPair_div_card_mem_Icc_exp_one hr
  exact ⟨a, b, h⟩

/-- **Sorting with the constant of the book** (p. 303). Every partial ordering `r` of a finite set
can be sorted with at most `⌈log_{1/(1-δ)} e(r)⌉` comparisons, where `δ = 1 / (2e)`, and with at
most `⌈(7/2) log₂ e(r)⌉` comparisons. -/
theorem page_303_sorting_constant (r : X → X → Prop) [IsPartialOrder X r] :
    (∃ t : ComparisonTree X, t.Sorts r ∧
      t.depth ≤ ⌈Real.logb (1 / (1 - 1 / (2 * Real.exp 1))) #(linearExtensions r)⌉₊) ∧
    ∃ t : ComparisonTree X, t.Sorts r ∧ t.depth ≤ ⌈7 / 2 * Real.logb 2 #(linearExtensions r)⌉₊ :=
  ⟨exists_sorts_depth_le_exp_one r, exists_sorts_depth_le_ceil_logb_two r⟩

/-- **Close heights** (p. 305), with the constant `1 / (2e)`. For different elements `a` and `b`
whose heights differ by less than `1` the comparison of `a` and `b` satisfies the inequalities of
Theorem 12.3.1. -/
theorem page_305_close_heights_constant (r : X → X → Prop) [IsPartialOrder X r] {a b : X}
    (hab : a ≠ b) (h : |height r a - height r b| < 1) :
    (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∈
      Set.Icc (1 / (2 * Real.exp 1)) (1 - 1 / (2 * Real.exp 1)) :=
  card_addPair_div_card_mem_Icc_exp_one hab h

/-- **The geometric part of the proof** (pp. 305–308). Let `P` be a compact convex set in the space
`ℝ^X` of dimension `n`, and let `φ` be a linear form that maps `P` onto `[-1, 1]` and whose value at
the centre of gravity of `P` lies between `-1 / (n + 1)` and `1 / (n + 1)`. The hyperplane `{φ = 0}`
divides `P` into two parts, and each of them has at least the part `1 / (2e)` of the volume of
`P`. -/
theorem page_306_convex_bodies {P : Set (X → ℝ)} (hP : Convex ℝ P) (hPc : IsCompact P)
    (φ : (X → ℝ) →ₗ[ℝ] ℝ) (hφ : φ '' P = Set.Icc (-1) 1)
    (hc : |φ (⨍ x in P, x)| ≤ 1 / ((Fintype.card X : ℝ) + 1)) :
    1 / (2 * Real.exp 1) * volume.real P ≤ volume.real {x ∈ P | φ x ≤ 0} ∧
    1 / (2 * Real.exp 1) * volume.real P ≤ volume.real {x ∈ P | 0 ≤ φ x} := by
  have hne : Fintype.card X ≠ 0 := by
    intro h
    have := Fintype.card_eq_zero_iff.1 h
    obtain ⟨x, -, hx⟩ : (1 : ℝ) ∈ φ '' P := hφ ▸ by norm_num
    rw [Subsingleton.elim x 0, map_zero] at hx
    exact zero_ne_one hx
  have hδ : 1 / (2 * Real.exp 1) * volume.real P ≤
      1 / 2 * (1 - 1 / (Fintype.card X : ℝ)) ^ (Fintype.card X - 1) * volume.real P := by
    rw [← one_div_mul_one_div]
    gcongr
    exact one_div_exp_one_le_pow (Nat.one_le_iff_ne_zero.2 hne)
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  refine ⟨?_, hδ.trans (TopComb.half_mul_pow_mul_volume_pi_le hP hPc φ hφ (by rwa [neg_div]))⟩
  have h3 : (-φ) '' P = Set.Icc (-1) 1 := by
    have : (-φ) '' P = Neg.neg '' (φ '' P) := by rw [Set.image_image]; rfl
    rw [this, hφ]
    simp
  have h4 := TopComb.half_mul_pow_mul_volume_pi_le hP hPc (-φ) h3 (by
    rw [LinearMap.neg_apply, neg_div]
    exact neg_le_neg h2)
  simp only [LinearMap.neg_apply, Left.nonneg_neg_iff] at h4
  exact hδ.trans h4

end LecturesOnDiscreteGeometry
