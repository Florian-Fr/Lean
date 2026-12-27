module

public import TopComb.PosetSorting.ComparisonTrees
import Mathlib.Tactic

/-!
# Chapter 12: Sorting partially ordered sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3, pp. 302–308.

An ordering of a finite set `X` is a relation `r : X → X → Prop`. `linearExtensions r` is the finite
set of its linear extensions, `addPair r a b` is the ordering `r + (a, b)`, and `height r a` is the
mean of the positions of `a` in the linear extensions of `r`. A sorting procedure is a
`ComparisonTree`: `t.Sorts r` says that `t` finds every linear extension `s` of `r` from comparisons
with the outcomes given by `s`, `t.comparisons s` is the number of comparisons for `s`, and
`t.depth` is the largest number of comparisons. -/

public section

open Finset TopComb.PosetSorting

open scoped Nat

namespace LecturesOnDiscreteGeometry

variable {X : Type*} [Fintype X]

/-- **Linear extensions** (pp. 302–303). The set `E(r)` of the linear extensions of a partial
ordering `r` of a finite set consists of the linear orderings that contain `r`. It is not empty, and
it has only one element if and only if `r` is linear. For the ordering without comparable elements
of a set of `n` elements it has `n!` elements. -/
theorem page_303_linear_extensions (r : X → X → Prop) [IsPartialOrder X r] :
    (∀ s, s ∈ linearExtensions r ↔ IsLinearOrder X s ∧ ∀ a b, r a b → s a b) ∧
    1 ≤ #(linearExtensions r) ∧ (#(linearExtensions r) = 1 ↔ IsLinearOrder X r) ∧
    #(linearExtensions (Eq : X → X → Prop)) = (Fintype.card X)! :=
  ⟨fun _ => mem_linearExtensions, card_linearExtensions_pos r, card_linearExtensions_eq_one_iff,
    card_linearExtensions_eq⟩

/-- **The outcome of a comparison** (p. 303). The ordering `r + (a, b)` is the transitive closure of
the relation `r ∪ {(a, b)}`. If `a` and `b` are incomparable, then `r + (a, b)` and `r + (b, a)` are
partial orderings, and `e(r + (a, b)) + e(r + (b, a)) = e(r)` for the numbers of linear
extensions. -/
theorem page_303_add_pair (r : X → X → Prop) [IsPartialOrder X r] (a b : X) :
    addPair r a b = Relation.TransGen (fun x y => r x y ∨ x = a ∧ y = b) ∧
    (¬ r a b → ¬ r b a → IsPartialOrder X (addPair r a b) ∧ IsPartialOrder X (addPair r b a) ∧
      #(linearExtensions (addPair r a b)) + #(linearExtensions (addPair r b a)) =
        #(linearExtensions r)) := by
  refine ⟨transGen_eq_addPair.symm, fun h1 h2 => ⟨isPartialOrder_addPair h2,
    isPartialOrder_addPair h1, card_linearExtensions_addPair_add ?_⟩⟩
  rintro rfl
  exact h1 (refl_of r a)

/-- **The lower bound for sorting** (p. 303). Every sorting procedure for the partial ordering `r`
needs at least `log₂ e(r)` comparisons for some linear extension of `r`. -/
theorem page_303_lower_bound (r : X → X → Prop) [IsPartialOrder X r] (t : ComparisonTree X)
    (ht : t.Sorts r) :
    ∃ s ∈ linearExtensions r, Real.logb 2 #(linearExtensions r) ≤ t.comparisons s :=
  ht.exists_logb_le_comparisons

/-- **Theorem 12.3.1** (p. 303), the efficient comparison theorem, with the constant `δ = e⁻² ≈
0.135`. If the partial ordering `r` of a finite set is not linear, then there are elements `a` and
`b` with `δ ≤ e(r + (a, b)) / e(r) ≤ 1 - δ`. -/
theorem theorem_12_3_1 (r : X → X → Prop) [IsPartialOrder X r] (hr : ¬ IsLinearOrder X r) :
    ∃ a b, Real.exp (-2) ≤ (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∧
      (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ≤ 1 - Real.exp (-2) := by
  obtain ⟨a, b, -, -, h⟩ := exists_exp_le_card_addPair_div_card hr
  exact ⟨a, b, h⟩

/-- **Sorting by efficient comparisons** (p. 303). (1) Let `0 < δ < 1` be a constant such that each
partial ordering `q` of `X` that is not linear has elements `a` and `b` with `δ ≤ e(q + (a, b)) /
e(q) ≤ 1 - δ`. Then every partial ordering `r` of `X` can be sorted with at most `⌈log_{1/(1-δ)}
e(r)⌉` comparisons. (2) This holds with `δ = e⁻²`. (3) At most `6 log₂ e(r)` comparisons are enough.
-/
theorem page_303_sorting (r : X → X → Prop) [IsPartialOrder X r] :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      (∀ q : X → X → Prop, IsPartialOrder X q → ¬ IsLinearOrder X q →
        ∃ a b, (#(linearExtensions (addPair q a b)) : ℝ) / #(linearExtensions q) ∈
          Set.Icc δ (1 - δ)) →
      ∃ t : ComparisonTree X, t.Sorts r ∧
        t.depth ≤ ⌈Real.logb (1 / (1 - δ)) #(linearExtensions r)⌉₊) ∧
    (∃ t : ComparisonTree X, t.Sorts r ∧
      t.depth ≤ ⌈Real.logb (1 / (1 - Real.exp (-2))) #(linearExtensions r)⌉₊) ∧
    ∃ t : ComparisonTree X, t.Sorts r ∧ (t.depth : ℝ) ≤ 6 * Real.logb 2 #(linearExtensions r) :=
  ⟨fun _ h0 h1 H => exists_sorts_depth_le h0 h1 H r, exists_sorts_depth_le_exp r,
    exists_sorts_depth_le_logb_two r⟩

/-- **Sorting without information** (p. 302). For a set of `n` elements without given comparisons
every sorting procedure needs at least `n log₂ (n / e)` comparisons for some linear ordering, and
there is a procedure with at most `6 n log₂ n` comparisons. -/
theorem page_302_sorting_without_information :
    (∀ t : ComparisonTree X, t.Sorts Eq → ∃ s, IsLinearOrder X s ∧
      Fintype.card X * Real.logb 2 (Fintype.card X / Real.exp 1) ≤ t.comparisons s) ∧
    ∃ t : ComparisonTree X, t.Sorts Eq ∧
      (t.depth : ℝ) ≤ 6 * (Fintype.card X * Real.logb 2 (Fintype.card X)) := by
  have : IsPartialOrder X Eq := { trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  set n := Fintype.card X
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  constructor
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht.exists_logb_le_comparisons
    refine ⟨s, (mem_linearExtensions.1 hs).1, le_trans ?_ h⟩
    rw [card_linearExtensions_eq]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [n, h0]
    have h0' : (0 : ℝ) < n := by exact_mod_cast h0
    rw [← Real.logb_pow]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    have h1 := Real.pow_div_factorial_le_exp (n : ℝ) h0'.le n
    rw [div_le_iff₀ hn] at h1
    rwa [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _), mul_comm]
  · obtain ⟨t, ht, hd⟩ := exists_sorts_depth_le_logb_two (Eq : X → X → Prop)
    refine ⟨t, ht, hd.trans ?_⟩
    rw [card_linearExtensions_eq, ← Real.logb_pow]
    gcongr
    · exact one_lt_two
    · exact_mod_cast Nat.factorial_le_pow n

/-- **The constant `1/3`** (p. 303). Let `r` be the ordering of three elements `0`, `1`, `2` in
which `0 < 1` is the only relation between different elements. It has three linear extensions, and
for a real number `δ` there are `a` and `b` with `δ ≤ e(r + (a, b)) / e(r) ≤ 1 - δ` if and only if
`δ ≤ 1/3`. So the constant of Theorem 12.3.1 is at most `1/3`. -/
theorem page_303_one_third (r : Fin 3 → Fin 3 → Prop) (hr : ∀ x y, r x y ↔ x = y ∨ x = 0 ∧ y = 1) :
    #(linearExtensions r) = 3 ∧ ∀ δ : ℝ,
      (∃ a b, δ ≤ (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∧
        (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ≤ 1 - δ) ↔ δ ≤ 1 / 3 := by
  have h0 : IsPartialOrder (Fin 3) Eq :=
    { trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
  have h1 : r = addPair Eq 0 1 := by
    ext x y
    rw [hr]
    exact or_congr Iff.rfl (and_congr Iff.rfl eq_comm)
  have hpo : IsPartialOrder (Fin 3) r := h1 ▸ isPartialOrder_addPair (by decide)
  have h2 : #(linearExtensions r) = 3 := by
    have h3 := card_linearExtensions_addPair_add (r := (Eq : Fin 3 → Fin 3 → Prop))
      (a := 0) (b := 1) (by decide)
    have h4 : #(linearExtensions (addPair (Eq : Fin 3 → Fin 3 → Prop) 0 1)) =
        #(linearExtensions (addPair (Eq : Fin 3 → Fin 3 → Prop) 1 0)) :=
      card_linearExtensions_congr (Equiv.swap 0 1) (by unfold addPair; decide)
    rw [card_linearExtensions_eq, Fintype.card_fin, ← h4, ← h1] at h3
    have h5 : 3 ! = 6 := rfl
    omega
  refine ⟨h2, fun δ => ?_⟩
  rw [h2]
  constructor
  · rintro ⟨a, b, h3, h4⟩
    by_contra! h5
    have h6 : (1 : ℝ) < #(linearExtensions (addPair r a b)) := by
      push_cast at h3
      linarith
    have h7 : (#(linearExtensions (addPair r a b)) : ℝ) < 2 := by
      push_cast at h4
      linarith
    have h8 : 1 < #(linearExtensions (addPair r a b)) := by exact_mod_cast h6
    have h9 : #(linearExtensions (addPair r a b)) < 2 := by exact_mod_cast h7
    omega
  · intro hδ
    have h3 : ¬ r 0 2 := by rw [hr]; decide
    have h4 : ¬ r 2 0 := by rw [hr]; decide
    have := isPartialOrder_addPair h3
    have := isPartialOrder_addPair h4
    have h5 := card_linearExtensions_pos (addPair r 0 2)
    have h6 := card_linearExtensions_pos (addPair r 2 0)
    have h7 := card_linearExtensions_addPair_add (r := r) (a := 0) (b := 2) (by decide)
    have h8 : (1 : ℝ) ≤ #(linearExtensions (addPair r 0 2)) := by exact_mod_cast h5
    have h9 : (#(linearExtensions (addPair r 0 2)) : ℝ) ≤ 2 := by
      have : #(linearExtensions (addPair r 0 2)) ≤ 2 := by omega
      exact_mod_cast this
    refine ⟨0, 2, ?_, ?_⟩ <;> push_cast <;> linarith

/-- **Heights** (pp. 304–305). The position of `a` in an ordering `s` is the number of the elements
`x` with `x ≤ a`, and the height of `a` in a partial ordering is the mean of the positions of `a` in
the linear extensions. For a linear ordering the height is the position. -/
theorem page_305_height (r : X → X → Prop) (a : X) :
    (∀ s : X → X → Prop, position s a = Nat.card {x | s x a}) ∧
    height r a = (∑ s ∈ linearExtensions r, (position s a : ℝ)) / #(linearExtensions r) ∧
    (IsLinearOrder X r → height r a = position r a) := by
  classical
  refine ⟨fun s => ?_, rfl, fun _ => height_eq_position a⟩
  rw [position, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

/-- **Heights and comparisons** (p. 305), with Exercise 12.3.1. (1) If a partial ordering `r` of a
finite set is not linear, then there are two different elements whose heights differ by less than
`1`. (2) Any two such elements `a` and `b` are incomparable, and `e⁻² ≤ e(r + (a, b)) / e(r) ≤ 1 -
e⁻²`. -/
theorem page_305_close_heights (r : X → X → Prop) [IsPartialOrder X r] :
    (¬ IsLinearOrder X r → ∃ a b, a ≠ b ∧ |height r a - height r b| < 1) ∧
    ∀ a b, a ≠ b → |height r a - height r b| < 1 → ¬ r a b ∧ ¬ r b a ∧
      (#(linearExtensions (addPair r a b)) : ℝ) / #(linearExtensions r) ∈
        Set.Icc (Real.exp (-2)) (1 - Real.exp (-2)) := by
  refine ⟨exists_abs_height_sub_lt_one, fun a b hab h => ?_⟩
  obtain ⟨h1, h2⟩ := not_rel_of_abs_height_sub_lt_one hab h
  exact ⟨h1, h2, card_addPair_div_card_mem_Icc hab h⟩

end LecturesOnDiscreteGeometry
