module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TopComb.PosetSorting.EfficientComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Sorting a partially ordered set by comparisons

A comparison tree describes an adaptive sorting procedure for the elements of a set `X`: an inner
node compares two elements `a` and `b`, the two branches belong to the two outcomes `a ≤ b` and
`b ≤ a`, and a leaf names a linear ordering. The procedure sorts a partial ordering `r` if for each
linear extension `s` of `r` the comparisons with the outcomes given by `s` lead to a leaf with the
name `s`. Let `e(r)` be the number of linear extensions of `r`.

* `TopComb.PosetSorting.ComparisonTree.Sorts.exists_logb_le_comparisons`: every tree that sorts `r`
  needs at least `log₂ e(r)` comparisons for some linear extension.
* `TopComb.PosetSorting.exists_sorts_depth_le`: suppose that each partial ordering of `X` that is
  not linear has elements `a`, `b` such that the part of the linear extensions with `a` before `b`
  is at least `δ` and at most `1 - δ`. Then there is a tree of depth at most `⌈log_{1/(1-δ)} e(r)⌉`
  that sorts `r`.
* `TopComb.PosetSorting.exists_sorts_depth_le_logb_two`: `6 log₂ e(r)` comparisons suffice.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

/-- Comparison trees for the elements of `X`. A node `node a b t₁ t₂` compares `a` and `b`; the
procedure goes on with `t₁` if `a ≤ b` and with `t₂` otherwise. A leaf names an ordering. -/
inductive ComparisonTree (X : Type*) where
  /-- The end of the procedure, with the ordering that is found. -/
  | leaf (s : X → X → Prop) : ComparisonTree X
  /-- The comparison of `a` and `b`. -/
  | node (a b : X) (t₁ t₂ : ComparisonTree X) : ComparisonTree X

namespace ComparisonTree

variable {X : Type*}

open Classical in
/-- The name of the leaf that is reached if the outcomes of the comparisons are given by `s`. -/
noncomputable def run : ComparisonTree X → (X → X → Prop) → (X → X → Prop)
  | leaf q, _ => q
  | node a b t₁ t₂, s => if s a b then t₁.run s else t₂.run s

open Classical in
/-- The number of comparisons that are made if the outcomes are given by `s`. -/
noncomputable def comparisons : ComparisonTree X → (X → X → Prop) → ℕ
  | leaf _, _ => 0
  | node a b t₁ t₂, s => (if s a b then t₁.comparisons s else t₂.comparisons s) + 1

/-- The depth of a tree: the largest number of comparisons on a path from the root to a leaf. -/
def depth : ComparisonTree X → ℕ
  | leaf _ => 0
  | node _ _ t₁ t₂ => max t₁.depth t₂.depth + 1

theorem comparisons_le_depth (t : ComparisonTree X) (s : X → X → Prop) :
    t.comparisons s ≤ t.depth := by
  induction t with
  | leaf q => exact le_rfl
  | node a b t₁ t₂ h₁ h₂ =>
    unfold comparisons depth
    split_ifs
    · exact Nat.succ_le_succ (h₁.trans (le_max_left _ _))
    · exact Nat.succ_le_succ (h₂.trans (le_max_right _ _))

/-- If the tree finds the ordering `s` for all `s` in a finite set `S` and makes at most `k`
comparisons, then `S` has at most `2 ^ k` elements. -/
theorem card_le_two_pow (t : ComparisonTree X) (S : Finset (X → X → Prop)) (k : ℕ)
    (h : ∀ s ∈ S, t.run s = s) (hk : ∀ s ∈ S, t.comparisons s ≤ k) : #S ≤ 2 ^ k := by
  classical
  induction t generalizing S k with
  | leaf q =>
    refine (card_le_one.2 fun s hs u hu => ?_).trans Nat.one_le_two_pow
    exact (h s hs).symm.trans (h u hu)
  | node a b t₁ t₂ h₁ h₂ =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
      have := hk s hs
      unfold comparisons at this
      exact ⟨k - 1, by omega⟩
    rw [← card_filter_add_card_filter_not (s := S) (fun s => s a b), pow_succ, mul_two]
    refine Nat.add_le_add (h₁ _ k (fun u hu => ?_) fun u hu => ?_)
      (h₂ _ k (fun u hu => ?_) fun u hu => ?_)
    all_goals
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      have h3 := h u hu1
      have h4 := hk u hu1
      simp only [run, comparisons, hu2, ↓reduceIte] at h3 h4
      first | exact h3 | omega

variable [Fintype X]

/-- The tree `t` sorts the partial ordering `r`: it finds every linear extension of `r`. -/
def Sorts (t : ComparisonTree X) (r : X → X → Prop) : Prop :=
  ∀ s ∈ linearExtensions r, t.run s = s

/-- **The information-theoretic bound.** A tree that sorts `r` makes at least `log₂ e(r)`
comparisons for some linear extension of `r`. -/
theorem Sorts.exists_logb_le_comparisons {t : ComparisonTree X} {r : X → X → Prop}
    [IsPartialOrder X r] (ht : t.Sorts r) :
    ∃ s ∈ linearExtensions r, Real.logb 2 #(linearExtensions r) ≤ t.comparisons s := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image (linearExtensions r) t.comparisons
    (linearExtensions_nonempty r)
  refine ⟨s, hs, ?_⟩
  have h := t.card_le_two_pow _ _ ht hmax
  have h0 : (0 : ℝ) < #(linearExtensions r) := by exact_mod_cast card_linearExtensions_pos r
  rw [Real.logb_le_iff_le_rpow one_lt_two h0, Real.rpow_natCast]
  exact_mod_cast h

/-- The two outcomes of a comparison. -/
theorem sorts_node {t₁ t₂ : ComparisonTree X} {r : X → X → Prop} [IsPreorder X r] {a b : X}
    (h₁ : t₁.Sorts (addPair r a b)) (h₂ : t₂.Sorts (addPair r b a)) : (node a b t₁ t₂).Sorts r := by
  classical
  intro s hs
  have := (mem_linearExtensions.1 hs).1
  unfold run
  split_ifs with h
  · exact h₁ s (by rw [linearExtensions_addPair]; exact mem_filter.2 ⟨hs, h⟩)
  · refine h₂ s ?_
    rw [linearExtensions_addPair]
    exact mem_filter.2 ⟨hs, (total_of s a b).resolve_left h⟩

end ComparisonTree

variable {X : Type*} [Fintype X]

/-- If some, but not all linear extensions of `r` put `a` before `b`, then `a` and `b` are
incomparable. -/
theorem not_rel_of_card_addPair {r : X → X → Prop} [IsPreorder X r] {a b : X}
    (h0 : 0 < #(linearExtensions (addPair r a b)))
    (h1 : #(linearExtensions (addPair r a b)) < #(linearExtensions r)) : ¬ r a b ∧ ¬ r b a := by
  classical
  rw [linearExtensions_addPair] at h0 h1
  obtain ⟨s, hs⟩ := card_pos.1 h0
  obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
  have h2 : ¬ r a b := fun h => by
    rw [filter_true_of_mem fun u hu => (mem_linearExtensions.1 hu).2 a b h] at h1
    exact lt_irrefl _ h1
  refine ⟨h2, fun h => h2 ?_⟩
  obtain ⟨h3, h4⟩ := mem_linearExtensions.1 hs1
  rw [antisymm_of s hs2 (h4 b a h)]
  exact refl_of r b

/-- **Sorting with efficient comparisons.** Let `0 < δ < 1`. Suppose that for each partial ordering
`q` of `X` that is not linear there are `a` and `b` such that the part of the linear extensions of
`q` that puts `a` before `b` is at least `δ` and at most `1 - δ`. Then every partial ordering `r` of
`X` can be sorted with at most `⌈log_{1/(1-δ)} e(r)⌉` comparisons. -/
theorem exists_sorts_depth_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (H : ∀ q : X → X → Prop, IsPartialOrder X q → ¬ IsLinearOrder X q →
      ∃ a b, (#(linearExtensions (addPair q a b)) : ℝ) / #(linearExtensions q) ∈ Set.Icc δ (1 - δ))
    (r : X → X → Prop) [hr : IsPartialOrder X r] :
    ∃ t : ComparisonTree X, t.Sorts r ∧
      t.depth ≤ ⌈Real.logb (1 / (1 - δ)) #(linearExtensions r)⌉₊ := by
  have hδ : 0 < 1 - δ := by linarith
  have hδ1 : 1 < 1 / (1 - δ) := (one_lt_div hδ).2 (by linarith)
  induction h : #(linearExtensions r) using Nat.strong_induction_on generalizing r with
  | _ N ih =>
    subst h
    by_cases hlin : IsLinearOrder X r
    · refine ⟨.leaf r, fun s hs => ?_, Nat.zero_le _⟩
      rw [linearExtensions_eq_singleton, mem_singleton] at hs
      exact hs.symm
    obtain ⟨a, b, h2, h3⟩ := H r hr hlin
    have h4 : (0 : ℝ) < #(linearExtensions r) := by exact_mod_cast card_linearExtensions_pos r
    rw [le_div_iff₀ h4] at h2
    rw [div_le_iff₀ h4] at h3
    have h5 : (0 : ℝ) < #(linearExtensions (addPair r a b)) := (mul_pos h0 h4).trans_le h2
    have h6 : (#(linearExtensions (addPair r a b)) : ℝ) < #(linearExtensions r) :=
      h3.trans_lt (by nlinarith)
    obtain ⟨h7, h8⟩ := not_rel_of_card_addPair (r := r) (by exact_mod_cast h5)
      (by exact_mod_cast h6)
    have h9 : (#(linearExtensions (addPair r a b)) : ℝ) + #(linearExtensions (addPair r b a)) =
        #(linearExtensions r) := by
      have hab : a ≠ b := by
        rintro rfl
        exact h7 (refl_of r a)
      exact_mod_cast card_linearExtensions_addPair_add hab
    have hpo1 := isPartialOrder_addPair h8
    have hpo2 := isPartialOrder_addPair h7
    have key (q : X → X → Prop) [IsPartialOrder X q]
        (hq : (#(linearExtensions q) : ℝ) ≤ (1 - δ) * #(linearExtensions r)) :
        #(linearExtensions q) < #(linearExtensions r) ∧
          ⌈Real.logb (1 / (1 - δ)) #(linearExtensions q)⌉₊ + 1 ≤
            ⌈Real.logb (1 / (1 - δ)) #(linearExtensions r)⌉₊ := by
      have hq0 : (1 : ℝ) ≤ #(linearExtensions q) := by exact_mod_cast card_linearExtensions_pos q
      have hq1 : Real.logb (1 / (1 - δ)) #(linearExtensions q) + 1 ≤
          Real.logb (1 / (1 - δ)) #(linearExtensions r) := by
        have hq2 : Real.logb (1 / (1 - δ)) #(linearExtensions q) + 1 =
            Real.logb (1 / (1 - δ)) (#(linearExtensions q) * (1 / (1 - δ))) := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one hδ1]
        rw [hq2]
        refine Real.logb_le_logb_of_le hδ1 (by positivity) ?_
        rwa [mul_one_div, div_le_iff₀ hδ, mul_comm (#(linearExtensions r) : ℝ)]
      refine ⟨by exact_mod_cast hq.trans_lt (show _ < (#(linearExtensions r) : ℝ) by nlinarith), ?_⟩
      rw [← Nat.ceil_add_one (Real.logb_nonneg hδ1 hq0)]
      exact Nat.ceil_mono hq1
    obtain ⟨h10, h11⟩ := key (addPair r a b) h3
    obtain ⟨h12, h13⟩ := key (addPair r b a) (by linarith)
    obtain ⟨t₁, ht₁, hd₁⟩ := ih _ h10 (addPair r a b) rfl
    obtain ⟨t₂, ht₂, hd₂⟩ := ih _ h12 (addPair r b a) rfl
    refine ⟨.node a b t₁ t₂, ComparisonTree.sorts_node ht₁ ht₂, ?_⟩
    unfold ComparisonTree.depth
    omega

/-- Every partial ordering `r` of a finite set can be sorted with at most `⌈log_{1/(1-δ)} e(r)⌉`
comparisons, where `δ = e⁻²`. -/
theorem exists_sorts_depth_le_exp (r : X → X → Prop) [IsPartialOrder X r] :
    ∃ t : ComparisonTree X, t.Sorts r ∧
      t.depth ≤ ⌈Real.logb (1 / (1 - Real.exp (-2))) #(linearExtensions r)⌉₊ :=
  exists_sorts_depth_le (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by norm_num)) (fun q _ hq => by
    obtain ⟨a, b, -, -, h⟩ := exists_exp_le_card_addPair_div_card hq
    exact ⟨a, b, h⟩) r

/-- Every partial ordering `r` of a finite set can be sorted with at most `6 log₂ e(r)`
comparisons. -/
theorem exists_sorts_depth_le_logb_two (r : X → X → Prop) [IsPartialOrder X r] :
    ∃ t : ComparisonTree X, t.Sorts r ∧ (t.depth : ℝ) ≤ 6 * Real.logb 2 #(linearExtensions r) := by
  obtain ⟨t, ht, hd⟩ := exists_sorts_depth_le_exp r
  refine ⟨t, ht, ?_⟩
  have hd' : (t.depth : ℝ) ≤ ⌈Real.logb (1 / (1 - Real.exp (-2))) #(linearExtensions r)⌉₊ := by
    exact_mod_cast hd
  refine hd'.trans ?_
  rcases (Nat.one_le_iff_ne_zero.2 (card_linearExtensions_pos r).ne').eq_or_lt with h1 | h1
  · simp [← h1]
  have h2 : (2 : ℝ) ≤ #(linearExtensions r) := by exact_mod_cast h1
  have h3 : 1 ≤ Real.logb 2 #(linearExtensions r) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    exact h2
  have h4 : (0.1353 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    have h5 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have h6 := Real.exp_one_lt_d9
    have h7 := Real.exp_pos 1
    nlinarith
  have h5 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  set c := 1 / (1 - Real.exp (-2)) with hc
  have hc1 : 1.1564 ≤ c := by
    rw [hc, le_div_iff₀ (by linarith)]
    linarith
  have hc2 : 2 ≤ c ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc1 5)
  have hc3 : Real.logb c 2 ≤ 5 := by
    rw [Real.logb_le_iff_le_rpow (by linarith) two_pos]
    exact_mod_cast hc2
  have hc4 : 0 ≤ Real.logb c #(linearExtensions r) :=
    Real.logb_nonneg (by linarith) (by linarith)
  have h6 : Real.logb c #(linearExtensions r) =
      Real.logb c 2 * Real.logb 2 #(linearExtensions r) := by
    rw [Real.mul_logb two_ne_zero (by norm_num) (by norm_num)]
  have h7 := (Nat.ceil_lt_add_one hc4).le
  rw [h6] at h7 ⊢
  nlinarith

end TopComb.PosetSorting
