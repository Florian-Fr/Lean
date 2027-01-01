module

public import TopComb.CupAlgorithms.Length
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Alexander–Whitney products on ordered simplicial cochains

For a simplex given by its list of vertices, deleting the first vertex or one of
the remaining vertices gives the recursion for the coboundary. Splitting at the
first vertex or at a remaining vertex gives the recursion for the cup product in
Equation (1) of arXiv:2212.01633. Cochains take values in `ZMod 2`.
-/

@[expose] public section

noncomputable section

open Finsupp
open scoped Classical

namespace TopComb.CupAlgorithms

/-- Coefficient field for the simplicial calculation. -/
abbrev F₂ := ZMod 2

namespace Word

variable {V : Type*}

/-- Evaluation with a fixed first vertex. -/
def prepend (v : V) (f : List V → F₂) (s : List V) := f (v :: s)

/-- The sum over all single deletions. -/
def delta (f : List V → F₂) : List V → F₂
  | [] => 0
  | v :: s => f s + delta (prepend v f) s

/-- The sum over all splits, with the splitting vertex in both factors. -/
def aw (f g : List V → F₂) : List V → F₂
  | [] => 0
  | v :: s => f [v] * g (v :: s) + aw (prepend v f) g s

variable (v : V) (f g h : List V → F₂) (c : F₂) (s : List V)

theorem prepend_add : prepend v (f + g) = prepend v f + prepend v g := rfl

theorem prepend_smul : prepend v (c • f) = c • prepend v f := rfl

theorem delta_add : delta (f + g) s = delta f s + delta g s := by
  induction s generalizing f g with
  | nil => simp [delta]
  | cons a s ih =>
    simp only [delta, prepend_add, ih, Pi.add_apply]
    ring

theorem delta_smul : delta (c • f) s = c * delta f s := by
  induction s generalizing f with
  | nil => simp [delta]
  | cons a s ih =>
    simp only [delta, prepend_smul, ih, Pi.smul_apply, smul_eq_mul, mul_add]

theorem aw_add_left : aw (f + g) h s = aw f h s + aw g h s := by
  induction s generalizing f g with
  | nil => simp [aw]
  | cons a s ih =>
    simp only [aw, prepend_add, ih, Pi.add_apply]
    ring

theorem aw_smul_left : aw (c • f) g s = c * aw f g s := by
  induction s generalizing f with
  | nil => simp [aw]
  | cons a s ih =>
    simp only [aw, prepend_smul, ih, Pi.smul_apply, smul_eq_mul]
    ring

theorem aw_add_right : aw f (g + h) s = aw f g s + aw f h s := by
  induction s generalizing f with
  | nil => simp [aw]
  | cons a s ih =>
    simp only [aw, ih, Pi.add_apply]
    ring

theorem aw_smul_right : aw f (c • g) s = c * aw f g s := by
  induction s generalizing f with
  | nil => simp [aw]
  | cons a s ih =>
    simp only [aw, ih, Pi.smul_apply, smul_eq_mul]
    ring

theorem prepend_delta : prepend v (delta f) = f + delta (prepend v f) := by
  funext s
  rfl

theorem prepend_aw : prepend v (aw f g) = f [v] • prepend v g + aw (prepend v f) g := by
  funext s
  rfl

theorem square : delta (delta f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [delta, prepend_delta, delta_add, ih, add_zero, CharTwo.add_self_eq_zero]

theorem leibniz (hg : g [] = 0) :
    delta (aw f g) s = f [] * g s + aw (delta f) g s + aw f (delta g) s := by
  induction s generalizing f with
  | nil => simp [delta, aw, hg]
  | cons a s ih =>
    simp only [delta, aw, prepend_aw, delta_add, delta_smul, ih, prepend_delta, aw_add_left]
    have hz := CharTwo.add_self_eq_zero (f [] * g (a :: s))
    simp only [prepend]
    linear_combination -hz

theorem delta_congr {f g : List V → F₂} (h : ∀ l : List V, l.Sublist s → f l = g l) :
    delta f s = delta g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    rw [delta, delta, h s (List.sublist_cons_self _ _)]
    exact congrArg (_ + ·) (ih fun l hl => h _ (hl.cons_cons a))

theorem aw_congr {f g f' g' : List V → F₂}
    (hf : ∀ l : List V, l.Sublist s → f l = f' l) (hg : ∀ l : List V, l.Sublist s → g l = g' l) :
    aw f g s = aw f' g' s := by
  induction s generalizing f f' with
  | nil => rfl
  | cons a s ih =>
    rw [aw, aw, hf [a] (List.singleton_sublist.mpr List.mem_cons_self),
      hg _ (List.Sublist.refl _)]
    exact congrArg (_ + ·) (ih (fun l hl => hf _ (hl.cons_cons a)) fun l hl => hg _ (hl.cons a))

/-- A nonzero product term uses a nonempty front and back sharing one vertex. -/
theorem split_of_ne (hne : aw f g s ≠ 0) :
    ∃ a b : List V, a.Sublist s ∧ b.Sublist s ∧ a ≠ [] ∧ b ≠ [] ∧
      f a ≠ 0 ∧ g b ≠ 0 ∧ a.length + b.length = s.length + 1 := by
  induction s generalizing f with
  | nil => exact (hne rfl).elim
  | cons v s ih =>
    rw [aw] at hne
    by_cases h : f [v] * g (v :: s) = 0
    · rw [h, zero_add] at hne
      obtain ⟨a, b, ha, hb, -, hbn, hfa, hgb, he⟩ := ih _ hne
      exact ⟨v :: a, b, ha.cons_cons v, hb.cons v, List.cons_ne_nil _ _, hbn, hfa, hgb,
        by simp only [List.length_cons]; omega⟩
    · exact ⟨[v], v :: s, List.singleton_sublist.mpr List.mem_cons_self, List.Sublist.refl _,
        List.cons_ne_nil _ _, List.cons_ne_nil _ _, left_ne_zero_of_mul h,
        right_ne_zero_of_mul h, by simp [Nat.add_comm]⟩

end Word

end TopComb.CupAlgorithms
