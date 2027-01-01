module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Common

/-!
# Tile slides and exchanges

A placement is an injection into the available sites. The relation
of being connected by slides allows movement along an edge only
when a site at one end is free.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop}

/-- A site carrying no tile. -/
def Free (f : Fin n ↪ α) (x : α) := ∀ i, f i ≠ x

/-- Exchange the contents of two sites. -/
def flipAt (x y : α) (f : Fin n ↪ α) : Fin n ↪ α :=
  f.trans (swap x y).toEmbedding

@[simp] theorem flip_eq (x y : α) (f : Fin n ↪ α) (i : Fin n) :
    flipAt x y f i = swap x y (f i) := rfl

@[simp] theorem flip_self (x : α) (f : Fin n ↪ α) : flipAt x x f = f := by
  ext
  simp

theorem flip_comm (x y : α) (f : Fin n ↪ α) : flipAt x y f = flipAt y x f := by
  unfold flipAt
  rw [swap_comm]

theorem free_iff (x y : α) (f : Fin n ↪ α) (z : α) :
    Free (flipAt x y f) z ↔ Free f (swap x y z) := by
  simp only [Free,flip_eq,ne_eq,swap_apply_eq_iff]

theorem triple {x y z : α} (h : x ≠ z) (hy : y ≠ z) (u : α) :
    swap x y (swap y z (swap x y u)) = swap x z u := by
  simp only [swap_apply_def]
  grind

theorem triple_flip {x y z : α} (h : x ≠ z) (hy : y ≠ z) (f : Fin n ↪ α) :
    flipAt x y (flipAt y z (flipAt x y f)) = flipAt x z f := by
  ext i
  exact triple h hy (f i)

theorem commute {x y a b : α}
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) (f : Fin n ↪ α) :
    flipAt x y (flipAt a b f) = flipAt a b (flipAt x y f) := by
  ext i
  simp only [flip_eq,swap_apply_def]
  grind

/-- Finite sequences of legal slides along edges of the board. -/
inductive Slide (E : α → α → Prop) : (Fin n ↪ α) → (Fin n ↪ α) → Prop where
  | refl (f) : Slide E f f
  | step {f x y} (edge : E x y) (free : Free f x ∨ Free f y) : Slide E f (flipAt x y f)
  | symm {f g} (p : Slide E f g) : Slide E g f
  | trans {f g k} (p : Slide E f g) (q : Slide E g k) : Slide E f k

/-- A pair that can be exchanged for every placement. -/
def Exchange (E : α → α → Prop) (n : ℕ) (x y : α) :=
  ∀ f : Fin n ↪ α, Slide E f (flipAt x y f)

variable {x y z a b : α}

theorem Exchange.refl (x : α) : Exchange E n x x := by
  intro f
  rw [flip_self]
  exact Slide.refl _

theorem Exchange.symm (p : Exchange E n x y) : Exchange E n y x := by
  intro f
  rw [flip_comm]
  exact p f

theorem Exchange.trans (p : Exchange E n x y) (q : Exchange E n y z) :
    Exchange E n x z := by
  by_cases h : x = z
  · subst z
    exact Exchange.refl x
  by_cases hy : y = z
  · subst z
    exact p
  intro f
  rw [← triple_flip h hy]
  exact ((p f).trans (q _)).trans (p _)

theorem all_placements (h : ∀ x y, Exchange E n x y) (f g : Fin n ↪ α) :
    Slide E f g := by
  have hw (s : Finset (Fin n)) : ∃ l, Slide E f l ∧ ∀ i ∈ s, l i = g i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f,Slide.refl _,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨l,hl,he⟩ := ih
      refine ⟨_,hl.trans (h (l i) (g i) l),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hm
      · simp
      have hji : j ≠ i := by rintro rfl; exact hi hm
      rw [flip_eq,swap_apply_of_ne_of_ne (l.injective.ne hji)
        (by rw [he j hm]; exact g.injective.ne hji),he j hm]
  obtain ⟨l,hl,he⟩ := hw Finset.univ
  have heq : l = g := by ext i; exact he i (mem_univ _)
  exact heq ▸ hl

end TopComb.PuzzleStability
