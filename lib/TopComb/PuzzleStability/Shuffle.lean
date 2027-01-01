module

public import TopComb.PuzzleStability.Rightmost

/-!
# Intersections of rightmost loci

A shuffle is a strict total order on the disjoint union of the
two lists, extending each list order. The vertical coordinates
determine the unique compatible shuffle.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

variable {r : ℕ} (d : Fin r ↪ Fin n)

/-- An interlacing of two ordered lists. -/
structure Shuffle (m r : ℕ) where
  /-- Strict order from top to bottom. -/
  earlier : Fin m ⊕ Fin r → Fin m ⊕ Fin r → Prop
  irrefl : ∀ x, ¬earlier x x
  compare : ∀ x y, earlier x y ∨ x = y ∨ earlier y x
  trans : ∀ x y z, earlier x y → earlier y z → earlier x z
  left : ∀ x y : Fin m, x < y → earlier (.inl x) (.inl y)
  right : ∀ x y : Fin r, x < y → earlier (.inr x) (.inr y)

/-- Labels from the disjoint lists in either order. -/
def both := Sum.elim l d

theorem both_injective (hd : ∀ i j, l i ≠ d j) : Function.Injective (both l d) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (l.injective he)
  · exact (hd i j he).elim
  · exact (hd j i he.symm).elim
  exact congrArg Sum.inr (d.injective he)

/-- The locus for a shuffle of the rightmost labels. -/
def Locus (p : Layout n) (s : Shuffle m r) :=
  (∀ x j, (p j).1 ≤ (p (both l d x)).1) ∧
  ∀ x y, s.earlier x y ↔ (p (both l d y)).2 < (p (both l d x)).2

theorem intersection (hd : ∀ i j, l i ≠ d j) (p : Points n) :
    Rightmost l p.val ∧ Rightmost d p.val ↔ ∃! s, Locus l d p.val s := by
  constructor
  · rintro ⟨hl,hr⟩
    have ht (x j) : (p.val j).1 ≤ (p.val (both l d x)).1 := by
      cases x with
      | inl i => exact hl.1 i j
      | inr i => exact hr.1 i j
    let s : Shuffle m r := {
      earlier := fun x y => (p.val (both l d y)).2 < (p.val (both l d x)).2
      irrefl := fun _ => lt_irrefl _
      compare := by
        intro x y
        rcases lt_trichotomy (p.val (both l d y)).2 (p.val (both l d x)).2 with h|h|h
        · exact .inl h
        · exact .inr (.inl (both_injective l d hd (p.property
            (Prod.ext (le_antisymm (ht y _) (ht x _)) h.symm))))
        exact .inr (.inr h)
      trans := fun _ _ _ hx hy => hy.trans hx
      left := hl.2
      right := hr.2 }
    refine ⟨s,⟨ht,fun _ _ => Iff.rfl⟩,?_⟩
    intro u hu
    have he : u.earlier = s.earlier := funext fun i => funext fun j => propext (hu.2 i j)
    exact (show ∀ a b : Shuffle m r, a.earlier = b.earlier → a = b by
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ rfl
      rfl) _ _ he
  rintro ⟨s,hs,_⟩
  exact ⟨⟨fun i => hs.1 (.inl i),fun i j h => (hs.2 _ _).mp (s.left i j h)⟩,
    ⟨fun i => hs.1 (.inr i),fun i j h => (hs.2 _ _).mp (s.right i j h)⟩⟩

/-- Proposition 2.10 as membership in a disjoint union, for all list sizes. -/
theorem square_intersection (hd : ∀ i j, l i ≠ d j) (p : Squares n w h) :
    Rightmost l p.val ∧ Rightmost d p.val ↔ ∃! s, Locus l d p.val s :=
  intersection l d hd (inclusion n w h p)

end TopComb.PuzzleStability
