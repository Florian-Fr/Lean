module

public import TopComb.SquareSnap.Orbit
public import TopComb.GridWire.Basic

/-!
# Lattice sites covered by a square

A site belongs to a footprint if both coordinates are within one
of the center. Grid separation makes these sets disjoint.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

/-- Lattice vertices of the unique open cell containing the point. -/
def Near (x : Pt) (v : Site p q) :=
  ((xy v).1 - 1 < x.1 ∧ x.1 < (xy v).1 + 1) ∧
  ((xy v).2 - 1 < x.2 ∧ x.2 < (xy v).2 + 1)

theorem apart {x y : ℝ} {m : ℕ} (h : GridSep x y)
    (hx : (m:ℝ)-1 < x) (hy : y < (m:ℝ)+1) : False := by
  obtain ⟨k,hk,h⟩ := h
  rcases le_or_gt m k with he|he
  · linarith [show (m:ℝ) ≤ k by exact_mod_cast he]
  linarith [show (k:ℝ)+1 ≤ m by exact_mod_cast he]

variable (t : Discrete n p q)

theorem exclusive {i j : Fin n} {v : Site p q} (hi : Near (t.val i) v)
    (hj : Near (t.val j) v) : i = j := by
  by_contra h
  rcases t.property.2 i j h with e|e|e|e
  · exact apart e hi.1.1 hj.1.2
  · exact apart e hj.1.1 hi.1.2
  · exact apart e hi.2.1 hj.2.2
  exact apart e hj.2.1 hi.2.2

/-- Lower-left vertex of the supporting cell. -/
def base (i : Fin n) : Site p q :=
  toLex (⟨⌊(t.val i).1⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le ((t.property.1 i).1.2))⟩,
         ⟨⌊(t.val i).2⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le ((t.property.1 i).2.2))⟩)

theorem lower (i : Fin n) :
    ((xy (base t i)).1 ≤ (t.val i).1 ∧ (t.val i).1 < (xy (base t i)).1 + 1) ∧
    ((xy (base t i)).2 ≤ (t.val i).2 ∧ (t.val i).2 < (xy (base t i)).2 + 1) := by
  have h := t.property.1 i
  exact ⟨⟨Nat.floor_le h.1.1,Nat.lt_floor_add_one _⟩,Nat.floor_le h.2.1,Nat.lt_floor_add_one _⟩

theorem near_base (i : Fin n) : Near (t.val i) (base t i) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := lower t i
  exact ⟨⟨by linarith,b⟩,by linarith,d⟩

theorem injective : Function.Injective (base t) := by
  intro i j h
  exact exclusive t (near_base t i) (by rw [h]; exact near_base t j)

end TopComb.Vacancy
