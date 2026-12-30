module

public import TopComb.TowerSize.Columns
public import Mathlib.Data.Fintype.Prod

/-!
# The three-level posets of Proposition 48

All grades in one layer are incomparable, and every grade precedes
all grades of higher layers. Only the adjacent layers contribute Hasse edges.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerSize

variable {m : ℕ}

/-- The labels `aᵢ, bᵢ, cᵢ` of the poset in Proposition 48. -/
structure Level (m : ℕ) where
  /-- Layer, in increasing order. -/
  row : Fin 3
  /-- Position in a layer. -/
  index : Fin m
  deriving DecidableEq

namespace Level

instance : PartialOrder (Level m) where
  le x y := x = y ∨ x.row < y.row
  lt x y := x.row < y.row
  le_refl _ := .inl rfl
  le_trans _ _ _ h g := by
    rcases h with rfl | h
    · exact g
    rcases g with rfl | g
    · exact .inr h
    exact .inr (h.trans g)
  le_antisymm _ _ h g := by
    rcases h with rfl | h
    · rfl
    rcases g with rfl | g
    · rfl
    exact (h.not_ge g.le).elim
  lt_iff_le_not_ge x y := by
    constructor
    · exact fun h => ⟨.inr h, fun g => g.elim (fun e => by subst y; exact lt_irrefl _ h)
        (fun hh => h.not_ge hh.le)⟩
    · rintro ⟨rfl | h,g⟩
      · exact (g (.inl rfl)).elim
      exact h

/-- Underlying rectangular array of grades. -/
def array : Level m ≃ Fin 3 × Fin m where
  toFun x := (x.row,x.index)
  invFun y := ⟨y.1,y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Level m) := Fintype.ofEquiv _ array.symm

theorem nodes (m : ℕ) : Nat.card (Level m) = 3 * m := by
  rw [Nat.card_congr array]
  simp

theorem sum (f : Level m → ℕ) :
    ∑ s, f s = (∑ i, f ⟨0,i⟩) + (∑ i, f ⟨1,i⟩) + ∑ i, f ⟨2,i⟩ := by
  rw [← Equiv.sum_comp array.symm f, Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

theorem le_iff {r s : Fin 3} {i j : Fin m} :
    (⟨r,i⟩ : Level m) ≤ ⟨s,j⟩ ↔ (r = s ∧ i = j) ∨ r < s := by
  change ((⟨r,i⟩ : Level m) = ⟨s,j⟩ ∨ r < s) ↔ _
  rw [Level.mk.injEq]

theorem cov_iff (x y : Level m) :
    x ⋖ y ↔ y.row.val = x.row.val + 1 := by
  constructor
  · rintro ⟨h,g⟩
    change x.row < y.row at h
    by_contra he
    let z : Level m := ⟨⟨x.row.val+1,by omega⟩,x.index⟩
    exact g (show x < z from show x.row.val < x.row.val + 1 by omega)
      (show z < y from show x.row.val + 1 < y.row.val by omega)
  · intro he
    refine ⟨show x.row < y.row by omega,?_⟩
    intro z h g
    change x.row < z.row at h
    change z.row < y.row at g
    omega

theorem incoming_zero (i : Fin m) : incoming (⟨0,i⟩ : Level m) = 0 := by
  have h : IsEmpty {x : Level m // x ⋖ ⟨0,i⟩} :=
    ⟨fun x => by have := (cov_iff _ _).mp x.property; simp at this⟩
  unfold incoming
  simp

theorem incoming_pos (r : Fin 3) (i : Fin m) (h : 0 < r) :
    incoming (⟨r,i⟩ : Level m) = m := by
  let E : {x : Level m // x ⋖ ⟨r,i⟩} ≃ Fin m := {
    toFun := fun x => x.val.index
    invFun := fun j => ⟨⟨⟨r.val-1,by omega⟩,j⟩,(cov_iff _ _).mpr (by simp; omega)⟩
    left_inv := by
      rintro ⟨⟨s,j⟩,hs⟩
      apply Subtype.ext
      have := (cov_iff _ _).mp hs
      simp at this ⊢
      exact Fin.ext (show r.val - 1 = s.val by omega)
    right_inv := fun _ => rfl }
  exact (Nat.card_congr E).trans (by simp)

theorem hasse (m : ℕ) : edges (Level m) = 2 * m ^ 2 := by
  rw [← sum_incoming, sum]
  simp [incoming_zero, incoming_pos 1 _ (by decide), incoming_pos 2 _ (by decide)]
  ring

end Level

end TopComb.TowerSize
