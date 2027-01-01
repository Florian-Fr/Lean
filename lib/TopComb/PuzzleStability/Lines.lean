module

public import TopComb.PuzzleStability.Cycle

/-!
# Paths through rows and columns

A row or column avoiding the two marked sites allows arbitrary
transport between the remaining vacancies along the line.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop}

variable {w h : ℕ}

theorem line {β : Type} {R : β → β → Prop} (he : Equivalence R)
    (f : Fin w → β) (k : ℕ)
    (h : ∀ i j : Fin w, k ≤ i.val → i.val + 1 = j.val → R (f i) (f j))
    (x y : Fin w) (hx : k ≤ x.val) (hy : k ≤ y.val) : R (f x) (f y) := by
  have hl (v : Fin w) (hv : k ≤ v.val) : R (f ⟨k,by omega⟩) (f v) := by
    obtain ⟨l,hl⟩ := v
    simp only at hv
    induction l,hv using Nat.le_induction with
    | base => exact he.refl _
    | succ m hm ih =>
      exact he.trans (ih (by omega)) (h ⟨m,by omega⟩ ⟨m+1,hl⟩ hm rfl)
  exact he.trans (he.symm (hl _ hx)) (hl _ hy)

/-- Consecutive positions along an axis. -/
def Next (i j : Fin w) := i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem Next.symm {i j : Fin w} (h : Next i j) : Next j i := Or.symm h

theorem Next.ne {i j : Fin w} (h : Next i j) : i ≠ j := by
  unfold Next at h
  omega

theorem neighbor (hh : 2 ≤ h) (r : Fin h) : ∃ s : Fin h, Next r s := by
  by_cases ha : r.val + 1 < h
  · exact ⟨⟨r.val+1,ha⟩,.inl rfl⟩
  exact ⟨⟨r.val-1,by omega⟩,.inr (by simp; omega)⟩

/-- An identification of the sites with a rectangular array having all grid edges. -/
structure Grid (E : α → α → Prop) (w h : ℕ) where
  /-- Label of each grid site. -/
  site : Fin w × Fin h ≃ α
  row : ∀ i j r, Next i j → E (site (i,r)) (site (j,r))
  column : ∀ i r s, Next r s → E (site (i,r)) (site (i,s))

variable {a b : α}

theorem trans_equiv : Equivalence (Transport E n a b) :=
  ⟨Transport.refl,fun h => h.symm,fun h k => h.trans k⟩

theorem exch_equiv : Equivalence (Exchange E n) :=
  ⟨Exchange.refl,fun h => h.symm,fun h k => h.trans k⟩

namespace Grid

variable (G : Grid E w h) (i j : Fin w) (r : Fin h)

/-- Transport on the complement of two positions along a row. -/
abbrev route (n : ℕ) := Transport E n (G.site (i,r)) (G.site (j,r))

theorem across (s : Fin h) (hs : s ≠ r) (u v : Fin w) :
    G.route i j r n (G.site (u,s)) (G.site (v,s)) := by
  refine line trans_equiv (fun x => G.site (x,s)) 0 (fun x y _ he => ?_) u v
    (Nat.zero_le _) (Nat.zero_le _)
  exact Transport.adjacent (G.row x y s (.inl he))
    (by simp [G.site.injective.eq_iff,hs]) (by simp [G.site.injective.eq_iff,hs])

theorem along (u : Fin w) (hu : u ≠ i ∧ u ≠ j) (s t : Fin h) :
    G.route i j r n (G.site (u,s)) (G.site (u,t)) := by
  refine line trans_equiv (fun y => G.site (u,y)) 0 (fun x y _ he => ?_) s t
    (Nat.zero_le _) (Nat.zero_le _)
  exact Transport.adjacent (G.column u x y (.inl he))
    (by simp [G.site.injective.eq_iff,hu.1,hu.2]) (by simp [G.site.injective.eq_iff,hu.1,hu.2])

end Grid

end TopComb.PuzzleStability
