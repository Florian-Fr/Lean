module

public import TopComb.Vacancy.Corner

/-!
# At most one tile can move

The upper endpoint of a moving coordinate provides an additional
footprint vertex. The single vacancy prevents diagonal motion.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

variable (t : Discrete n p q) (h : n+1 = (p+1)*(q+1))

theorem horizontal (i : Fin n) (hx : (xy (base t i)).1 < (t.val i).1) :
    Near (t.val i) (hole h t) ∧
    (xy (hole h t)).1 = (xy (base t i)).1 + 1 ∧ (xy (hole h t)).2 = (xy (base t i)).2 := by
  have hp : (ofLex (base t i)).1.val < p := by
    exact Nat.cast_lt (α := ℝ) |>.mp (hx.trans_le (t.property.1 i).1.2)
  let v : Site p q := toLex (⟨_,Nat.succ_lt_succ hp⟩,(ofLex (base t i)).2)
  have ha : (xy v).1 = (xy (base t i)).1 + 1 := Nat.cast_succ _
  have hb : (xy v).2 = (xy (base t i)).2 := rfl
  have he : base t i ≠ v := by intro he; rw [he] at ha; linarith
  obtain ⟨⟨_,a⟩,b,c⟩ := lower t i
  have hv : Near (t.val i) v := by
    rw [Near,ha,hb]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,c⟩
  rw [← other t h i hv he]
  exact ⟨hv,ha,hb⟩

theorem vertical (i : Fin n) (hy : (xy (base t i)).2 < (t.val i).2) :
    Near (t.val i) (hole h t) ∧
    (xy (hole h t)).1 = (xy (base t i)).1 ∧ (xy (hole h t)).2 = (xy (base t i)).2 + 1 := by
  have hq : (ofLex (base t i)).2.val < q := by
    exact Nat.cast_lt (α := ℝ) |>.mp (hy.trans_le (t.property.1 i).2.2)
  let v : Site p q := toLex ((ofLex (base t i)).1,⟨_,Nat.succ_lt_succ hq⟩)
  have ha : (xy v).1 = (xy (base t i)).1 := rfl
  have hb : (xy v).2 = (xy (base t i)).2 + 1 := Nat.cast_succ _
  have he : base t i ≠ v := by intro he; rw [he] at hb; linarith
  obtain ⟨⟨a,b⟩,_,c⟩ := lower t i
  have hv : Near (t.val i) v := by
    rw [Near,ha,hb]
    exact ⟨⟨by linarith,b⟩,by linarith,by linarith⟩
  rw [← other t h i hv he]
  exact ⟨hv,ha,hb⟩

/-- Tile i is away from the grid. -/
def Moving (i : Fin n) := xy (base t i) ≠ t.val i

theorem moving {i : Fin n} (hi : Moving t i) :
    Near (t.val i) (hole h t) ∧
    ((xy (base t i)).1 = (t.val i).1 ∨ (xy (base t i)).2 = (t.val i).2) := by
  rcases (lower t i).1.1.eq_or_lt with hx|hx
  · have hy := (lower t i).2.1.lt_of_ne (fun he => hi (Prod.ext hx he))
    exact ⟨(vertical t h i hy).1,.inl hx⟩
  obtain ⟨hn,he,_⟩ := horizontal t h i hx
  refine ⟨hn,.inr ((lower t i).2.1.eq_or_lt.resolve_right fun hy => ?_)⟩
  linarith [(vertical t h i hy).2.1]

end TopComb.Vacancy
