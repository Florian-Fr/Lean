module

public import TopComb.Vacancy.Edge

/-!
# The trace of the vacant position

Subtracting the tile centers from the sum of all lattice positions
places the vacancy on the same edge, moving in the opposite direction.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

variable (t : Discrete n p q) (h : n+1 = (p+1)*(q+1))

/-- The vacancy in center coordinates. -/
def trace := (∑ v : Site p q, xy v) - ∑ i, t.val i

include h in
theorem alone {i j : Fin n} (hi : Moving t i) (hj : Moving t j) : i = j :=
  exclusive t (moving t h hi).1 (moving t h hj).1

theorem fixed (hf : ¬ ∃ i, Moving t i) : trace t = xy (hole h t) := by
  have H (i : Fin n) : xy (base t i) = t.val i := by_contra fun hi => hf ⟨i,hi⟩
  rw [trace,coordinates t h,Finset.sum_congr rfl (fun i _ => H i),add_sub_cancel_right]

theorem moving_trace {i : Fin n} (hi : Moving t i) :
    trace t = xy (hole h t) + xy (base t i) - t.val i := by
  rw [trace,coordinates t h,add_sub_assoc,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · exact (add_sub_assoc _ _ _).symm
  · intro j _ hj
    exact sub_eq_zero.mpr (by_contra fun hm => hj (alone t h hm hi))
  simp

/-- The lower corner of a point. -/
def low (x b : Pt) :=
  (b.1 ≤ x.1 ∧ x.1 < b.1 + 1) ∧ (b.2 ≤ x.2 ∧ x.2 < b.2 + 1)

/-- The upper corner of a point. -/
def high (x b : Pt) :=
  (x.1 ≤ b.1 ∧ b.1 < x.1 + 1) ∧ (x.2 ≤ b.2 ∧ b.2 < x.2 + 1)

theorem bounds {i : Fin n} (hi : Moving t i) :
    low (trace t) (xy (base t i)) ∧ high (trace t) (xy (hole h t)) ∧
    ((trace t).1 = (xy (base t i)).1 ∨ (trace t).2 = (xy (base t i)).2) := by
  rw [moving_trace t h hi]
  obtain ⟨⟨a,b⟩,c,d⟩ := lower t i
  have he := (moving t h hi).2
  simp only [low,high,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  rcases a.eq_or_lt with hx|hx
  · have hy := c.lt_of_ne (fun hg => hi (Prod.ext hx hg))
    obtain ⟨_,hu,hv⟩ := vertical t h i hy
    refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨⟨?_,?_⟩,?_,?_⟩,Or.inl ?_⟩ <;> linarith
  have hy := he.resolve_left hx.ne
  obtain ⟨_,hu,hv⟩ := horizontal t h i hx
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨⟨?_,?_⟩,?_,?_⟩,Or.inr ?_⟩ <;> linarith

theorem upper : high (trace t) (xy (hole h t)) := by
  by_cases he : ∃ i, Moving t i
  · obtain ⟨_,hi⟩ := he
    exact (bounds t h hi).2.1
  rw [fixed t h he]
  simp [high]

end TopComb.Vacancy
