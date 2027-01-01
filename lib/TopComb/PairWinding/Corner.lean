module

public import TopComb.PairWinding.Room
public import TopComb.TwoTileBraid.Center

/-!
# A square of parameters for each pair of tiles

Two centers vary symmetrically in a two by two corner. Other tiles
at integral sites remain separated even over the interior of the
parameter square.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

open unitInterval

variable {n w h : ℕ}

/-- Parameter square. -/
abbrev Disk := I × I

/-- Centers in the two by two corner. -/
def Local (u : ℝ × ℝ) :=
  (-(3/2) ≤ u.1 ∧ u.1 ≤ -(1/2)) ∧ (-(3/2) ≤ u.2 ∧ u.2 ≤ -(1/2))

/-- One center varies in the corner. -/
def first (t : Disk) : ℝ × ℝ := (-1/2-t.1.val,-1/2-t.2.val)

/-- The other center is reflected in the midpoint. -/
def second (t : Disk) : ℝ × ℝ := (t.1.val-3/2,t.2.val-3/2)

theorem locals (t : Disk) : Local (first t) ∧ Local (second t) := by
  obtain ⟨ha,hb⟩ := t.1.property
  obtain ⟨hc,hd⟩ := t.2.property
  unfold Local first second
  dsimp only
  exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem outer {u : ℝ × ℝ} (hu : Local u) (s : Outside w h) :
    1 ≤ gap u (location s.val) := by
  obtain ⟨⟨a,_⟩,b,_⟩ := hu
  rw [gap_iff]
  rcases s.property with hx|hy
  · left
    have he : (2:ℝ) ≤ s.val.1.val := by exact_mod_cast hx
    simp only [location,center]
    linarith
  right; right; left
  have he : (2:ℝ) ≤ s.val.2.val := by exact_mod_cast hy
  simp only [location,center]
  linarith

variable {a : Pair n} (f : Others a ↪ Outside w h)

/-- The two moving labels and the stationary exterior. -/
def cells (t : Disk) (i : Fin n) : ℝ × ℝ :=
  if hi : i = a.val.1 then first t else
  if hj : i = a.val.2 then second t else location (f ⟨i,hi,hj⟩).val

theorem initial (t : Disk) : cells f t a.val.1 = first t := by simp [cells]

theorem final_pos (t : Disk) : cells f t a.val.2 = second t := by
  simp [cells,a.property.ne']

theorem interior (t : Disk) (i : Fin n) :
    Local (cells f t i) ∨ ∃ hi : i ≠ a.val.1 ∧ i ≠ a.val.2,
      cells f t i = location (f ⟨i,hi⟩).val := by
  by_cases he : i = a.val.1
  · rw [he,initial]
    exact .inl (locals t).1
  by_cases hh : i = a.val.2
  · rw [hh,final_pos]
    exact .inl (locals t).2
  exact .inr ⟨⟨he,hh⟩,by simp [cells,he,hh]⟩

theorem cells_continuous (i : Fin n) : Continuous (fun t => cells f t i) := by
  by_cases ha : i = a.val.1
  · simp only [ha,initial,first]
    fun_prop
  by_cases hb : i = a.val.2
  · simp only [hb,final_pos,second]
    fun_prop
  simp only [cells,dite_eq_right ha,dite_eq_right hb]
  exact continuous_const

end TopComb.PairWinding
