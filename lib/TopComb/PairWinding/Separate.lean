module

public import TopComb.PairWinding.Corner

/-!
# Distances between tile pairs

Each pair other than the selected one stays separated throughout
the square of parameters.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

variable {n w h : ℕ}

theorem symmetric (u v : ℝ × ℝ) : gap u v = gap v u := by
  rw [gap,gap,abs_sub_comm,abs_sub_comm u.2]

variable {a : Pair n} (f : Others a ↪ Outside w h)

theorem inside (hw : 2 ≤ w) (hh : 2 ≤ h) (t : Disk) (i : Fin n) :
    Inside w (cells f t i).1 ∧ Inside h (cells f t i).2 := by
  rcases interior f t i with he | ⟨_,he⟩
  · have ha : (2:ℝ) ≤ w := by exact_mod_cast hw
    have hb : (2:ℝ) ≤ h := by exact_mod_cast hh
    unfold Local at he
    unfold Inside
    constructor <;> constructor <;> linarith
  rw [he]
  exact ⟨center_inside _,center_inside _⟩

theorem far (t : Disk) (i j : Fin n) (hi : i ≠ a.val.1 ∧ i ≠ a.val.2) (hij : i ≠ j) :
    1 ≤ gap (cells f t i) (cells f t j) := by
  have he : cells f t i = location (f ⟨i,hi⟩).val := by simp [cells,hi]
  rw [he]
  rcases interior f t j with h|⟨hj,h⟩
  · rw [symmetric]
    exact outer h _
  rw [h]
  exact location_gap fun e => hij (congrArg Subtype.val
    (f.injective (Subtype.ext e : f ⟨i,hi⟩ = f ⟨j,hj⟩)))

theorem other (t : Disk) {b : Pair n} (hb : b ≠ a) :
    1 ≤ gap (cells f t b.val.1) (cells f t b.val.2) := by
  by_cases h : b.val.1 ≠ a.val.1 ∧ b.val.1 ≠ a.val.2
  · exact far f t _ _ h b.property.ne
  rw [symmetric]
  refine far f t _ _ ?_ b.property.ne'
  have := a.property
  have := b.property
  have he : ¬(b.val.1 = a.val.1 ∧ b.val.2 = a.val.2) :=
    fun e => hb (Subtype.ext (Prod.ext e.1 e.2))
  omega

end TopComb.PairWinding
