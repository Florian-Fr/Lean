module

public import TopComb.TwoTileBraid.Lines

/-!
# Displacements of two unit squares

In a two by two rectangle the difference of the centers has
maximum norm exactly one.
-/

@[expose] public section

noncomputable section

open TopComb.SquareSnap Complex
open scoped Classical

namespace TopComb.TwoTileBraid

variable {w h : ℕ}

/-- The horizontal and vertical displacements as a complex number. -/
def delta (x : Fin 2 → Pt) : ℂ :=
  ⟨(x 1).1 - (x 0).1,(x 1).2 - (x 0).2⟩

theorem delta_continuous : Continuous delta := by
  have h : delta = fun x => ((x 1).1 - (x 0).1 : ℝ) + ((x 1).2 - (x 0).2 : ℝ) * I := by
    funext x
    exact (Complex.re_add_im (delta x)).symm
  rw [h]
  fun_prop

theorem fits (x : Fin 2 → Pt) (hb : ∀ i, Box 1 1 (x i)) :
    (∀ i j, i ≠ j → (x i).1+1 ≤ (x j).1 ∨ (x j).1+1 ≤ (x i).1 ∨
      (x i).2+1 ≤ (x j).2 ∨ (x j).2+1 ≤ (x i).2) ↔ size (delta x) = 1 := by
  have h₁ := hb 1
  have h₀ := hb 0
  simp only [Box,Nat.cast_one] at h₁ h₀
  simp only [size,delta]
  constructor
  · intro h
    apply le_antisymm
    · rw [max_le_iff,abs_le,abs_le]
      constructor <;> constructor <;> linarith
    specialize h 0 1 (by decide)
    rw [le_max_iff,le_abs,le_abs]
    rcases h with h|h|h|h
    · exact .inl (.inl (by linarith))
    · exact .inl (.inr (by linarith))
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  intro h i j hij
  have he := h.ge
  rw [le_max_iff,le_abs,le_abs] at he
  have hs : (x 0).1+1 ≤ (x 1).1 ∨ (x 1).1+1 ≤ (x 0).1 ∨
      (x 0).2+1 ≤ (x 1).2 ∨ (x 1).2+1 ≤ (x 0).2 := by
    rcases he with (a|a)|(a|a)
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (.inl (by linarith)))
    · exact .inr (.inr (.inr (by linarith)))
  have hh : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs
  tauto

/-- Oriented direction in the two by two board. -/
def direction : C(Board 2 1 1,Rim) :=
  ⟨fun x => ⟨_,(fits x.val x.property.1).mp x.property.2⟩,
    (delta_continuous.comp continuous_subtype_val).subtype_mk _⟩

end TopComb.TwoTileBraid
