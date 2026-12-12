module

public import TopComb.Prescribable.Defs

@[expose] public section

/-! # The complex of rainbow faces of a colored simplex -/

noncomputable section

open Finset

namespace TopComb

variable {N s : ℕ}

/-- The rainbow complex of a coloring. Its faces use at most one vertex
of each color. If every color class has size `m`, this is the join of
the color classes, conventionally written `[m]^{*s}`. -/
def rainbowComplex (col : Fin (N + 1) → Fin s) : Cx N where
  faces := {σ | σ.Nonempty ∧ Set.InjOn col (σ : Set (Fin (N + 1)))}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hτσ hτ :=
    ⟨hτ, fun _ ha _ hb hab => h.2 (hτσ ha) (hτσ hb) hab⟩

/-- A rainbow face has at most as many vertices as there are colors. -/
theorem card_le_of_mem_rainbowComplex (col : Fin (N + 1) → Fin s)
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ (rainbowComplex col).faces) : σ.card ≤ s := by
  rw [← card_image_of_injOn hσ.2]
  exact (card_le_univ _).trans (by simp)

end TopComb
