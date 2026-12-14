module

public import TopComb.Prescribable.Defs

@[expose] public section

/-! # The complex of rainbow faces of a colored simplex

`Cx.rainbow col`: the nonempty faces on which a coloring `col` (colors in any type) is
injective; `rainbowComplex col` is its case of colors `Fin s`. -/

noncomputable section

open Finset

namespace TopComb

variable {N s : ℕ}

/-- The complex of nonempty sets on which the coloring is injective. -/
def Cx.rainbow {N : ℕ} {ι : Type*} (col : Fin (N + 1) → ι) : Cx N where
  faces := {σ | σ.Nonempty ∧ Set.InjOn col (σ : Set (Fin (N + 1)))}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hsub hne := ⟨hne, h.2.mono hsub⟩

@[simp]
theorem Cx.mem_rainbow_faces {N : ℕ} {ι : Type*} {col : Fin (N + 1) → ι}
    {σ : Finset (Fin (N + 1))} :
    σ ∈ (Cx.rainbow col).faces ↔ σ.Nonempty ∧ Set.InjOn col (σ : Set (Fin (N + 1))) :=
  Iff.rfl

/-- The rainbow complex of a coloring. Its faces use at most one vertex
of each color. If every color class has size `m`, this is the join of
the color classes, conventionally written `[m]^{*s}`. -/
def rainbowComplex (col : Fin (N + 1) → Fin s) : Cx N :=
  Cx.rainbow col

/-- A rainbow face has at most as many vertices as there are colors. -/
theorem card_le_of_mem_rainbowComplex (col : Fin (N + 1) → Fin s)
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ (rainbowComplex col).faces) : σ.card ≤ s := by
  rw [← card_image_of_injOn hσ.2]
  exact (card_le_univ _).trans (by simp)

end TopComb
