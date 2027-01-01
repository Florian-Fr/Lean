module

public import TopComb.PuzzleStability.Transport

/-!
# Exchange on a four-cycle

Two vacant sites opposite an occupied edge allow its endpoints to
be exchanged by four slides. Moving the vacancies into position
and reversing that motion completes the exchange.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop}

variable {a b x y : α}

theorem flip_symm (e : E a b) (f : Fin n ↪ α) (h : Free f a ∨ Free f b) :
    Slide E f (flipAt b a f) := by
  rw [flip_comm]
  exact Slide.step e h

theorem four_moves (e : E a b) (t : E a x) (u : E b y) (s : E x y)
    (f : Fin n ↪ α) (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b)
    (hne : x ≠ y) (_ha : a ≠ b) (hu : Free f x) (hv : Free f y) :
    Slide E f (flipAt a b f) := by
  let f₁ := flipAt a x f
  let f₂ := flipAt a b f₁
  let f₃ := flipAt x y f₂
  have h₁ : Slide E f f₁ := .step t (.inr hu)
  have h₂ : Slide E f₁ f₂ := .step e (.inl (by
    rw [show f₁ = flipAt a x f from rfl,free_iff,swap_apply_left]
    exact hu))
  have h₃ : Slide E f₂ f₃ := .step s (.inr (by
    simp only [f₂,f₁,free_iff,swap_apply_of_ne_of_ne hy.1 hy.2,
      swap_apply_of_ne_of_ne hy.1 hne.symm]
    exact hv))
  have h₄ : Slide E f₃ (flipAt b y f₃) := .step u (.inl (by
    simp only [f₃,f₂,f₁,free_iff,swap_apply_of_ne_of_ne hx.2.symm hy.2.symm,swap_apply_right,
      swap_apply_left]
    exact hu))
  have heq : flipAt b y f₃ = flipAt a b f := by
    ext i
    have hi := hu i
    have hj := hv i
    simp only [f₃,f₂,f₁,flip_eq,swap_apply_def]
    grind
  rw [heq] at h₄
  exact ((h₁.trans h₂).trans h₃).trans h₄

theorem around [Fintype α] (h : n + 2 ≤ Fintype.card α)
    (e : E a b) (t : E a x) (u : E b y) (s : E x y)
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) (hne : x ≠ y)
    (p : ∀ i j, i ≠ a ∧ i ≠ b → j ≠ a ∧ j ≠ b → Transport E n a b i j) :
    Exchange E n a b := by
  by_cases hab : a = b
  · subst b
    exact Exchange.refl _
  intro f
  by_cases hf : Free f a ∨ Free f b
  · exact .step e hf
  obtain ⟨g,pg,sg,hu,hv⟩ := two_vacancies h f (not_or.mp hf).1 (not_or.mp hf).2 p hx hy hne
  exact (pg.trans (four_moves e t u s g hx hy hne hab hu hv)).trans sg.symm

end TopComb.PuzzleStability
