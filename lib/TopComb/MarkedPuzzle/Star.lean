module

public import TopComb.MarkedPuzzle.Holes

/-!
# Attaching a site by a three-legged junction

With two spare neighbors of the junction, a specified occupant
of the center can be moved onto any third neighbor.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

theorem star {i : Fin n} (he : E a x) (hb : E a b) (hc : E a c)
    (ha : a ≠ x) (hba : b ≠ a) (hca : c ≠ a)
    (hbx : b ≠ x) (hcx : c ≠ x) (hcb : c ≠ b)
    (hi : f i = a) (hu : Free f b) (hv : Free f c) :
    ∃ g, Slide E f g ∧ g i = x := by
  let f₁ := flipAt a b f
  let f₂ := flipAt a x f₁
  let f₃ := flipAt a c f₂
  let f₄ := flipAt a b f₃
  have p₁ : Slide E f f₁ := .step hb (.inr hu)
  have p₂ : Slide E f₁ f₂ := .step he (.inl (by
    rw [show f₁ = flipAt a b f from rfl,free_iff,swap_apply_left]
    exact hu))
  have p₃ : Slide E f₂ f₃ := .step hc (.inr (by
    simp only [f₂,f₁,free_iff,swap_apply_of_ne_of_ne hca hcx,swap_apply_of_ne_of_ne hca hcb]
    exact hv))
  have p₄ : Slide E f₃ f₄ := .step hb (.inl (by
    simp only [f₃,f₂,f₁,free_iff,swap_apply_left,swap_apply_of_ne_of_ne hca hcx,
      swap_apply_of_ne_of_ne hca hcb]
    exact hv))
  have p₅ : Slide E f₄ (flipAt a x f₄) := .step he (.inr (by
    simp only [f₄,f₃,f₂,f₁,free_iff,swap_apply_of_ne_of_ne ha.symm hbx.symm,
      swap_apply_of_ne_of_ne ha.symm hcx.symm,swap_apply_right,swap_apply_left]
    exact hu))
  refine ⟨_,(((p₁.trans p₂).trans p₃).trans p₄).trans p₅,?_⟩
  simp only [f₄,f₃,f₂,f₁,flip_eq,hi,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne hba hbx,swap_apply_of_ne_of_ne hba hcb.symm]

variable [Fintype α]

theorem Flexible.two (h : Flexible E n S) (hn : n+2 ≤ Fintype.card α)
    (hf : Covered S f) (hb : b ∈ S) (hc : c ∈ S) (hcb : c ≠ b)
    (i : Fin n) (hib : f i ≠ b) (hic : f i ≠ c) :
    ∃ g, Slide (Within E S) f g ∧ Free g b ∧ Free g c ∧ g i = f i := by
  obtain ⟨u,hu,_⟩ := vacancy hn f b
  let g := flipAt u b f
  have hg : Slide (Within E S) f g := h.exchange hf (hf u hu) hb
  have he : g i = f i := swap_apply_of_ne_of_ne (hu i) hib
  have hbg : Free g b := by
    rw [show g = flipAt u b f from rfl,free_iff,swap_apply_right]
    exact hu
  obtain ⟨v,hv,hvb⟩ := vacancy hn g b
  have hg' := stays hf hg
  refine ⟨_,hg.trans (h.exchange hg' (hg' v hv) hc),?_,?_,?_⟩
  · rw [free_iff,swap_apply_of_ne_of_ne hvb.symm hcb.symm]
    exact hbg
  · rw [free_iff,swap_apply_right]
    exact hv
  rw [flip_eq,swap_apply_of_ne_of_ne (hv i) (by rw [he]; exact hic),he]

end TopComb.MarkedPuzzle
