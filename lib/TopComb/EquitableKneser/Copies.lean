module

public import TopComb.EquitableKneser.Basic
public import Mathlib.Data.Fintype.Sigma

/-! # The deleted join on indexed copies of the vertices -/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α δ ι : Type*} [Fintype ι] [DecidableEq α] {s : α → ℕ}

/-- Forgetting copy indices converts disjoint sets into an admissible tuple.
Several copies on the same shore contribute a single occurrence there. -/
theorem admissible_image (e : δ ≃ Σ x, Fin (s x)) {A : ι → Finset δ}
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    Admissible s (fun i => (A i).image fun v => (e v).1) := by
  classical
  intro x
  let I := univ.filter fun i => x ∈ (A i).image fun v => (e v).1
  have hp (i : I) : ∃ k : Fin (s x), e.symm ⟨x,k⟩ ∈ A i := by
    obtain ⟨v,hv,he⟩ := mem_image.mp (mem_filter.mp i.2).2
    obtain ⟨⟨y,k⟩,rfl⟩ := e.symm.surjective v
    rw [e.apply_symm_apply] at he
    change y = x at he
    subst y
    exact ⟨k,hv⟩
  choose f hf using hp
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hd i j hne) (hf i) (by rw [hij]; exact hf j)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem Admissible.not_all {A : ι → Finset α} (ha : Admissible s A)
    (hs : ∀ x, s x < Fintype.card ι) (hne : ∃ i, (A i).Nonempty) :
    ¬ ∀ i j, A i = A j := by
  intro he
  obtain ⟨i,x,hx⟩ := hne
  have hx' (j : ι) : x ∈ A j := he i j ▸ hx
  have hle := ha x
  simp only [hx', filter_true, card_univ] at hle
  exact (hs x).not_ge hle

theorem Admissible.mem_of_restriction {A : ι → Finset α} {U : Finset α}
    (ha : Admissible (fun x => if x ∈ U then 1 else 0) A) :
    ∀ i, A i ⊆ U := by
  intro i x hx
  have hle := ha x
  have hpos : 0 < #{j | x ∈ A j} := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  by_contra h
  simp only [h, ↓reduceIte] at hle
  omega

end TopComb.EquitableKneser
