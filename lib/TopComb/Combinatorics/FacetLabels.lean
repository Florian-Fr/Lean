module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Subsets of codimension one with prescribed labels

Let `σ` be a finite set with `|S| + 1` elements and `f` a labelling. If the set `ρ ⊆ σ` arises from
`σ` by leaving out one element `v` and the labels of `ρ` are exactly the elements of `S`, then there
is no other such subset if `f v ∉ S` (`TopComb.FacetLabels.eq_of_notMem`), and exactly one other if
`f v ∈ S` (`TopComb.FacetLabels.exists_other`). This is the counting step of path-following proofs
of the lemmas of Sperner and Tucker.
-/

@[expose] public section

namespace TopComb.FacetLabels

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {σ ρ : Finset V} {f : V → L} {S : Finset L}

/-- `ρ` arises from `σ` by leaving out one element and has the label set `S`. -/
def IsDoorOf (f : V → L) (S : Finset L) (σ ρ : Finset V) : Prop :=
  ρ ⊆ σ ∧ ρ.card + 1 = σ.card ∧ ρ.image f = S

theorem IsDoorOf.exists_eq_erase (h : IsDoorOf f S σ ρ) : ∃ v ∈ σ, ρ = σ.erase v := by
  obtain ⟨v, hv, hvρ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ρ.card < σ.card by have := h.2.1; omega)
  refine ⟨v, hv, Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_erase.2 ⟨fun hxv => hvρ (hxv ▸ hx), h.1 hx⟩) ?_⟩
  rw [Finset.card_erase_of_mem hv]
  have := h.2.1
  omega

/-- If the label of the element left out is new, there is no other door. -/
theorem eq_of_notMem {v : V} (hv : v ∈ σ) (hf : f v ∉ S) (hρ : ρ = σ.erase v)
    {τ : Finset V} (hτ : IsDoorOf f S σ τ) : τ = ρ := by
  obtain ⟨w, hw, rfl⟩ := hτ.exists_eq_erase
  by_cases h : v = w
  · rw [hρ, h]
  · exact absurd (hτ.2.2 ▸ Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨h, hv⟩)) hf

/-- If all elements of `S` are labels of `σ` and `σ` has a further label, there is exactly one
door. -/
theorem exists_unique_of_card (hcard : S.card + 1 = σ.card) (hS : S ⊆ σ.image f)
    {v : V} (hv : v ∈ σ) (hf : f v ∉ S) : ∃ ρ, ∀ τ, IsDoorOf f S σ τ ↔ τ = ρ := by
  have hsub : S ⊆ (σ.erase v).image f := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hS hs)
    exact Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨fun h => hf (h ▸ hs), hx⟩)
  have hc := Finset.card_erase_of_mem hv
  refine ⟨σ.erase v, fun τ => ⟨eq_of_notMem hv hf rfl, ?_⟩⟩
  rintro rfl
  refine ⟨Finset.erase_subset _ _, by omega, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  exact Finset.card_image_le.trans (by omega)

/-- If all labels of `σ` lie in `S` and there is a door, then there are exactly two. -/
theorem exists_other (hcard : S.card + 1 = σ.card) (hS : σ.image f ⊆ S)
    (hρ : IsDoorOf f S σ ρ) : ∃ ρ', ρ' ≠ ρ ∧ ∀ τ, IsDoorOf f S σ τ ↔ τ = ρ ∨ τ = ρ' := by
  obtain ⟨v, hv, rfl⟩ := hρ.exists_eq_erase
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.1
    (hρ.2.2.symm ▸ hS (Finset.mem_image_of_mem f hv) : f v ∈ (σ.erase v).image f)
  obtain ⟨hne, huσ⟩ := Finset.mem_erase.1 hu
  have hcu := Finset.card_erase_of_mem huσ
  have himg : (σ.erase u).image f = S := by
    refine Finset.Subset.antisymm
      ((Finset.image_subset_image (Finset.erase_subset _ _)).trans hS) ?_
    intro s hs
    rw [← hρ.2.2] at hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    by_cases hxu : x = u
    · rw [hxu, huv]
      exact Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨hne.symm, hv⟩)
    · exact Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨hxu, Finset.mem_of_mem_erase hx⟩)
  refine ⟨σ.erase u, fun h => ?_, fun τ => ⟨fun hτ => ?_, ?_⟩⟩
  · exact (Finset.mem_erase.1 (h ▸ hu)).1 rfl
  · obtain ⟨w, hw, rfl⟩ := hτ.exists_eq_erase
    by_contra hcon
    push Not at hcon
    have hwv : v ≠ w := fun h => hcon.1 (by rw [h])
    have hwu : u ≠ w := fun h => hcon.2 (by rw [h])
    have hinj : Set.InjOn f (σ.erase w) := Finset.card_image_iff.1 (by
      rw [hτ.2.2]; have := hτ.2.1; omega)
    exact hne (hinj (Finset.mem_erase.2 ⟨hwu, huσ⟩) (Finset.mem_erase.2 ⟨hwv, hv⟩) huv)
  · rintro (rfl | rfl)
    · exact hρ
    · exact ⟨Finset.erase_subset _ _, by omega, himg⟩

end TopComb.FacetLabels
