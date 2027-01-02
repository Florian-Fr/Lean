module

public import TopComb.Leray.ThetaNumber

@[expose] public section

/-!
# The theta-number under injective maps of the vertices

The theta-number of Bıyıkoğlu and Civan (`TopComb.Leray.ThetaNumber`) does not change under an
injective map of the vertices, so it does not depend on the ground set of the complex.

* `TopComb.Leray.ThetaLE.image`: the image of a complex does not have a larger theta-number.
* `TopComb.Leray.thetaNumber_image`: the two numbers are equal.
-/

open Finset

namespace TopComb.Leray

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Set (Finset α)} {d : ℕ} {f : α → β}

omit [DecidableEq α] in
theorem image_mem_image_iff (hf : Function.Injective f) {s : Finset α} :
    s.image f ∈ Finset.image f '' S ↔ s ∈ S := (Finset.image_injective hf).mem_set_image

omit [DecidableEq α] in
theorem vertexDeletion_image (hf : Function.Injective f) (S : Set (Finset α)) (v : α) :
    vertexDeletion (Finset.image f '' S) (f v) = Finset.image f '' vertexDeletion S v := by
  ext t
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hv⟩
    exact ⟨s, ⟨hs, fun h => hv (mem_image_of_mem f h)⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hv⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, fun h => hv (by simpa [hf.eq_iff] using h)⟩

theorem link_image (hf : Function.Injective f) (S : Set (Finset α)) (v : α) :
    link (Finset.image f '' S) {f v} = Finset.image f '' link S {v} := by
  ext t
  constructor
  · rintro ⟨hd, s, hs, h⟩
    obtain ⟨t', -, rfl⟩ := subset_image_iff.1 (subset_union_left.trans h.ge : t ⊆ s.image f)
    refine ⟨t', ⟨?_, ?_⟩, rfl⟩
    · simpa [hf.eq_iff] using hd
    · have h1 : s = t' ∪ {v} := Finset.image_injective hf (by rw [image_union, h, image_singleton])
      exact h1 ▸ hs
  · rintro ⟨s, ⟨hd, hs⟩, rfl⟩
    exact ⟨by simpa [hf.eq_iff] using hd, _, hs, by rw [image_union, image_singleton]⟩

/-- The image of a complex under an injective map of the vertices does not have a larger
theta-number. -/
theorem ThetaLE.image (hf : Function.Injective f) (h : ThetaLE d S) :
    ThetaLE d (Finset.image f '' S) := by
  induction h with
  | simplex d τ =>
    convert ThetaLE.simplex d (τ.image f) using 1
    ext t
    exact subset_image_iff.symm
  | step v hv hc _ _ ih1 ih2 =>
    refine .step (f v) ⟨{v}, hv, image_singleton f v⟩ (fun h => hc fun s hs => ?_) ?_ ?_
    · have h1 := h _ ⟨s, hs, rfl⟩
      rwa [← image_insert, image_mem_image_iff hf] at h1
    · rwa [vertexDeletion_image hf]
    · rwa [link_image hf]

/-- **The theta-number does not change under an injective map of the vertices.** -/
theorem thetaNumber_image (hf : Function.Injective f) (hS : IsLowerSet S) :
    thetaNumber (Finset.image f '' S) = thetaNumber S := by
  refine le_antisymm (le_iInf₂ fun _ h => thetaNumber_le_iff.2 (h.image hf))
    (le_iInf₂ fun d h => thetaNumber_le_iff.2 ?_)
  have hlow : IsLowerSet (Finset.image f '' S) := by
    rintro _ t ht ⟨s, hs, rfl⟩
    obtain ⟨s', hs', rfl⟩ := subset_image_iff.1 ht
    exact ⟨s', hS (by exact_mod_cast hs') hs, rfl⟩
  have h1 := h.comap hf hlow
  have h2 : {s : Finset α | s.image f ∈ Finset.image f '' S} = S := by
    ext s
    exact image_mem_image_iff hf
  rwa [h2] at h1

end TopComb.Leray
