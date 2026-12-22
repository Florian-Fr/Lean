module

public import NeuralCodes.ComputableGreat
public import NeuralCodes.Reductions
public import Mathlib.Computability.Reduce

/-!
# Recognition problems on lists of finite sets

Label the vertices by natural numbers and present a code or a generating family of a complex
by lists of labels. Neither order nor repetitions affect the predicates. The bounds on the
sizes of words are checked on the underlying sets.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

abbrev Rows := List (List ℕ)

def wordSet (C : Rows) : Finset (Finset ℕ) := (C.map List.toFinset).toFinset

def listComplex (C : Rows) := downClosure (↑(wordSet C) : Set (Finset ℕ))

def goodLists (C : Rows) : Prop :=
  ∀ σ ∈ listComplex C, σ ∉ wordSet C → IsContractible (link (listComplex C) σ)

def sparseLists (k : ℕ) (C : Rows) : Prop := ∀ σ ∈ wordSet C, σ.card ≤ k

def contractibleDim (d : ℕ) (C : Rows) : Prop :=
  sparseLists (d + 1) C ∧ IsContractible (listComplex C)

def sparseGood (k : ℕ) (C : Rows) : Prop := sparseLists k C ∧ goodLists C

/-- Every list of words represents a code with a finite number of neurons. -/
theorem exists_numbering (L : Rows) :
    ∃ (n : ℕ) (C : Code n), wordSet L = C.image (Finset.image (Fin.valEmbedding : Fin n ↪ ℕ)) := by
  let m := ((wordSet L).biUnion id).sup id
  let f : ℕ → Fin (m+1) := fun i => ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨m + 1, (wordSet L).image (Finset.image f), ?_⟩
  rw [image_image]
  symm
  refine (image_congr (g := id) ?_).trans image_id
  intro s hs
  change (s.image f).image Fin.valEmbedding = s
  rw [image_image]
  refine (image_congr (g := id) ?_).trans image_id
  intro i hi
  exact min_eq_left (show i ≤ m from le_sup (f := id) (mem_biUnion.mpr ⟨s, hs, hi⟩))

theorem downClosure_image {α : Type} (C : Finset (Finset α)) (e : α → ℕ) :
    downClosure (↑(C.image (Finset.image e)) : Set (Finset ℕ)) =
      (downClosure (↑C : Set (Finset α))).map e := by
  refine SetLike.ext fun σ => ?_
  rw [mem_downClosure, mem_map_iff]
  constructor
  · rintro ⟨hne, s, hs, hsub⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp hsub
    exact ⟨t, mem_downClosure.mpr ⟨image_nonempty.mp hne, c, hc, ht⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hne, c, hc, hsub⟩ := mem_downClosure.mp ht
    exact ⟨hne.image _, c.image e, mem_image_of_mem _ hc, image_subset_image hsub⟩

variable {n : ℕ} {C : Code n} {L : Rows} (e : Fin n ↪ ℕ)
  (h : wordSet L = C.image (Finset.image e))
include h

theorem listComplex_eq_map : listComplex L = C.complex.map e := by
  rw [listComplex, h]
  exact downClosure_image C e

theorem sparseLists_iff (k : ℕ) : sparseLists k L ↔ C.IsSparse k := by
  unfold sparseLists Code.IsSparse
  rw [h, forall_mem_image]
  simp only [card_image_of_injective _ e.injective]

private theorem word_mem_iff (σ : Finset (Fin n)) : σ.image e ∈ wordSet L ↔ σ ∈ C := by
  simp [h, mem_image, image_inj e.injective]

/-- Local goodness on natural-number labels agrees with Definition 2.14. -/
theorem goodLists_iff : goodLists L ↔ C.LocallyGood := by
  rw [proposition_2_18, goodLists, listComplex_eq_map e h]
  constructor
  · intro hg σ hσ
    by_contra hmiss
    have ht := hg _ (mem_map_iff.mpr ⟨σ, hσ.1, rfl⟩) (mt (word_mem_iff e h σ).mp hmiss)
    rw [← map_link e e.injective] at ht
    exact hσ.2 ((TopComb.Nerve.relabelHomeomorph _ e).contractibleSpace_iff.mpr ht)
  · intro hg σ hσ hmiss
    obtain ⟨s, hs, rfl⟩ := mem_map_iff.mp hσ
    rw [← map_link e e.injective]
    apply (TopComb.Nerve.relabelHomeomorph _ e).contractibleSpace_iff.mp
    by_contra hn
    exact hmiss ((word_mem_iff e h s).mpr (hg ⟨hs, hn⟩))

/-- Local greatness on natural-number labels agrees with Definition 5.11. -/
theorem greatLists_iff_locallyGreat : greatLists L ↔ C.LocallyGreat := by
  change (∀ σ ∈ listComplex L, σ ∉ wordSet L → Collapsible (link (listComplex L) σ)) ↔ _
  rw [listComplex_eq_map e h]
  constructor
  · intro hg σ hσ hmiss
    have ht := hg _ (mem_map_iff.mpr ⟨σ, hσ, rfl⟩) (mt (word_mem_iff e h σ).mp hmiss)
    rw [← map_link e e.injective, Collapsible.map_iff_of_injective _ e.injective] at ht
    exact (proposition_B_2 _).mpr ht
  · intro hg σ hσ hmiss
    obtain ⟨s, hs, rfl⟩ := mem_map_iff.mp hσ
    rw [← map_link e e.injective, Collapsible.map_iff_of_injective _ e.injective]
    exact (proposition_B_2 _).mp (hg s hs (mt (word_mem_iff e h s).mpr hmiss))

end NeuralCodes
