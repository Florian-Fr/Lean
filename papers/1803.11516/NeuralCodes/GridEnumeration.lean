module

public import NeuralCodes.ListModel

/-!
# Enumerating inputs for the grid bound in Lemma 4.2

Sublists of the first `n` labels represent the possible words. Sublists of that enumeration
represent the codes. This includes the code with no words and the code with only the empty word.
-/

@[expose] public section

namespace NeuralCodes.Grid

open Finset

/-- Representatives of all codes on `n` neurons as lists of lists of natural numbers. -/
def allCodes (n : ℕ) : List Rows := (List.range n).sublists'.sublists'

theorem primrec_allCodes : Primrec allCodes :=
  primrec_sublists.comp (primrec_sublists.comp Primrec.list_range)

theorem length_allCodes (n : ℕ) : (allCodes n).length = 2 ^ (2 ^ n) := by
  simp [allCodes, List.length_sublists']

private theorem allWords (n : ℕ) :
    wordSet (List.range n).sublists' =
      (univ : Code n).image (Finset.image Fin.valEmbedding) := by
  ext σ
  rw [wordSet, List.mem_toFinset, List.mem_map, mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsub : s.toFinset ⊆ (univ : Finset (Fin n)).image Fin.valEmbedding := by
      intro i hi
      have hlt := List.mem_range.mp ((List.mem_sublists'.mp hs).subset (List.mem_toFinset.mp hi))
      exact mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, rfl⟩
    obtain ⟨τ, -, he⟩ := subset_image_iff.mp hsub
    exact ⟨τ, mem_univ _, he⟩
  · rintro ⟨τ, -, rfl⟩
    refine ⟨(List.range n).filter (fun i => decide (i ∈ τ.image Fin.valEmbedding)),
      List.mem_sublists'.mpr List.filter_sublist, ?_⟩
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact j.isLt

/-- Every code has a representative in the enumeration used for the grid bound. -/
theorem mem_allCodes {n : ℕ} (C : Code n) :
    ∃ L ∈ allCodes n, wordSet L = C.image (Finset.image Fin.valEmbedding) := by
  let W := C.image (Finset.image Fin.valEmbedding)
  refine ⟨(List.range n).sublists'.filter (fun s => decide (s.toFinset ∈ W)),
    List.mem_sublists'.mpr List.filter_sublist, ?_⟩
  ext σ
  simp only [wordSet, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, rfl⟩
    exact hs
  · intro hσ
    have hm : σ ∈ wordSet (List.range n).sublists' := by
      rw [allWords]
      exact image_subset_image (subset_univ C) hσ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact ⟨s, ⟨hs, hσ⟩, rfl⟩

/-- All outputs of the grid-bound enumeration are codes on the prescribed labels. -/
theorem allCodes_bounded {n : ℕ} {L : Rows} (h : L ∈ allCodes n) :
    ∃ C : Code n, wordSet L = C.image (Finset.image Fin.valEmbedding) := by
  have hs : wordSet L ⊆ (univ : Code n).image (Finset.image Fin.valEmbedding) := by
    rw [← allWords]
    intro σ hσ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσ)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨s, (List.mem_sublists'.mp h).subset hs, rfl⟩)
  obtain ⟨C, -, he⟩ := subset_image_iff.mp hs
  exact ⟨C, he.symm⟩

end NeuralCodes.Grid
