module

public import FewVertices.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Maximum disjoint families of forbidden sets -/

noncomputable section

namespace FewVertices

open Finset
open scoped Classical

variable {N : ℕ}

/-- A collection of distinct, pairwise disjoint members of the forbidden family. -/
def IsMatching (F : Set (Finset (Fin (N+1)))) (M : Finset (Finset (Fin (N+1)))) : Prop :=
  (↑M : Set (Finset (Fin (N+1)))) ⊆ F ∧
    (↑M : Set (Finset (Fin (N+1)))).Pairwise Disjoint

def matchings (F : Set (Finset (Fin (N+1)))) : Finset (Finset (Finset (Fin (N+1)))) :=
  univ.filter (IsMatching F)

/-- The maximum number of distinct pairwise disjoint forbidden sets. -/
def matchingNumber (F : Set (Finset (Fin (N+1)))) : ℕ :=
  (matchings F).sup Finset.card

theorem exists_maximumMatching (F : Set (Finset (Fin (N+1)))) :
    ∃ M, IsMatching F M ∧ M.card = matchingNumber F := by
  have h : (matchings F).Nonempty := ⟨∅, by simp [matchings, IsMatching]⟩
  obtain ⟨M,hm, hmax⟩ := Finset.exists_max_image (matchings F) Finset.card h
  refine ⟨M, (mem_filter.mp hm).2, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup (f := Finset.card) hm
  · exact Finset.sup_le fun T hT => hmax T hT

/-- Enumerate a maximum matching by the ordinal of its size. -/
theorem exists_matchingBlocks (F : Set (Finset (Fin (N+1)))) (he : ∅ ∉ F) :
    ∃ S : Fin (matchingNumber F) → Finset (Fin (N+1)),
      (∀ i, (S i).Nonempty) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧ Set.range S ⊆ F := by
  obtain ⟨M,hM,hm⟩ := exists_maximumMatching F
  let e := (finCongr hm.symm).trans M.equivFin.symm
  let S := fun i => (e i).val
  have hmem (i : Fin (matchingNumber F)) : S i ∈ M := (e i).property
  refine ⟨S, fun i => Finset.nonempty_iff_ne_empty.mpr ?_, ?_, ?_⟩
  · exact fun h => he (h ▸ hM.1 (hmem i))
  · intro i j hij
    apply hM.2 (hmem i) (hmem j)
    exact fun h => hij (e.injective (Subtype.ext h))
  · rintro _ ⟨i,rfl⟩
    exact hM.1 (hmem i)

end FewVertices
