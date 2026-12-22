module

public import NeuralCodes.ListModel

/-!
# Valid face lists and sparsity

In the input to Lemma 5.17, nonempty faces can be listed explicitly. To test validity it
suffices to check the nonempty faces obtained by deleting one vertex at a time. This avoids
enumerating the powerset of a row. For Theorem 4.3 we also test sparsity in the sense of
Definition 4.1, counting each vertex of a word once.
-/

@[expose] public section

namespace NeuralCodes

open Primrec Finset

theorem primrec_dedup : Primrec (@List.dedup ℕ _) := by
  have h : Primrec₂ fun (_ : List ℕ) (p : ℕ × List ℕ) =>
      if p.1 ∈ p.2 then p.2 else p.1 :: p.2 :=
    Primrec.ite (primrec_mem.of_eq (fun _ _ => List.mem_toFinset) |>.comp
      (fst.comp snd) (snd.comp snd)) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))
  refine (list_foldr .id (const []) h).of_eq fun s => ?_
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [id_eq] at ih
    simp only [id_eq, List.foldr_cons, List.dedup_cons' a s, ih]

/-- Sparsity of a code is primitive recursive on lists, allowing repeated labels. -/
theorem primrec_sparseLists (k : ℕ) : PrimrecPred (sparseLists k) := by
  have h : PrimrecPred fun s : List ℕ => s.toFinset.card ≤ k := by
    refine (nat_le.comp (list_length.comp primrec_dedup) (const k)).of_eq fun s => ?_
    rw [Finset.card, List.toFinset_val, Multiset.coe_card]
  exact h.forall_mem_list.of_eq fun _ => by simp [sparseLists, wordSet]

/-- The rows, regarded as sets, list exactly the nonempty faces of a complex. -/
def validFaceList (F : Rows) : Prop :=
  ∃ K : PreAbstractSimplicialComplex ℕ, ∀ σ, σ ∈ K ↔ σ ∈ wordSet F

/-- Every nonempty face of the generated complex occurs among the rows, and conversely. -/
theorem validFaceList_iff (F : Rows) :
    validFaceList F ↔ ∀ σ, σ ∈ listComplex F ↔ σ ∈ wordSet F := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨K, hK⟩ σ
  change σ ∈ downClosure _ ↔ _
  rw [mem_downClosure]
  constructor
  · rintro ⟨hne, τ, hτ, hστ⟩
    exact (hK σ).mp ((K.isRelLowerSet_faces ((hK τ).mpr hτ)).2 hστ hne)
  · intro hσ
    exact ⟨(K.isRelLowerSet_faces ((hK σ).mpr hσ)).1, σ, hσ, subset_refl _⟩

/-- Recognizing complexes by codimension-one inclusions. -/
theorem validFaceList_iff_erase (F : Rows) :
    validFaceList F ↔ ∀ σ ∈ wordSet F, σ.Nonempty ∧
      ∀ i ∈ σ, (σ.erase i).Nonempty → σ.erase i ∈ wordSet F := by
  constructor
  · rintro ⟨K, hK⟩ σ hσ
    have h := K.isRelLowerSet_faces ((hK σ).mpr hσ)
    exact ⟨h.1, fun i _ hi => (hK _).mp (h.2 (erase_subset _ _) hi)⟩
  · intro h
    refine (validFaceList_iff F).mpr fun σ => ?_
    change σ ∈ downClosure _ ↔ _
    rw [mem_downClosure]
    refine ⟨?_, fun hσ => ⟨(h σ hσ).1, σ, hσ, subset_refl _⟩⟩
    rintro ⟨hne, τ, hτ, hστ⟩
    induction τ using Finset.strongInductionOn with
    | _ τ ih =>
      by_cases he : τ ⊆ σ
      · exact he.antisymm hστ ▸ hτ
      obtain ⟨i, hi, hni⟩ := not_subset.mp he
      have hsub := subset_erase.mpr ⟨hστ, hni⟩
      exact ih _ (erase_ssubset hi) ((h τ hτ).2 i hi (hne.mono hsub)) hsub

private def dropLabel (s : List ℕ) (i : ℕ) : List ℕ :=
  s.filter fun j => j ≠ i

private theorem primrec_dropLabel : Primrec₂ dropLabel :=
  Primrec.eq.not.listFilter

private theorem dropLabel_toFinset (s : List ℕ) (i : ℕ) :
    (dropLabel s i).toFinset = s.toFinset.erase i := by
  ext j
  simp [dropLabel, and_comm]

private theorem primrec_nonempty : PrimrecPred fun s : List ℕ => s.toFinset.Nonempty :=
  (Primrec.eq.comp .id (const [])).not.of_eq fun s => by
    simp [Finset.nonempty_iff_ne_empty]

/-- Checking that a face list describes a complex is primitive recursive. -/
theorem primrec_validFaceList : PrimrecPred validFaceList := by
  have hm : PrimrecRel fun (s : List ℕ) (F : Rows) => s.toFinset ∈ wordSet F :=
    primrec_same.exists_mem_list.swap.of_eq fun _ _ => by simp [wordSet]
  have he : PrimrecRel fun (i : ℕ) (p : List ℕ × Rows) =>
      (p.1.toFinset.erase i).Nonempty → p.1.toFinset.erase i ∈ wordSet p.2 := by
    have hr := primrec_dropLabel.comp (fst.comp snd) fst (α := ℕ × List ℕ × Rows)
    refine ((primrec_nonempty.comp hr).not.or (hm.comp hr (snd.comp snd))).primrecRel.of_eq
      fun _ _ => ?_
    simp only [dropLabel_toFinset, ← imp_iff_not_or]
  have hs : PrimrecRel fun (s : List ℕ) (F : Rows) =>
      s.toFinset.Nonempty ∧ ∀ i ∈ s, (s.toFinset.erase i).Nonempty →
      s.toFinset.erase i ∈ wordSet F :=
    (primrec_nonempty.comp fst).and (he.forall_mem_list.comp fst .id)
  refine (hs.forall_mem_list.comp .id .id).of_eq fun F => ?_
  rw [validFaceList_iff_erase]
  simp [wordSet]

/-- Recognition of collapsible complexes from all their faces, with rejection
of invalid face lists, defines a primitive recursive predicate for the problem in Lemma 5.17. -/
theorem primrec_collapsibleFaceList : PrimrecPred fun F : Rows =>
    ∃ K : PreAbstractSimplicialComplex ℕ, (∀ σ, σ ∈ K ↔ σ ∈ wordSet F) ∧ PaperCollapsible K := by
  refine (primrec_validFaceList.and primrec_collapseLists).of_eq fun _ => ?_
  constructor
  · rintro ⟨⟨K, hK⟩, h⟩
    exact ⟨K, hK, (collapseLists_iff hK).mp h⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨⟨K, hK⟩, (collapseLists_iff hK).mpr h⟩

end NeuralCodes
