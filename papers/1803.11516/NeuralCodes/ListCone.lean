module

public import NeuralCodes.ListModel

/-!
# Effective cone reductions for local goodness and local greatness

On a generating family of a finite complex, enumerate the nonempty faces and shift each
vertex label by one. For each shifted face, write both that face and its union with the
singleton `{0}`. The resulting code has the same nonempty words as the cone code of
Theorems 4.3 and 5.18. The empty word does not enter either recognition problem.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

/-- The cone construction on lists of generators, with cone vertex `0`. -/
def coneLists (C : Rows) : Rows :=
  let F := (codeFaces C).map (List.map Nat.succ)
  F ++ F.map (List.cons 0)

open Primrec in
theorem primrec_coneLists : Primrec coneLists := by
  have h : Primrec fun C => (codeFaces C).map (List.map Nat.succ) :=
    list_map primrec_codeFaces (list_map snd (Primrec.succ.comp snd))
  exact list_append.comp h (list_map h (list_cons.comp (const 0) snd))

private theorem toFinset_succ (s : List ℕ) :
    (s.map Nat.succ).toFinset = s.toFinset.image Nat.succ := by
  ext x
  simp

private theorem zero_notMem_succ {C : Rows} {σ : Finset ℕ}
    (hσ : σ ∈ (listComplex C).map Nat.succ) : 0 ∉ σ := by
  obtain ⟨τ, -, rfl⟩ := mem_map_iff.mp hσ
  simp

/-- Erasing the cone vertex from a word leaves a shifted face of the original complex. -/
theorem mem_wordSet_coneLists {C : Rows} {σ : Finset ℕ} :
    σ ∈ wordSet (coneLists C) ↔ σ.erase 0 ∈ (listComplex C).map Nat.succ := by
  simp only [wordSet, coneLists, List.mem_toFinset, List.mem_map, List.mem_append]
  constructor
  · rintro ⟨s, (⟨t, ht, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩), rfl⟩
    · rw [toFinset_succ, erase_eq_of_notMem (by simp)]
      exact mem_map_iff.mpr ⟨_, mem_codeFaces_iff.mpr ⟨t, ht, rfl⟩, rfl⟩
    · rw [List.toFinset_cons, toFinset_succ, erase_insert (by simp)]
      exact mem_map_iff.mpr ⟨_, mem_codeFaces_iff.mpr ⟨t, ht, rfl⟩, rfl⟩
  · intro h
    obtain ⟨τ, hτ, he⟩ := mem_map_iff.mp h
    obtain ⟨t, ht, rfl⟩ := mem_codeFaces_iff.mp hτ
    by_cases h0 : 0 ∈ σ
    · exact ⟨_, .inr ⟨_, ⟨t, ht, rfl⟩, rfl⟩, by
        rw [List.toFinset_cons, toFinset_succ, he, insert_erase h0]⟩
    · exact ⟨_, .inl ⟨t, ht, rfl⟩, by rw [toFinset_succ, he, erase_eq_of_notMem h0]⟩

private theorem missing_eq_zero {C : Rows} {σ : Finset ℕ}
    (h : σ ∈ listComplex (coneLists C)) (hmiss : σ ∉ wordSet (coneLists C)) : σ = {0} := by
  obtain ⟨hs, τ, ht, hst⟩ := mem_downClosure.mp h
  by_contra hne
  have hσ : (σ.erase 0).Nonempty :=
    nonempty_iff_ne_empty.mpr fun he => ((erase_eq_empty_iff σ 0).mp he).elim hs.ne_empty hne
  apply hmiss
  exact mem_wordSet_coneLists.mpr
    ((((listComplex C).map Nat.succ).isRelLowerSet_faces (mem_wordSet_coneLists.mp ht)).2
      (erase_subset_erase 0 hst) hσ)

private theorem insert_zero_word {C : Rows} {σ : Finset ℕ}
    (hσ : σ ∈ (listComplex C).map Nat.succ) : insert 0 σ ∈ wordSet (coneLists C) := by
  rwa [mem_wordSet_coneLists, erase_insert (zero_notMem_succ hσ)]

private theorem zero_missing {C : Rows} (hC : codeFaces C ≠ []) :
    {0} ∈ listComplex (coneLists C) ∧ {0} ∉ wordSet (coneLists C) := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hC
  have hs' : s.toFinset.image Nat.succ ∈ (listComplex C).map Nat.succ :=
    mem_map_iff.mpr ⟨_, mem_codeFaces_iff.mpr ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨mem_downClosure.mpr ⟨singleton_nonempty _, _, insert_zero_word hs',
    singleton_subset_iff.mpr (mem_insert_self ..)⟩, ?_⟩
  intro hm
  have h := (((listComplex C).map Nat.succ).isRelLowerSet_faces
    (mem_wordSet_coneLists.mp hm)).1
  simp at h

/-- For a nonvoid input the only missing nonempty face is the cone vertex. -/
theorem coneLists_missing_iff {C : Rows} (hC : codeFaces C ≠ []) (s : Finset ℕ) :
    s ∈ listComplex (coneLists C) ∧ s ∉ wordSet (coneLists C) ↔ s = {0} := by
  exact ⟨fun h => missing_eq_zero h.1 h.2, by rintro rfl; exact zero_missing hC⟩

/-- The link of the cone vertex is the original complex with shifted labels. -/
theorem link_coneLists (C : Rows) :
    link (listComplex (coneLists C)) {0} = (listComplex C).map Nat.succ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, disjoint_singleton_right, union_comm, ← insert_eq]
  constructor
  · rintro ⟨hσ, h0, hin⟩
    obtain ⟨-, τ, ht, hsub⟩ := mem_downClosure.mp hin
    have hst := erase_subset_erase 0 hsub
    rw [erase_insert h0] at hst
    exact (((listComplex C).map Nat.succ).isRelLowerSet_faces
      (mem_wordSet_coneLists.mp ht)).2 hst hσ
  · intro h
    exact ⟨(((listComplex C).map Nat.succ).isRelLowerSet_faces h).1, zero_notMem_succ h,
      mem_downClosure.mpr ⟨insert_nonempty .., _, insert_zero_word h, Subset.rfl⟩⟩

private theorem coneLists_iff {C : Rows} (hC : codeFaces C ≠ [])
    (P : PreAbstractSimplicialComplex ℕ → Prop) :
    (∀ σ ∈ listComplex (coneLists C), σ ∉ wordSet (coneLists C) →
      P (link (listComplex (coneLists C)) σ)) ↔ P ((listComplex C).map Nat.succ) := by
  rw [← link_coneLists]
  constructor
  · exact fun h => h _ (zero_missing hC).1 (zero_missing hC).2
  · intro h σ hσ hmiss
    rwa [missing_eq_zero hσ hmiss]

/-- The cone test for local goodness on lists of generators. -/
theorem goodLists_coneLists_iff {C : Rows} (hC : codeFaces C ≠ []) :
    goodLists (coneLists C) ↔ IsContractible (listComplex C) := by
  refine (coneLists_iff hC IsContractible).trans ?_
  exact (TopComb.Nerve.relabelHomeomorph (listComplex C)
    ⟨Nat.succ, Nat.succ_injective⟩).contractibleSpace_iff.symm

/-- The cone test for local greatness on lists of generators. -/
theorem greatLists_coneLists_iff {C : Rows} (hC : codeFaces C ≠ []) :
    greatLists (coneLists C) ↔ Collapsible (listComplex C) :=
  (coneLists_iff hC Collapsible).trans (Collapsible.map_iff_of_injective _ Nat.succ_injective)

/-- Coning increases the bound on the number of vertices by exactly one. -/
theorem sparseLists_coneLists_iff (k : ℕ) (C : Rows) :
    sparseLists (k + 1) (coneLists C) ↔ sparseLists k C := by
  constructor
  · intro h σ hσ
    by_cases he : σ = ∅
    · simp [he]
    have hface : σ ∈ listComplex C :=
      mem_downClosure.mpr ⟨nonempty_iff_ne_empty.mpr he, σ, hσ, Subset.rfl⟩
    have hs : σ.image Nat.succ ∈ (listComplex C).map Nat.succ :=
      mem_map_iff.mpr ⟨σ, hface, rfl⟩
    have hh := h _ (insert_zero_word hs)
    rwa [card_insert_of_notMem (zero_notMem_succ hs),
      card_image_of_injective _ Nat.succ_injective, Nat.add_le_add_iff_right] at hh
  · intro h σ hσ
    obtain ⟨τ, hτ, he⟩ := mem_map_iff.mp (mem_wordSet_coneLists.mp hσ)
    obtain ⟨-, c, hc, hsub⟩ := mem_downClosure.mp hτ
    have hle : (σ.erase 0).card ≤ k := by
      rw [← he, card_image_of_injective _ Nat.succ_injective]
      exact (card_le_card hsub).trans (h c hc)
    exact (card_le_card (insert_erase_subset 0 σ)).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right hle 1))

private theorem listComplex_bot {C : Rows} (he : codeFaces C = []) :
    listComplex C = ⊥ := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨t, ht, -⟩ := mem_codeFaces_iff.mp h
  simp [he] at ht

theorem not_contractible_bot :
    ¬ IsContractible (⊥ : PreAbstractSimplicialComplex ℕ) := by
  intro h
  have : ContractibleSpace (TopComb.Nerve.Poly (⊥ : PreAbstractSimplicialComplex ℕ)) := h
  obtain ⟨_, hx⟩ := Classical.arbitrary (TopComb.Nerve.Poly (⊥ : PreAbstractSimplicialComplex ℕ))
  exact hx

open Primrec in
private theorem primrec_cone_with_default (D : Rows) :
    Primrec fun C => if codeFaces C = [] then D else coneLists C :=
  Primrec.ite (Primrec.eq.comp primrec_codeFaces (const [])) (const D) primrec_coneLists

/-- **Theorem 4.3**, many-one reduction. Contractibility in dimension at most `d` reduces to
local goodness with sparsity at most `d + 2`. A generating family without any nonempty face
is sent to a code exceeding the sparsity bound. -/
theorem contractibleDim_reduces (d : ℕ) : contractibleDim d ≤₀ sparseGood (d + 2) := by
  refine ⟨_, (primrec_cone_with_default [List.range (d + 3)]).to_comp, fun C => ?_⟩
  by_cases h : codeFaces C = []
  · have hn : ¬ sparseLists (d + 2) [List.range (d + 3)] := by
      intro hs
      have hh := hs (range (d + 3)) (by simp [wordSet, List.toFinset_range])
      simp at hh
    simp [h, contractibleDim, sparseGood, listComplex_bot h, not_contractible_bot, hn]
  · rw [ite_eq_right h, contractibleDim, sparseGood, sparseLists_coneLists_iff,
      goodLists_coneLists_iff h]

/-- **Theorem 5.18**, many-one reduction on generating families. A void complex is sent
to the code `01, 02`, where the missing singleton `0` has a disconnected link. -/
theorem collapsible_reduces_greatLists :
    (fun C => Collapsible (listComplex C)) ≤₀ greatLists := by
  refine ⟨_, (primrec_cone_with_default [[0, 1], [0, 2]]).to_comp, fun C => ?_⟩
  by_cases h : codeFaces C = []
  · have hn : ¬ greatLists [[0, 1], [0, 2]] := by
      rw [greatLists_iff]
      unfold collapseLists
      decide +kernel
    have hb : ¬ Collapsible (listComplex C) := fun hc => hc.ne_bot (listComplex_bot h)
    simp [h, hn, hb]
  · rw [ite_eq_right h, greatLists_coneLists_iff h]

end NeuralCodes
