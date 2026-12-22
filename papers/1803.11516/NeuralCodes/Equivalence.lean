module

public import NeuralCodes.CollapseWedge
public import NeuralCodes.JoinQueries
public import NeuralCodes.ListCone
public import NeuralCodes.SmallLinks
public import NeuralCodes.ValidLists
public import NeuralCodes.Wedge

/-!
# Recognition problems of Sections 4 and 5 up to many-one equivalence

On generating lists, contractibility in dimension at most `d` and local goodness at sparsity
at most `d + 2` are many-one equivalent. The reverse reduction takes the union of all the
links to be tested along a shared vertex. It never raises their dimension. A void link makes
the entire test negative. The same construction reduces local greatness to collapsibility.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

/-- One complex encoding all missing-face tests of a code. -/
def linkTest (C : Rows) : Rows := combine ((missingFaces C).map (linkFaces C))

theorem primrec_linkTest : Primrec linkTest :=
  primrec_combine.comp (Primrec.list_map primrec_missingFaces primrec_linkFaces)

theorem listComplex_linkFaces (C : Rows) (s : List ℕ) :
    listComplex (linkFaces C s) = link (listComplex C) s.toFinset := by
  refine SetLike.ext fun τ => ?_
  rw [listComplex, mem_downClosure]
  constructor
  · rintro ⟨hne, σ, hσ, hsub⟩
    have hm : σ ∈ link (listComplex C) s.toFinset := mem_linkFaces_iff.mpr hσ
    exact ((link (listComplex C) s.toFinset).isRelLowerSet_faces hm).2 hsub hne
  · intro h
    exact ⟨((link (listComplex C) s.toFinset).isRelLowerSet_faces h).1, τ,
      mem_linkFaces_iff.mp h, Subset.rfl⟩

theorem sparseLists_linkTest {d : ℕ} {C : Rows} (h : sparseLists (d + 2) C) :
    sparseLists (d + 1) (linkTest C) := by
  apply sparseLists_combine (by omega)
  intro L hL
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hL
  intro τ hτ
  have ht : τ ∈ link (listComplex C) s.toFinset := mem_linkFaces_iff.mpr hτ
  obtain ⟨-, hdisj, hu⟩ := mem_link.mp ht
  obtain ⟨-, w, hw, hsub⟩ := mem_downClosure.mp hu
  have hle := (card_le_card hsub).trans (h w hw)
  rw [card_union_of_disjoint hdisj] at hle
  have hpos := (mem_downClosure.mp (mem_missingFaces_iff.mpr ⟨s, hs, rfl⟩).1).1.card_pos
  omega

private theorem all_links_iff (P : _root_.PreAbstractSimplicialComplex ℕ → Prop) (C : Rows) :
    (∀ L ∈ (missingFaces C).map (linkFaces C), P (listComplex L)) ↔
      ∀ σ ∈ listComplex C, σ ∉ wordSet C → P (link (listComplex C) σ) := by
  rw [List.forall_mem_map]
  simp only [listComplex_linkFaces]
  constructor
  · intro h σ hm hn
    obtain ⟨s, hs, rfl⟩ := mem_missingFaces_iff.mp ⟨hm, hn⟩
    exact h s hs
  · intro h s hs
    obtain ⟨hm, hn⟩ := mem_missingFaces_iff.mpr ⟨s, hs, rfl⟩
    exact h _ hm hn

/-- Local goodness can be tested by one contractibility query. -/
theorem isContractible_linkTest_iff (C : Rows) :
    IsContractible (listComplex (linkTest C)) ↔ goodLists C := by
  apply Iff.trans _ (all_links_iff IsContractible C)
  apply combine_iff _ not_contractible_bot
  · exact (Collapsible.point 0).contractibleSpace (A := ⊤) (le_top _)
  · intro K f hf
    exact (TopComb.Nerve.relabelHomeomorph K ⟨f, hf⟩).contractibleSpace_iff.symm
  · exact fun _ _ => isContractible_sup_iff

/-- The same query complex tests local greatness by collapsibility. -/
theorem collapsible_linkTest_iff (C : Rows) :
    Collapsible (listComplex (linkTest C)) ↔ greatLists C := by
  apply Iff.trans _ (all_links_iff Collapsible C)
  apply combine_iff _ (fun h => h.ne_bot rfl) (Collapsible.point 0)
  · exact fun _ _ hf => Collapsible.map_iff_of_injective _ hf
  · exact fun _ _ => collapsible_sup_iff

/-- **Theorem 4.3**, the many-one equivalence for every dimension bound. Out-of-range inputs
are rejected on both sides. -/
theorem contractibleDim_manyOneEquiv (d : ℕ) :
    ManyOneEquiv (contractibleDim d) (sparseGood (d + 2)) := by
  classical
  have hr := Primrec.ite (primrec_sparseLists (d+2)) primrec_linkTest (.const [])
  refine ⟨contractibleDim_reduces d, _, hr.to_comp, fun C => ?_⟩
  by_cases hs : sparseLists (d + 2) C
  · simp [hs, contractibleDim, sparseGood, sparseLists_linkTest hs, isContractible_linkTest_iff]
  · have hb : listComplex [] = ⊥ := by
      refine SetLike.ext fun σ => ?_
      simp [listComplex, mem_downClosure, wordSet]
      exact fun h => h
    simp [hs, sparseGood, contractibleDim, hb, not_contractible_bot]

theorem computable_contractibility_iff_localGoodness (d : ℕ) :
    ComputablePred (contractibleDim d) ↔ ComputablePred (sparseGood (d + 2)) :=
  ⟨ComputablePred.computable_of_manyOneReducible (contractibleDim_manyOneEquiv d).2,
    ComputablePred.computable_of_manyOneReducible (contractibleDim_manyOneEquiv d).1⟩

/-- **Theorem 4.3**, dimension four corresponds to sparsity six. -/
theorem theorem_4_3_undecidability_iff :
    ¬ ComputablePred (sparseGood 6) ↔ ¬ ComputablePred (contractibleDim 4) :=
  not_congr (computable_contractibility_iff_localGoodness 4).symm

/-- The corresponding criterion for the printed sparsity bound. -/
theorem five_sparse_undecidability_iff :
    ¬ ComputablePred (sparseGood 5) ↔ ¬ ComputablePred (contractibleDim 3) :=
  not_congr (computable_contractibility_iff_localGoodness 3).symm

/-- **Proposition 4.4** on arbitrary lists of codewords, rejecting inputs above the bound. -/
theorem proposition_4_4_primrec : PrimrecPred (sparseGood 3) := by
  apply ((primrec_sparseLists 3).and primrec_greatLists).of_eq
  intro L
  obtain ⟨n, C, h⟩ := exists_numbering L
  rw [sparseGood, sparseLists_iff _ h, goodLists_iff _ h, greatLists_iff_locallyGreat _ h]
  exact and_congr_right fun hs => (proposition_4_4 hs).symm

theorem primrec_contractibleDim_one : PrimrecPred (contractibleDim 1) := by
  apply ((primrec_sparseLists 2).and
    (primrec_collapseLists.comp primrec_codeFaces)).of_eq
  intro L
  have hf (σ) : σ ∈ listComplex L ↔ σ ∈ ((codeFaces L).map List.toFinset).toFinset := by
    simp only [List.mem_toFinset, List.mem_map]
    exact mem_codeFaces_iff
  obtain ⟨n, C, h⟩ := exists_numbering L
  rw [contractibleDim, collapseLists_iff_collapsible hf, sparseLists_iff _ h,
    listComplex_eq_map _ h, Collapsible.map_iff_of_injective _ Fin.valEmbedding.injective]
  apply and_congr_right
  intro hs
  rw [← (show IsContractible C.complex ↔ IsContractible (C.complex.map Fin.valEmbedding) from
    (TopComb.Nerve.relabelHomeomorph _ _).contractibleSpace_iff), ← proposition_B_2]
  refine ⟨lemma_5_5_contractible,
    (contractible_implies_collapsible_iff_dimension_le_one 1).mpr le_rfl n C.complex ?_⟩
  intro σ hσ
  obtain ⟨-, w, hw, hsub⟩ := Code.mem_complex.mp hσ
  exact (card_le_card hsub).trans (hs w hw)

theorem collapsibility_manyOneEquiv_greatLists :
    ManyOneEquiv (fun C => Collapsible (listComplex C)) greatLists :=
  ⟨collapsible_reduces_greatLists, linkTest, primrec_linkTest.to_comp,
    fun C => (collapsible_linkTest_iff C).symm⟩

end NeuralCodes
