module

public import NeuralCodes.Equivalence

/-!
# Exact dimension and bounded dimension in Lemma 4.2

A complex of dimension at most `d` can be presented by generators. For the problem in
dimension exactly `d`, we take a list of all the nonempty faces. To reduce the first
recognition problem to the second, attach a `d`-simplex along one vertex and enumerate the
faces of the resulting complex. A void complex remains void.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

/-- The input lists precisely the nonempty faces of a contractible complex of dimension
exactly `d` (Lemma 4.2 for `d = 4`). -/
def exactContractible (d : ℕ) (F : Rows) : Prop :=
  validFaceList F ∧ sparseLists (d + 1) F ∧ ¬ sparseLists d F ∧ IsContractible (listComplex F)

private theorem mem_faces (L : Rows) (σ : Finset ℕ) :
    σ ∈ listComplex L ↔ σ ∈ wordSet (codeFaces L) := by
  rw [wordSet, List.mem_toFinset, List.mem_map]
  exact mem_codeFaces_iff

private theorem faces_complex (L : Rows) : listComplex (codeFaces L) = listComplex L := by
  have h : validFaceList (codeFaces L) := ⟨_, mem_faces L⟩
  exact SetLike.ext fun σ => ((validFaceList_iff _).mp h σ).trans (mem_faces L σ).symm

private theorem sparse_iff (k : ℕ) (L : Rows) :
    sparseLists k L ↔ ∀ σ ∈ listComplex L, σ.card ≤ k := by
  constructor
  · intro h σ hσ
    obtain ⟨-, τ, hτ, hστ⟩ := mem_downClosure.mp hσ
    exact (card_le_card hστ).trans (h τ hτ)
  · intro h σ hσ
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · simp
    exact h σ (mem_downClosure.mpr ⟨hne, σ, hσ, Subset.rfl⟩)

private theorem simplex_complex (d : ℕ) :
    listComplex [List.range (d + 1)] = simplex (range (d + 1)) := by
  refine SetLike.ext fun σ => ?_
  simp [listComplex, mem_downClosure, wordSet, mem_simplex, List.toFinset_range]

open JoinQueries

private theorem simplex_nonempty (d : ℕ) : [List.range (d + 1)].flatten ≠ [] := by simp

private theorem padded_contractible {L : Rows} (d : ℕ) (hL : L.flatten ≠ []) :
    IsContractible (listComplex (JoinQueries.pair L [List.range (d + 1)])) ↔
      IsContractible (listComplex L) := by
  rw [complex_pair hL (simplex_nonempty d),
    isContractible_sup_iff (intersection hL (simplex_nonempty d))]
  have hc : IsContractible (listComplex [List.range (d + 1)]) := by
    rw [simplex_complex]
    exact (collapsible_simplex ⟨0, mem_range.mpr (by omega)⟩).contractibleSpace
      (A := ⊤) (le_top _)
  have he (K : PreAbstractSimplicialComplex ℕ) (b : Bool) (F : Rows) :
      IsContractible (K.map (label b F)) ↔ IsContractible K :=
    (TopComb.Nerve.relabelHomeomorph K ⟨_, label_injective b F⟩).contractibleSpace_iff.symm
  rw [he, he, and_iff_left hc]

private theorem padded_sparse {L : Rows} (d k : ℕ) (hL : L.flatten ≠ []) :
    sparseLists k (codeFaces (JoinQueries.pair L [List.range (d + 1)])) ↔
      sparseLists k L ∧ d + 1 ≤ k := by
  rw [sparse_iff, faces_complex, complex_pair hL (simplex_nonempty d),
    simplex_complex, sparse_iff]
  constructor
  · intro h
    constructor
    · intro σ hσ
      have hh := h _ (mem_sup.mpr (.inl (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)))
      rwa [card_image_of_injective _ (label_injective _ _)] at hh
    · have hσ : range (d + 1) ∈ simplex (range (d + 1)) :=
        mem_simplex.mpr ⟨⟨0, mem_range.mpr (by omega)⟩, Subset.rfl⟩
      have hh := h _ (mem_sup.mpr (.inr (mem_map_iff.mpr ⟨_, hσ, rfl⟩)))
      rwa [card_image_of_injective _ (label_injective _ _), card_range] at hh
  · rintro ⟨h, hd⟩ σ hσ
    rcases mem_sup.mp hσ with hl | hr
    · obtain ⟨τ, ht, rfl⟩ := mem_map_iff.mp hl
      exact card_image_le.trans (h τ ht)
    · obtain ⟨τ, ht, rfl⟩ := mem_map_iff.mp hr
      have hc := card_le_card (mem_simplex.mp ht).2
      rw [card_range] at hc
      exact card_image_le.trans (hc.trans hd)

/-- Attach a simplex along a vertex and list every nonempty face. -/
def padDimension (d : ℕ) (L : Rows) : Rows :=
  codeFaces (JoinQueries.pair L [List.range (d + 1)])

theorem primrec_padDimension (d : ℕ) : Primrec (padDimension d) :=
  primrec_codeFaces.comp (primrec_pair.comp .id (.const _))

/-- Every nonvoid input within the bound gives a valid list of dimension exactly
`d`, regardless of contractibility. -/
theorem padDimension_valid {L : Rows} {d : ℕ} (hne : L.flatten ≠ [])
    (hs : sparseLists (d + 1) L) :
    validFaceList (padDimension d L) ∧ sparseLists (d + 1) (padDimension d L) ∧
      ¬ sparseLists d (padDimension d L) := by
  refine ⟨⟨_, mem_faces _⟩, (padded_sparse d _ hne).mpr ⟨hs, le_rfl⟩, ?_⟩
  exact fun h => (Nat.not_succ_le_self d) ((padded_sparse d _ hne).mp h).2

/-- The dimension bound and contractibility are both tested by the exact-dimension problem. -/
theorem exactContractible_padDimension (d : ℕ) (L : Rows) :
    exactContractible d (padDimension d L) ↔ contractibleDim d L := by
  by_cases hL : L.flatten = []
  · have hf : padDimension d L = [] := by simp [padDimension, JoinQueries.pair, hL, codeFaces]
    simp [exactContractible, hf, contractibleDim, bot_of_flatten hL, not_contractible_bot,
      sparseLists, wordSet]
  have hv : validFaceList (padDimension d L) := ⟨_, mem_faces _⟩
  rw [exactContractible, and_iff_right hv, padDimension, padded_sparse _ _ hL,
    padded_sparse _ _ hL, faces_complex, padded_contractible d hL]
  simp [contractibleDim]

/-- Contractibility on the explicit face lists of dimension exactly `d` is many-one
equivalent to contractibility on generating lists of dimension at most `d`. -/
theorem exactContractible_manyOneEquiv (d : ℕ) :
    ManyOneEquiv (exactContractible d) (contractibleDim d) := by
  classical
  have ht := primrec_validFaceList.and (primrec_sparseLists d).not
  have hr := Primrec.ite ht Primrec.id (Primrec.const [])
  refine ⟨⟨_, hr.to_comp, fun L => ?_⟩,
    padDimension d, (primrec_padDimension d).to_comp,
      fun L => (exactContractible_padDimension d L).symm⟩
  by_cases h : validFaceList L ∧ ¬ sparseLists d L
  · simp [exactContractible, contractibleDim, h.1, h.2]
  · rw [ite_eq_right h]
    have hb : listComplex [] = ⊥ := bot_of_flatten rfl
    simp only [contractibleDim, hb, not_contractible_bot, and_false, iff_false]
    exact fun he => h ⟨he.1, he.2.2.1⟩

/-- **Theorem 4.3** with the source problem on explicit face lists of dimension exactly `d`. -/
theorem exactContractible_manyOneEquiv_sparseGood (d : ℕ) :
    ManyOneEquiv (exactContractible d) (sparseGood (d + 2)) :=
  (exactContractible_manyOneEquiv d).trans (contractibleDim_manyOneEquiv d)

/-- The undecidability statements of Lemma 4.2 and Theorem 4.3 at sparsity six are
equivalent on explicit face lists and lists of codewords. -/
theorem lemma_4_2_iff_theorem_4_3 :
    ¬ ComputablePred (exactContractible 4) ↔ ¬ ComputablePred (sparseGood 6) := by
  have h := exactContractible_manyOneEquiv_sparseGood 4
  exact not_congr ⟨ComputablePred.computable_of_manyOneReducible h.2,
    ComputablePred.computable_of_manyOneReducible h.1⟩

end NeuralCodes
