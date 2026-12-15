module

public import NeuralCodes.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Join
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Collapses: Proposition B.2 and Lemmas 5.5, 5.6

The collapses of Definition 5.1 remove, in one step, every face between a face `σ` and the unique
facet `τ` above it. TauCeti's collapses (`PreAbstractSimplicialComplex.CollapsesTo`,
`PreAbstractSimplicialComplex.Collapsible`) use only free pairs `(σ, τ)` with `dim σ = dim τ - 1`,
which is Definition B.1.

## Main results

* `NeuralCodes.proposition_B_2`: the two notions of collapsibility agree.
* `NeuralCodes.lemma_5_5`, `NeuralCodes.lemma_5_5_contractible`: an elementary collapse preserves
  the homotopy type, and collapsible complexes are contractible.
* `NeuralCodes.lemma_5_6`: an elementary `d`-collapse of a contractible complex leaves a
  contractible nonvoid complex exactly when it is an elementary collapse.

The proof of Lemma 5.6 differs from the paper's Mayer–Vietoris argument: if `σ` is a facet, then
`Δ = Δ' ∪ σ̄` with `Δ' ∩ σ̄ = ∂σ`, and when `Δ'` is contractible the two-cones lemma
(`TopComb.Nerve.nonempty_homotopyEquiv_suspension_inf`) gives `|Δ| ≃ |Σ ∂σ|`, a sphere.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset ContinuousMap

namespace NeuralCodes

variable {ι : Type*}

section Facets

variable {K : _root_.PreAbstractSimplicialComplex ι} {σ τ ω : Finset ι}

/-- In a complex on a finite vertex type, every face lies in a facet. -/
theorem exists_isFacet_superset [Finite ι] (hω : ω ∈ K) : ∃ τ, IsFacet K τ ∧ ω ⊆ τ := by
  have hfin : (K.faces).Finite := Set.toFinite _
  obtain ⟨τ, hωτ, hmax⟩ := hfin.exists_le_maximal hω
  exact ⟨τ, ⟨hmax.prop, fun ρ hρ hτρ => (hmax.eq_of_le hρ hτρ).symm⟩, hωτ⟩

/-- If every face containing `σ` lies in the face `τ ⊇ σ`, then `τ` is the unique facet
containing `σ`. -/
theorem isUniqueFacet_of (hτ : τ ∈ K) (hστ : σ ⊆ τ) (h : ∀ ⦃ω⦄, ω ∈ K → σ ⊆ ω → ω ⊆ τ) :
    IsUniqueFacet K σ τ := by
  refine ⟨⟨hτ, fun ω hω hτω => (h hω (hστ.trans hτω)).antisymm hτω⟩, hστ, ?_⟩
  intro ω hω hσω
  exact (hω.2 hτ (h hω.1 hσω)).symm

/-- On a finite vertex type, every face containing `σ` lies in the unique facet above `σ`. -/
theorem IsUniqueFacet.subset [Finite ι] (h : IsUniqueFacet K σ τ) (hω : ω ∈ K) (hσω : σ ⊆ ω) :
    ω ⊆ τ := by
  obtain ⟨ρ, hρ, hωρ⟩ := exists_isFacet_superset hω
  exact h.2.2 hρ (hσω.trans hωρ) ▸ hωρ

theorem isUniqueFacet_iff [Finite ι] :
    IsUniqueFacet K σ τ ↔ τ ∈ K ∧ σ ⊆ τ ∧ ∀ ⦃ω⦄, ω ∈ K → σ ⊆ ω → ω ⊆ τ :=
  ⟨fun h => ⟨h.1.1, h.2.1, fun _ hω hσω => h.subset hω hσω⟩,
    fun h => isUniqueFacet_of h.1 h.2.1 h.2.2⟩

end Facets

section PropositionB2

variable [DecidableEq ι]

/-- The inductive step of Proposition B.2 (the paper's induction on `dim τ - dim σ`): removing
all faces between `σ` and the face `τ ⊋ σ` that contains every face above `σ` is a collapse in
the sense of Definition B.1. -/
theorem collapsesTo_deletion_of_card (k : ℕ) :
    ∀ (K : _root_.PreAbstractSimplicialComplex ι) (σ τ : Finset ι), (τ \ σ).card = k + 1 →
      σ ∈ K → σ ⊆ τ → τ ∈ K → (∀ ⦃ω⦄, ω ∈ K → σ ⊆ ω → ω ⊆ τ) →
      CollapsesTo K (deletion K σ) := by
  induction k with
  | zero =>
    intro K σ τ hcard hσ hστ hτ h
    obtain ⟨z, hz⟩ := card_eq_one.mp hcard
    have hzτ : z ∈ τ := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
    have hzσ : z ∉ σ := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).2
    have hτeq : τ = insert z σ := by
      ext x
      by_cases hx : x ∈ σ
      · simp [hx, hστ hx]
      · have : x ∈ τ ↔ x ∈ τ \ σ := by simp [hx]
        rw [this, hz]
        simp [hx]
    refine CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair ⟨hσ, hτ, ?_, ?_⟩ rfl)
    · rw [hτeq]
      exact ssubset_insert hzσ
    · intro ω hω hσω
      have hωτ := h hω hσω
      by_cases hzω : z ∈ ω
      · right
        refine hωτ.antisymm ?_
        rw [hτeq]
        exact insert_subset hzω hσω
      · left
        refine (subset_antisymm ?_ hσω)
        intro x hx
        have hxτ := hωτ hx
        rw [hτeq, mem_insert] at hxτ
        rcases hxτ with rfl | hxσ
        · exact absurd hx hzω
        · exact hxσ
  | succ k ih =>
    intro K σ τ hcard hσ hστ hτ h
    have hne : (τ \ σ).Nonempty := card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hne
    have hzτ : z ∈ τ := (mem_sdiff.mp hz).1
    have hzσ : z ∉ σ := (mem_sdiff.mp hz).2
    set σ' := insert z σ with hσ'
    have hσ'τ : σ' ⊆ τ := insert_subset hzτ hστ
    have hσ'K : σ' ∈ K := (K.isRelLowerSet_faces hτ).2 hσ'τ (insert_nonempty z σ)
    have hcard' : (τ \ σ').card = k + 1 := by
      have : τ \ σ = insert z (τ \ σ') := by
        ext x
        simp only [mem_sdiff, mem_insert, σ']
        constructor
        · rintro ⟨hxτ, hxσ⟩
          by_cases hxz : x = z
          · exact Or.inl hxz
          · exact Or.inr ⟨hxτ, by simp [hxz, hxσ]⟩
        · rintro (rfl | ⟨hxτ, hx⟩)
          · exact ⟨hzτ, hzσ⟩
          · exact ⟨hxτ, fun hxσ => hx (Or.inr hxσ)⟩
      rw [this, card_insert_of_notMem (by simp [σ'])] at hcard
      omega
    have h1 := ih K σ' τ hcard' hσ'K hσ'τ hτ
      (fun ω hω hσ'ω => h hω ((subset_insert z σ).trans hσ'ω))
    set K₁ := deletion K σ'
    have hσK₁ : σ ∈ K₁ := mem_deletion.mpr ⟨hσ, fun h' => hzσ (h' (mem_insert_self z σ))⟩
    have hτ'K₁ : τ.erase z ∈ K₁ := by
      refine mem_deletion.mpr ⟨(K.isRelLowerSet_faces hτ).2 (erase_subset z τ)
        ((K.isRelLowerSet_faces hσ).1.mono (subset_erase.mpr ⟨hστ, hzσ⟩)), ?_⟩
      intro h'
      exact notMem_erase z τ (h' (mem_insert_self z σ))
    have hcard'' : (τ.erase z \ σ).card = k + 1 := by
      have : τ.erase z \ σ = (τ \ σ).erase z := by
        ext x
        simp only [mem_sdiff, mem_erase]
        tauto
      rw [this, card_erase_of_mem hz, hcard]
      rfl
    have h2 := ih K₁ σ (τ.erase z) hcard'' hσK₁ (subset_erase.mpr ⟨hστ, hzσ⟩) hτ'K₁ (by
      intro ω hω hσω
      obtain ⟨hωK, hσ'ω⟩ := mem_deletion.mp hω
      have hzω : z ∉ ω := fun hzω => hσ'ω (insert_subset hzω hσω)
      exact subset_erase.mpr ⟨h hωK hσω, hzω⟩)
    have hdel : deletion K₁ σ = deletion K σ := by
      refine SetLike.ext fun ρ => ?_
      simp only [mem_deletion, K₁]
      constructor
      · exact fun h' => ⟨h'.1.1, h'.2⟩
      · exact fun h' => ⟨⟨h'.1, fun h'' => h'.2 ((subset_insert z σ).trans h'')⟩, h'.2⟩
    rw [← hdel]
    exact h1.trans h2

/-- An elementary collapse in the sense of Definition 5.1(2) is a collapse in the sense of
Definition B.1. -/
theorem ElemCollapse.collapsesTo [Finite ι] {K K' : _root_.PreAbstractSimplicialComplex ι}
    (h : ElemCollapse K K') : CollapsesTo K K' := by
  obtain ⟨σ, τ, hσ, hστ, hu, rfl⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, (τ \ σ).card = k + 1 :=
    ⟨(τ \ σ).card - 1, by have := card_pos.mpr (sdiff_nonempty.mpr hστ.2); omega⟩
  exact collapsesTo_deletion_of_card k K σ τ hk hσ hστ.1 hu.1.1
    (fun _ hω hσω => hu.subset hω hσω)

omit [DecidableEq ι] in
/-- A collapse along a free pair is an elementary collapse of Definition 5.1(2). -/
theorem elemCollapse_of_elementaryCollapsesTo {K L : _root_.PreAbstractSimplicialComplex ι}
    (h : ElementaryCollapsesTo K L) : ElemCollapse K L := by
  obtain ⟨σ, τ, hfree, -, hmem⟩ := h.exists_pair
  refine ⟨σ, τ, hfree.lower_mem, hfree.lower_ssubset_upper,
    isUniqueFacet_of hfree.upper_mem hfree.lower_ssubset_upper.subset ?_, ?_⟩
  · intro ω hω hσω
    rcases hfree.eq_lower_or_eq_upper hω hσω with rfl | rfl
    · exact hfree.lower_ssubset_upper.subset
    · exact subset_rfl
  · refine SetLike.ext fun ω => ?_
    rw [hmem, ← mem_deletion_of_isFreePair K hfree, mem_deletion]

/-- The paper's collapses (Definition 5.1(2)) and TauCeti's collapses along free pairs
(Definition B.1) are the same relation, up to the length of the sequence. -/
theorem reflTransGen_elemCollapse_iff [Finite ι] {K L : _root_.PreAbstractSimplicialComplex ι} :
    Relation.ReflTransGen ElemCollapse K L ↔ CollapsesTo K L := by
  constructor
  · intro h
    induction h with
    | refl => exact CollapsesTo.refl _
    | tail _ hstep ih => exact ih.trans hstep.collapsesTo
  · intro h
    induction h using CollapsesTo.trans_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | single hstep =>
      exact Relation.ReflTransGen.single (elemCollapse_of_elementaryCollapsesTo hstep)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Proposition B.2.** Collapsibility in the sense of Definition 5.1(2) agrees with
collapsibility through free pairs of codimension one (Definition B.1, TauCeti's `Collapsible`). -/
theorem proposition_B_2 [Finite ι] (K : _root_.PreAbstractSimplicialComplex ι) :
    PaperCollapsible K ↔ Collapsible K := by
  unfold PaperCollapsible
  rw [collapsible_iff]
  simp only [reflTransGen_elemCollapse_iff]

end PropositionB2

section Lemma55

open TopComb.Nerve

/-- A collapse in the sense of Definition B.1 gives a homotopy equivalence of polyhedra. -/
theorem nonempty_homotopyEquiv_of_collapsesTo {K L : _root_.PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K L) : Nonempty (Poly L ≃ₕ Poly K) := by
  obtain ⟨r, hr, hR⟩ := h.exists_strong_deformation_retraction
    (A := (⊤ : AbstractSimplicialComplex ι)) (le_top K)
  exact ⟨ContinuousMap.HomotopyEquiv.ofRetraction
    (A := {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
      x.1.support ∈ L})
    (B := {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
      x.1.support ∈ K})
    (fun _ hx => h.le hx) r hr hR.homotopic.symm.some⟩

variable [DecidableEq ι] [Finite ι]

/-- **Lemma 5.5.** An elementary collapse preserves the homotopy type. -/
theorem lemma_5_5 {K K' : _root_.PreAbstractSimplicialComplex ι} (h : ElemCollapse K K') :
    Nonempty (Poly K' ≃ₕ Poly K) :=
  nonempty_homotopyEquiv_of_collapsesTo h.collapsesTo

/-- **Lemma 5.5**, second part: collapsible complexes are contractible. -/
theorem lemma_5_5_contractible {K : _root_.PreAbstractSimplicialComplex ι}
    (h : PaperCollapsible K) : IsContractible K :=
  ((proposition_B_2 K).mp h).contractibleSpace (A := ⊤) (le_top K)

end Lemma55

section Lemma56

open TopComb.Nerve

variable [DecidableEq ι]

/-- The suspension of the boundary of a simplex with `m + 1` vertices is a combinatorial
`m`-sphere. -/
theorem isCombinatorialSphere_suspension_simplexBoundary {σ : Finset ι} {m : ℕ}
    (hσ : σ.card = m + 1) : IsCombinatorialSphere (suspension (simplexBoundary σ)) m := by
  cases m with
  | zero =>
    obtain ⟨v, rfl⟩ := card_eq_one.mp hσ
    have hbot : simplexBoundary ({v} : Finset ι) = ⊥ := by
      refine SetLike.ext fun ρ => ?_
      simp only [mem_simplexBoundary]
      constructor
      · rintro ⟨hρ, hρv⟩
        exact absurd (ssubset_singleton_iff.mp hρv) hρ.ne_empty
      · intro h
        exact h.elim
    rw [suspension, hbot, bot_join, isCombinatorialSphere_map_iff Sum.inr_injective]
    exact isCombinatorialSphere_simplexBoundary (V := (Finset.univ : Finset Bool)) rfl
  | succ m =>
    exact isCombinatorialSphere_join_simplexBoundary_simplexBoundary (n := 0) hσ rfl

/-- The polyhedron of the suspension of the boundary of a nonempty simplex is not
contractible. -/
theorem not_isContractible_suspension_simplexBoundary {σ : Finset ι} (hσ : σ.Nonempty) :
    ¬ IsContractible (suspension (simplexBoundary σ)) := by
  have h := isCombinatorialSphere_suspension_simplexBoundary (σ := σ) (m := σ.card - 1)
    (by have := hσ.card_pos; omega)
  exact h.not_contractibleSpace (A := ⊤) (le_top _)

/-- If `σ` is a facet of `K`, then `K` is the union of the deletion of `σ` and the simplex on
`σ`, which meet in the boundary of `σ`. -/
theorem sup_simplex_of_isFacet {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : IsFacet K σ) : deletion K σ ⊔ simplex σ = K := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_sup_iff, mem_deletion, mem_simplex]
  constructor
  · rintro (⟨hρ, -⟩ | ⟨hρ, hρσ⟩)
    · exact hρ
    · exact (K.isRelLowerSet_faces hσ.1).2 hρσ hρ
  · intro hρ
    by_cases hσρ : σ ⊆ ρ
    · right
      rw [hσ.2 hρ hσρ]
      exact ⟨(K.isRelLowerSet_faces hσ.1).1, subset_rfl⟩
    · exact Or.inl ⟨hρ, hσρ⟩

omit [DecidableEq ι] in
theorem deletion_inf_simplex {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ K) : deletion K σ ⊓ simplex σ = simplexBoundary σ := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_inf, mem_deletion, mem_simplex, mem_simplexBoundary]
  constructor
  · rintro ⟨⟨-, hσρ⟩, hρ, hρσ⟩
    exact ⟨hρ, ssubset_of_subset_not_subset hρσ hσρ⟩
  · rintro ⟨hρ, hρσ⟩
    exact ⟨⟨(K.isRelLowerSet_faces hσ).2 hρσ.subset hρ, not_subset_of_ssubset hρσ⟩,
      hρ, hρσ.subset⟩

/-- **Lemma 5.6.** Let `K` be contractible and let `K → K'` be an elementary `d`-collapse induced
by `σ`, with `K'` nonvoid. Then `K'` is contractible if and only if `σ` is not a facet of `K`,
that is, if and only if the step is an elementary collapse. -/
theorem lemma_5_6 [Finite ι] {d : ℕ} {K K' : _root_.PreAbstractSimplicialComplex ι}
    {σ τ : Finset ι} (hK : IsContractible K) (h : ElemDCollapse d K K' σ τ) (hne : K' ≠ ⊥) :
    IsContractible K' ↔ ¬ IsFacet K σ := by
  obtain ⟨hσ, -, hu, rfl⟩ := h
  constructor
  · intro hK' hfacet
    have hcov := sup_simplex_of_isFacet hfacet
    have : ContractibleSpace (Poly (deletion K σ)) := hK'
    have : ContractibleSpace (Poly (simplex σ)) :=
      contractibleSpace_poly_top_of_isCone
        (isCone_simplex (Classical.choose_spec (K.isRelLowerSet_faces hσ).1))
    obtain ⟨e⟩ := nonempty_homotopyEquiv_suspension_inf hcov
    rw [deletion_inf_simplex hσ] at e
    have : ContractibleSpace (Poly K) := hK
    exact not_isContractible_suspension_simplexBoundary (K.isRelLowerSet_faces hσ).1
      e.symm.contractibleSpace
  · intro hnf
    have hστ : σ ⊂ τ := by
      refine ssubset_of_subset_of_ne hu.2.1 ?_
      rintro rfl
      exact hnf hu.1
    obtain ⟨e⟩ := lemma_5_5 ⟨σ, τ, hσ, hστ, hu, rfl⟩
    have : ContractibleSpace (Poly K) := hK
    exact e.contractibleSpace

end Lemma56

end NeuralCodes
