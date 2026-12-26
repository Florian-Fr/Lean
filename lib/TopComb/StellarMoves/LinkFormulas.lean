module

public import TopComb.StellarMoves.Bistellar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link

/-!
# Links, joins and commutation of stellar subdivisions

Formulas for stellar subdivisions, joins (`PreAbstractSimplicialComplex.disjJoin`, for complexes on
disjoint sets of vertices) and stellar exchanges on one vertex type. Links of faces that do not
contain the vertex of the subdivision are treated by
`PreAbstractSimplicialComplex.link_stellarSubdivision_of_notMem`.

* `TopComb.StellarMoves.link_stellarSubdivision_insert_eq`: the link of a face `a ⋆ C` after the
  subdivision at `A` with the vertex `a` is the join of the boundary of `A` and the link of `A ∪ C`.
* `TopComb.StellarMoves.stellarSubdivision_stellarSubdivision_union`,
  `TopComb.StellarMoves.stellarSubdivision_comm_of_disjoint`: subdivisions at nested faces and at
  disjoint faces commute.
* `TopComb.StellarMoves.link_disjJoin_left`,
  `TopComb.StellarMoves.stellarSubdivision_disjJoin_left`: links and subdivisions of joins.
* `TopComb.StellarMoves.stellarExchange`: the stellar exchange of `P` and `D`, where the link of `P`
  is the join of the boundary of `D` and a complex `R`.
  `TopComb.StellarMoves.IsExchangeable.stellarSubdivision_stellarExchange`: it is a subdivision at
  `P` followed by the inverse of a subdivision at `D`.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
  299–320, arXiv:math/9911256, Definition 5.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι : Type*} [DecidableEq ι] {M N K L R S : PreAbstractSimplicialComplex ι}
  {A C D P σ τ ρ : Finset ι} {a b d x : ι}

omit [DecidableEq ι] in
theorem notMem_of_augMem (ha : ({a} : Finset ι) ∉ M) (h : AugMem M σ) : a ∉ σ := by
  rcases h with rfl | h
  exacts [notMem_empty _, notMem_of_singleton_notMem ha h]

/-! ### Links and commutation -/

/-- **The link of a face that contains the vertex of the subdivision.** -/
theorem link_stellarSubdivision_insert_eq (ha : ({a} : Finset ι) ∉ M) (hA : A.Nonempty)
    (hAC : Disjoint C A) (hM : A ∪ C ∈ M) :
    link (stellarSubdivision M A a) (insert a C) =
      disjJoin (simplexBoundary A) (link M (A ∪ C)) := by
  have haAC := notMem_of_singleton_notMem ha hM
  rw [mem_union, not_or] at haAC
  have hAsub : ∀ σ : Finset ι, A ⊆ σ ∪ C ↔ A ⊆ σ := fun σ =>
    ⟨fun h x hx => (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 hAC h' hx,
      fun h => h.trans subset_union_left⟩
  have hmem : insert a C ∈ stellarSubdivision M A a := by
    rw [insert_mem_stellarSubdivision_iff haAC.2, union_comm]
    refine ⟨fun h => ?_, hM⟩
    obtain ⟨x, hx⟩ := hA
    exact disjoint_left.1 hAC (h hx) hx
  refine ext_augMem fun σ => ?_
  rw [augMem_link hmem, augMem_simplexBoundary_disjJoin hA fun τ hτ =>
    disjoint_of_subset_right subset_union_left (mem_link.1 hτ).2.1, augMem_link hM]
  have h1 : σ ∪ insert a C = insert a (σ.erase a ∪ C) := by
    ext y
    simp only [mem_union, mem_insert, mem_erase]
    tauto
  have h2 : a ∉ σ.erase a ∪ C := by simp [haAC.2]
  constructor
  · rintro ⟨hd, h⟩
    rw [disjoint_insert_right] at hd
    rw [h1, insert_mem_stellarSubdivision_iff h2, hAsub, erase_eq_of_notMem hd.1] at h
    refine ⟨h.1, ?_, ?_⟩
    · rw [disjoint_union_right]
      exact ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hd.2⟩
    · convert h.2 using 1
      ext y
      simp only [mem_union, mem_sdiff]
      tauto
  · rintro ⟨h3, h4, h5⟩
    have haσ : a ∉ σ := fun h => notMem_of_singleton_notMem ha h5
      (mem_union_left _ (mem_sdiff.2 ⟨h, haAC.1⟩))
    rw [h1, insert_mem_stellarSubdivision_iff h2, hAsub, erase_eq_of_notMem haσ,
      disjoint_insert_right]
    rw [disjoint_union_right] at h4
    refine ⟨⟨haσ, disjoint_left.2 fun y hy hyC => ?_⟩, h3, ?_⟩
    · exact disjoint_left.1 h4.2 (mem_sdiff.2 ⟨hy, fun h => disjoint_left.1 hAC hyC h⟩) hyC
    · convert h5 using 1
      ext y
      simp only [mem_union, mem_sdiff]
      tauto

/-- **Subdivisions at nested faces.** The subdivision at `A ∪ C` followed by that at `A` is the
subdivision at `A` followed by that at `a ⋆ C`. -/
theorem stellarSubdivision_stellarSubdivision_union (ha : ({a} : Finset ι) ∉ M)
    (hd : ({d} : Finset ι) ∉ M) (had : a ≠ d) (hAC : Disjoint C A)
    (hM : A ∪ C ∈ M) :
    stellarSubdivision (stellarSubdivision M (A ∪ C) d) A a =
      stellarSubdivision (stellarSubdivision M A a) (insert a C) d := by
  have haAC := notMem_of_singleton_notMem ha hM
  have hdAC := notMem_of_singleton_notMem hd hM
  rw [mem_union, not_or] at haAC hdAC
  have hda := had.symm
  refine SetLike.ext fun τ => ?_
  have er : ∀ (E σ : Finset ι) (y : ι), y ∉ E → (E ⊆ σ.erase y ↔ E ⊆ σ) := fun E σ y hy =>
    ⟨fun h => h.trans (erase_subset _ _),
      fun h z hz => mem_erase.2 ⟨fun h' => hy (h' ▸ hz), h hz⟩⟩
  have un : ∀ σ : Finset ι, A ⊆ σ ∪ C ↔ A ⊆ σ := fun σ =>
    ⟨fun h x hx => (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 hAC h' hx,
      fun h => h.trans subset_union_left⟩
  have un' : ∀ σ : Finset ι, C ⊆ σ ∪ A ↔ C ⊆ σ := fun σ =>
    ⟨fun h x hx => (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 hAC hx h',
      fun h => h.trans subset_union_left⟩
  by_cases h1 : a ∈ τ <;> by_cases h2 : d ∈ τ
  · have e1 : (τ.erase a ∪ A).erase d ∪ (A ∪ C) = (τ.erase d ∪ insert a C).erase a ∪ A := by
      ext y
      simp only [mem_union, mem_erase, mem_insert]
      by_cases hy : y = a
      · subst hy; simp [haAC]
      · by_cases hy' : y = d
        · subst hy'; simp [hy, or_comm]
        · simp [hy, hy']; tauto
    have e2 : A ⊆ (τ.erase a ∪ A).erase d := fun y hy =>
      mem_erase.2 ⟨fun h => hdAC.1 (h ▸ hy), mem_union_right _ hy⟩
    simp only [mem_stellarSubdivision_iff, h1, h2, mem_union, mem_erase, mem_insert, ne_eq, hda,
      had,
      not_true_eq_false, not_false_eq_true, false_and, true_and, false_or, or_true, and_true,
      or_false, haAC, hdAC, union_subset_iff, insert_subset_iff, er _ _ _ haAC.1, er _ _ _ haAC.2,
      er _ _ _ hdAC.1, er _ _ _ hdAC.2, e1, un', Finset.subset_union_right, not_and]
    have e3 : A ⊆ τ.erase d ∪ insert a C ↔ A ⊆ τ := by
      constructor
      · intro h y hy
        rcases mem_union.1 (h hy) with h' | h'
        · exact mem_of_mem_erase h'
        · rcases mem_insert.1 h' with h' | h'
          · exact absurd (h' ▸ hy) haAC.1
          · exact absurd hy (disjoint_left.1 hAC h')
      · intro h y hy
        exact mem_union_left _ (mem_erase.2 ⟨fun h' => hdAC.1 (h' ▸ hy), h hy⟩)
    rw [e3]
    tauto
  · have e3 : d ∉ τ.erase a ∪ A := by simp [h2, hdAC.1]
    simp only [mem_stellarSubdivision_iff, h1, h2, e3, not_true_eq_false, not_false_eq_true,
      false_and, true_and, false_or, or_false, union_subset_iff, insert_subset_iff,
      er _ _ _ haAC.1, un', Finset.subset_union_right, er _ _ _ haAC.2]
    tauto
  · have e1 : a ∈ τ.erase d ∪ insert a C := by simp
    have e2 : (τ.erase d ∪ insert a C).erase a ∪ A = τ.erase d ∪ (A ∪ C) := by
      ext y
      simp only [mem_union, mem_erase, mem_insert]
      by_cases hy : y = a
      · subst hy; simp [h1, haAC]
      · simp [hy]; tauto
    have e3 : A ⊆ τ.erase d ∪ insert a C ↔ A ⊆ τ := by
      constructor
      · intro h y hy
        rcases mem_union.1 (h hy) with h' | h'
        · exact mem_of_mem_erase h'
        · rcases mem_insert.1 h' with h' | h'
          · exact absurd (h' ▸ hy) haAC.1
          · exact absurd hy (disjoint_left.1 hAC h')
      · intro h y hy
        exact mem_union_left _ (mem_erase.2 ⟨fun h' => hdAC.1 (h' ▸ hy), h hy⟩)
    have e4 : a ∉ τ.erase d := fun h => h1 (mem_of_mem_erase h)
    simp only [mem_stellarSubdivision_iff, h1, h2, e1, e2, e4, not_true_eq_false,
      not_false_eq_true, false_and, true_and, false_or, or_false, union_subset_iff,
      insert_subset_iff, er _ _ _ haAC.1, er _ _ _ hdAC.1, er _ _ _ hdAC.2, e3]
    tauto
  · simp only [mem_stellarSubdivision_iff, h1, h2, not_false_eq_true, false_and, true_and,
      or_false, union_subset_iff, insert_subset_iff]
    tauto

/-- **Subdivisions at disjoint faces commute.** -/
theorem stellarSubdivision_comm_of_disjoint (hAC : Disjoint A C) (hab : a ≠ b) (haA : a ∉ A)
    (haC : a ∉ C) (hbA : b ∉ A) (hbC : b ∉ C) :
    stellarSubdivision (stellarSubdivision M A a) C b =
      stellarSubdivision (stellarSubdivision M C b) A a := by
  have hba := hab.symm
  have er : ∀ (E σ : Finset ι) (y : ι), y ∉ E → (E ⊆ σ.erase y ↔ E ⊆ σ) := fun E σ y hy =>
    ⟨fun h => h.trans (erase_subset _ _),
      fun h z hz => mem_erase.2 ⟨fun h' => hy (h' ▸ hz), h hz⟩⟩
  have un : ∀ σ : Finset ι, A ⊆ σ ∪ C ↔ A ⊆ σ := fun σ =>
    ⟨fun h x hx => (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 hAC hx h',
      fun h => h.trans subset_union_left⟩
  have un' : ∀ σ : Finset ι, C ⊆ σ ∪ A ↔ C ⊆ σ := fun σ =>
    ⟨fun h x hx => (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 hAC h' hx,
      fun h => h.trans subset_union_left⟩
  refine SetLike.ext fun τ => ?_
  have e1 : (τ.erase b ∪ C).erase a ∪ A = (τ.erase a ∪ A).erase b ∪ C := by
    ext y
    simp only [mem_union, mem_erase]
    by_cases hy : y = a
    · subst hy; simp [haA, haC]
    · by_cases hy' : y = b
      · subst hy'; simp [hbA, hbC]
      · simp [hy, hy']; tauto
  simp only [mem_stellarSubdivision_iff, e1, mem_union, mem_erase, ne_eq, hab, hba, haC, hbA,
    not_false_eq_true, true_and, or_false, er _ _ _ haA, er _ _ _ haC, er _ _ _ hbA,
    er _ _ _ hbC, un, un']
  tauto

/-! ### Joins -/

/-- Two complexes have disjoint faces. -/
def VertexDisjoint (L S : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ σ ∈ L, ∀ τ ∈ S, Disjoint σ τ

omit [DecidableEq ι] in
theorem VertexDisjoint.symm (h : VertexDisjoint L S) : VertexDisjoint S L :=
  fun σ hσ τ hτ => (h τ hτ σ hσ).symm

omit [DecidableEq ι] in
theorem VertexDisjoint.disjoint_of_augMem (h : VertexDisjoint L S) (hσ : AugMem L σ)
    (hτ : AugMem S τ) : Disjoint σ τ := by
  rcases hσ with rfl | hσ
  · exact disjoint_empty_left _
  · rcases hτ with rfl | hτ
    · exact disjoint_empty_right _
    · exact h σ hσ τ hτ

/-- The link of a face of the first factor of a join. -/
theorem link_disjJoin_left (h : VertexDisjoint L S) (hC : C ∈ L) :
    link (disjJoin L S) C = disjJoin (link L C) S := by
  have hC' : C ∈ disjJoin L S := mem_disjJoin_iff.2 (.inl hC)
  refine ext_augMem fun σ => ?_
  rw [augMem_link hC', augMem_disjJoin, mem_iff_augMem, augMem_disjJoin]
  constructor
  · rintro ⟨hd, -, α, β, hα, hβ, he⟩
    have hαβ := h.disjoint_of_augMem hα hβ
    have hCβ := h.disjoint_of_augMem (.inr hC) hβ
    have hCα : C ⊆ α := fun y hy => (mem_union.1 (he.ge (mem_union_right _ hy))).resolve_right
      fun h' => disjoint_left.1 hCβ hy h'
    refine ⟨α \ C, β, (augMem_link hC).2 ⟨sdiff_disjoint, ?_⟩, hβ, ?_⟩
    · rw [sdiff_union_of_subset hCα]
      exact hα.resolve_left fun h' => (nonempty_of_mem hC).ne_empty (subset_empty.1 (h' ▸ hCα))
    · have : σ = (α ∪ β) \ C := by
        rw [he, union_sdiff_right, sdiff_eq_self_of_disjoint hd]
      rw [this, union_sdiff_distrib, sdiff_eq_self_of_disjoint hCβ.symm]
  · rintro ⟨α, β, hα, hβ, rfl⟩
    rw [augMem_link hC] at hα
    refine ⟨disjoint_union_left.2 ⟨hα.1, (h.disjoint_of_augMem (.inr hC) hβ).symm⟩,
      (nonempty_of_mem hC).mono subset_union_right, α ∪ C, β, .inr hα.2, hβ, ?_⟩
    ext y; simp only [mem_union]; tauto

/-- The subdivision of a join at a face of the first factor. -/
theorem stellarSubdivision_disjJoin_left (h : VertexDisjoint L S) (hC : C ∈ L)
    (hdL : ({d} : Finset ι) ∉ L) (hdS : ({d} : Finset ι) ∉ S) :
    stellarSubdivision (disjJoin L S) C d = disjJoin (stellarSubdivision L C d) S := by
  have hCne := nonempty_of_mem hC
  have hdC := notMem_of_singleton_notMem hdL hC
  have hsub : ∀ {α β : Finset ι}, AugMem S β → (C ⊆ α ∪ β ↔ C ⊆ α) := fun {α β} hβ =>
    ⟨fun h' y hy => (mem_union.1 (h' hy)).resolve_right
      fun hy' => disjoint_left.1 (h.disjoint_of_augMem (.inr hC) hβ) hy hy',
      fun h' => h'.trans subset_union_left⟩
  refine SetLike.ext fun σ => ?_
  rw [mem_iff_augMem (K := disjJoin _ S), augMem_disjJoin, mem_stellarSubdivision_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨hne, h2⟩ := mem_iff_augMem.1 h2
      obtain ⟨α, β, hα, hβ, rfl⟩ := augMem_disjJoin.1 h2
      rw [hsub hβ] at h3
      refine ⟨hne, α, β, hα.imp_right fun hα => ?_, hβ, rfl⟩
      exact mem_stellarSubdivision_iff.2 (.inl ⟨notMem_of_singleton_notMem hdL hα, hα, h3⟩)
    · obtain ⟨-, h4⟩ := mem_iff_augMem.1 h3
      obtain ⟨α, β, hα, hβ, he⟩ := augMem_disjJoin.1 h4
      have hCβ := h.disjoint_of_augMem (.inr hC) hβ
      have hCα : C ⊆ α := fun y hy => (mem_union.1 (he.ge (mem_union_right _ hy))).resolve_right
        fun h' => disjoint_left.1 hCβ hy h'
      have hdα := notMem_of_augMem hdL hα
      have hdβ := notMem_of_augMem hdS hβ
      have hσ : insert d (σ ∩ α) ∪ β = σ := by
        ext y
        have := congrArg (y ∈ ·) he
        simp only [mem_union, mem_erase, eq_iff_iff] at this
        simp only [mem_union, mem_insert, mem_inter]
        by_cases hy : y = d
        · subst hy; simp [h1]
        · have hyC : y ∈ C → y ∉ β := fun h => disjoint_left.1 hCβ h
          have hyC' : y ∈ C → y ∈ α := fun h => hCα h
          tauto
      have hdσ : d ∉ σ ∩ α := fun h => hdα (mem_inter.1 h).2
      refine ⟨⟨d, h1⟩, insert d (σ ∩ α), β, .inr ?_, hβ, hσ⟩
      rw [insert_mem_stellarSubdivision_iff hdσ]
      refine ⟨fun h' => h2 fun y hy => ?_, ?_⟩
      · exact mem_erase.2 ⟨fun h => hdC (h ▸ hy), (mem_inter.1 (h' hy)).1⟩
      · exact mem_of_subset (hα.resolve_left fun h' =>
          hCne.ne_empty (subset_empty.1 (h' ▸ hCα)))
          (union_subset inter_subset_right hCα) (hCne.mono subset_union_right)
  · rintro ⟨hne, α, β, hα, hβ, rfl⟩
    have hdβ := notMem_of_augMem hdS hβ
    rcases hα with rfl | hα
    · refine .inl ⟨by simpa using hdβ, mem_iff_augMem.2 ⟨hne, augMem_disjJoin.2
        ⟨∅, β, .inl rfl, hβ, rfl⟩⟩, ?_⟩
      rw [hsub hβ]
      exact fun h' => hCne.ne_empty (subset_empty.1 h')
    · rcases mem_stellarSubdivision_iff.1 hα with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨?_, mem_iff_augMem.2 ⟨hne, augMem_disjJoin.2 ⟨α, β, .inr h2, hβ, rfl⟩⟩, ?_⟩
        · exact fun h => (mem_union.1 h).elim h1 hdβ
        · rwa [hsub hβ]
      · have e1 : (α ∪ β).erase d = α.erase d ∪ β := by
          rw [erase_union_distrib, erase_eq_of_notMem hdβ]
        refine .inr ⟨mem_union_left _ h1, ?_, ?_⟩
        · rwa [e1, hsub hβ]
        · rw [e1, mem_iff_augMem, augMem_disjJoin]
          refine ⟨hCne.mono subset_union_right, _, β, .inr h3, hβ, ?_⟩
          ext y; simp only [mem_union]; tauto

/-! ### Stellar exchanges -/

/-- The **stellar exchange** of `P` and `D`: if the link of `P` in `M` is `∂D ⋆ R`, then
`P ⋆ ∂D ⋆ R` is replaced by `∂P ⋆ D ⋆ R`. -/
def stellarExchange (M : PreAbstractSimplicialComplex ι) (P D : Finset ι)
    (R : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex ι :=
  deletion M P ⊔ disjJoin (simplexBoundary P) (disjJoin (simplex D) R)

/-- The hypotheses of a stellar exchange. -/
structure IsExchangeable (M : PreAbstractSimplicialComplex ι) (P D : Finset ι)
    (R : PreAbstractSimplicialComplex ι) : Prop where
  mem : P ∈ M
  nonempty : D.Nonempty
  notMem : D ∉ M
  link_eq : link M P = disjJoin (simplexBoundary D) R
  disjoint : ∀ σ ∈ R, Disjoint σ D

namespace IsExchangeable

variable (h : IsExchangeable M P D R)
include h

theorem disjoint_faces : Disjoint P D := by
  rw [Finset.disjoint_left]
  intro x hxP hxD
  have h1 : D ≠ {x} := fun h' =>
    h.notMem (h' ▸ mem_of_subset h.mem (singleton_subset_iff.2 hxP) (by simp))
  have h2 : ({x} : Finset ι) ∈ link M P := by
    rw [h.link_eq, mem_disjJoin_iff, mem_simplexBoundary]
    exact .inl ⟨by simp, (singleton_subset_iff.2 hxD).ssubset_of_ne h1.symm⟩
  exact (disjoint_singleton_left.1 (mem_link.1 h2).2.1) hxP

theorem disjoint_left_of_mem (hσ : σ ∈ R) : Disjoint σ P := by
  have : σ ∈ link M P := by rw [h.link_eq, mem_disjJoin_iff]; exact .inr (.inl hσ)
  exact (mem_link.1 this).2.1

theorem union_mem_iff : σ ∪ P ∈ M ↔ ¬ D ⊆ σ ∧ AugMem R ((σ \ P) \ D) := by
  have h1 := augMem_simplexBoundary_disjJoin (σ := σ \ P) h.nonempty h.disjoint
  rw [← h.link_eq, augMem_link h.mem, sdiff_union_self_eq_union, subset_sdiff] at h1
  have h2 := h.disjoint_faces.symm
  have h3 : Disjoint (σ \ P) P := sdiff_disjoint
  tauto

theorem mem_stellarExchange_iff : τ ∈ stellarExchange M P D R ↔
    ¬ P ⊆ τ ∧ (τ ∈ M ∨ (τ.Nonempty ∧ AugMem R ((τ \ P) \ D))) := by
  change τ ∈ deletion M P ∨ τ ∈ disjJoin _ _ ↔ _
  have hd : ∀ σ ∈ disjJoin (simplex D) R, Disjoint σ P := by
    intro σ hσ
    obtain ⟨α, β, hα, hβ, rfl⟩ := augMem_disjJoin.1 (.inr hσ)
    refine disjoint_union_left.2 ⟨?_, ?_⟩
    · rcases hα with rfl | hα
      · exact disjoint_empty_left _
      · exact (disjoint_of_subset_right (mem_simplex.1 hα).2 h.disjoint_faces).symm
    · rcases hβ with rfl | hβ
      · exact disjoint_empty_left _
      · exact h.disjoint_left_of_mem hβ
  have hj : ∀ σ : Finset ι, AugMem (disjJoin (simplex D) R) σ ↔ AugMem R (σ \ D) := by
    intro σ
    rw [augMem_disjJoin]
    constructor
    · rintro ⟨α, β, hα, hβ, rfl⟩
      refine hβ.mono fun y hy => ?_
      rw [mem_sdiff, mem_union] at hy
      refine hy.1.resolve_left fun hy' => hy.2 ?_
      rcases hα with rfl | hα
      · exact absurd hy' (notMem_empty _)
      · exact (mem_simplex.1 hα).2 hy'
    · intro hσ
      refine ⟨σ ∩ D, σ \ D, ?_, hσ, by rw [union_comm, sdiff_union_inter]⟩
      exact (σ ∩ D).eq_empty_or_nonempty.imp_right fun h' => mem_simplex.2 ⟨h', inter_subset_right⟩
  rw [mem_deletion, mem_iff_augMem (K := disjJoin _ _),
    augMem_simplexBoundary_disjJoin (nonempty_of_mem h.mem) hd, hj]
  tauto

/-- **Factorization of an exchange**: the subdivision of `M` at `P` is the subdivision of the
exchanged complex at `D`. -/
theorem stellarSubdivision_stellarExchange (hx : ({x} : Finset ι) ∉ M) :
    stellarSubdivision (stellarExchange M P D R) D x = stellarSubdivision M P x := by
  have hPD := h.disjoint_faces
  have hxP := notMem_of_singleton_notMem hx h.mem
  refine SetLike.ext fun τ => ?_
  rw [mem_stellarSubdivision_iff, mem_stellarSubdivision_iff, h.mem_stellarExchange_iff,
    h.mem_stellarExchange_iff, h.union_mem_iff]
  have h1 : P ⊆ τ.erase x ∪ D ↔ P ⊆ τ.erase x :=
    ⟨fun h' y hy => (mem_union.1 (h' hy)).resolve_right fun hy' => disjoint_left.1 hPD hy hy',
      fun h' => h'.trans subset_union_left⟩
  have h2 : ((τ.erase x ∪ D) \ P) \ D = (τ.erase x \ P) \ D := by
    ext y; simp only [mem_sdiff, mem_union]; tauto
  have h3 : τ.erase x ∪ D ∉ M := fun h' => h.notMem
    (mem_of_subset h' subset_union_right h.nonempty)
  have h4 : (τ.erase x ∪ D).Nonempty := h.nonempty.mono subset_union_right
  have h5 : τ ∈ M → ¬ D ⊆ τ := fun h' h'' => h.notMem (mem_of_subset h' h'' h.nonempty)
  have h6 : ¬ D ⊆ τ → AugMem R ((τ \ P) \ D) → τ.Nonempty → τ ∈ M := fun h' h'' hne =>
    mem_of_subset (h.union_mem_iff.2 ⟨h', h''⟩) subset_union_left hne
  rw [h1, h2]
  tauto

/-- The face `D` belongs to the exchanged complex. -/
theorem mem_exchange : D ∈ stellarExchange M P D R := by
  rw [h.mem_stellarExchange_iff]
  refine ⟨fun h' => ?_, .inr ⟨h.nonempty, .inl ?_⟩⟩
  · obtain ⟨y, hy⟩ := nonempty_of_mem h.mem
    exact disjoint_left.1 h.disjoint_faces hy (h' hy)
  · rw [sdiff_eq_empty_iff_subset]; exact sdiff_subset

/-- The link of `D` in the exchanged complex. -/
theorem link_stellarExchange :
    link (stellarExchange M P D R) D = disjJoin (simplexBoundary P) R := by
  refine ext_augMem fun σ => ?_
  rw [augMem_link h.mem_exchange, h.mem_stellarExchange_iff,
    augMem_simplexBoundary_disjJoin (nonempty_of_mem h.mem) fun τ hτ => h.disjoint_left_of_mem hτ]
  have hPD := h.disjoint_faces
  have h1 : P ⊆ σ ∪ D ↔ P ⊆ σ :=
    ⟨fun h' y hy => (mem_union.1 (h' hy)).resolve_right fun hy' => disjoint_left.1 hPD hy hy',
      fun h' => h'.trans subset_union_left⟩
  have h3 : σ ∪ D ∉ M := fun h' => h.notMem (mem_of_subset h' subset_union_right h.nonempty)
  have h4 : (σ ∪ D).Nonempty := h.nonempty.mono subset_union_right
  have h2 : ((σ ∪ D) \ P) \ D = (σ \ P) \ D := by
    ext y; simp only [mem_sdiff, mem_union]; tauto
  rw [h1, h2]
  constructor
  · rintro ⟨hd, h5, h6⟩
    refine ⟨h5, ?_⟩
    have := (h6.resolve_left h3).2
    rwa [sdiff_eq_self_of_disjoint (disjoint_of_subset_left sdiff_subset hd)] at this
  · rintro ⟨h5, h6⟩
    have hd : Disjoint (σ \ P) D := by
      rcases h6 with h6 | h6
      · rw [h6]; exact disjoint_empty_left _
      · exact h.disjoint _ h6
    refine ⟨disjoint_left.2 fun y hy hyD => ?_, h5, .inr ⟨h4, h6.mono sdiff_subset⟩⟩
    exact disjoint_left.1 hd (mem_sdiff.2 ⟨hy, fun hyP => disjoint_left.1 hPD hyP hyD⟩) hyD

end IsExchangeable

/-- **The link of `A` after an exchange at `d ⋆ A`.** If the link of `A` is the subdivision of `K`
at `D` with the vertex `d`, then the exchange of `d ⋆ A` and `D` replaces this link by `K`. -/
theorem IsExchangeable.link_stellarExchange_of_link (h : IsExchangeable M (insert d A) D R)
    (hA : A ∈ M) (hdA : d ∉ A) (hd : ({d} : Finset ι) ∉ K)
    (hl : link M A = stellarSubdivision K D d) :
    link (stellarExchange M (insert d A) D R) A = K := by
  have hPD := h.disjoint_faces
  rw [disjoint_insert_left] at hPD
  have hmem : A ∈ stellarExchange M (insert d A) D R := by
    rw [h.mem_stellarExchange_iff]
    exact ⟨fun h' => hdA (h' (mem_insert_self _ _)), .inl hA⟩
  have hlink : ∀ σ : Finset ι, Disjoint σ A →
      (σ ∪ A ∈ M ↔ AugMem (stellarSubdivision K D d) σ) := fun σ hσ => by
    rw [← hl, augMem_link hA]; exact (and_iff_right hσ).symm
  have hKA : ∀ σ ∈ K, Disjoint σ A := by
    intro σ hσ
    rw [Finset.disjoint_left]
    intro y hy hyA
    have hyK := mem_of_subset hσ (singleton_subset_iff.2 hy) (by simp)
    have hyD : ¬ D ⊆ {y} := fun h' => by
      obtain ⟨z, hz⟩ := h.nonempty
      exact disjoint_left.1 hPD.2 (Finset.mem_singleton.1 (h' hz) ▸ hyA) hz
    have hyl : ({y} : Finset ι) ∈ link M A := by
      rw [hl, mem_stellarSubdivision_iff]
      exact .inl ⟨fun h' => hd (Finset.mem_singleton.1 h' ▸ hyK), hyK, hyD⟩
    exact disjoint_singleton_left.1 (mem_link.1 hyl).2.1 hyA
  refine ext_augMem fun σ => ?_
  rw [augMem_link hmem, h.mem_stellarExchange_iff]
  have hP : insert d A ⊆ σ ∪ A ↔ d ∈ σ := by
    rw [insert_subset_iff, mem_union]
    constructor
    · exact fun h' => h'.1.resolve_right hdA
    · exact fun h' => ⟨.inl h', subset_union_right⟩
  have hne : (σ ∪ A).Nonempty := (nonempty_of_mem hA).mono subset_union_right
  -- faces that contain `D`
  have key : Disjoint σ A → d ∉ σ →
      (AugMem R (((σ ∪ A) \ insert d A) \ D) ↔ σ ∪ D ∈ K) := by
    intro hσA hdσ
    have e1 : ((σ ∪ A) \ insert d A) \ D = ((σ \ D) \ insert d A) \ D := by
      ext y
      have := fun h' : y ∈ σ => disjoint_left.1 hσA h'
      simp only [mem_sdiff, mem_union, mem_insert]
      tauto
    have e2 : ¬ D ⊆ σ \ D := fun h' => by
      obtain ⟨z, hz⟩ := h.nonempty
      exact (mem_sdiff.1 (h' hz)).2 hz
    have e3 : (σ \ D) ∪ insert d A = insert d (σ \ D) ∪ A := by
      ext y; simp only [mem_union, mem_insert]; tauto
    have e4 : d ∉ σ \ D := fun h' => hdσ (mem_sdiff.1 h').1
    have e5 : Disjoint (insert d (σ \ D)) A :=
      disjoint_insert_left.2 ⟨hdA, disjoint_of_subset_left sdiff_subset hσA⟩
    have e6 := h.union_mem_iff (σ := σ \ D)
    rw [e3, hlink _ e5] at e6
    have e7 : AugMem (stellarSubdivision K D d) (insert d (σ \ D)) ↔ σ ∪ D ∈ K := by
      rw [AugMem, or_iff_right (insert_ne_empty _ _), insert_mem_stellarSubdivision_iff e4,
        sdiff_union_self_eq_union]
      exact and_iff_right e2
    rw [e1, ← e7, e6]
    exact (and_iff_right e2).symm
  rw [hP]
  constructor
  · rintro ⟨hσA, hdσ, h1 | ⟨-, h1⟩⟩
    · rcases (hlink σ hσA).1 h1 with h2 | h2
      · exact .inl h2
      · exact .inr ((mem_stellarSubdivision_iff_of_notMem hdσ).1 h2).1
    · exact AugMem.mono (.inr ((key hσA hdσ).1 h1)) subset_union_left
  · intro hσ
    have hσA : Disjoint σ A := by
      rcases hσ with rfl | hσ
      exacts [disjoint_empty_left _, hKA σ hσ]
    have hdσ := notMem_of_augMem hd hσ
    refine ⟨hσA, hdσ, ?_⟩
    by_cases hDσ : D ⊆ σ
    · refine .inr ⟨hne, (key hσA hdσ).2 ?_⟩
      rw [union_eq_left.2 hDσ]
      exact hσ.resolve_left fun h' => h.nonempty.ne_empty (subset_empty.1 (h' ▸ hDσ))
    · refine .inl ((hlink σ hσA).2 (hσ.imp_right fun h' => ?_))
      exact (mem_stellarSubdivision_iff_of_notMem hdσ).2 ⟨h', hDσ⟩

/-- **The link of `D` after a subdivision at `A`**, if the link of `D` is the join of the boundary
of `d ⋆ A` and a complex `R`. -/
theorem link_stellarSubdivision_of_link_eq (ha : ({a} : Finset ι) ∉ N) (hD : D ∈ N)
    (hA : A.Nonempty) (hdA : d ∉ A) (had : a ≠ d) (hAD : Disjoint (insert d A) D)
    (hl : link N D = disjJoin (simplexBoundary (insert d A)) R)
    (hR : ∀ σ ∈ R, Disjoint σ (insert d A)) :
    link (stellarSubdivision N A a) D =
      disjJoin (simplexBoundary A) (disjJoin (simplexBoundary {a, d}) R) := by
  have haD := notMem_of_singleton_notMem ha hD
  have hAD' := (disjoint_insert_left.1 hAD).2
  have hDmem : D ∈ stellarSubdivision N A a := by
    rw [mem_stellarSubdivision_iff_of_notMem haD]
    refine ⟨hD, fun h => ?_⟩
    obtain ⟨y, hy⟩ := hA
    exact disjoint_left.1 hAD' hy (h hy)
  have hRN : ∀ σ ∈ R, σ ∈ N := fun σ hσ => by
    have : σ ∈ link N D := by rw [hl, mem_disjJoin_iff]; exact .inr (.inl hσ)
    exact (mem_link.1 this).1
  have haR : ({a} : Finset ι) ∉ R := fun h => ha (hRN _ h)
  have hR1 : ∀ σ ∈ R, Disjoint σ ({a, d} : Finset ι) := by
    intro σ hσ
    rw [disjoint_insert_right, disjoint_singleton_right]
    exact ⟨notMem_of_singleton_notMem haR hσ, (disjoint_insert_right.1 (hR σ hσ)).1⟩
  have hR2 : ∀ σ ∈ disjJoin (simplexBoundary {a, d}) R, Disjoint σ A := by
    intro σ hσ
    obtain ⟨α, β, hα, hβ, rfl⟩ := augMem_disjJoin.1 (.inr hσ)
    rw [augMem_simplexBoundary (insert_nonempty _ _)] at hα
    refine disjoint_union_left.2 ⟨disjoint_of_subset_left hα.1 ?_, ?_⟩
    · rw [disjoint_insert_left, disjoint_singleton_left]
      refine ⟨fun haA => ?_, hdA⟩
      have : ({a} : Finset ι) ∈ link N D := by
        rw [hl, mem_disjJoin_iff, mem_simplexBoundary]
        refine .inl ⟨by simp, (singleton_subset_iff.2 (mem_insert_of_mem haA)).ssubset_of_ne ?_⟩
        intro h
        exact had (Finset.mem_singleton.1 (h.ge (mem_insert_self _ _))).symm
      exact ha (mem_link.1 this).1
    · rcases hβ with rfl | hβ
      exacts [disjoint_empty_left _, (disjoint_insert_right.1 (hR _ hβ)).2]
  have hNl : ∀ σ : Finset ι, Disjoint σ D → (σ ∪ D ∈ N ↔
      ¬ insert d A ⊆ σ ∧ AugMem R (σ \ insert d A)) := fun σ hσ => by
    rw [← augMem_simplexBoundary_disjJoin (insert_nonempty _ _) hR, ← hl, augMem_link hD]
    exact (and_iff_right hσ).symm
  have hRD : ∀ σ, AugMem R σ → Disjoint σ D := by
    rintro σ (rfl | hσ)
    · exact disjoint_empty_left _
    · have : σ ∈ link N D := by rw [hl, mem_disjJoin_iff]; exact .inr (.inl hσ)
      exact (mem_link.1 this).2.1
  have hAsub : ∀ σ : Finset ι, A ⊆ σ ∪ D ↔ A ⊆ σ := fun σ =>
    ⟨fun h x hx => (mem_union.1 (h hx)).resolve_right fun h' => disjoint_left.1 hAD' hx h',
      fun h => h.trans subset_union_left⟩
  have haA : a ∉ A := fun h => by
    have := hR2 {a} (mem_disjJoin_iff.2 (.inl (mem_simplexBoundary.2 ⟨by simp, by
      refine (singleton_subset_iff.2 (mem_insert_self _ _)).ssubset_of_ne fun h' => ?_
      exact had (Finset.mem_singleton.1 (h'.ge (mem_insert_of_mem (Finset.mem_singleton_self _)))
        ).symm⟩)))
    exact disjoint_singleton_left.1 this h
  refine ext_augMem fun σ => ?_
  rw [augMem_link hDmem, augMem_simplexBoundary_disjJoin hA hR2,
    augMem_simplexBoundary_disjJoin (insert_nonempty _ _) hR1]
  have hpair : ({a, d} : Finset ι) ⊆ σ \ A ↔ a ∈ σ ∧ d ∈ σ := by
    simp only [insert_subset_iff, Finset.singleton_subset_iff, mem_sdiff, haA, hdA,
      not_false_eq_true, and_true]
  rw [hpair]
  -- the face is disjoint from `D` in both cases
  have hdis : AugMem R ((σ \ A) \ {a, d}) → Disjoint σ D := by
    intro h
    rw [Finset.disjoint_left]
    intro y hy hyD
    refine disjoint_left.1 (hRD _ h) (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hy, fun h' =>
      disjoint_left.1 hAD' h' hyD⟩, ?_⟩) hyD
    simp only [mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h' => haD (h' ▸ hyD), fun h' => (disjoint_insert_left.1 hAD).1 (h' ▸ hyD)⟩
  by_cases haσ : a ∈ σ
  · have e1 : (σ ∪ D).erase a = σ.erase a ∪ D := by
      rw [erase_union_distrib, erase_eq_of_notMem haD]
    have e2 : σ.erase a ∪ D ∪ A = (σ.erase a ∪ A) ∪ D := by
      ext y; simp only [mem_union]; tauto
    have e3 : (σ.erase a ∪ A) \ insert d A = (σ \ A) \ {a, d} := by
      ext y
      simp only [mem_sdiff, mem_union, mem_erase, mem_insert, Finset.mem_singleton]
      tauto
    have e4 : insert d A ⊆ σ.erase a ∪ A ↔ d ∈ σ := by
      rw [insert_subset_iff, mem_union, mem_erase]
      have := subset_union_right (s₁ := σ.erase a) (s₂ := A)
      have := had.symm
      tauto
    have e5 : A ⊆ σ.erase a ↔ A ⊆ σ :=
      ⟨fun h => h.trans (erase_subset _ _),
        fun h z hz => mem_erase.2 ⟨fun h' => haA (h' ▸ hz), h hz⟩⟩
    have e6 : Disjoint σ D → Disjoint (σ.erase a ∪ A) D := fun h =>
      disjoint_union_left.2 ⟨disjoint_of_subset_left (erase_subset _ _) h, hAD'⟩
    have e7 := fun h => hNl _ (e6 h)
    rw [e3, e4] at e7
    simp only [mem_stellarSubdivision_iff, mem_union, haσ, true_or, not_true_eq_false, false_and,
      false_or, true_and, e1, e2, hAsub, e5]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, (e7 h1).1 h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨hdis h3.2, h2, (e7 (hdis h3.2)).2 h3⟩
  · have e1 : a ∉ σ ∪ D := fun h => (mem_union.1 h).elim haσ haD
    have e3 : σ \ insert d A = (σ \ A) \ {a, d} := by
      ext y
      simp only [mem_sdiff, mem_insert, Finset.mem_singleton]
      have : y ∈ σ → y ≠ a := fun h h' => haσ (h' ▸ h)
      tauto
    have e7 := hNl σ
    rw [e3, insert_subset_iff] at e7
    rw [mem_stellarSubdivision_iff_of_notMem e1, hAsub]
    tauto

end TopComb.StellarMoves
