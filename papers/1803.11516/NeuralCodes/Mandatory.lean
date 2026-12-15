module

public import NeuralCodes.Collapse
public import NeuralCodes.Realization

/-!
# Proposition 2.18: local goodness and mandatory faces

A code is locally good exactly when it contains every mandatory face of its complex, and every
mandatory face is the intersection of the maximal codewords containing it.

For the first statement, let `(σ, τ)` be a pair as in a local obstruction: every codeword
containing `σ` meets `τ`, so `σ` is not a codeword. Starting from `Lk_σ(Δ)`, which is contractible
when `C` contains the mandatory faces, delete the vertices outside `σ ∪ τ` one at a time. The link
of a deleted vertex `v` is `Lk_{σ ∪ v}(Δ)` restricted to the remaining vertices, and `σ ∪ v` is
again such a face, so by induction on the number of deleted vertices every link is contractible
and every deletion is a homotopy equivalence; at the end the complex is `Lk_σ(Δ|_{σ ∪ τ})`.
Conversely a mandatory face `σ ∉ C` gives the local obstruction `(σ, [n] ∖ σ)`.

For the second statement, if a vertex `v ∉ σ` lies in every facet containing `σ`, then `Lk_σ(Δ)`
is a cone with apex `v`, hence contractible.

## Main results

* `NeuralCodes.proposition_2_18`: locally good codes are those containing their mandatory faces.

* `NeuralCodes.isCone_link_of_forall_isFacet`: the cone criterion for links.
* `NeuralCodes.mem_iff_forall_isFacet_of_mem_mandatory`: mandatory faces are intersections of
  facets.
* `NeuralCodes.proposition_2_18_inter`: the statement for codes, with maximal codewords.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

variable {ι : Type*} [DecidableEq ι] {K : _root_.PreAbstractSimplicialComplex ι}

/-- If `v ∉ σ` lies in every facet of `Δ` containing `σ`, then `Lk_σ(Δ)` is a cone with apex
`v`. -/
theorem isCone_link_of_forall_isFacet [Finite ι] {σ : Finset ι} {v : ι} (hσ : σ ∈ K)
    (hv : v ∉ σ) (h : ∀ F, IsFacet K F → σ ⊆ F → v ∈ F) : IsCone (link K σ) v := by
  have key : ∀ ρ, ρ ∪ σ ∈ K → insert v ρ ∪ σ ∈ K := by
    intro ρ hρ
    obtain ⟨F, hF, hsub⟩ := exists_isFacet_superset hρ
    have hvF := h F hF (subset_union_right.trans hsub)
    refine (K.isRelLowerSet_faces hF.1).2 ?_ (insert_nonempty _ _ |>.mono subset_union_left)
    rw [insert_union]
    exact insert_subset hvF hsub
  have hdisj : ∀ ρ : Finset ι, Disjoint ρ σ → Disjoint (insert v ρ) σ := fun ρ hρ =>
    disjoint_insert_left.mpr ⟨hv, hρ⟩
  refine ⟨?_, ?_⟩
  · have hu : {v} ∪ σ ∈ K := by
      have := key ∅ (by rwa [empty_union])
      rwa [insert_empty] at this
    exact mem_link.mpr ⟨(K.isRelLowerSet_faces hu).2 subset_union_left (singleton_nonempty v),
      disjoint_singleton_left.mpr hv, hu⟩
  · intro ρ hρ
    obtain ⟨-, hρσ, hu⟩ := mem_link.mp hρ
    have hu' := key ρ hu
    exact mem_link.mpr ⟨(K.isRelLowerSet_faces hu').2 subset_union_left (insert_nonempty _ _),
      hdisj ρ hρσ, hu'⟩

/-- **Proposition 2.18, second sentence, for complexes.** A mandatory face is the intersection of
the facets containing it. -/
theorem mem_iff_forall_isFacet_of_mem_mandatory [Finite ι] {σ : Finset ι}
    (hσ : σ ∈ mandatory K) (i : ι) : i ∈ σ ↔ ∀ F, IsFacet K F → σ ⊆ F → i ∈ F := by
  refine ⟨fun hi F _ hσF => hσF hi, fun h => ?_⟩
  by_contra hi
  exact hσ.2 (TopComb.Nerve.contractibleSpace_poly_top_of_isCone
    (isCone_link_of_forall_isFacet hσ.1 hi h))

/-- The facets of `Δ(C)` are maximal codewords of `C`. -/
theorem mem_and_maximal_of_isFacet {n : ℕ} {C : Code n} {F : Finset (Fin n)}
    (hF : IsFacet C.complex F) : F ∈ C ∧ ∀ c ∈ C, F ⊆ c → c = F := by
  obtain ⟨hne, c, hc, hFc⟩ := Code.mem_complex.mp hF.1
  have hcm : ∀ c ∈ C, F ⊆ c → c = F := fun c hc hFc =>
    hF.2 (Code.mem_complex.mpr ⟨hne.mono hFc, c, hc, subset_rfl⟩) hFc
  exact ⟨hcm c hc hFc ▸ hc, hcm⟩

/-- **Proposition 2.18, second sentence.** A mandatory face of `Δ(C)` is the intersection of the
maximal codewords of `C` containing it. -/
theorem proposition_2_18_inter {n : ℕ} {C : Code n} {σ : Finset (Fin n)}
    (hσ : σ ∈ mandatory C.complex) (i : Fin n) :
    i ∈ σ ↔ ∀ c ∈ C, (∀ c' ∈ C, c ⊆ c' → c' = c) → σ ⊆ c → i ∈ c := by
  rw [mem_iff_forall_isFacet_of_mem_mandatory hσ i]
  refine ⟨fun h c hc hmax hσc => h c ⟨?_, fun ω hω hcω => ?_⟩ hσc, fun h F hF hσF =>
    h F (mem_and_maximal_of_isFacet hF).1 (mem_and_maximal_of_isFacet hF).2 hσF⟩
  · exact Code.mem_complex.mpr ⟨(hσ.1 |> Code.mem_complex.mp).1.mono hσc, c, hc, subset_rfl⟩
  · obtain ⟨-, c', hc', hωc'⟩ := Code.mem_complex.mp hω
    have := hmax c' hc' (hcω.trans hωc')
    exact Subset.antisymm (this ▸ hωc') hcω

/-! ### Local goodness -/

section LocallyGood

open TopComb.Nerve

variable {n : ℕ} {C : Code n}

theorem fullSub_univ_compl_empty (P : _root_.PreAbstractSimplicialComplex (Fin n)) :
    fullSub P (↑(∅ : Finset (Fin n)))ᶜ = P := by
  refine SetLike.ext fun ρ => ?_
  simp

theorem fullSub_insert_eq_deletion (P : _root_.PreAbstractSimplicialComplex (Fin n))
    (R : Finset (Fin n)) (v : Fin n) :
    fullSub P (↑(insert v R))ᶜ = deletion (fullSub P (↑R)ᶜ) {v} := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_fullSub, mem_deletion, mem_fullSub, singleton_subset_iff]
  simp only [coe_insert, Set.subset_def, Set.mem_compl_iff, Set.mem_insert_iff, mem_coe, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun x hx => (h2 x hx).2⟩, fun hvρ => (h2 v hvρ).1 rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun x hx => ⟨fun e => h3 (e ▸ hx), h2 x hx⟩⟩

theorem link_fullSub_link_singleton {σ R : Finset (Fin n)} {v : Fin n} (hvR : v ∉ R)
    (hvσ : v ∉ σ) :
    link (fullSub (link C.complex σ) (↑R)ᶜ) {v} = fullSub (link C.complex (insert v σ)) (↑R)ᶜ := by
  have hu : ∀ ρ : Finset (Fin n), ρ ∪ {v} ∪ σ = ρ ∪ insert v σ := fun ρ => by
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  refine SetLike.ext fun ρ => ?_
  simp only [mem_link, mem_fullSub]
  constructor
  · rintro ⟨⟨⟨hρ, hρσ, -⟩, hρR⟩, hvρ, ⟨⟨-, -, hu'⟩, -⟩⟩
    rw [hu] at hu'
    refine ⟨⟨hρ, disjoint_insert_right.mpr ⟨disjoint_singleton_right.mp hvρ, hρσ⟩, hu'⟩, hρR⟩
  · rintro ⟨⟨hρ, hdisj, hu'⟩, hρR⟩
    obtain ⟨hvρ, hρσ⟩ := disjoint_insert_right.mp hdisj
    have hne := (C.complex.isRelLowerSet_faces hρ).1
    have hsub1 : ρ ∪ σ ⊆ ρ ∪ insert v σ := union_subset_union subset_rfl (subset_insert _ _)
    have hsub2 : ρ ∪ {v} ⊆ ρ ∪ insert v σ := union_subset_union subset_rfl
      (singleton_subset_iff.mpr (mem_insert_self _ _))
    refine ⟨⟨⟨hρ, hρσ, (C.complex.isRelLowerSet_faces hu').2 hsub1 (hne.mono subset_union_left)⟩,
      hρR⟩, disjoint_singleton_right.mpr hvρ,
      ⟨⟨(C.complex.isRelLowerSet_faces hu').2 hsub2 (hne.mono subset_union_left),
      disjoint_union_left.mpr ⟨hρσ, disjoint_singleton_left.mpr hvσ⟩, by rwa [hu]⟩, ?_⟩⟩
    intro x hx
    rcases mem_union.mp (mem_coe.mp hx) with hx | hx
    · exact hρR (mem_coe.mpr hx)
    · rw [mem_singleton.mp hx]
      exact hvR

/-- The deletion argument: if `C` contains its mandatory faces and `σ ∈ Δ(C)` is disjoint from `τ`
and every codeword containing `σ` meets `τ`, then `Lk_σ(Δ)` with any set of vertices outside `τ`
deleted is contractible. -/
theorem isContractible_fullSub_link (hM : C.ContainsMandatory) {τ : Finset (Fin n)}
    (R : Finset (Fin n)) (hR : Disjoint R τ) :
    ∀ σ, σ ∈ C.complex → Disjoint σ τ → (∀ c ∈ C, σ ⊆ c → ¬ Disjoint c τ) →
      IsContractible (fullSub (link C.complex σ) (↑R)ᶜ) := by
  induction R using Finset.induction_on with
  | empty =>
    intro σ hσ hd hc
    rw [fullSub_univ_compl_empty]
    by_contra hnc
    exact hc σ (hM ⟨hσ, hnc⟩) subset_rfl hd
  | insert v R hv ih =>
    intro σ hσ hd hc
    obtain ⟨hvτ, hR'⟩ := disjoint_insert_left.mp hR
    have hP := ih hR' σ hσ hd hc
    rw [fullSub_insert_eq_deletion]
    by_cases hvP : ({v} : Finset (Fin n)) ∈ fullSub (link C.complex σ) (↑R)ᶜ
    · obtain ⟨hvlink, -⟩ := (mem_fullSub).mp hvP
      obtain ⟨-, hvσ, hvσu⟩ := mem_link.mp hvlink
      have hvσ' : v ∉ σ := disjoint_singleton_left.mp hvσ
      have hins : insert v σ ∈ C.complex := by rwa [insert_eq]
      have hlink := ih hR' (insert v σ) hins (disjoint_insert_left.mpr ⟨hvτ, hd⟩)
        (fun c hc' hsub => hc c hc' ((subset_insert _ _).trans hsub))
      rw [← link_fullSub_link_singleton hv hvσ'] at hlink
      have : ContractibleSpace (Poly (link (fullSub (link C.complex σ) (↑R)ᶜ) {v})) := hlink
      obtain ⟨e, -⟩ := exists_homotopyEquiv_deletion_of_contractible_link
        (fullSub (link C.complex σ) (↑R)ᶜ) hvP
      exact e.contractibleSpace_iff.mpr hP
    · have heq : deletion (fullSub (link C.complex σ) (↑R)ᶜ) {v} =
          fullSub (link C.complex σ) (↑R)ᶜ := by
        refine SetLike.ext fun ρ => ⟨fun h => ((mem_deletion).mp h).1, fun h => ?_⟩
        refine (mem_deletion).mpr ⟨h, fun hvρ => hvP ?_⟩
        exact (isRelLowerSet_faces _ h).2 hvρ (singleton_nonempty v)
      rwa [heq]

theorem link_fullSub_eq {σ τ : Finset (Fin n)} :
    link (fullSub C.complex ↑(σ ∪ τ)) σ =
      fullSub (link C.complex σ) (↑(univ \ (σ ∪ τ)))ᶜ := by
  refine SetLike.ext fun ρ => ?_
  have key : ∀ ω : Finset (Fin n), ((ω : Set (Fin n)) ⊆ (↑(univ \ (σ ∪ τ)))ᶜ ↔ ω ⊆ σ ∪ τ) :=
    fun ω => by
      simp only [Set.subset_def, Set.mem_compl_iff, mem_coe, mem_sdiff, mem_univ, true_and,
        not_not]
      rfl
  rw [mem_link, mem_fullSub, mem_fullSub, mem_fullSub, mem_link, key, coe_subset, coe_subset]
  constructor
  · rintro ⟨⟨hρ, hρs⟩, hd, hu, -⟩
    exact ⟨⟨hρ, hd, hu⟩, hρs⟩
  · rintro ⟨⟨hρ, hd, hu⟩, hρs⟩
    exact ⟨⟨hρ, hρs⟩, hd, hu, union_subset hρs subset_union_left⟩

/-- Containing the mandatory faces rules out local obstructions. -/
theorem not_isLocalObstruction_of_containsMandatory (hM : C.ContainsMandatory)
    (σ τ : Finset (Fin n)) : ¬ C.IsLocalObstruction σ τ := by
  rintro ⟨hσ, -, hd, hc, hnc⟩
  apply hnc
  rw [link_fullSub_eq]
  refine isContractible_fullSub_link hM _ ?_ σ hσ hd hc
  exact disjoint_left.mpr fun x hx hxτ => (mem_sdiff.mp hx).2 (mem_union_right _ hxτ)

/-- A mandatory face that is not a codeword gives a local obstruction. -/
theorem isLocalObstruction_of_mem_mandatory {σ : Finset (Fin n)} (hσ : σ ∈ mandatory C.complex)
    (hσC : σ ∉ C) : C.IsLocalObstruction σ (univ \ σ) := by
  have hc : ∀ c ∈ C, σ ⊆ c → ¬ Disjoint c (univ \ σ) := by
    intro c hc hσc hdisj
    refine hσC ((Subset.antisymm (fun x hx => ?_) hσc) ▸ hc)
    by_contra hxσ
    exact disjoint_left.mp hdisj hx (mem_sdiff.mpr ⟨mem_univ x, hxσ⟩)
  refine ⟨hσ.1, ?_, disjoint_sdiff, hc, ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro h
    obtain ⟨-, c, hc', hσc⟩ := Code.mem_complex.mp hσ.1
    refine hc c hc' hσc ?_
    rw [h]
    exact disjoint_empty_right _
  · have : (↑(σ ∪ (univ \ σ)) : Set (Fin n)) = Set.univ := by simp
    have hfull : fullSub C.complex ↑(σ ∪ (univ \ σ)) = C.complex := by
      refine SetLike.ext fun ρ => ?_
      rw [mem_fullSub, this]
      simp
    rw [hfull]
    exact hσ.2

/-- **Proposition 2.18.** A code is locally good exactly when it contains every mandatory face of
its complex. -/
theorem proposition_2_18 : C.LocallyGood ↔ C.ContainsMandatory := by
  rw [Code.locallyGood_iff]
  constructor
  · intro h σ hσ
    by_contra hσC
    exact h σ _ (isLocalObstruction_of_mem_mandatory hσ hσC)
  · exact fun hM => not_isLocalObstruction_of_containsMandatory hM

end LocallyGood

end NeuralCodes
