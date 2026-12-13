module

public import TopComb.Combinatorics.Pseudomanifold.Rainbow

/-!
# Barycentric subdivision and rainbow faces

The barycentric subdivision of a complex `P` is the complex `chainSubdivision P` of nonempty
chains of faces of `P` (its vertices are the faces of `P`). If `P` is a weak `m`-pseudomanifold,
so is `chainSubdivision P` (`isWeakPseudomanifold_chainSubdivision`), and its boundary is the
barycentric subdivision of the boundary of `P` (`pseudomanifoldBoundary_chainSubdivision`). A
carried subdivision `L` of `B` gives the carried subdivision `chainSubdivision L` of `B`, a face
`σ` of `L` being carried by `σ.biUnion κ` (`IsCarriedSubdivision.chainSubdivision`).

With these, the colorful version of the quantitative Sperner lemma (arXiv:1701.04955,
Theorem 4.8) follows from Theorem 4.7 for the barycentric subdivision
(`numFacets_le_colorful`): given `d + 1` Sperner colorings `c 0, …, c d`, color the barycenter of
a face `σ` of dimension `k` by `c k` of a vertex of `σ`; rainbow facets of the subdivision are
complete flags of faces of `K`, whose top face exhibits the same colors.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι β : Type*}

/-! ### Chains of faces -/

section Chains

variable {C : Finset (Finset ι)}

theorem chain_total (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) {σ τ : Finset ι} (hσ : σ ∈ C)
    (hτ : τ ∈ C) : σ ⊆ τ ∨ τ ⊆ σ :=
  hC.total (Finset.mem_coe.mpr hσ) (Finset.mem_coe.mpr hτ)

theorem chain_eq_of_card_eq (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) {σ τ : Finset ι}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (h : σ.card = τ.card) : σ = τ := by
  rcases chain_total hC hσ hτ with h' | h'
  · exact Finset.eq_of_subset_of_card_le h' h.ge
  · exact (Finset.eq_of_subset_of_card_le h' h.le).symm

theorem chain_subset_of_card_le (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) {σ τ : Finset ι}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (h : σ.card ≤ τ.card) : σ ⊆ τ := by
  rcases chain_total hC hσ hτ with h' | h'
  · exact h'
  · have := Finset.eq_of_subset_of_card_le h' h
    subst this
    exact Finset.Subset.rfl

theorem card_image_card_of_chain (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) :
    (C.image Finset.card).card = C.card :=
  Finset.card_image_of_injOn fun _ hσ _ hτ h => chain_eq_of_card_eq hC hσ hτ h

theorem exists_top_of_chain (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) (hne : C.Nonempty) :
    ∃ τ ∈ C, ∀ σ ∈ C, σ ⊆ τ := by
  obtain ⟨τ, hτ, hmax⟩ := C.exists_max_image Finset.card hne
  exact ⟨τ, hτ, fun σ hσ => chain_subset_of_card_le hC hσ hτ (hmax σ hσ)⟩

variable [DecidableEq ι]

/-- Every chain of nonempty subsets of `F` extends to a complete flag of nonempty subsets of `F`
containing `F`. -/
theorem exists_flag (k : ℕ) : ∀ F : Finset ι, F.card = k → F.Nonempty →
    ∀ C : Finset (Finset ι), (∀ σ ∈ C, σ.Nonempty ∧ σ ⊆ F) →
      IsChain (· ⊆ ·) (C : Set (Finset ι)) →
      ∃ D : Finset (Finset ι), C ⊆ D ∧ F ∈ D ∧ (∀ σ ∈ D, σ.Nonempty ∧ σ ⊆ F) ∧
        IsChain (· ⊆ ·) (D : Set (Finset ι)) ∧ D.card = F.card := by
  induction k with
  | zero =>
    intro F hF hne
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ k ih =>
    intro F hF hFne C hCF hC
    have hC' : IsChain (· ⊆ ·) ((C.erase F : Finset (Finset ι)) : Set (Finset ι)) :=
      hC.mono (Finset.coe_subset.mpr (Finset.erase_subset F C))
    obtain ⟨x, hxF, hx⟩ : ∃ x ∈ F, ∀ σ ∈ C.erase F, x ∉ σ := by
      rcases (C.erase F).eq_empty_or_nonempty with h | h
      · obtain ⟨x, hx⟩ := hFne
        exact ⟨x, hx, by simp [h]⟩
      · obtain ⟨G, hG, hGtop⟩ := exists_top_of_chain hC' h
        have hGF : G ⊆ F := (hCF G (Finset.mem_of_mem_erase hG)).2
        have hGne : G ≠ F := Finset.ne_of_mem_erase hG
        obtain ⟨x, hxF, hxG⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hGF, hGne⟩)
        exact ⟨x, hxF, fun σ hσ hxσ => hxG (hGtop σ hσ hxσ)⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- `F` is a singleton: every element of `C` is `F`
      refine ⟨{F}, fun σ hσ => ?_, Finset.mem_singleton_self F, fun σ hσ => ?_, ?_, ?_⟩
      · have := hCF σ hσ
        have hσF : σ = F := Finset.eq_of_subset_of_card_le this.2
          (by rw [hF]; exact Finset.card_pos.mpr this.1)
        exact Finset.mem_singleton.mpr hσF
      · rw [Finset.mem_singleton.mp hσ]
        exact ⟨hFne, Finset.Subset.rfl⟩
      · rw [Finset.coe_singleton]
        exact Set.Subsingleton.isChain Set.subsingleton_singleton
      · rw [Finset.card_singleton, hF]
    · set F' := F.erase x with hF'
      have hF'c : F'.card = k := by rw [hF', Finset.card_erase_of_mem hxF, hF]; rfl
      have hF'ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨D', hCD', hF'D', hD'F', hD'ch, hD'c⟩ := ih F' hF'c hF'ne (C.erase F)
        (fun σ hσ => ⟨(hCF σ (Finset.mem_of_mem_erase hσ)).1, fun y hy => Finset.mem_erase.mpr
          ⟨fun h => hx σ hσ (h ▸ hy), (hCF σ (Finset.mem_of_mem_erase hσ)).2 hy⟩⟩) hC'
      have hFD' : F ∉ D' := fun h => Finset.notMem_erase x F ((hD'F' F h).2 hxF)
      refine ⟨insert F D', fun σ hσ => ?_, Finset.mem_insert_self F D', fun σ hσ => ?_, ?_, ?_⟩
      · by_cases h : σ = F
        · rw [h]; exact Finset.mem_insert_self F D'
        · exact Finset.mem_insert_of_mem (hCD' (Finset.mem_erase.mpr ⟨h, hσ⟩))
      · rcases Finset.mem_insert.mp hσ with rfl | hσ
        · exact ⟨hFne, Finset.Subset.rfl⟩
        · exact ⟨(hD'F' σ hσ).1, (hD'F' σ hσ).2.trans (Finset.erase_subset x F)⟩
      · rw [Finset.coe_insert]
        exact hD'ch.insert fun b hb _ =>
          Or.inr ((hD'F' b (Finset.mem_coe.mp hb)).2.trans (Finset.erase_subset x F))
      · rw [Finset.card_insert_of_notMem hFD', hD'c, hF'c, hF]

end Chains

/-! ### The complex of chains -/

/-- The barycentric subdivision of `P`: the complex of nonempty chains of faces of `P`. -/
def chainSubdivision (P : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (Finset ι) where
  faces := {C | C.Nonempty ∧ (∀ σ ∈ C, σ ∈ P) ∧ IsChain (· ⊆ ·) (C : Set (Finset ι))}
  isRelLowerSet_faces := by
    rintro C ⟨hne, hP, hch⟩
    exact ⟨hne, fun {D} hDC hD =>
      ⟨hD, fun σ hσ => hP σ (hDC hσ), hch.mono (Finset.coe_subset.mpr hDC)⟩⟩

theorem mem_chainSubdivision {P : PreAbstractSimplicialComplex ι} {C : Finset (Finset ι)} :
    C ∈ chainSubdivision P ↔
      C.Nonempty ∧ (∀ σ ∈ C, σ ∈ P) ∧ IsChain (· ⊆ ·) (C : Set (Finset ι)) := Iff.rfl

theorem singleton_mem_chainSubdivision {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    ({σ} : Finset (Finset ι)) ∈ chainSubdivision P ↔ σ ∈ P := by
  rw [mem_chainSubdivision, Finset.coe_singleton]
  simp only [Finset.singleton_nonempty, Finset.mem_singleton, forall_eq, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, Set.Subsingleton.isChain Set.subsingleton_singleton⟩⟩

section Incidence

variable [DecidableEq ι] {α : Type*} [DecidableEq α]

/-- The facets of a complex containing a ridge `C` are the `insert X C`. -/
theorem encard_incidentFacets_eq {Q : PreAbstractSimplicialComplex α} {m : ℕ} {C : Finset α}
    (hC : C.card = m) :
    (Q.incidentFacets m C).encard = {X | X ∉ C ∧ insert X C ∈ Q}.encard := by
  have heq : Q.incidentFacets m C = (fun X => insert X C) '' {X | X ∉ C ∧ insert X C ∈ Q} := by
    ext D
    simp only [mem_incidentFacets_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hD, hCD, hDc⟩
      obtain ⟨X, hX⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hCD, hDc, hC]; omega : (D \ C).card = 1)
      have hXD : X ∈ D \ C := hX ▸ Finset.mem_singleton_self X
      have hDeq : D = insert X C := by
        ext t
        rw [Finset.mem_insert]
        constructor
        · intro ht
          by_cases htC : t ∈ C
          · exact Or.inr htC
          · have : t ∈ D \ C := Finset.mem_sdiff.mpr ⟨ht, htC⟩
            rw [hX] at this
            exact Or.inl (Finset.mem_singleton.mp this)
        · rintro (rfl | ht)
          · exact (Finset.mem_sdiff.mp hXD).1
          · exact hCD ht
      exact ⟨X, ⟨(Finset.mem_sdiff.mp hXD).2, hDeq ▸ hD⟩, hDeq.symm⟩
    · rintro ⟨X, ⟨hXC, hX⟩, rfl⟩
      exact ⟨hX, Finset.subset_insert X C, by rw [Finset.card_insert_of_notMem hXC, hC]⟩
  rw [heq]
  refine Set.InjOn.encard_image fun X hX Y hY h => ?_
  have : X ∈ insert Y C := h ▸ Finset.mem_insert_self X C
  rcases Finset.mem_insert.mp this with h' | h'
  · exact h'
  · exact absurd h' hX.1

variable {P : PreAbstractSimplicialComplex ι}

theorem insert_mem_chainSubdivision_iff {C : Finset (Finset ι)} (hC : C ∈ chainSubdivision P)
    {X : Finset ι} :
    insert X C ∈ chainSubdivision P ↔ X ∈ P ∧ ∀ σ ∈ C, σ ⊆ X ∨ X ⊆ σ := by
  obtain ⟨hne, hCP, hch⟩ := hC
  constructor
  · rintro ⟨-, hP, hch'⟩
    exact ⟨hP X (Finset.mem_insert_self X C), fun σ hσ =>
      chain_total hch' (Finset.mem_insert_of_mem hσ) (Finset.mem_insert_self X C)⟩
  · rintro ⟨hX, h⟩
    refine ⟨Finset.insert_nonempty X C, fun σ hσ => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hσ with rfl | hσ
      · exact hX
      · exact hCP σ hσ
    · rw [Finset.coe_insert]
      exact hch.insert fun b hb _ => (h b (Finset.mem_coe.mp hb)).symm

/-- The two kinds of ridges of the barycentric subdivision of a weak `m`-pseudomanifold: a chain
whose top face is a ridge `ρ` of `P` lies in as many facets as `ρ`, and any other ridge lies in
two facets. -/
theorem incidence_chainSubdivision {m : ℕ} (hP : P.IsWeakPseudomanifold m)
    {C : Finset (Finset ι)} (hC : C ∈ chainSubdivision P) (hCc : C.card = m) :
    (∃ ρ ∈ C, ρ.card = m ∧ (∀ σ ∈ C, σ ⊆ ρ) ∧
      ((chainSubdivision P).incidentFacets m C).encard = (P.incidentFacets m ρ).encard) ∨
    ((∃ F ∈ C, F.card = m + 1) ∧ ((chainSubdivision P).incidentFacets m C).encard = 2) := by
  have hC0 := hC
  obtain ⟨hne, hCP, hch⟩ := hC
  have hpure := hP.isPure
  have hle : ∀ σ ∈ P, σ.card ≤ m + 1 := fun σ hσ => hpure.card_le hσ
  have hpos : ∀ σ ∈ P, 1 ≤ σ.card := fun σ hσ => Finset.card_pos.mpr (nonempty_of_mem hσ)
  set S := C.image Finset.card with hS
  have hSc : S.card = m := by rw [hS, card_image_card_of_chain hch, hCc]
  have hSsub : S ⊆ Finset.Icc 1 (m + 1) := by
    intro t ht
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_Icc.mpr ⟨hpos σ (hCP σ hσ), hle σ (hCP σ hσ)⟩
  have hmem : ∀ {σ}, σ ∈ C → σ.card ∈ S := fun hσ => Finset.mem_image_of_mem _ hσ
  -- a new face of a chain has a new cardinality
  have hnew : ∀ {X}, X ∉ C → insert X C ∈ chainSubdivision P → X.card ∉ S := by
    intro X hXC hX hXS
    obtain ⟨σ, hσ, hσX⟩ := Finset.mem_image.mp hXS
    exact hXC (chain_eq_of_card_eq hX.2.2 (Finset.mem_insert_of_mem hσ)
      (Finset.mem_insert_self X C) hσX ▸ hσ)
  have hm : 1 ≤ m := by rw [← hCc]; exact Finset.card_pos.mpr hne
  rw [encard_incidentFacets_eq hCc]
  by_cases hm1 : m + 1 ∈ S
  · -- some cardinality `s ≤ m` is missing
    right
    obtain ⟨F, hF, hFc⟩ := Finset.mem_image.mp hm1
    refine ⟨⟨F, hF, hFc⟩, ?_⟩
    obtain ⟨s, hsI, hsS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hSsub, fun h => by rw [h, Nat.card_Icc] at hSc; omega⟩)
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hsI
    have hsm' : s ≤ m := by
      rcases Nat.lt_or_ge s (m + 1) with h | h
      · omega
      · exact absurd (show s = m + 1 by omega ▸ hm1) hsS
    have hSeq : S = (Finset.Icc 1 (m + 1)).erase s := Finset.eq_of_subset_of_card_le
      (fun t ht => Finset.mem_erase.mpr ⟨fun h => hsS (h ▸ ht), hSsub ht⟩)
      (by rw [Finset.card_erase_of_mem hsI, Nat.card_Icc, hSc]; omega)
    have hinS : ∀ t, 1 ≤ t → t ≤ m + 1 → t ≠ s → t ∈ S := fun t h1 h2 h3 => by
      rw [hSeq]; exact Finset.mem_erase.mpr ⟨h3, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
    obtain ⟨B, hB, hBc⟩ := Finset.mem_image.mp (hinS (s + 1) (by omega) (by omega) (by omega))
    obtain ⟨A, hAc, hA⟩ : ∃ A : Finset ι, A.card = s - 1 ∧ (A = ∅ ∨ A ∈ C) := by
      rcases Nat.lt_or_ge s 2 with h | h
      · exact ⟨∅, by simp; omega, Or.inl rfl⟩
      · obtain ⟨A, hA, hAc⟩ := Finset.mem_image.mp (hinS (s - 1) (by omega) (by omega)
          (by omega))
        exact ⟨A, hAc, Or.inr hA⟩
    have hAB : A ⊆ B := by
      rcases hA with rfl | hA
      · exact Finset.empty_subset B
      · exact chain_subset_of_card_le hch hA hB (by omega)
    have hsplit : ∀ σ ∈ C, σ ⊆ A ∨ B ⊆ σ := by
      intro σ hσ
      have hσs : σ.card ≠ s := fun h => hsS (h ▸ hmem hσ)
      rcases Nat.lt_or_gt_of_ne hσs with h | h
      · left
        rcases hA with rfl | hA
        · have := hpos σ (hCP σ hσ)
          simp at hAc
          omega
        · exact chain_subset_of_card_le hch hσ hA (by omega)
      · right
        exact chain_subset_of_card_le hch hB hσ (by omega)
    have hset : {X | X ∉ C ∧ insert X C ∈ chainSubdivision P} =
        (fun y => insert y A) '' ↑(B \ A) := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rintro ⟨hXC, hX⟩
        have hXS := hnew hXC hX
        obtain ⟨hXP, hcomp⟩ := (insert_mem_chainSubdivision_iff hC0).mp hX
        have hXs : X.card = s := by
          by_contra h
          exact hXS (hinS _ (hpos X hXP) (hle X hXP) h)
        have hXB : X ⊆ B := by
          rcases hcomp B hB with h | h
          · have := Finset.card_le_card h
            omega
          · exact h
        have hAX : A ⊆ X := by
          rcases hA with rfl | hA
          · exact Finset.empty_subset X
          · rcases hcomp A hA with h | h
            · exact h
            · have := Finset.card_le_card h
              omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset hAX, hXs, hAc]; omega : (X \ A).card = 1)
        have hyX : y ∈ X \ A := hy ▸ Finset.mem_singleton_self y
        refine ⟨y, ⟨hXB (Finset.mem_sdiff.mp hyX).1, (Finset.mem_sdiff.mp hyX).2⟩, ?_⟩
        ext t
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | ht)
          · exact (Finset.mem_sdiff.mp hyX).1
          · exact hAX ht
        · intro ht
          by_cases htA : t ∈ A
          · exact Or.inr htA
          · have : t ∈ X \ A := Finset.mem_sdiff.mpr ⟨ht, htA⟩
            rw [hy] at this
            exact Or.inl (Finset.mem_singleton.mp this)
      · rintro ⟨y, ⟨hyB, hyA⟩, rfl⟩
        have hXc : (insert y A).card = s := by rw [Finset.card_insert_of_notMem hyA, hAc]; omega
        have hXB : insert y A ⊆ B := Finset.insert_subset hyB hAB
        have hXP : insert y A ∈ P :=
          mem_of_mem_of_subset (hCP B hB) hXB (Finset.insert_nonempty y A)
        refine ⟨fun h => hsS (hXc ▸ hmem h), (insert_mem_chainSubdivision_iff hC0).mpr
          ⟨hXP, fun σ hσ => ?_⟩⟩
        rcases hsplit σ hσ with h | h
        · exact Or.inl (h.trans (Finset.subset_insert y A))
        · exact Or.inr (hXB.trans h)
    rw [hset, Set.InjOn.encard_image (fun y hy z hz h => ?_), Set.encard_coe_eq_coe_finsetCard,
      Finset.card_sdiff_of_subset hAB, hBc, hAc]
    · norm_cast
      omega
    · have : y ∈ insert z A := h ▸ Finset.mem_insert_self y A
      rcases Finset.mem_insert.mp this with h' | h'
      · exact h'
      · exact absurd h' (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2
  · -- the cardinalities are `1, …, m`
    left
    have hSeq : S = Finset.Icc 1 m := Finset.eq_of_subset_of_card_le
      (fun t ht => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hSsub ht)
        exact Finset.mem_Icc.mpr ⟨h1, by
          rcases Nat.lt_or_ge t (m + 1) with h | h
          · omega
          · exact absurd (show t = m + 1 by omega ▸ ht) hm1⟩)
      (by rw [Nat.card_Icc, hSc]; omega)
    obtain ⟨ρ, hρ, hρc⟩ := Finset.mem_image.mp
      (show m ∈ S by rw [hSeq]; exact Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
    have hcle : ∀ σ ∈ C, σ.card ≤ m := fun σ hσ => by
      have := hmem hσ
      rw [hSeq] at this
      exact (Finset.mem_Icc.mp this).2
    have htop : ∀ σ ∈ C, σ ⊆ ρ := fun σ hσ =>
      chain_subset_of_card_le hch hσ hρ (by rw [hρc]; exact hcle σ hσ)
    refine ⟨ρ, hρ, hρc, htop, ?_⟩
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq, mem_incidentFacets_iff]
    constructor
    · rintro ⟨hXC, hX⟩
      have hXS := hnew hXC hX
      obtain ⟨hXP, hcomp⟩ := (insert_mem_chainSubdivision_iff hC0).mp hX
      have hXc : X.card = m + 1 := by
        by_contra h
        exact hXS (by
          rw [hSeq]
          exact Finset.mem_Icc.mpr ⟨hpos X hXP, by have := hle X hXP; omega⟩)
      refine ⟨hXP, ?_, hXc⟩
      rcases hcomp ρ hρ with h | h
      · exact h
      · have := Finset.card_le_card h
        omega
    · rintro ⟨hXP, hρX, hXc⟩
      refine ⟨fun h => hm1 (hXc ▸ hmem h), (insert_mem_chainSubdivision_iff hC0).mpr
        ⟨hXP, fun σ hσ => Or.inl ((htop σ hσ).trans hρX)⟩⟩

/-- The barycentric subdivision of a weak `m`-pseudomanifold is a weak `m`-pseudomanifold; its
boundary ridges are the complete flags of the boundary ridges of `P`. -/
theorem isWeakPseudomanifold_chainSubdivision {m : ℕ} (hP : P.IsWeakPseudomanifold m) :
    (chainSubdivision P).IsWeakPseudomanifold m ∧ ∀ C,
      (chainSubdivision P).IsBoundaryRidge m C ↔
        C ∈ chainSubdivision P ∧ C.card = m ∧ ∃ ρ ∈ C, P.IsBoundaryRidge m ρ ∧ ∀ σ ∈ C, σ ⊆ ρ := by
  have hpure := hP.isPure
  refine ⟨isWeakPseudomanifold_iff.mpr ⟨isPure_iff.mpr fun C hC => ?_, fun C hC => ?_⟩,
    fun C => ?_⟩
  · obtain ⟨hne, hCP, hch⟩ := hC
    obtain ⟨τ, hτ, htop⟩ := exists_top_of_chain hch hne
    obtain ⟨F, hF, hτF, hFc⟩ := hpure.exists_coface (hCP τ hτ)
    obtain ⟨D, hCD, -, hDF, hDch, hDc⟩ := exists_flag F.card F rfl (nonempty_of_mem hF) C
      (fun σ hσ => ⟨nonempty_of_mem (hCP σ hσ), (htop σ hσ).trans hτF⟩) hch
    exact ⟨D, ⟨hne.mono hCD, fun σ hσ => mem_of_mem_of_subset hF (hDF σ hσ).2 (hDF σ hσ).1,
      hDch⟩, hCD, by rw [hDc, hFc]⟩
  · obtain ⟨hC, hCc⟩ := isRidge_iff.mp hC
    rcases incidence_chainSubdivision hP hC hCc with ⟨ρ, hρ, hρc, -, h⟩ | ⟨-, h⟩
    · rw [h]
      exact (isWeakPseudomanifold_iff.mp hP).2 (isRidge_iff.mpr ⟨hC.2.1 ρ hρ, hρc⟩)
    · rw [h]
  · rw [isBoundaryRidge_iff, isRidge_iff]
    constructor
    · rintro ⟨⟨hC, hCc⟩, h1⟩
      rcases incidence_chainSubdivision hP hC hCc with ⟨ρ, hρ, hρc, htop, h⟩ | ⟨-, h⟩
      · rw [h] at h1
        exact ⟨hC, hCc, ρ, hρ, isBoundaryRidge_iff.mpr
          ⟨isRidge_iff.mpr ⟨hC.2.1 ρ hρ, hρc⟩, h1⟩, htop⟩
      · rw [h] at h1
        exact absurd h1 (by decide)
    · rintro ⟨hC, hCc, ρ, hρ, hbr, htop⟩
      refine ⟨⟨hC, hCc⟩, ?_⟩
      have hρc := (isRidge_iff.mp (isBoundaryRidge_iff.mp hbr).1).2
      rcases incidence_chainSubdivision hP hC hCc with ⟨ρ', hρ', -, htop', h⟩ | ⟨⟨F, hF, hFc⟩, -⟩
      · have : ρ' = ρ := Finset.Subset.antisymm (htop ρ' hρ') (htop' ρ hρ)
        rw [h, this]
        exact (isBoundaryRidge_iff.mp hbr).2
      · have := Finset.card_le_card (htop F hF)
        omega

/-- The boundary of the barycentric subdivision is the barycentric subdivision of the boundary. -/
theorem pseudomanifoldBoundary_chainSubdivision {m : ℕ} (hP : P.IsWeakPseudomanifold m) :
    (chainSubdivision P).pseudomanifoldBoundary m =
      chainSubdivision (P.pseudomanifoldBoundary m) := by
  have hbr := (isWeakPseudomanifold_chainSubdivision hP).2
  refine SetLike.ext fun C => ?_
  rw [mem_pseudomanifoldBoundary_iff, mem_chainSubdivision]
  constructor
  · rintro ⟨hne, R, hR, hCR⟩
    obtain ⟨hRmem, -, ρ, -, hρ, htop⟩ := (hbr R).mp hR
    refine ⟨hne, fun σ hσ => mem_pseudomanifoldBoundary_iff.mpr
      ⟨nonempty_of_mem (hRmem.2.1 σ (hCR hσ)), ρ, hρ, htop σ (hCR hσ)⟩,
      hRmem.2.2.mono (Finset.coe_subset.mpr hCR)⟩
  · rintro ⟨hne, hCB, hch⟩
    obtain ⟨τ, hτ, htop⟩ := exists_top_of_chain hch hne
    obtain ⟨-, ρ, hρ, hτρ⟩ := mem_pseudomanifoldBoundary_iff.mp (hCB τ hτ)
    obtain ⟨hρP, hρc⟩ := isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1
    obtain ⟨D, hCD, hρD, hDρ, hDch, hDc⟩ := exists_flag ρ.card ρ rfl (nonempty_of_mem hρP) C
      (fun σ hσ => ⟨nonempty_of_mem (hCB σ hσ), (htop σ hσ).trans hτρ⟩) hch
    refine ⟨hne, D, (hbr D).mpr ⟨⟨hne.mono hCD, fun σ hσ =>
      mem_of_mem_of_subset hρP (hDρ σ hσ).2 (hDρ σ hσ).1, hDch⟩, by rw [hDc, hρc], ρ, hρD, hρ,
      fun σ hσ => (hDρ σ hσ).2⟩, hCD⟩

end Incidence

/-! ### Carried subdivisions -/

section Carried

variable [DecidableEq ι] [DecidableEq β] {L : PreAbstractSimplicialComplex ι}
  {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β}

/-- The carrier of the barycenter of a face `σ`: the union of the carriers of its vertices. -/
def baryCarrier (κ : ι → Finset β) (σ : Finset ι) : Finset β := σ.biUnion κ

omit [DecidableEq ι] in
theorem carriedSub_chainSubdivision (τ : Finset β) :
    carriedSub (chainSubdivision L) (baryCarrier κ) τ = chainSubdivision (carriedSub L κ τ) := by
  refine SetLike.ext fun C => ?_
  rw [mem_carriedSub, mem_chainSubdivision, mem_chainSubdivision]
  simp only [mem_carriedSub_iff_biUnion, baryCarrier]
  constructor
  · rintro ⟨⟨hne, hL, hch⟩, h⟩
    exact ⟨hne, fun σ hσ => ⟨hL σ hσ, h σ hσ⟩, hch⟩
  · rintro ⟨hne, h, hch⟩
    exact ⟨⟨hne, fun σ hσ => (h σ hσ).1, hch⟩, fun σ hσ => (h σ hσ).2⟩

/-- A carried subdivision of `B` gives the carried subdivision of `B` by its barycentric
subdivision. -/
theorem IsCarriedSubdivision.chainSubdivision (hL : IsCarriedSubdivision L B κ) :
    IsCarriedSubdivision (chainSubdivision L) B (baryCarrier κ) := by
  refine ⟨?_, fun σ hσ => ?_, fun C hC => ?_, fun τ hτ => ?_, fun τ hτ h2 C => ?_,
    fun b hb => ?_⟩
  · refine (hL.finite.toFinset.powerset.finite_toSet).subset fun C hC => ?_
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun σ hσ =>
      hL.finite.mem_toFinset.mpr (hC.2.1 σ hσ))
  · exact hL.biUnion_mem (singleton_mem_chainSubdivision.mp hσ)
  · obtain ⟨hne, hCL, hch⟩ := hC
    obtain ⟨τ, hτ, htop⟩ := exists_top_of_chain hch hne
    exact ⟨_, hL.biUnion_mem (hCL τ hτ), fun σ hσ =>
      Finset.biUnion_subset_biUnion_of_subset_left κ (htop σ hσ)⟩
  · rw [carriedSub_chainSubdivision]
    exact (isWeakPseudomanifold_chainSubdivision (hL.isWeakPseudomanifold τ hτ)).1
  · rw [carriedSub_chainSubdivision,
      pseudomanifoldBoundary_chainSubdivision (hL.isWeakPseudomanifold τ hτ)]
    simp only [carriedSub_chainSubdivision]
    constructor
    · rintro ⟨hne, hCB, hch⟩
      obtain ⟨σ, hσ, htop⟩ := exists_top_of_chain hch hne
      obtain ⟨b, hb, hσb⟩ := (hL.mem_boundary_iff τ hτ h2 σ).mp (hCB σ hσ)
      exact ⟨b, hb, hne, fun σ' hσ' => mem_of_mem_of_subset hσb (htop σ' hσ')
        (nonempty_of_mem (hCB σ' hσ')), hch⟩
    · rintro ⟨b, hb, hne, hCb, hch⟩
      exact ⟨hne, fun σ hσ => (hL.mem_boundary_iff τ hτ h2 σ).mpr ⟨b, hb, hCb σ hσ⟩, hch⟩
  · rw [carriedSub_chainSubdivision]
    have h0 := (hL.isWeakPseudomanifold {b} hb).isPure
    rw [Finset.card_singleton] at h0
    have heq : {σ | ({σ} : Finset (Finset ι)) ∈
        Pseudomanifold.chainSubdivision (carriedSub L κ {b})} =
        (fun x => ({x} : Finset ι)) '' {x | ({x} : Finset ι) ∈ carriedSub L κ {b}} := by
      ext σ
      simp only [singleton_mem_chainSubdivision, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hσ
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm (h0.card_le hσ)
          (Finset.card_pos.mpr (nonempty_of_mem hσ)))
        exact ⟨x, hσ, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [heq, Set.ncard_image_of_injective _ Finset.singleton_injective]
    exact hL.odd_vertices b hb

end Carried

/-! ### Theorem 4.8 -/

section Colorful

variable [DecidableEq ι] [DecidableEq β] [Nonempty ι]

/-- The color of the barycenter of a face `σ` of dimension `k`: `c k` of a vertex of `σ`. -/
noncomputable def baryColoring {d : ℕ} (c : Fin (d + 1) → ι → β) (σ : Finset ι) : β :=
  c ⟨min (σ.card - 1) d, Nat.lt_succ_of_le (min_le_right _ _)⟩ (Classical.epsilon (· ∈ σ))

/-- The color sets exhibited by rainbow faces with respect to `c 0, …, c d`: the sets
`{c 0 (v 0), …, c d (v d)}` of `d + 1` colors, for vertices `v j` of a common face of `K`. -/
def colorfulColorSets (K : PreAbstractSimplicialComplex ι) (d : ℕ) (c : Fin (d + 1) → ι → β) :
    Set (Finset β) :=
  {I | I.card = d + 1 ∧ ∃ σ ∈ K, ∃ v : Fin (d + 1) → ι, (∀ j, v j ∈ σ) ∧
    Finset.univ.image (fun j => c j (v j)) = I}

omit [DecidableEq ι] [Nonempty ι] in
theorem finite_colorfulColorSets {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (d : ℕ) (c : Fin (d + 1) → ι → β) : (colorfulColorSets K d c).Finite := by
  refine (hK.biUnion fun σ _ =>
    (Finset.univ.biUnion fun j => σ.image (c j)).powerset.finite_toSet).subset ?_
  rintro I ⟨-, σ, hσ, v, hv, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨σ, hσ, Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_)⟩
  intro b hb
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (hv j)⟩

/-- **Theorem 4.8 of arXiv:1701.04955.** Let `K` be a finite weak `(n + 1)`-pseudomanifold whose
boundary is a carried subdivision of an `n`-pseudomanifold `B` with connected links (`n ≥ 1`),
and let `c 0, …, c (n + 1)` be Sperner colorings. Then at least `(f - 2) / n` sets of `n + 2`
colors are exhibited by rainbow faces with respect to `c 0, …, c (n + 1)`, where `f` is the
number of facets of `B`. -/
theorem numFacets_le_colorful {n : ℕ} (hn : 1 ≤ n) {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite)
    {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β} {c : Fin (n + 2) → ι → β}
    (hB : IsClosedPseudomanifold B n)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : ∀ j, IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ (c j)) :
    numFacets B n ≤ n * (colorfulColorSets K (n + 1) c).ncard + 2 := by
  have hK'w := (isWeakPseudomanifold_chainSubdivision hK).1
  have hK'fin : (chainSubdivision K).faces.Finite := by
    refine (hKfin.toFinset.powerset.finite_toSet).subset fun C hC => ?_
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun σ hσ =>
      hKfin.mem_toFinset.mpr (hC.2.1 σ hσ))
  have hbd := pseudomanifoldBoundary_chainSubdivision hK
  have hL' : IsCarriedSubdivision ((chainSubdivision K).pseudomanifoldBoundary (n + 1)) B (baryCarrier κ) := by
    rw [hbd]
    exact hL.chainSubdivision
  have hc' : IsSpernerColoringWrt ((chainSubdivision K).pseudomanifoldBoundary (n + 1)) (baryCarrier κ)
      (baryColoring c) := by
    intro σ hσ
    rw [hbd, singleton_mem_chainSubdivision] at hσ
    have hw : Classical.epsilon (· ∈ σ) ∈ σ := Classical.epsilon_spec (nonempty_of_mem hσ)
    exact Finset.mem_biUnion.mpr ⟨_, hw, hc _ _ (singleton_mem_of_mem hσ hw)⟩
  have h1 := (numFacets_le_of_carriedSubdivision hn hK'w hK'fin hB hL' hc').1
  -- rainbow facets of the subdivision are complete flags
  have hsub : rainbowColorSets (chainSubdivision K) (n + 1) (baryColoring c) ⊆ colorfulColorSets K (n + 1) c := by
    rintro I ⟨C, ⟨hC, hCc, hCi⟩, rfl⟩
    obtain ⟨hne, hCK, hch⟩ := hC
    have hle : ∀ σ ∈ C, σ.card ≤ n + 2 := fun σ hσ => hK.isPure.card_le (hCK σ hσ)
    have hpos : ∀ σ ∈ C, 1 ≤ σ.card := fun σ hσ => Finset.card_pos.mpr (nonempty_of_mem (hCK σ hσ))
    have hS : C.image Finset.card = Finset.Icc 1 (n + 2) := Finset.eq_of_subset_of_card_le
      (fun t ht => by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_Icc.mpr ⟨hpos σ hσ, hle σ hσ⟩)
      (by rw [card_image_card_of_chain hch, hCc, Nat.card_Icc]; omega)
    have hflag : ∀ j : Fin (n + 2), ∃ σ ∈ C, σ.card = j.1 + 1 := fun j =>
      Finset.mem_image.mp (by rw [hS]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    choose σ hσC hσc using hflag
    obtain ⟨T, hT, htop⟩ := exists_top_of_chain hch hne
    have hcol : ∀ j, baryColoring c (σ j) = c j (Classical.epsilon (· ∈ σ j)) := by
      intro j
      unfold baryColoring
      congr
      rw [hσc j]
      simp only [Nat.add_sub_cancel]
      exact min_eq_left (by omega)
    refine ⟨hCi, T, hCK T hT, fun j => Classical.epsilon (· ∈ σ j), fun j =>
      htop _ (hσC j) (Classical.epsilon_spec (Finset.card_pos.mp (by rw [hσc j]; omega))), ?_⟩
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨σ j, hσC j, hcol j⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hτc := hpos τ hτ
      have hτle := hle τ hτ
      let j : Fin (n + 2) := ⟨τ.card - 1, by omega⟩
      have : σ j = τ := chain_eq_of_card_eq hch (hσC j) hτ (by rw [hσc j]; simp [j]; omega)
      exact ⟨j, by rw [← hcol j, this]⟩
  have h2 := Set.ncard_le_ncard hsub (finite_colorfulColorSets hKfin (n + 1) c)
  have := Nat.mul_le_mul_left n h2
  omega

end Colorful

end TopComb.Pseudomanifold
