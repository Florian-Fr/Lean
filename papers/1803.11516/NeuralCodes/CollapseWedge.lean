module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone

/-!
# Collapsibility of a union along a vertex

A wedge of two complexes is collapsible exactly when both summands are collapsible. The
distinguished vertex is a possible endpoint of each of the three collapses. Keeping this vertex
fixed permits the projection of a collapse to either summand.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

variable {ι : Type*} {M N K L : PreAbstractSimplicialComplex ι}

private theorem mem_union_complex {σ : Finset ι} :
    σ ∈ M ⊔ N ↔ σ ∈ M ∨ σ ∈ N := Iff.rfl

/-- Extend a collapse by a subcomplex whose intersection with the collapsing part is fixed. -/
theorem extend_collapse (h : CollapsesTo K L) (hN : K ⊓ N ≤ L) :
    CollapsesTo (K ⊔ N) (L ⊔ N) := by
  induction h using CollapsesTo.trans_induction_on with
  | refl => exact CollapsesTo.refl _
  | @single K L h =>
    obtain ⟨σ, τ, hp, -, hm⟩ := h.exists_pair
    have ha : σ ∉ N := fun hs => ((hm σ).mp (hN ⟨hp.lower_mem, hs⟩)).2.1 rfl
    have hb : τ ∉ N := fun ht => ha ((N.isRelLowerSet_faces ht).2
      hp.lower_ssubset_upper.subset (K.isRelLowerSet_faces hp.lower_mem).1)
    have hp' : IsFreePair (K ⊔ N) σ τ := by
      refine ⟨Or.inl hp.lower_mem, Or.inl hp.upper_mem, hp.lower_ssubset_upper, ?_⟩
      intro ω hω hσω
      rcases mem_union_complex.mp hω with hk | hn
      · exact hp.eq_lower_or_eq_upper hk hσω
      · exact (ha ((N.isRelLowerSet_faces hn).2 hσω
          (K.isRelLowerSet_faces hp.lower_mem).1)).elim
    refine CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair hp' ?_)
    refine SetLike.ext fun ω => ?_
    rw [mem_deletion, mem_deletion_of_isFreePair _ hp', mem_union_complex, mem_union_complex, hm]
    have hn : ω ∈ N → ω ≠ σ ∧ ω ≠ τ := fun hw =>
      ⟨fun e => ha (e ▸ hw), fun e => hb (e ▸ hw)⟩
    tauto
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ (hN.trans h₂.le)).trans (ih₂ ((inf_le_inf h₁.le le_rfl).trans hN))

private def CanEndAnywhere (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ v, {v} ∈ K → CollapsesTo K (point v)

private theorem pull_back_vertex (h : ElementaryCollapsesTo K L) (hL : CanEndAnywhere L) :
    CanEndAnywhere K := by
  classical
  intro v hv
  by_cases hvL : {v} ∈ L
  · exact CollapsesTo.head h (hL v hvL)
  obtain ⟨σ, τ, hp, -, hm⟩ := h.exists_pair
  have hs : σ = {v} := by
    have hsub : σ ⊆ {v} := by
      by_contra hn
      exact hvL ((hm _).mpr ((mem_deletion_of_isFreePair K hp).mp ⟨hv, hn⟩))
    exact (subset_singleton_iff.mp hsub).resolve_left
      (K.isRelLowerSet_faces hp.lower_mem).1.ne_empty
  subst σ
  -- The first move deletes the leaf v and the edge from v to w.
  obtain ⟨w, hw, hwv⟩ := exists_of_ssubset hp.lower_ssubset_upper
  have hver : v ∈ τ := singleton_subset_iff.mp hp.lower_ssubset_upper.subset
  have he : τ = {v, w} := by
    have hsub : ({v, w} : Finset ι) ⊆ τ := insert_subset hver (singleton_subset_iff.mpr hw)
    have hmem := (K.isRelLowerSet_faces hp.upper_mem).2 hsub (insert_nonempty _ _)
    have hor := hp.eq_lower_or_eq_upper hmem (singleton_subset_iff.mpr (mem_insert_self _ _))
    exact (hor.resolve_left (fun eq => hwv (eq ▸ (show w ∈ ({v, w} : Finset ι) by simp)))).symm
  have hwL : {w} ∈ L := by
    rw [hm, ← mem_deletion_of_isFreePair K hp]
    refine ⟨(K.isRelLowerSet_faces hp.upper_mem).2 (singleton_subset_iff.mpr hw)
      (singleton_nonempty _), ?_⟩
    simp [Ne.symm (show w ≠ v from fun heq => hwv (mem_singleton.mpr heq))]
  have hinter : L ⊓ simplex τ ≤ point w := by
    intro ρ hρ
    obtain ⟨hl, hρ'⟩ := mem_inf.mp hρ
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hρ'
    have hnot : v ∉ ρ := fun hvρ => hvL ((L.isRelLowerSet_faces hl).2
      (singleton_subset_iff.mpr hvρ) (singleton_nonempty v))
    rw [he, subset_insert_iff_of_notMem hnot] at hsub
    exact mem_point.mpr ((subset_singleton_iff.mp hsub).resolve_left hne.ne_empty)
  have heq : K = L ⊔ simplex τ := by
    refine le_antisymm ?_ (sup_le h.le (simplex_le_iff.mpr fun _ => hp.upper_mem))
    intro ρ hρ
    change ρ ∈ L ⊔ simplex τ
    rw [mem_union_complex, hm, ← mem_deletion_of_isFreePair K hp]
    by_cases hsub : {v} ⊆ ρ
    · right
      apply mem_simplex.mpr
      refine ⟨(K.isRelLowerSet_faces hρ).1, ?_⟩
      rcases hp.eq_lower_or_eq_upper hρ hsub with rfl | rfl
      · exact hp.lower_ssubset_upper.subset
      · exact Subset.rfl
    exact Or.inl ⟨hρ, hsub⟩
  have hcollapse := extend_collapse (hL w hwL) hinter
  rw [← heq, sup_eq_right.mpr (point_le_iff.mpr (singleton_mem_simplex.mpr hw))] at hcollapse
  exact hcollapse.trans (collapsesTo_point_simplex hver)

private theorem any_vertex (h : Collapsible K) : CanEndAnywhere K := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  suffices CanEndAnywhere (point v) → CanEndAnywhere K by
    apply this
    intro w hw
    rw [singleton_mem_point.mp hw]
  clear h
  generalize point v = P at hv ⊢
  induction hv using CollapsesTo.trans_induction_on with
  | refl => exact id
  | single h => exact pull_back_vertex h
  | trans _ _ ih₁ ih₂ => exact ih₁ ∘ ih₂

private theorem restrict_collapse (h : CollapsesTo K L) (hK : K ≤ M ⊔ N) (hL : M ⊓ N ≤ L) :
    CollapsesTo (M ⊓ K) (M ⊓ L) := by
  induction h using CollapsesTo.trans_induction_on with
  | refl => exact CollapsesTo.refl _
  | @single K L h =>
    obtain ⟨σ, τ, hp, -, hm⟩ := h.exists_pair
    by_cases hs : σ ∈ M
    · have ht : τ ∈ M := by
        rcases mem_union_complex.mp (hK hp.upper_mem) with hτ | hτ
        · exact hτ
        have hn := (N.isRelLowerSet_faces hτ).2 hp.lower_ssubset_upper.subset
          (K.isRelLowerSet_faces hp.lower_mem).1
        exact ((hm σ).mp (hL ⟨hs, hn⟩)).2.1 rfl |>.elim
      have hp' : IsFreePair (M ⊓ K) σ τ :=
        ⟨⟨hs, hp.lower_mem⟩, ⟨ht, hp.upper_mem⟩, hp.lower_ssubset_upper,
          fun _ hω => hp.eq_lower_or_eq_upper hω.2⟩
      refine CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair hp' ?_)
      refine SetLike.ext fun ω => ?_
      rw [mem_deletion, mem_deletion_of_isFreePair _ hp', mem_inf, mem_inf, hm]
      exact and_assoc.symm
    · have heq : M ⊓ K = M ⊓ L := by
        refine SetLike.ext fun ω => ?_
        rw [mem_inf, mem_inf, hm, ← mem_deletion_of_isFreePair K hp]
        exact ⟨fun hω => ⟨hω.1, hω.2, fun hsub => hs ((M.isRelLowerSet_faces hω.1).2
          hsub (K.isRelLowerSet_faces hp.lower_mem).1)⟩, fun hω => ⟨hω.1, hω.2.1⟩⟩
      rw [heq]
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hK (hL.trans h₂.le)).trans (ih₂ (h₁.le.trans hK) hL)

private theorem summand_collapsible {v : ι} (h : M ⊓ N = point v)
    (hc : Collapsible (M ⊔ N)) : Collapsible M := by
  have hm : point v ≤ M := h ▸ inf_le_left
  have hv := any_vertex hc v (point_le_iff.mp (hm.trans le_sup_left))
  have hr := restrict_collapse hv (M := M) (N := N) le_rfl h.le
  rw [inf_sup_self, inf_eq_right.mpr hm] at hr
  exact collapsible_iff.mpr ⟨v, hr⟩

/-- A union along a single vertex is collapsible exactly when both summands are collapsible. -/
theorem collapsible_sup_iff {M N : PreAbstractSimplicialComplex ℕ} (h : M ⊓ N = point 0) :
    Collapsible (M ⊔ N) ↔ M.Collapsible ∧ N.Collapsible := by
  constructor
  · intro hc
    exact ⟨summand_collapsible h hc,
      summand_collapsible ((inf_comm _ _).trans h) ((sup_comm M N) ▸ hc)⟩
  rintro ⟨hm, hn⟩
  have hmn : point 0 ≤ M := h ▸ inf_le_left
  have hnm : point 0 ≤ N := h ▸ inf_le_right
  have he := extend_collapse (any_vertex hm 0 (point_le_iff.mp hmn)) h.le
  rw [sup_eq_right.mpr hnm] at he
  exact Collapsible.of_collapsesTo he hn

end NeuralCodes
