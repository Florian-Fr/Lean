module

public import NeuralCodes.OrderSpec

/-!
# Collapsibility by ordered face pairs

For the certificate direction of Lemma 5.17 a list of pairs ends with the last vertex,
written twice. Each preceding row consists of two incident faces. The order condition
prevents the lower face from having any further surviving coface. Thus pairwise checks
suffice to validate a collapse without building the intermediate complexes.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace NeuralCodes.OrderCert

variable {ι : Type} {F : Finset (Finset ι)} {L : List (Entry ι)} {p : Entry ι}

variable [DecidableEq ι]

private theorem cons_strict (hne : p.1 ≠ p.2) :
    Valid F (p :: L) ↔ p.1 ∈ F ∧ p.2 ∈ F ∧ IsFreeIn F p.1 p.2 ∧
      Valid (F.filter fun ω => ¬ p.1 ⊆ ω) L := by
  simp only [Valid, List.forall_mem_cons, List.pairwise_cons]
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, hne, false_or]
  constructor
  · rintro ⟨⟨⟨hok, hl, hu⟩, hrows⟩, hcover, hend, hb, hpw⟩
    have hs : p.1 ⊂ p.2 := hok.resolve_right (fun h => hne h.1)
    refine ⟨hl, hu, ⟨hs, ?_⟩, ?_, ?_, hend, hpw⟩
    · intro σ hσ hsub
      rcases hcover σ hσ with h | ⟨q, hq, rfl | rfl⟩
      · exact h
      · exact False.elim ((hb q hq).2.1 hsub)
      · exact False.elim ((hb q hq).2.2 hsub)
    · intro q hq
      obtain ⟨ho, h₁, h₂⟩ := hrows q hq
      exact ⟨ho, mem_filter.mpr ⟨h₁, (hb q hq).2.1⟩, mem_filter.mpr ⟨h₂, (hb q hq).2.2⟩⟩
    · intro σ hσ
      obtain ⟨hm, hn⟩ := mem_filter.mp hσ
      exact (hcover σ hm).resolve_left (by
        rintro (rfl | rfl)
        · exact hn Subset.rfl
        · exact hn hs.subset)
  · rintro ⟨hl, hu, ⟨hs, hfree⟩, hrows, hcover, hend, hpw⟩
    refine ⟨⟨⟨Or.inl hs, hl, hu⟩, ?_⟩, ?_, hend, ?_, hpw⟩
    · intro q hq
      obtain ⟨ho, h₁, h₂⟩ := hrows q hq
      exact ⟨ho, (mem_filter.mp h₁).1, (mem_filter.mp h₂).1⟩
    · intro σ hσ
      by_cases hsub : p.1 ⊆ σ
      · exact Or.inl (hfree σ hσ hsub)
      exact Or.inr (hcover σ (mem_filter.mpr ⟨hσ, hsub⟩))
    · intro q hq
      obtain ⟨-, h₁, h₂⟩ := hrows q hq
      exact ⟨hne, (mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩

omit [DecidableEq ι] in
private theorem cons_eq (hv : Valid F (p :: L)) (he : p.1 = p.2) :
    L = [] ∧ IsPointFaces F := by
  have ht : L = [] := by
    by_contra hn
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil L hn
    exact (List.pairwise_cons.mp hv.2.2.2).1 q hq |>.1 he
  subst L
  obtain ⟨hok, hl, -⟩ := hv.1 p List.mem_cons_self
  have hcard := (hok.resolve_left (fun h => h.ne he)).2
  refine ⟨rfl, p.1, hl, Subset.antisymm ?_ (singleton_subset_iff.mpr hl), hcard⟩
  intro σ hσ
  obtain ⟨q, hq, hs⟩ := hv.2.1 σ hσ
  rw [List.mem_singleton] at hq
  subst q
  simpa [he] using hs

omit [DecidableEq ι] in
/-- Each strict row accounts for two faces and the final row for one. -/
theorem Valid.length_eq (h : Valid F L) : 2 * L.length = F.card + 1 := by
  classical
  induction L generalizing F with
  | nil => obtain ⟨_, hm, -⟩ := h.2.2.1; contradiction
  | cons p L ih =>
    by_cases he : p.1 = p.2
    · obtain ⟨rfl, _, -, rfl, -⟩ := cons_eq h he
      simp
    obtain ⟨hl, hu, ⟨hs, hf⟩, ht⟩ := (cons_strict he).mp h
    have hpair : F.filter (fun ω => p.1 ⊆ ω) = {p.1, p.2} := by
      ext ω
      rw [mem_filter, mem_insert, mem_singleton]
      refine ⟨fun h => hf _ h.1 h.2, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨hl, Subset.rfl⟩
      · exact ⟨hu, hs.subset⟩
    have hcount := card_filter_add_card_filter_not (s := F) (fun ω => p.1 ⊆ ω)
    rw [hpair, card_pair he] at hcount
    have hlen := ih ht
    rw [List.length_cons]
    omega

omit [DecidableEq ι] in
/-- The certificate has at most as many rows as the input has distinct faces. -/
theorem Valid.length_le (h : Valid F L) : L.length ≤ F.card := by
  have := h.length_eq
  omega

variable {K : PreAbstractSimplicialComplex ι}

private theorem sound (hF : ∀ σ, σ ∈ K ↔ σ ∈ F) (hv : Valid F L) : Collapsible K := by
  induction L generalizing K F with
  | nil => obtain ⟨_, h, -⟩ := hv.2.2.1; contradiction
  | cons p L ih =>
    by_cases he : p.1 = p.2
    · have hpt := (cons_eq hv he).2
      obtain ⟨v, rfl⟩ := (isPointFaces_iff hF).mp hpt
      exact Collapsible.point v
    · obtain ⟨hl, hu, hfree, hv'⟩ := (cons_strict he).mp hv
      have hp := (isFreePair_iff_isFreeIn hF).mpr ⟨hl, hu, hfree⟩
      exact Collapsible.of_elementaryCollapsesTo
        (ElementaryCollapsesTo.of_isFreePair hp rfl)
        (ih (mem_deletion_iff_mem_filter hF p.1) hv')

private theorem complete {K : PreAbstractSimplicialComplex ι} {F : Finset (Finset ι)}
    (hF : ∀ σ, σ ∈ K ↔ σ ∈ F) (hc : Collapsible K) :
    ∃ L, Valid F L := by
  obtain ⟨v, hv⟩ := PreAbstractSimplicialComplex.collapsible_iff.mp hc
  rcases hv.eq_or_exists_head with rfl | ⟨P, hKP, hPv⟩
  · obtain ⟨σ, -, rfl, hσ⟩ := (isPointFaces_iff hF).mpr ⟨v, rfl⟩
    exact ⟨[(σ, σ)], by simp [Valid, OK, hσ]⟩
  · obtain ⟨σ, τ, hp, -, hm⟩ := hKP.exists_pair
    have hnext : ∀ ω, ω ∈ P ↔ ω ∈ F.filter fun ω => ¬ σ ⊆ ω := by
      intro ω
      rw [hm, ← mem_deletion_of_isFreePair K hp, mem_filter, hF]
    obtain ⟨L, hL⟩ := complete hnext (collapsible_iff.mpr ⟨v, hPv⟩)
    obtain ⟨hl, hu, hfree⟩ := (isFreePair_iff_isFreeIn hF).mp hp
    exact ⟨(σ, τ) :: L, (cons_strict hp.lower_ssubset_upper.ne).mpr ⟨hl, hu, hfree, hL⟩⟩
termination_by F.card
decreasing_by
  exact card_lt_card (filter_ssubset.mpr ⟨σ, (hF _).mp hp.lower_mem, fun h => h Subset.rfl⟩)

/-- **Lemma 5.17, ordered certificates.** A complex is collapsible if and only if its
nonempty faces admit a valid list of pairs. -/
theorem collapsible_iff (hF : ∀ σ, σ ∈ K ↔ σ ∈ F) : Collapsible K ↔ ∃ L, Valid F L :=
  ⟨complete hF, fun ⟨_, hv⟩ => sound hF hv⟩

end NeuralCodes.OrderCert
