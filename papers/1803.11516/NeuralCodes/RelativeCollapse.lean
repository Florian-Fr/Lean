module

public import NeuralCodes.ValidLists

/-!
# Relative collapses of complexes given by generators

The search starts with all nonempty faces of the source, enumerates deletions of
free pairs, and compares the surviving faces with the target. Every nontrivial step
decreases the number of distinct faces. The length of the initial face list therefore
bounds the number of rounds, even with repeated faces and vertex labels.
-/

@[expose] public section

namespace NeuralCodes.Cells

open PreAbstractSimplicialComplex Primrec

private def cut (F : Rows) (s : List ℕ) : Rows :=
  F.filter fun w => ¬ s.toFinset ⊆ w.toFinset

private theorem cut_eq (F : Rows) (s : List ℕ) :
    wordSet (cut F s) = (wordSet F).filter fun ω => ¬ s.toFinset ⊆ ω := by
  ext ω
  simp [wordSet, cut]
  aesop

private def children (F : Rows) : List Rows :=
  (F.filter fun s => ∃ t ∈ F, IsFreeIn (wordSet F) s.toFinset t.toFinset).map (cut F)

private def expand (A : List Rows) : List Rows := A ++ A.flatMap children

private theorem expand_prim : Primrec expand := by
  have hc : Primrec₂ cut := primrec_subset.swap.not.listFilter
  have h : Primrec children := list_map (primrec_free.listFilter.comp .id .id) hc
  exact list_append.comp .id (list_flatMap .id (h.comp₂ .right))

private theorem same_prim : PrimrecRel fun F G : Rows => wordSet F = wordSet G := by
  have hm : PrimrecRel fun (s : List ℕ) (G : Rows) => s.toFinset ∈ wordSet G :=
    primrec_same.exists_mem_list.swap.of_eq fun _ _ => by simp [wordSet]
  have hs : PrimrecRel fun F G : Rows => wordSet F ⊆ wordSet G :=
    hm.forall_mem_list.of_eq fun _ _ => by simp [wordSet, Finset.subset_iff]
  exact (PrimrecPred.and hs hs.swap).primrecRel.of_eq fun _ _ =>
    ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

private def Presents (F : Rows) (K : PreAbstractSimplicialComplex ℕ) :=
  ∀ σ, σ ∈ K ↔ σ ∈ wordSet F

private theorem codeFaces_presents (C : Rows) : Presents (codeFaces C) (listComplex C) := by
  intro σ
  unfold listComplex wordSet
  rw [mem_codeFaces_iff, List.mem_toFinset, List.mem_map]

variable {K L : PreAbstractSimplicialComplex ℕ} {F : Rows}

private theorem sound (hF : Presents F K) (k : ℕ) {G : Rows} (hG : G ∈ expand^[k] [F]) :
    ∃ P, Presents G P ∧ CollapsesTo K P := by
  induction k generalizing G with
  | zero =>
    obtain rfl := List.mem_singleton.mp hG
    exact ⟨K, hF, CollapsesTo.refl K⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', expand, List.mem_append, List.mem_flatMap] at hG
    rcases hG with hG | ⟨A, hA, hG⟩
    · exact ih hG
    obtain ⟨P, hP, hKP⟩ := ih hA
    simp only [children, List.mem_map, List.mem_filter, decide_eq_true_eq] at hG
    obtain ⟨s, ⟨hs, t, ht, hf⟩, rfl⟩ := hG
    have hfree : IsFreePair P s.toFinset t.toFinset :=
      (isFreePair_iff_isFreeIn hP).mpr
        ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hs),
          List.mem_toFinset.mpr (List.mem_map_of_mem ht), hf⟩
    refine ⟨deletion P s.toFinset, ?_,
      hKP.trans (.single (.of_isFreePair hfree rfl))⟩
    intro ω
    rw [cut_eq, mem_deletion_iff_mem_filter hP]

private theorem complete (k : ℕ) (hF : Presents F K) (hc : (wordSet F).card ≤ k)
    (h : CollapsesTo K L) {A : List Rows} (ha : F ∈ A) :
    ∃ G ∈ expand^[k] A, Presents G L := by
  induction k generalizing F K A with
  | zero =>
    rcases h.eq_or_exists_head with rfl | ⟨P, hp, -⟩
    · exact ⟨F, ha, hF⟩
    obtain ⟨σ, τ, hf, -⟩ := hp.exists_pair
    exact (not_lt_of_ge hc (Finset.card_pos.mpr ⟨σ, (hF _).mp hf.lower_mem⟩)).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases h.eq_or_exists_head with rfl | ⟨P, hp, hPL⟩
    · refine ⟨F, ?_, hF⟩
      have hm : ∀ n, F ∈ expand^[n] A := by
        intro n
        induction n with
        | zero => exact ha
        | succ n hn =>
          rw [Function.iterate_succ_apply']
          exact List.mem_append_left _ hn
      exact hm (k + 1)
    obtain ⟨σ, τ, hf, -, hmem⟩ := hp.exists_pair
    obtain ⟨hσ, hτ, hfree⟩ := (isFreePair_iff_isFreeIn hF).mp hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσ)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
    apply ih (F := cut F s) _ _ hPL
    · apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨F, ha, ?_⟩
      exact List.mem_map.mpr ⟨s, List.mem_filter.mpr
        ⟨hs, decide_eq_true ⟨t, ht, hfree⟩⟩, rfl⟩
    · intro ω
      rw [cut_eq, hmem, ← mem_deletion_of_isFreePair K hf, Finset.mem_filter, hF]
    · rw [cut_eq]
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨_, hσ, fun h => h Finset.Subset.rfl⟩)) hc)

/-- Testing whether one finite complex collapses onto another is primitive recursive
on lists of generating faces. -/
theorem collapse_prim : PrimrecRel fun y x : Rows =>
    CollapsesTo (listComplex y) (listComplex x) := by
  have hr : Primrec fun F : Rows => expand^[F.length] [F] :=
    nat_iterate list_length (list_cons.comp .id (const [])) (expand_prim.comp₂ .right)
  refine (same_prim.exists_mem_list.comp (hr.comp (primrec_codeFaces.comp fst))
    (primrec_codeFaces.comp snd)).primrecRel.of_eq fun y x => ?_
  constructor
  · rintro ⟨G, hG, he⟩
    obtain ⟨P, hP, hp⟩ := sound (codeFaces_presents y) _ hG
    have e : P = listComplex x := SetLike.ext fun σ => by
      rw [hP, codeFaces_presents x, he]
    exact e ▸ hp
  · intro h
    have hc : (wordSet (codeFaces y)).card ≤ (codeFaces y).length :=
      (List.toFinset_card_le _).trans (by simp)
    obtain ⟨G, hG, hg⟩ := complete _ (codeFaces_presents y) hc h (List.mem_singleton_self _)
    refine ⟨G, hG, ?_⟩
    exact Finset.ext fun σ => (hg σ).symm.trans (codeFaces_presents x σ)

end NeuralCodes.Cells
