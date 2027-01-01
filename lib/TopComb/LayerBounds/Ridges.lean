module

public import TopComb.LayerBounds.Stars

/-! # Ridge counting along distance layers -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p k : ℕ} {f : Finset ι → ℕ}

theorem ridge_step (h : Pure S d W) (hf : Lipschitz S d f)
    (ha : A ∈ S) (hb : B ∈ S) (hr : d ≤ (A ∩ B).card + 1) :
    f B ≤ f A + 1 := by
  have hA := (h A ha).2
  have hB := (h B hb).2
  by_cases he : (A ∩ B).card + 1 = d
  · exact hf ⟨⟨ha, hA⟩, ⟨hb, hB⟩, he⟩
  have hs : A = B := (eq_of_subset_of_card_le inter_subset_left
    (show A.card ≤ (A ∩ B).card by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega))
  rw [hs]
  omega

theorem common_ridge (h : Pure S d W) (ha : A ∈ S) (hb : B ∈ S)
    (hta : T ⊆ A) (htb : T ⊆ B) (ht : T.card + k + 1 = d)
    (hu : U ∈ (A \ T).powersetCard k) (hv : U ∈ (B \ T).powersetCard k) :
    d ≤ (A ∩ B).card + 1 ∧ (A ≠ B → U ∪ T = A ∩ B) := by
  obtain ⟨hua, hcu⟩ := mem_powersetCard.mp hu
  have hub := (mem_powersetCard.mp hv).1
  have hs : U ∪ T ⊆ A ∩ B :=
    union_subset (subset_inter (hua.trans sdiff_subset) (hub.trans sdiff_subset))
      (subset_inter hta htb)
  have hc := card_union_of_disjoint (Disjoint.mono_left hua sdiff_disjoint)
  have := card_le_card hs
  refine ⟨by omega, fun hne => eq_of_subset_of_card_le hs ?_⟩
  have hl : (A ∩ B).card < d := by
    by_contra! hh
    exact hne ((eq_of_subset_of_card_le inter_subset_left
      ((h _ ha).2.trans_le hh)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right ((h _ hb).2.trans_le hh)))
  omega

theorem ridge_count_aux (h : Pure S d W) (hf : Lipschitz S d f)
    (hc : Linked S d T) (ht : T.card + k + 1 = d)
    (ha : A ∈ S) (hta : T ⊆ A) (hb : B ∈ S) (htb : T ⊆ B) {n : ℕ} (hn : f B = f A + n) :
    ∃ R : Finset (Finset ι), n * k + (k + 1) ≤ R.card ∧
      ∀ U ∈ R, U ∈ (B \ T).powersetCard k ∨
        ∃ D ∈ S, T ⊆ D ∧ f D < f B ∧ U ∈ (D \ T).powersetCard k := by
  have size (D) (hD : D ∈ S) (hT : T ⊆ D) : ((D \ T).powersetCard k).card = k + 1 := by
    rw [card_powersetCard, card_sdiff_of_subset hT, (h D hD).2,
      show d - T.card = k + 1 by omega, Nat.choose_succ_self_right]
  induction n generalizing B with
  | zero => exact ⟨_, (by rw [Nat.zero_mul, zero_add]; exact (size B hb htb).symm.le),
      fun _ hu => .inl hu⟩
  | succ n ih =>
    obtain ⟨C, ⟨hC, he⟩, htc⟩ := hc.intermediate hf ha hb hta htb
      (i := f A + n) (by omega) (by omega)
    obtain ⟨R, hr, hR⟩ := ih hC htc he
    let L := (B \ T).powersetCard k
    have key (U) (hu : U ∈ R ∩ L) : U ∪ T = B ∩ C := by
      obtain ⟨hur, hub⟩ := mem_inter.mp hu
      rcases hR U hur with huc | ⟨D, hD, htD, hd, hud⟩
      · exact (common_ridge h hb hC htb htc ht hub huc).2 (by rintro rfl; omega)
      · have := ridge_step h hf hD hb (common_ridge h hD hb htD htb ht hud hub).1
        omega
    have hi : (R ∩ L).card ≤ 1 := by
      apply card_le_one.mpr
      intro U hU V hV
      have hu := (mem_powersetCard.mp (mem_inter.mp hU).2).1
      have hv := (mem_powersetCard.mp (mem_inter.mp hV).2).1
      have hh := (key U hU).trans (key V hV).symm
      ext x
      have hx := Finset.ext_iff.mp hh x
      simp only [mem_union] at hx
      exact ⟨fun h' => (hx.mp (.inl h')).resolve_right (mem_sdiff.mp (hu h')).2,
        fun h' => (hx.mpr (.inl h')).resolve_right (mem_sdiff.mp (hv h')).2⟩
    refine ⟨R ∪ L, ?_, ?_⟩
    · have hl : L.card = k + 1 := size B hb htb
      have := card_union_add_card_inter R L
      rw [Nat.succ_mul]
      omega
    intro U hU
    rcases mem_union.mp hU with hu | hu
    · rcases hR U hu with hu | ⟨D, hD, htD, hd, hu⟩
      · exact .inr ⟨C, hC, htc, by omega, hu⟩
      · exact .inr ⟨D, hD, htD, by omega, hu⟩
    · exact .inl hu

/-- Lemma 3.2 including the common face of a link in each facet. -/
theorem ridge_count (h : Pure S d W) (hf : Lipschitz S d f)
    (hc : Linked S d T) (ht : T.card + k + 1 = d)
    (ha : A ∈ S) (hta : T ⊆ A) (hb : B ∈ S) (htb : T ⊆ B) (hle : f A ≤ f B) :
    (f B - f A) * k + (k + 1) ≤ (W.card - T.card).choose k := by
  obtain ⟨R, hr, hR⟩ := ridge_count_aux h hf hc ht ha hta hb htb
    (show f B = f A + (f B - f A) by omega)
  have hs : R ⊆ (W \ T).powersetCard k := by
    intro U hU
    rcases hR U hU with hu | ⟨D, hD, _, _, hu⟩
    · exact powersetCard_mono (sdiff_subset_sdiff (h B hb).1 (Subset.refl _)) hu
    · exact powersetCard_mono (sdiff_subset_sdiff (h D hD).1 (Subset.refl _)) hu
  have he := card_le_card hs
  rw [card_powersetCard, card_sdiff_of_subset (hta.trans (h A ha).1)] at he
  exact hr.trans he

end TopComb.LayerBounds
