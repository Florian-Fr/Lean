module

public import TopComb.HiltonMilner.Basic

/-! # Counting sets meeting one or two prescribed sets -/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- The family of `m`-subsets of `V` meeting `t`. -/
def cap (V : Finset ℕ) (m : ℕ) (t : Finset ℕ) : Family :=
  V.powersetCard m \ (V \ t).powersetCard m

theorem mem_cap : s ∈ cap V m t ↔ s ⊆ V ∧ s.card = m ∧ ¬Disjoint s t := by
  simp only [cap, mem_sdiff, mem_powersetCard]
  have h : s ⊆ V \ t ↔ s ⊆ V ∧ Disjoint s t := by
    simp only [subset_iff, mem_sdiff, disjoint_left]
    grind
  rw [h]
  tauto

theorem card_cap (h : t ⊆ V) (m : ℕ) :
    (cap V m t).card + (V.card - t.card).choose m = V.card.choose m := by
  have hs : (V \ t).powersetCard m ⊆ V.powersetCard m := fun s hs =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hs).1.trans sdiff_subset, (mem_powersetCard.mp hs).2⟩
  have he := card_sdiff_add_card_eq_card hs
  rw [card_powersetCard, card_powersetCard, card_sdiff_of_subset h] at he
  exact he

theorem cap_subset (h : Uniform V m A) (hc : Cross A B) (ht : t ∈ B) : A ⊆ cap V m t :=
  fun _ hs => mem_cap.mpr ⟨h.sub hs, h.size hs, hc _ hs _ ht⟩

theorem bound_one (h : Uniform V m A) (hb : Uniform V k B) (hc : Cross A B)
    (hn : B.Nonempty) : A.card + (V.card-k).choose m ≤ V.card.choose m := by
  obtain ⟨t,ht⟩ := hn
  have e := card_cap (hb.sub ht) m
  rw [hb.size ht] at e
  exact (Nat.add_le_add_right (card_le_card (cap_subset h hc ht)) _).trans_eq e

theorem bound_two (h : Uniform V (m+1) A) (hb : Uniform V k B) (hc : Cross A B)
    (hn : 2 ≤ B.card) :
    A.card + (V.card-k).choose (m+1) + (V.card-k-1).choose m ≤ V.card.choose (m+1) := by
  obtain ⟨s,hs,t,ht,hne⟩ := one_lt_card.mp hn
  have hn' : ¬s ⊆ t := fun he => hne (eq_of_subset_of_card_le he
    ((hb.size ht).trans_le (hb.size hs).symm.le))
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hn'
  have hv := hb.sub hs hi
  let R := ((V \ t).erase i).powersetCard m
  let D := R.image (insert i)
  have hR {u} (hu : u ∈ R) : i ∉ u ∧ insert i u ⊆ V \ t ∧ (insert i u).card = m + 1 := by
    obtain ⟨hu,hu'⟩ := mem_powersetCard.mp hu
    have hm : i ∉ u := fun e => notMem_erase _ _ (hu e)
    exact ⟨hm, insert_subset (mem_sdiff.mpr ⟨hv,hi'⟩) (hu.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hm, hu']⟩
  have he : D.card = (V.card-k-1).choose m := by
    unfold D
    rw [card_image_of_injOn]
    · unfold R
      rw [card_powersetCard, card_erase_of_mem (mem_sdiff.mpr ⟨hv,hi'⟩),
        card_sdiff_of_subset (hb.sub ht), hb.size ht]
    intro u hu v hv' he
    simpa only [erase_insert (hR hu).1, erase_insert (hR hv').1] using congrArg (·.erase i) he
  have hd : Disjoint A D := by
    apply disjoint_left.mpr
    intro u hu hu'
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu'
    exact hc _ hu _ ht (disjoint_left.mpr fun _ hh => (mem_sdiff.mp ((hR hv').2.1 hh)).2)
  have hsub : A ∪ D ⊆ cap V (m+1) s := by
    apply union_subset (cap_subset h hc hs)
    intro u hu
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hu
    exact mem_cap.mpr ⟨(hR hv').2.1.trans sdiff_subset, (hR hv').2.2,
      fun e => disjoint_left.mp e (mem_insert_self i v) hi⟩
  have he' := card_le_card hsub
  rw [card_union_of_disjoint hd, he] at he'
  have hh := card_cap (hb.sub hs) (m+1)
  rw [hb.size hs] at hh
  omega

theorem two_le_choose (hm : 0 < m) (hn : m < n) : 2 ≤ n.choose m := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.choose_succ_succ]
      have h := Nat.choose_pos (show m ≤ n by omega)
      have h' := Nat.choose_pos (show m.succ ≤ n by omega)
      omega

end TopComb.HiltonMilner
