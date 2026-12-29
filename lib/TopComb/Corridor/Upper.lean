module

public import TopComb.Corridor.Longest

/-! # Counting ridges along a shortest path, arXiv:1603.06238, Theorem 1.1 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

/-- The upper bound for the order of growth in Theorem 1.2. -/
theorem upper (hd : 2 ≤ d) (K : Set (Finset V)) (hs : Pure K d) (hc : (dual K).Connected) :
    (dual K).diam * (d-1) ≤ (Fintype.card V).choose (d-1) := by
  classical
  obtain ⟨F,h⟩ := extract hc hs.1
  obtain ⟨a,b,g⟩ := h.gates hd
  let L := (dual K).diam
  let Q (i) := (F i).erase (b i)
  let S (i) := (Q i).image (F i).erase
  have hcard (i) (hi : i < L) : #(S i) = d-1 := by
    rw [show S i = (Q i).image (F i).erase from rfl,
      card_image_of_injOn ((F i).erase_injOn.mono (coe_subset.mpr (erase_subset _ _)))]
    exact (card_erase_of_mem (g.last i hi.le)).trans (by rw [h.size _ hi.le])
  have hm (i) (hi : i < L) (R) (hr : R ∈ S i) : R ⊆ F i ∧ #R + 1 = d ∧ R ≠ Q i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    exact ⟨erase_subset .., (card_erase_add_one hv).trans (h.size i hi.le), fun he =>
      hne ((F i).erase_injOn hv (g.last i hi.le) he)⟩
  have disj (i j) (hij : i < j) (hj : j < L) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro R hi hj'
    obtain ⟨hs,hc,he⟩ := hm i (hij.trans hj) R hi
    exact he (g.shared h hij hj.le hs (hm j hj R hj').1 hc).2
  have hle : (range L).biUnion S ⊆ (univ : Finset V).powersetCard (d-1) := by
    intro R hr
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hr
    have := (hm _ (mem_range.mp hi) _ hi').2.1
    exact mem_powersetCard.mpr ⟨subset_univ _,by omega⟩
  have hp : Set.PairwiseDisjoint (range L : Finset ℕ) S := by
    intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact disj i j hlt (mem_range.mp hj)
    · exact (disj j i hlt (mem_range.mp hi)).symm
  have hb := card_le_card hle
  rw [card_biUnion hp, sum_congr rfl (fun i hi => hcard i (mem_range.mp hi)),
    sum_const, smul_eq_mul, card_range, card_powersetCard, card_univ] at hb
  exact hb

end TopComb.Corridor
