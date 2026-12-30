module

public import TopComb.BierIndependence.Sharp

/-!
# Independence number in terms of the two factors

Proposition 5.3 and Corollary 5.6 of arXiv:2608.05568.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.Bier
open scoped Classical

namespace TopComb.BierIndependence

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Set (Finset V)}

/-- Contribution of matched pairs to the independence number. -/
def pairTerm (K : Set (Finset V)) : ℕ :=
  if ∃ x ∈ active K, x ∈ active (alexanderDual K) then 2 else 0

/-- Proposition 5.3, including complexes with missing vertices. -/
theorem formula (h0 : ∅ ∈ K) (h1 : univ ∉ K) :
    (graph (bierComplex K)).indepNum =
      max (max (graph K).indepNum (graph (alexanderDual K)).indepNum) (pairTerm K) := by
  have h := free_bier h0 h1
  apply le_antisymm
  · obtain ⟨s, hs, he⟩ := exists_largest (bierComplex K)
    rw [← he, ← s.toLeft_disjSum_toRight, card_disjSum]
    obtain ⟨hl,hr,hm⟩ := (h s.toLeft s.toRight).mp (by rwa [toLeft_disjSum_toRight])
    rcases s.toLeft.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · rw [he, card_empty, zero_add]
      exact le_max_of_le_left (le_max_of_le_right hr.card_le)
    rcases s.toRight.eq_empty_or_nonempty with he | ⟨y,hy⟩
    · rw [he, card_empty, add_zero]
      exact le_max_of_le_left (le_max_of_le_left hl.card_le)
    have ha : #s.toLeft ≤ 1 := card_le_one.mpr fun a ha b hb =>
      (hm a ha y hy).trans (hm b hb y hy).symm
    have hb : #s.toRight ≤ 1 := card_le_one.mpr fun a ha b hb =>
      (hm x hx a ha).symm.trans (hm x hx b hb)
    apply le_max_of_le_right
    have he : x = y := hm x hx y hy
    rw [pairTerm, ite_eq_left ⟨x, hl.1 hx, he.symm ▸ hr.1 hy⟩]
    omega
  · refine max_le (max_le ?_ ?_) ?_
    · obtain ⟨s,hs,he⟩ := exists_largest K
      have hi := (h s ∅).mpr ⟨hs, free_empty _, by simp⟩
      simpa [he] using hi.card_le
    · obtain ⟨t,ht,he⟩ := exists_largest (alexanderDual K)
      have hi := (h ∅ t).mpr ⟨free_empty _, ht, by simp⟩
      simpa [he] using hi.card_le
    · unfold pairTerm
      split
      · next hx =>
          obtain ⟨x,hl,hr⟩ := hx
          have hi := (h {x} {x}).mpr ⟨free_single hl, free_single hr, by simp⟩
          simpa using hi.card_le
      · exact Nat.zero_le _

/-- Corollary 5.6, upper bound when all labels occur. -/
theorem full_bound (hK : IsLowerSet K) (h0 : ∅ ∈ K) (h1 : univ ∉ K)
    (he : active (bierComplex K) = univ) :
    (graph (bierComplex K)).indepNum ≤ Fintype.card V := by
  have hm : 3 ≤ Fintype.card V := by
    have hall (x : V) : x ∈ active K ∧ x ∈ active (alexanderDual K) := by
      have hp : Sum.inl x ∈ active (bierComplex K) := by simp [he]
      have hn : Sum.inr x ∈ active (bierComplex K) := by simp [he]
      rw [active_bier h0 h1, inl_mem_disjSum] at hp
      rw [active_bier h0 h1, inr_mem_disjSum] at hn
      exact ⟨hp,hn⟩
    have hn : (univ : Finset V).Nonempty :=
      nonempty_iff_ne_empty.mpr fun h => h1 (h.symm ▸ h0)
    obtain ⟨x,_⟩ := hn
    have hnx := mem_alexanderDual.mp (mem_active.mp (hall x).2)
    by_contra! hh
    have hc : #({x} : Finset V)ᶜ ≤ 1 := by rw [card_compl, card_singleton]; omega
    apply hnx
    rcases (({x} : Finset V)ᶜ).eq_empty_or_nonempty with he | ⟨y,hy⟩
    · rwa [he]
    · apply hK _ (mem_active.mp (hall y).1)
      intro z hz
      exact mem_singleton.mpr (card_le_one.mp hc _ hz _ hy)
  have hn : #(active (bierComplex K)) = Fintype.card V + Fintype.card V := by
    rw [he, card_univ, Fintype.card_sum]
  have hu := upper hK h0 h1 (by omega)
  omega

/-- Corollary 5.6, attainment with every label present. -/
theorem full_sharp (hm : 3 ≤ Fintype.card V) :
    active (bierComplex (points (univ : Finset V))) = univ ∧
      (graph (bierComplex (points (univ : Finset V)))).indepNum = Fintype.card V := by
  have h0 : ∅ ∈ points (univ : Finset V) := ⟨empty_subset _, by simp⟩
  have h1 : univ ∉ points (univ : Finset V) := by
    intro h
    have he := h.2
    rw [card_univ] at he
    omega
  have he : active (bierComplex (points (univ : Finset V))) = univ := by
    rw [active_bier h0 h1, points_active, points_dual_active _ hm]
    ext x
    cases x <;> simp
  refine ⟨he, le_antisymm (full_bound (points_lower _) h0 h1 he) ?_⟩
  have hx := points_lower_bound (univ : Finset V) hm
  rw [card_univ] at hx
  exact le_trans (le_max_left _ _) hx

end TopComb.BierIndependence
