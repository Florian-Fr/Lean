module

public import TopComb.RelativeSqueezed.Sweep

/-!
# The distinguished maximal element of the first slice
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

theorem first_slot (hx : Tag n k X) (hl : 0 ∈ X) (hy : Tag n k Y)
    (h : Below Y X) : 0 ∈ Y := by
  by_contra hh
  obtain ⟨U,rfl⟩ := decr hh
  have hc := (tag_down hy).card.trans hx.card.symm
  exact below_pos h hc hl

/-- Lemma 3.14 uses the antichain element with end blocks `[1,2]`
and `[n-2k+3,n]`. -/
def Cap (n k : ℕ) (X : Finset ℕ) :=
  facet X = Icc 1 2 ∪ Icc (n - 2*k + 3) n

theorem Cap.zero (hx : Cap n k X) : 0 ∈ X := by
  have h : 1 ∈ facet X := hx.symm ▸ (show 1 ∈ Icc 1 2 ∪ Icc (n-2*k+3) n from
    mem_union.mpr (.inl (by decide)))
  simpa [facet,tile] using h

theorem cap_above (hc : Cap n k X) (hx : Tag n k X) (hy : Tag n k Y)
    (hn : 2*k ≤ n) (h₀ : 0 ∈ Y) : Below Y X := by
  intro a
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [tail,hx.card,hy.card]
  have hs : Spaced (tail Y a) := fun i h h' => hy.spaced _ (mem_tail.mp h).1 (mem_tail.mp h').1
  have ht : Spaced (tail X a) := fun i h h' => hx.spaced _ (mem_tail.mp h).1 (mem_tail.mp h').1
  have hlt : (tail Y a).card < k := by
    rw [← hy.card]
    exact card_lt_card ⟨filter_subset _ _,fun h => ha.not_ge (mem_tail.mp (h h₀)).2⟩
  by_cases hl : a ≤ n
  · have hsub : tile (tail Y a) ⊆ Ico a n := by
      intro i h
      rcases mem_union.mp h with h|h
      · obtain ⟨h,hl⟩ := mem_tail.mp h
        exact mem_Ico.mpr ⟨hl,by have := hy.lt _ h; omega⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hj,ha⟩ := mem_tail.mp hj
      exact mem_Ico.mpr ⟨by omega,hy.lt _ hj⟩
    have hcount := card_le_card hsub
    rw [hs.card_tile,Nat.card_Ico] at hcount
    let b := (tail Y a).card
    have hcover : Icc (n - 2*b + 2) n ⊆ facet (tail X a) := by
      intro i hi
      obtain ⟨ha',hb⟩ := mem_Icc.mp hi
      have hm : i ∈ facet X := by
        rw [show facet X = _ from hc]
        exact mem_union.mpr (.inr (mem_Icc.mpr ⟨by unfold b at *; omega,hb⟩))
      rcases mem_union.mp hm with h|h
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_union.mpr (.inl (mem_up.mpr (mem_tail.mpr ⟨hj,by unfold b at *; omega⟩)))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
      exact mem_union.mpr (.inr (mem_up.mpr (mem_up.mpr
        (mem_tail.mpr ⟨ht,by unfold b at *; omega⟩))))
    have hnum := card_le_card hcover
    rw [Nat.card_Icc,facet,ht.shift.card_tile,card_up] at hnum
    unfold b at hnum
    omega
  have hnil : tail Y a = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
    obtain ⟨hi,ha'⟩ := mem_tail.mp hi
    have := hy.lt _ hi
    omega
  simp [hnil]

end TopComb.RelativeSqueezed
