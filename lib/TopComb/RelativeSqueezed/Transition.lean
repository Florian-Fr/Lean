module

public import TopComb.RelativeSqueezed.Witness

/-!
# Adjoining one noninitial configuration to an ideal
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- Extension by a single admissible translate `up X`. -/
structure Extension (n k : ℕ) (I J : Finset (Finset ℕ)) (X : Finset ℕ) : Prop where
  old : Lower n k I
  next : Lower n k J
  fresh : up X ∉ I
  step : J = insert (up X) I

namespace Extension

variable (h : Extension n k I J X)
include h

theorem high : up X ∈ J := by rw [h.step]; exact mem_insert_self _ _

theorem hi : Tag n k (up X) := h.next.tag _ h.high

theorem lo : Tag n k X := tag_down h.hi

theorem maximal (hy : Y ∈ I) : ¬ Below (up X) Y :=
  fun he => h.fresh (h.old.down hy h.hi he)

theorem of_ne (hy : Y ∈ J) (hne : Y ≠ up X) : Y ∈ I := by
  rw [h.step] at hy
  exact (mem_insert.mp hy).resolve_left hne

theorem orig (hk : 1 ≤ k) : X ∈ layer I := by
  refine mem_layer.mpr ⟨h.of_ne (h.next.weaker h.high) ?_,h.fresh⟩
  intro he
  have := congrArg weight he
  rw [weight_up,h.lo.card] at this
  omega

theorem later (hk : 1 ≤ k) : up X ∈ layer J := by
  refine mem_layer.mpr ⟨h.high,fun hm => ?_⟩
  have ne : up (up X) ≠ up X := by
    intro he
    have := congrArg weight he
    rw [weight_up,h.hi.card] at this
    omega
  exact h.maximal (h.of_ne hm ne) (below_up _)

theorem wide (hw : Wide n k J) : Wide n k I :=
  fun _ hy hz => h.of_ne (hw _ hy hz) (fun he => zero_notMem_up (he ▸ hz))

theorem update (hk : 1 ≤ k) (hc : T.card = 2*k) :
    T ∈ relative J ↔ (T ∈ relative I ∧ T ≠ facet X) ∨ T = facet (up X) := by
  constructor
  · intro ht
    obtain ⟨Y,hy,rfl⟩ := (top_relative h.next hk hc).mp ht
    obtain ⟨hy,hn⟩ := mem_layer.mp hy
    by_cases he : Y = up X
    · exact .inr (congrArg facet he)
    have hh := h.of_ne hy he
    rw [h.step] at hn
    exact .inl ⟨(facet_mem h.old hk (h.old.tag _ hh)).mpr (mem_layer.mpr
      ⟨hh,fun g => hn (mem_insert_of_mem g)⟩),fun g =>
      hn (mem_insert.mpr (.inl (congrArg up (facet_inj (h.old.tag _ hh) h.lo g))))⟩
  · rintro (⟨ht,he⟩|rfl)
    · obtain ⟨Y,hy,rfl⟩ := (top_relative h.old hk hc).mp ht
      obtain ⟨hy,hn⟩ := mem_layer.mp hy
      refine (facet_mem h.next hk (h.old.tag _ hy)).mpr (mem_layer.mpr ?_)
      rw [h.step]
      exact ⟨mem_insert_of_mem hy,fun hm =>
        (mem_insert.mp hm).elim (fun e => he (congrArg facet
          (image_injective Nat.succ_injective e))) hn⟩
    exact (facet_mem h.next hk h.hi).mpr (h.later hk)

theorem left (hk : 1 ≤ k) (ht : up X ⊆ T) (hc : T.card = 2*k) :
    T ∈ relative I ↔ T = facet X := by
  refine ⟨fun hm => ?_,fun he => he.symm ▸ (facet_mem h.old hk h.lo).mpr (h.orig hk)⟩
  obtain ⟨Y,hy,rfl⟩ := (top_relative h.old hk hc).mp hm
  obtain ⟨hm,hn⟩ := mem_layer.mp hy
  have hY := h.old.tag _ hm
  have hl := (matching h.lo.spaced.shift ht (by rw [card_up,card_up,h.lo.card,hY.card])).1
  suffices hY' : Tag n k (up Y) by
    have hh := h.next.down h.high hY' hl
    have he : up Y = up X := Classical.byContradiction fun hne => hn (h.of_ne hh hne)
    exact congrArg facet (image_injective Nat.succ_injective he)
  refine ⟨by rw [card_up,hY.card],hY.spaced.shift,?_⟩
  intro i hi
  have hpos : 0 < (tail (up Y) i).card := card_pos.mpr ⟨i,mem_tail.mpr ⟨hi,le_rfl⟩⟩
  obtain ⟨j,hj⟩ := card_pos.mp (hpos.trans_le (hl i))
  obtain ⟨hj,hij⟩ := mem_tail.mp hj
  exact lt_of_le_of_lt (Nat.succ_le_succ hij) (h.hi.lt _ hj)

end Extension

end TopComb.RelativeSqueezed
