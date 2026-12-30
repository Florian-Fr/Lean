module

public import TopComb.RelativeSqueezed.Capped

/-!
# Expanding the outer ideal with fixed inner ideal

Only the first bistellar move is required. The transferred facet stays in
the enlarged difference because the predecessor lies outside the inner ideal.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {L : Finset (Finset ℕ)} {K : PreAbstractSimplicialComplex ℕ}

namespace Cut

variable (h : Cut n k I L) (e : Extension n k I J X) (hs : Capped n k (I \ L) K)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (ho : X ∉ L)

include h

theorem tag : ∀ X ∈ I \ L, Tag n k X := fun _ hx => h.outer.tag _ (mem_sdiff.mp hx).1

include e hs hk hn

theorem absent : mark (n+1) (up X) ∉ K := by
  intro hm
  have hx := e.hi
  have hp : n+2 ∉ up (up (up X)) := fun hem => by have := hx.right _ hem; omega
  have ht : up (up (up X)) ∈ link K {n+2} := by
    rw [mem_link,union_comm,singleton_union]
    exact ⟨mem_of_subset hm (subset_insert _ _) (card_pos.mp (by simp [hx.card]; omega)),
      disjoint_singleton_right.mpr hp,hm⟩
  rw [← hs.boundary hk h.tag hn] at ht
  obtain ⟨_,Y,hy,he⟩ := mem_body.mp (pseudomanifoldBoundary_le _ _ ht)
  have hh := (mem_sdiff.mp hy).1
  have h₁ := matching hx.spaced.shift.shift he (by simp [e.lo.card,(h.outer.tag _ hh).card])
  exact e.maximal hh (below_shift.mp (below_shift.mp h₁.2))

include ho

theorem middle (hc : T.card = 2*k) (hp : n+2 ∉ T) (hu : up (up X) ⊆ T) :
    T ∈ K ↔ T = facet (up X) := by
  rw [hs.away T hc hp]
  constructor
  · rintro ⟨ht,hno⟩
    obtain ⟨Z,hz,rfl,hl,hh⟩ := middle_cover e.hi hk hn hc ht hu
    obtain ⟨Y,rfl⟩ := decr (below_pos hh (e.lo.card.trans hz.card.symm))
    have hy : Tag n k Y := by
      have ha := tag_down hz
      exact ⟨ha.card,ha.spaced,fun _ hi => Nat.lt_of_succ_lt_succ (hz.lt _ (mem_up.mpr hi))⟩
    by_cases he : Y = up X
    · rw [he]; rfl
    have hm := e.of_ne (e.next.down e.high hy (below_shift.mp hl)) he
    have hL : Y ∉ L := fun hy' => ho (h.inner.down hy' e.lo (below_shift.mp hh))
    exact (hno (mem_body.mpr ⟨card_pos.mp (by omega),Y,mem_sdiff.mpr ⟨hm,hL⟩,Subset.rfl⟩)).elim
  · rintro rfl
    refine ⟨in_circle hk hn e.hi,fun g => ?_⟩
    obtain ⟨Y,hy,he,_⟩ := (top_body h.tag hc).mp g
    exact e.fresh ((facet_inj e.hi (h.tag _ hy) he).symm ▸ (mem_sdiff.mp hy).1)

theorem expand : Capped n k (J \ L) (takeOut K (n+1) (up X)) := by
  have hg := e.lifted
  have hc := facet_size e.hi
  have hp : n+2 ∉ facet (up X) := fun hem => by have := ground e.hi hem; omega
  have hpos : (up (up X)).Nonempty := card_pos.mp (by simp [e.lo.card]; omega)
  have hkeep {T : Finset ℕ} (he : T ∈ K ∧ ¬ up (up X) ⊆ T) :
      T ∈ takeOut K (n+1) (up X) := (mem_bistellarMove hpos hg.mark_disj).mpr (.inl he)
  have hlow {T : Finset ℕ} (ht : T ∈ K) (hl : T.card < k) : T ∈ takeOut K (n+1) (up X) :=
    hkeep ⟨ht,fun hsub => by
      have := card_le_card hsub
      rw [card_up,hg.card] at this
      omega⟩
  refine ⟨?_,?_,?_,fun _ ht hT => hlow (hs.small _ ht hT) hT⟩
  · refine remove hs.sph hpos (hpos.image Nat.succ) (by simp only [card_up,e.lo.card]; omega)
      hg.spaced.shift.disj hg.no_right (h.absent e hs hk hn)
      ((h.middle e hs hk hn ho hc hp subset_union_left).mpr rfl) ?_ hg.no_mid
    intro U hu hsub hc' hp'
    exact (h.middle e hs hk hn ho (by omega) hp' hsub).mp hu
  · exact hkeep ⟨hs.apex,fun hsub => by
      obtain ⟨i,hi⟩ := hpos
      exact hg.no_mid ((mem_singleton.mp (hsub hi)) ▸ hi)⟩
  intro T hc' hp'
  have htop : T ∈ takeOut K (n+1) (up X) ↔ T ∈ K ∧ ¬ up (up X) ⊆ T := by
    refine ⟨fun h' => ?_,hkeep⟩
    rcases (mem_bistellarMove hpos hg.mark_disj).mp h' with hh | ⟨_,ht,hno⟩
    · exact hh
    rw [mark,union_insert] at ht
    have hh : T ⊆ facet (up X) := fun i hi => (mem_insert.mp (ht hi)).resolve_left
      (ne_of_mem_of_not_mem hi hp')
    have heq := eq_of_subset_of_card_le hh (hc.trans hc'.symm).le
    exact (hno (heq.symm ▸ (show up (up X) ⊆ facet (up X) from subset_union_left))).elim
  rw [htop,h.maximal e ho hk hc']
  constructor
  · rintro ⟨ht,hno⟩
    have hm := (hs.away _ hc' hp').mp ht
    exact ⟨hm.1,fun h' => h'.elim hm.2
      (fun he => hno (he.symm ▸ (show up (up X) ⊆ facet (up X) from subset_union_left)))⟩
  rintro ⟨ht,hno⟩
  have hmem := (hs.away _ hc' hp').mpr ⟨ht,fun hb => hno (.inl hb)⟩
  exact ⟨hmem,fun h' => hno (.inr ((h.middle e hs hk hn ho hc' hp' h').mp hmem))⟩

end Cut

end TopComb.RelativeSqueezed
