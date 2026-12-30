module

public import TopComb.RelativeSqueezed.Middle

/-!
# Two bistellar moves across an admissible translate
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {K : PreAbstractSimplicialComplex ℕ}

namespace Extension

variable (h : Extension n k I J X) (hs : Witness n k I K) (hk : 2 ≤ k) (hn : 2*k ≤ n)
include h

theorem lifted : Tag (n+1) k (up X) :=
  ⟨h.hi.card,h.hi.spaced,fun _ hi => (h.hi.lt _ hi).trans (Nat.lt_succ_self _)⟩

include hs hk hn

theorem first_move : (takeOut K (n+1) (up X)).IsCombinatorialSphere (2*k-1) := by
  have hg := h.lifted
  have hc := facet_size h.hi
  have hp : n+2 ∉ facet (up X) := fun hem => by have := ground h.hi hem; omega
  refine remove hs.sph (hg.pos hk) ((hg.pos hk).image Nat.succ)
    (by simp only [card_up,h.lo.card]; omega)
    hg.spaced.shift.disj hg.no_right (h.absent hs (by omega) hn)
    ((h.middle hs (by omega) hn hc hp subset_union_left).mpr rfl) ?_ hg.no_mid
  intro U hu hsub hc' hp'
  exact (h.middle hs (by omega) hn (by omega) hp' hsub).mp hu

theorem moves : (switch K (n+1) (up X)).IsCombinatorialSphere (2*k-1) := by
  have hg := h.lifted
  have h1 : 1 ≤ k := by omega
  have no : ¬ up X ⊆ facet (up X) := by
    intro he
    have hle := (matching h.lo.spaced.shift he
      (by simp [h.lo.card])).1
    have hne : up (up X) ≠ up X := by
      intro hh
      have := congrArg weight hh
      rw [weight_up,h.hi.card] at this
      omega
    have hw := hle.strict (card_up (X := up X)) hne
    rw [weight_up] at hw
    omega
  refine restore (h.first_move hs hk hn) (circle_sphere h1 hn).sphere
    (by rw [card_up,h.hi.card]; omega) (by simp only [card_up,h.lo.card]; omega)
    hg.spaced.disj hg.no_left hg.no_mid ?_ (in_circle h1 hn h.lo)
    (fun ht => no_apex h1 hn ht (mem_insert_self _ _)) ?_
  · rw [hg.out_iff hk]
    simp
  intro U hu hc' hp'
  have he : U.card = 2*k := by omega
  rw [hg.out_top hk he hp', hs.away U he hp',h.left h1 hu he]
  refine and_iff_left_of_imp fun h' hu' => ?_
  have heq := (h.middle hs h1 hn he hp' hu').mp ((hs.away _ he hp').mpr
    ⟨h'.1,mt (h.left h1 hu he).mp h'.2⟩)
  exact no (heq ▸ hu)

theorem away (hc : T.card = 2*k) (hp : n+2 ∉ T) :
    T ∈ switch K (n+1) (up X) ↔ T ∈ circle n k ∧ T ∉ relative J := by
  have hg := h.lifted
  have h1 : 1 ≤ k := by omega
  have he : ¬insert (n+2) (up X) ⊆ T := fun hm => hp (hm (mem_insert_self _ _))
  rw [hg.switch_iff,hg.out_top hk hc hp,and_iff_left he,and_iff_left he,
    and_iff_right (card_pos.mp (by omega : 0 < T.card)),h.update h1 hc]
  have ht : T ⊆ insert (n+2) (tile (up X)) ↔ T = facet X := by
    refine ⟨fun h' => ?_,fun e => e.symm ▸ subset_insert _ _⟩
    exact eq_of_subset_of_card_le (fun i hi => (mem_insert.mp (h' hi)).resolve_left
      (ne_of_mem_of_not_mem hi hp)) ((facet_size h.lo).trans hc.symm).le
  rw [ht]
  constructor
  · rintro (⟨hm,hno⟩|rfl)
    · obtain ⟨hcir,hb⟩ := (hs.away _ hc hp).mp hm
      exact ⟨hcir,fun h' => h'.elim (fun g => hb g.1)
        (fun e => hno (e.symm ▸ (show up (up X) ⊆ facet (up X) from subset_union_left)))⟩
    · refine ⟨in_circle h1 hn h.lo,?_⟩
      rintro (⟨_,hne⟩|heq)
      · exact hne rfl
      have he' := congrArg weight (facet_inj h.lo h.hi heq)
      rw [weight_up,h.lo.card] at he'
      omega
  rintro ⟨ht,hno⟩
  by_cases heq : T = facet X
  · exact .inr heq
  have hmem := (hs.away _ hc hp).mpr ⟨ht,fun hb => hno (.inl ⟨hb,heq⟩)⟩
  exact .inl ⟨hmem,fun h' => hno (.inr ((h.middle hs h1 hn hc hp h').mp hmem))⟩

omit hn hs in
theorem preserve (ht : T ∈ K) (hc : T.card ≤ k) :
    T ∈ switch K (n+1) (up X) := by
  have hg := h.lifted
  have hno : ¬ insert (n+2) (up X) ⊆ T := by
    intro he
    have := card_le_card he
    rw [card_insert_of_notMem hg.no_left,hg.card] at this
    omega
  rw [hg.switch_iff,hg.out_iff hk]
  by_cases hu : up (up X) ⊆ T
  · have he := eq_of_subset_of_card_le hu (by rw [card_up,hg.card]; exact hc)
    exact .inr ⟨nonempty_of_mem ht,he ▸ (show up (up X) ⊆ insert (n+2) (tile (up X)) from
      subset_union_right.trans (subset_insert _ _)),hno⟩
  exact .inl ⟨.inl ⟨ht,hu⟩,hno⟩

theorem advance : Witness n k J (switch K (n+1) (up X)) := by
  refine ⟨h.moves hs hk hn,h.preserve hk hs.apex (by simp; omega),
    fun _ => h.away hs hk hn,fun _ ht hc => h.preserve hk (hs.small _ ht hc) hc,?_⟩
  intro hw T ht he hc
  exact h.preserve hk (hs.full (h.wide hw) _ ht he hc) (by
    have := card_insert_le (n+2) T
    omega)

end Extension

end TopComb.RelativeSqueezed
