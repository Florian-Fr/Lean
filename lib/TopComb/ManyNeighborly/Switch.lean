module

public import TopComb.ManyNeighborly.Flips
public import TopComb.ManyNeighborly.Orders

/-!
# Exchanges along a level of the domino poset

Each switch uses two bistellar moves. The first removes the middle translate
and the second restores it. Between successive switches all small faces are
present, and the facets off the distinguished point follow the tiling pattern.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.StellarMoves

namespace TopComb.ManyNeighborly

variable {n k : ℕ} {X Y T : Finset ℕ} {I : Finset (Finset ℕ)}
  {K : PreAbstractSimplicialComplex ℕ}

/-- The apical face recording the value of a switch at its level. -/
def mark (n : ℕ) (X : Finset ℕ) := insert (n+1) (up (up X))

/-- First exchange in a pair. -/
def takeOut (K : PreAbstractSimplicialComplex ℕ) (n : ℕ) (X : Finset ℕ) :=
  bistellarMove K (up X) (mark n X)

/-- The pair of exchanges for `X`. -/
def switch (K : PreAbstractSimplicialComplex ℕ) (n : ℕ) (X : Finset ℕ) :=
  bistellarMove (takeOut K n X) (insert (n+1) X) (up X)

/-- Data at a stage of the construction. -/
structure Stage (n k : ℕ) (I : Finset (Finset ℕ)) (K : PreAbstractSimplicialComplex ℕ) :
    Prop extends Sphere (2*k) k (n+2) K where
  away : ∀ T : Finset ℕ, T.card = 2*k → n+1 ∉ T → (T ∈ K ↔ Pattern n k I T)
  detect : ∀ Y, Tag n k Y → (∀ Z ∈ I, weight Z ≤ weight Y) → (mark n Y ∈ K ↔ Y ∈ I)

theorem initial (hk : 2 ≤ k) (hn : 2*k ≤ n) : Stage n k ∅ (first n k) := by
  refine ⟨first_sphere (by omega) hn,fun _ => first_top (by omega) hn,?_⟩
  intro X hx _
  exact iff_of_false (first_missing (by omega) hn hx) (notMem_empty _)

theorem Tag.pos (h : Tag n k X) (hk : 2 ≤ k) : (up X).Nonempty :=
  card_pos.mp (by rw [card_up,h.card]; omega)

theorem Tag.mark_disj (h : Tag n k X) : Disjoint (up X) (mark n X) :=
  disjoint_insert_right.mpr ⟨h.no_mid,h.spaced.shift.disj⟩

theorem Tag.back_disj (h : Tag n k X) : Disjoint (insert (n+1) X) (up X) :=
  disjoint_insert_left.mpr ⟨h.no_mid,h.spaced.disj⟩

theorem Tag.out_iff (hx : Tag n k X) (hk : 2 ≤ k) :
    T ∈ takeOut K n X ↔
      (T ∈ K ∧ ¬up X ⊆ T) ∨ (T.Nonempty ∧ T ⊆ insert (n+1) (tile (up X)) ∧ ¬up X ⊆ T) := by
  rw [takeOut,mem_bistellarMove (hx.pos hk) hx.mark_disj,mark,union_insert]
  rfl

theorem Tag.switch_iff (hx : Tag n k X) :
    T ∈ switch K n X ↔ (T ∈ takeOut K n X ∧ ¬insert (n+1) X ⊆ T) ∨
      (T.Nonempty ∧ T ⊆ insert (n+1) (tile X) ∧ ¬insert (n+1) X ⊆ T) := by
  rw [switch,mem_bistellarMove (insert_nonempty _ _) hx.back_disj,insert_union]
  rfl

theorem Tag.out_top (hx : Tag n k X) (hk : 2 ≤ k) (ht : T.card = 2*k) (hp : n+1 ∉ T) :
    T ∈ takeOut K n X ↔ T ∈ K ∧ ¬up X ⊆ T := by
  rw [hx.out_iff hk]
  refine or_iff_left ?_
  rintro ⟨_,hs,he⟩
  have hsub : T ⊆ tile (up X) := by
    intro i hi
    exact (mem_insert.mp (hs hi)).resolve_left (ne_of_mem_of_not_mem hi hp)
  have eq := eq_of_subset_of_card_le hsub
    (by rw [hx.spaced.shift.card_tile,card_up,hx.card,ht])
  exact he (eq.symm ▸ (show up X ⊆ tile (up X) from subset_union_left))

theorem Ready.switch_top (h : Ready n k I X) (hk : 2 ≤ k) (hs : Stage n k I K)
    (ht : T.card = 2*k) (hp : n+1 ∉ T) :
    T ∈ switch K n X ↔ Pattern n k (insert X I) T := by
  have he : ¬insert (n+1) X ⊆ T := fun ha => hp (ha (mem_insert_self _ _))
  rw [h.tag.switch_iff,h.tag.out_top hk ht hp,hs.away _ ht hp,h.update (by omega),
    and_iff_left he,and_iff_left he,and_iff_right (card_pos.mp (by omega : 0 < T.card))]
  refine or_congr Iff.rfl ⟨?_,fun e => e ▸ subset_insert _ _⟩
  intro hu
  exact eq_of_subset_of_card_le
    (fun i hi => (mem_insert.mp (hu hi)).resolve_left (ne_of_mem_of_not_mem hi hp))
    (by rw [h.tag.spaced.card_tile,h.tag.card,ht])

theorem Ready.out_sphere (h : Ready n k I X) (hk : 2 ≤ k) (hs : Stage n k I K) :
    (takeOut K n X).IsCombinatorialSphere (2*k-1) := by
  have hm := h.tag
  have hcard : (tile (up X)).card = 2*k := by rw [hm.spaced.shift.card_tile,card_up,hm.card]
  have hp : n+1 ∉ tile (up X) := fun hf =>
    (mem_union.mp hf).elim hm.no_mid hm.no_right
  refine remove hs.sphere (hm.pos hk) (hm.pos hk |>.image Nat.succ)
    (by simp only [card_up, hm.card]; omega) hm.spaced.shift.disj hm.no_right
    (mt (hs.detect X hm h.before).mp h.fresh) ?_ ?_ hm.no_mid
  · exact (hs.away _ hcard hp).mpr (.inr (.inl ⟨X,hm,h.fresh,rfl⟩))
  · intro U hu huX hc hpu
    exact (h.contains_mid huX).mp ((hs.away U (by omega) hpu).mp hu)

theorem Ready.switch_sphere (h : Ready n k I X) (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hs : Stage n k I K) : (switch K n X).IsCombinatorialSphere (2*k-1) := by
  have hx := h.tag
  have hp : n+1 ∉ tile X := fun hf => (mem_union.mp hf).elim hx.no_left hx.no_mid
  have hc : (tile X).card = 2*k := by rw [hx.spaced.card_tile,hx.card]
  refine restore (h.out_sphere hk hs) (last_sphere (by omega) hn).sphere
    (by rwa [card_up,hx.card]) (by rw [card_up,hx.card]; omega)
    hx.spaced.disj hx.no_left hx.no_mid ?_ ?_ (last_missing (by omega) hn hx) ?_
  · rw [hx.out_iff hk]
    simp
  · exact (last_top (by omega) hn hc hp).mpr (.inr ⟨X,hx,rfl⟩)
  intro U hu hc' hp'
  have hc'' : U.card = 2*k := by omega
  rw [hx.out_top hk hc'' hp', hs.away _ hc'' hp', last_top (by omega) hn hc'' hp']
  refine and_iff_left_of_imp (fun hm hu' => ?_) |>.trans (h.contains_left (by omega) hu)
  have he := (h.contains_mid hu').mp hm
  have he' : X ⊆ tile (up X) := he ▸ hu
  have hl := (hx.spaced.bounds he' (card_up (X := X))).1
  have hw : weight (up X) ≤ weight X := hl.elim (fun e => (congrArg weight e).le)
    (fun h => h.le)
  rw [weight_up,hx.card] at hw
  omega

end TopComb.ManyNeighborly
