module

public import TopComb.HiltonMilner.Common

/-!
# Protecting one or two simplex boundaries

Lemmas 3 and 6 of arXiv:2411.02513 enlarge an intersecting family by the sets
through a distinguished pair which meet every exception. An initial set common
to both sides gives a complete boundary with the pair. Such a boundary survives
all shifts towards a member of the pair.
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- All facets obtained from `insert i t`, where `t` avoids `i`. -/
def Protected (i : ℕ) (F : Family) (t : Finset ℕ) : Prop :=
  t ∈ del i F ∧ ∀ a ∈ t, swap i a t ∈ F

theorem Protected.shifted (h : Protected i F t) (j : ℕ) : Protected i (shift i j F) t := by
  obtain ⟨ht,hi⟩ := mem_del.mp h.1
  refine ⟨mem_del.mpr ⟨?_,hi⟩,fun a ha => stays (h.2 a ha) (.inl (mem_insert_self ..))⟩
  by_cases hj : j ∈ t
  · exact (retained ht hi hj).mpr (h.2 _ hj)
  exact stays ht (.inr hj)

theorem stabilise (hf : Uniform V k F) (hc : Cross F F)
    (hi : i ∈ V) (hs : ∀ t ∈ A, Protected i F t) :
    ∃ G, Uniform V k G ∧ Cross G G ∧ F.card = G.card ∧ A.card ≤ (del i G).card ∧
      ∀ j ∈ V, Stable i j G := by
  let p (G : Family) := Uniform V k G ∧ Cross G G ∧ F.card = G.card ∧
    ∀ t ∈ A, Protected i G t
  obtain ⟨G,⟨hg,hd,he,ht⟩,hm⟩ := minimise p (fun G => (del i G).card)
    (x := F) ⟨hf,hc,rfl,hs⟩
  refine ⟨G,hg,hd,he,card_le_card (fun _ h => (ht _ h).1),fun j _ => ?_⟩
  by_contra hn
  exact (del_towards hn).not_ge (hm _ ⟨hg.shifted hi _,hd.shifted _ _,
    he.trans (card_shift ..).symm,fun _ hx => (ht _ hx).shifted j⟩)

/-- The sets through the pair that can be added without destroying intersection. -/
def extra (V : Finset ℕ) (k i j : ℕ) (F : Family) : Family :=
  (V.powersetCard k).filter fun t => i ∈ t ∧ j ∈ t ∧
    ∀ e ∈ del j (del i F), ¬Disjoint t e

theorem enlarged (hf : Uniform V k F) (hc : Cross F F) (i j : ℕ) :
    Uniform V k (F ∪ extra V k i j F) ∧ Cross (F ∪ extra V k i j F) (F ∪ extra V k i j F) := by
  have he : Cross (extra V k i j F) F := by
    intro t ht s hs hd
    obtain ⟨_, hi, hj, he⟩ := mem_filter.mp ht
    exact he _ (mem_del.mpr ⟨mem_del.mpr ⟨hs,disjoint_left.mp hd hi⟩,disjoint_left.mp hd hj⟩) hd
  constructor
  · intro t ht
    exact (mem_union.mp ht).elim (hf t) (fun h => mem_powersetCard.mp (mem_filter.mp h).1)
  intro t ht s hs
  rcases mem_union.mp ht with ht|ht <;> rcases mem_union.mp hs with hs|hs
  · exact hc _ ht _ hs
  · exact he.symm _ ht _ hs
  · exact he _ ht _ hs
  exact fun hd => disjoint_left.mp hd (mem_filter.mp ht).2.1 (mem_filter.mp hs).2.1

theorem protect (hf : Uniform V (m+1) F) (hi : i ∈ V)
    (hm : (del j (del i F)).Nonempty → 2 ≤ m)
    (hs : s ∈ common (link i (del j F)) (link j (del i F)) (del j (del i F))) :
    Protected i (F ∪ extra V (m+1) i j F) (insert j s) := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hs
  obtain ⟨ha,hb⟩ := mem_inter.mp hs
  obtain ⟨_,ha⟩ := mem_link.mp ha
  obtain ⟨hj,hb⟩ := mem_link.mp hb
  obtain ⟨ht,hi'⟩ := mem_del.mp hb
  refine ⟨mem_del.mpr ⟨mem_union_left _ ht,hi'⟩,fun a h => ?_⟩
  by_cases e : a = j
  · rw [e, swap, erase_insert hj]
    exact mem_union_left _ (mem_del.mp ha).1
  have hsize := hf.size ht
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi
    ((erase_subset _ _).trans (hf.sub ht)), ?_⟩, mem_insert_self .., mem_insert_of_mem
      (mem_erase.mpr ⟨Ne.symm e,mem_insert_self ..⟩),fun t hte hd => ?_⟩
  · rw [swap, card_insert_of_notMem (by simp [hi']),card_erase_add_one h,hsize]
  have hm' := hm ⟨_,hte⟩
  rw [card_insert_of_notMem hj] at hsize
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (s.erase a).card from
    by rw [card_erase_of_mem ((mem_insert.mp h).resolve_left e)]; omega)
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  exact disjoint_left.mp hd (mem_insert_of_mem (mem_erase.mpr
    ⟨hne,mem_insert_of_mem hb⟩)) (hc _ hte hb)

end TopComb.HiltonMilner
