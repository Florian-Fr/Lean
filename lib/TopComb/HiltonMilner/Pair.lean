module

public import TopComb.HiltonMilner.Statistics
public import TopComb.HiltonMilner.Capacity

/-! # Shifting away from the last point and splitting cross-intersecting systems -/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- Hypotheses in Theorem 2 of arXiv:2411.02513 with `k = m + 1`. -/
structure Pair (V : Finset ℕ) (m : ℕ) (A B : Family) : Prop where
  left : Uniform V m A
  right : Uniform V (m+1) B
  cross : Cross A B
  nonempty : B.Nonempty
  shadow : B.shadow ⊆ A

theorem Pair.pos (h : Pair V m A B) : 0 < m := by
  obtain ⟨t, ht⟩ := h.nonempty
  have he := h.right.size ht
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < t.card)
  have hu := h.shadow (mem_shadow_iff.mpr ⟨_,ht,a,ha,rfl⟩)
  obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (h.cross _ hu _ ht)
  exact (card_pos.mpr ⟨x,hx⟩).trans_eq (h.left.size hu)

theorem Pair.shifted (h : Pair V m A B) (hi : i ∈ V) (j : ℕ) :
    Pair V m (shift i j A) (shift i j B) :=
  ⟨h.left.shifted hi _, h.right.shifted hi _, h.cross.shifted _ _,
    card_pos.mp (by rw [card_shift]; exact card_pos.mpr h.nonempty), shadow_shift h.shadow i j⟩

theorem Pair.away (h : Pair V m A B) (j : ℕ) :
    ∃ C D, Pair V m C D ∧ C.card = A.card ∧ D.card = B.card ∧ ∀ i ∈ V, Stable i j D := by
  let p (a : Family × Family) := Pair V m a.1 a.2 ∧ a.1.card = A.card ∧ a.2.card = B.card
  obtain ⟨⟨C,D⟩, ⟨hc,he,hf⟩, hmin⟩ := minimise p (fun a => (link j a.2).card)
    (x := (A,B)) ⟨h,rfl,rfl⟩
  refine ⟨C,D,hc,he,hf,fun i hi => ?_⟩
  by_contra hn
  exact (link_away hn).not_ge (hmin (shift i j C, shift i j D)
    ⟨hc.shifted hi _, (card_shift ..).trans he, (card_shift ..).trans hf⟩)

theorem Pair.deletion (h : Pair V m A B) (hn : m+1 < V.card)
    (hs : ∀ i ∈ V, Stable i j B) : Pair (V.erase j) m (del j A) (del j B) := by
  refine ⟨h.left.del _, h.right.del _, h.cross.deletion _, ?_, shadow_del h.shadow _⟩
  obtain ⟨t, ht⟩ := h.nonempty
  by_cases hj : j ∈ t
  · obtain ⟨i, hi, ht'⟩ := not_subset.mp (fun he =>
      hn.not_ge ((card_le_card (show V ⊆ t from he)).trans_eq (h.right.size ht)))
    exact ⟨_, mem_del.mpr ⟨hs i hi _ ht ht' hj, by simp [swap, ne_of_mem_of_not_mem hj ht']⟩⟩
  exact ⟨_,mem_del.mpr ⟨ht,hj⟩⟩

theorem Pair.links (h : Pair V (m+1) A B) (hn : 2*m+3 ≤ V.card)
    (hs : ∀ i ∈ V, Stable i j B) (he : (link j B).Nonempty) :
    Pair (V.erase j) m (link j A) (link j B) := by
  refine ⟨h.left.link _, h.right.link _, ?_, he, shadow_link h.shadow _⟩
  intro s hs' t ht hd
  obtain ⟨hjs, hA⟩ := mem_link.mp hs'
  obtain ⟨hjt, hB⟩ := mem_link.mp ht
  have hh := h.left.size hA
  have hh' := h.right.size hB
  rw [card_insert_of_notMem hjs] at hh
  have hlt : (s ∪ insert j t).card < V.card :=
    (card_union_le ..).trans_lt (by omega)
  obtain ⟨i, hi, ha⟩ := not_subset.mp (fun e => hlt.not_ge (card_le_card e))
  simp only [mem_union, mem_insert, not_or] at ha
  have hm := hs i hi _ hB (by simp [ha.2.1, ha.2.2]) (mem_insert_self ..)
  rw [swap, erase_insert hjt] at hm
  exact h.cross _ hA _ hm (by rw [disjoint_insert_left, disjoint_insert_right]
                              exact ⟨by simp [Ne.symm ha.2.1, hjt], ha.1, hd⟩)

/-- The complementary pairs in the initial case of Theorem 2 of arXiv:2411.02513. -/
theorem Pair.base (h : Pair V m A B) (hn : V.card = 2*m+1) :
    A.card + B.card ≤ V.card.choose m := by
  let g (s : Finset ℕ) := V \ s
  have hi : Set.InjOn g B := by
    intro s hs t ht e
    change V \ s = V \ t at e
    have hs' := h.right.sub hs
    have ht' := h.right.sub ht
    ext i
    have hi := show i ∈ V \ s ↔ i ∈ V \ t by rw [e]
    simp only [mem_sdiff] at hi
    exact ⟨fun h1 => by_contra fun h2 => (hi.mpr ⟨hs' h1,h2⟩).2 h1,
      fun h1 => by_contra fun h2 => (hi.mp ⟨ht' h1,h2⟩).2 h1⟩
  have hd : Disjoint A (B.image g) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨t,hu,rfl⟩ := mem_image.mp ht
    exact h.cross _ hs _ hu (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
  have hs : A ∪ B.image g ⊆ V.powersetCard m := by
    apply union_subset (fun s hs => mem_powersetCard.mpr (h.left s hs))
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨sdiff_subset, by
      unfold g; rw [card_sdiff_of_subset (h.right.sub ht), h.right.size ht]; omega⟩
  simpa only [card_union_of_disjoint hd, card_image_of_injOn hi, card_powersetCard]
    using card_le_card hs

end TopComb.HiltonMilner
