module

public import TopComb.HiltonMilner.Shift

/-! # Statistics decreased by shifts in arXiv:2411.02513 -/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- Image of an original set under a shift of the whole family. -/
def move (F : Family) (i j : ℕ) (s : Finset ℕ) :=
  if UV.compress {i} {j} s ∈ F then s else UV.compress {i} {j} s

theorem image_move (F : Family) (i j : ℕ) : F.image (move F i j) = shift i j F := by
  ext s
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    unfold move
    split
    · exact UV.mem_compression.mpr (.inl ⟨ht,by assumption⟩)
    exact UV.compress_mem_compression ht
  intro h
  rcases UV.mem_compression.mp h with ⟨hs,he⟩|⟨hn,t,ht,rfl⟩
  · exact mem_image.mpr ⟨s, hs, ite_eq_left he⟩
  exact mem_image.mpr ⟨t, ht, ite_eq_right hn⟩

theorem inj_move (F : Family) (i j : ℕ) : Set.InjOn (move F i j) F :=
  card_image_iff.mp ((image_move F i j) ▸ card_shift i j F)

theorem move_mem (F : Family) (i j : ℕ) (hi : k ≠ i) :
    k ∈ move F i j s → k ∈ s := by
  simp only [move, UV.compress]
  split_ifs <;> simp; grind

theorem move_iff (F : Family) (i j : ℕ) (hi : k ≠ i) (hj : k ≠ j) :
    k ∈ move F i j s ↔ k ∈ s := by
  unfold move UV.compress
  split_ifs <;> simp [hi, hj]

theorem del_move (F : Family) (j : ℕ) (hi : k ≠ i) :
    (del k F).card ≤ (del k (shift i j F)).card := by
  refine card_le_card_of_injOn (move F i j) ?_ ((inj_move F i j).mono (filter_subset _ _))
  intro s hs
  obtain ⟨hs, hk⟩ := mem_del.mp hs
  exact mem_del.mpr ⟨image_move F i j ▸ mem_image_of_mem _ hs,
    fun h => hk (move_mem F _ _ hi h)⟩

theorem filter_move (F : Family) (i j : ℕ) {p : Finset ℕ → Prop} [DecidablePred p]
    (hp : ∀ s, p (move F i j s) ↔ p s) :
    ((shift i j F).filter p).card = (F.filter p).card := by
  rw [← image_move, filter_image]
  simp only [hp]
  exact card_image_of_injOn ((inj_move F i j).mono (filter_subset _ _))

theorem del_towards (h : ¬Stable i j F) : (del i (shift i j F)).card < (del i F).card := by
  unfold Stable at h
  push Not at h
  obtain ⟨s,hs,hi,hj,hn⟩ := h
  refine card_lt_card ⟨fun x hx => ?_, fun he => ?_⟩
  · obtain ⟨hx, hw⟩ := mem_del.mp hx
    exact mem_del.mpr ⟨by_contra fun he => hw (gained hx he).1, hw⟩
  exact hn ((retained hs hi hj).mp (mem_del.mp (he (mem_del.mpr ⟨hs,hi⟩))).1)

theorem link_le (F : Family) (i j : ℕ) :
    (link j (shift i j F)).card ≤ (link j F).card := by
  have aux : link j (shift i j F) ⊆ link j F := by
    intro s hs
    obtain ⟨hj, hs⟩ := mem_link.mp hs
    exact mem_link.mpr ⟨hj, by_contra fun he => (gained hs he).2.1 (mem_insert_self ..)⟩
  exact card_le_card aux

theorem link_away (h : ¬Stable i j F) : (link j (shift i j F)).card < (link j F).card := by
  unfold Stable at h
  push Not at h
  obtain ⟨s,hs,hi,hj,hn⟩ := h
  have he : s.erase j ∈ link j F := mem_link.mpr ⟨notMem_erase _ _, by rwa [insert_erase hj]⟩
  have hf : s.erase j ∉ link j (shift i j F) := by
    intro hx
    have he' := (mem_link.mp hx).2
    rw [insert_erase hj] at he'
    exact hn ((retained hs hi hj).mp he')
  refine card_lt_card ⟨fun t ht => ?_, fun h' => hf (h' he)⟩
  obtain ⟨hj', ht⟩ := mem_link.mp ht
  exact mem_link.mpr ⟨hj', by_contra fun he => (gained ht he).2.1 (mem_insert_self ..)⟩

/-- Sum of the labels of a set. -/
def wt (s : Finset ℕ) := ∑ x ∈ s, x

theorem wt_swap (hi : i ∉ s) (hj : j ∈ s) (h : i < j) : wt (swap i j s) < wt s := by
  rw [wt, wt, swap, sum_insert (by simp [hi] : i ∉ s.erase j),
    ← sum_erase_add s _ hj]
  omega

theorem wt_shift (h : ¬Stable i j F) (hlt : i < j) :
    ∑ s ∈ shift i j F, wt s < ∑ s ∈ F, wt s := by
  rw [← image_move, sum_image (inj_move ..)]
  apply sum_lt_sum
  · intro s _
    by_cases hi : i ∉ s ∧ j ∈ s
    · simp only [move, compress_eq hi.1 hi.2]
      split
      · exact le_rfl
      exact (wt_swap hi.1 hi.2 hlt).le
    simp [move, compress_fixed (i := i) (j := j) (s := s) (by tauto)]
  unfold Stable at h
  push Not at h
  obtain ⟨s,hs,hi,hj,hn⟩ := h
  refine ⟨s,hs,?_⟩
  rw [move, compress_eq hi hj, ite_eq_right hn]
  exact wt_swap hi hj hlt

end TopComb.HiltonMilner
