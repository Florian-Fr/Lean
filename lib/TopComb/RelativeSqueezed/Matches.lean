module

public import TopComb.RelativeSqueezed.Order

/-!
# Transversals of a domino matching
-/

@[expose] public section

open Finset TopComb.ManyNeighborly

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- Assign each covered vertex to its domino. -/
def start (Y : Finset ℕ) (i : ℕ) := if i ∈ Y then i else i-1

theorem start_spec {i : ℕ} (h : i ∈ tile Y) :
    start Y i ∈ Y ∧ start Y i ≤ i ∧ i ≤ start Y i + 1 := by
  by_cases hi : i ∈ Y
  · simp [start,hi]
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_union.mp h).resolve_left hi)
  simpa [start,hi] using hj

theorem start_inj (h : Spaced X) (hs : X ⊆ tile Y) : Set.InjOn (start Y) X := by
  intro i hi j hj he
  have := start_spec (hs hi)
  have := start_spec (hs hj)
  rcases (show i = j ∨ i+1 = j ∨ j+1 = i by omega) with h'|h'|h'
  · exact h'
  · exact (h i hi (h'.symm ▸ (show j ∈ X from hj))).elim
  · exact (h j hj (h'.symm ▸ (show i ∈ X from hi))).elim

/-- Comparison with both endpoints of the matching. -/
theorem matching (h : Spaced X) (hs : X ⊆ tile Y) (hc : X.card = Y.card) :
    Below Y X ∧ Below X (up Y) := by
  have hi := start_inj h hs
  have he : X.image (start Y) = Y :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hv => (start_spec (hs hv)).1)
      (by rw [card_image_of_injOn hi,hc])
  constructor
  · intro a
    have hsub : tail Y a ⊆ (tail X a).image (start Y) := by
      intro i hh
      obtain ⟨hm,ha⟩ := mem_tail.mp hh
      rw [← he] at hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨j,mem_tail.mpr ⟨hj,ha.trans (start_spec (hs hj)).2.1⟩,rfl⟩
    exact (card_le_card hsub).trans card_image_le
  · refine Below.of_map (fun i => start Y i + 1) (fun _ ha _ hb e =>
      hi ha hb (Nat.succ_injective e)) ?_ ?_
    · exact fun _ h => mem_up.mpr (start_spec (hs h)).1
    exact fun _ h => (start_spec (hs h)).2.2

/-- A domino matching on a path is determined by its covered vertices. -/
theorem tile_inj (hx : Spaced X) (hy : Spaced Y) (he : tile X = tile Y) : X = Y := by
  have hc := congrArg card he
  rw [hx.card_tile,hy.card_tile] at hc
  have hc' : X.card = Y.card := by omega
  by_contra h
  have h₁ : X ⊆ tile Y := he ▸ (show X ⊆ tile X from subset_union_left)
  have h₂ : Y ⊆ tile X := he.symm ▸ (show Y ⊆ tile Y from subset_union_left)
  exact ((matching hx h₁ hc').1.strict hc'.symm (Ne.symm h)).not_ge
    ((matching hy h₂ hc'.symm).1.strict hc' h).le

theorem decr (hh : 0 ∉ X) : ∃ Y, X = up Y := by
  refine ⟨X.image Nat.pred,?_⟩
  unfold up
  rw [image_image]
  exact (image_congr (s := X) (f := Nat.succ ∘ Nat.pred) (g := id)
    (fun i hi => by have := ne_of_mem_of_not_mem hi hh; simp; omega)).trans image_id |>.symm

theorem tag_down {X : Finset ℕ} (h : Tag n k (up X)) : Tag n k X := by
  refine ⟨by simpa using h.card,fun i hi hi' => ?_,fun i hi => ?_⟩
  · exact h.spaced _ (mem_up.mpr hi) (mem_up.mpr hi')
  · have := h.lt _ (mem_up.mpr hi)
    omega

theorem below_pos (h : Below (up X) Y) (hc : X.card = Y.card) : 0 ∉ Y := by
  have h₁ := h 1
  have ht : tail (up X) 1 = up X := by ext i; cases i <;> simp
  rw [ht,card_up,hc] at h₁
  have he := eq_of_subset_of_card_le (filter_subset (fun i => 1 ≤ i) Y) h₁
  intro hm
  have hp : 0 ∈ tail Y 1 := by unfold tail; rw [he]; exact hm
  exact Nat.not_succ_le_zero _ (mem_tail.mp hp).2

end TopComb.RelativeSqueezed
