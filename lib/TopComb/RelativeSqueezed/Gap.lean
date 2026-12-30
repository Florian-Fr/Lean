module

public import TopComb.RelativeSqueezed.Matches

/-!
# Finding the exposed endpoint in the shelling of a squeezed ball
-/

@[expose] public section

open Finset TopComb.ManyNeighborly

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

private theorem short (h : Spaced X) (a : ℕ) :
    2 * (X.filter fun i => i < a).card ≤ a+1 := by
  let L := X.filter fun i => i < a
  have hs : Spaced L := fun i hi h' => h i (mem_filter.mp hi).1 (mem_filter.mp h').1
  have hh : tile L ⊆ range (a+1) := by
    intro i hi
    rcases mem_union.mp hi with h'|h'
    · exact mem_range.mpr ((mem_filter.mp h').2.trans (Nat.lt_succ_self _))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
    exact mem_range.mpr (Nat.succ_lt_succ (mem_filter.mp hj).2)
  simpa only [hs.card_tile,card_range] using card_le_card hh

theorem gap (hx : Spaced X) (hy : Spaced Y) (hc : X.card = Y.card)
    (hne : ¬ Below X Y) :
    ∃ x ∈ X, x+1 ∉ tile Y ∧ ∃ u < x, u ∉ tile X := by
  unfold Below at hne
  push Not at hne
  obtain ⟨a,ha⟩ := hne
  have hex : ∃ u < a, u ∉ tile X := by
    by_contra! hh
    let L := X.filter fun i => i < a
    have hs : Spaced L := fun i hi h' => hx i (mem_filter.mp hi).1 (mem_filter.mp h').1
    have hr : range a ⊆ tile L := by
      intro i hi
      have hi' := mem_range.mp hi
      rcases mem_union.mp (hh i hi') with h|h
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,hi'⟩))
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_union.mpr (.inr (mem_up.mpr (mem_filter.mpr ⟨hj,by omega⟩)))
    have h₁ := card_le_card hr
    rw [card_range,hs.card_tile] at h₁
    have h₂ := short hy a
    have hs' (Z : Finset ℕ) : (Z.filter (· < a)).card + (tail Z a).card = Z.card := by
      simpa [tail,not_lt] using card_filter_add_card_filter_not (s := Z) (p := fun i => i < a)
    have h₃ := hs' X
    have h₄ := hs' Y
    unfold L at h₁
    omega
  obtain ⟨u,hu,ho⟩ := hex
  by_contra! h
  have hsub : up (tail X a) ⊆ tile Y := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,hl⟩ := mem_tail.mp hj
    by_contra hn
    exact ho (h j hj hn u (hu.trans_le hl))
  have hs : Spaced (tail X a) := fun i hi h' => hx i (mem_tail.mp hi).1 (mem_tail.mp h').1
  have he : (up (tail X a)).image (start Y) ⊆ tail Y a := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    have hm := start_spec (hsub hj)
    exact mem_tail.mpr ⟨hm.1,(mem_tail.mp hv).2.trans (Nat.le_of_succ_le_succ hm.2.2)⟩
  have ht := card_le_card he
  rw [card_image_of_injOn (start_inj hs.shift hsub),card_up] at ht
  exact ha.not_ge ht

end TopComb.RelativeSqueezed
