module

public import TopComb.PosetSorting.CrossProductShrinkInterval
public import TopComb.PosetSorting.CrossProductSupport
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Shortening the first gap in a linear extension

Slide a point from the first gap past the first or third mark when possible.
In the remaining case, move a point past the middle mark and use a point
from the second gap to correct the distance to the third mark. Keeping
the directions and displacements of the slides makes the map injective.

## References

* S. H. Chan, I. Pak and G. Panova, *On the cross-product conjecture for
  the number of linear extensions*, Lemma 6.1 and equation (6.1).
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s t : X → X → Prop} {x y z : X} {k l : ℕ}

/-- If a slide stops after a designated lower mark, none of the
points it crosses belong to the lower ideal of that mark. -/
theorem CrossProduct.RightStep.bound_diff [IsPartialOrder X r] {d : ℕ}
    (h : CrossProduct.RightStep r s t z d) (hyz : r y z)
    (hd : position s y + d ≤ position s z) :
    d ≤ position r z - position r y := by
  classical
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.1 h.hs
  obtain ⟨v,hv,_⟩ := h.witness
  have hle {a b : X} (h : s a b) : position s a ≤ position s b := by
    by_cases e : a = b
    · rw [e]
    · exact Nat.le_of_succ_le (position_add_one_le h e)
  have hvz : s v z := (total_of s v z).resolve_right fun h' => by
    have := hle h'
    have := h.pos
    omega
  have sub {q : X → X → Prop} [IsPreorder X q] {a b : X} (hab : q a b) :
      (univ.filter fun u => q u a) ⊆ (univ.filter fun u => q u b) := by
    intro u hu
    simp only [mem_filter_univ] at hu ⊢
    exact trans_of q hu hab
  have he : d = position s z - position s v := by omega
  rw [he]
  unfold position
  rw [← card_sdiff_of_subset (sub hvz), ← card_sdiff_of_subset (sub hyz)]
  apply card_le_card
  intro a ha
  simp only [mem_sdiff, mem_filter_univ] at ha ⊢
  have hva : position s v < position s a :=
    position_add_one_le ((total_of s a v).resolve_left ha.2)
      (by rintro rfl; exact ha.2 (refl_of s _))
  exact ⟨h.covered (by omega) (hle ha.1), fun h' => by have := hle (hsub _ _ h'); omega⟩

/-- The dual estimate for a slide ending before an upper mark. -/
theorem CrossProduct.LeftStep.bound_diff [IsPartialOrder X r] {d : ℕ}
    (h : CrossProduct.LeftStep r s t x d) (hxz : r x z)
    (hd : position s x + d ≤ position s z) :
    d ≤ position (swap r) x - position (swap r) z := by
  have : IsPartialOrder X (swap r) := partial_swap
  have := (mem_linearExtensions.1 h.hs).1
  have := position_add_swap s x
  have := position_add_swap s z
  exact h.dual.bound_diff (y := z) hxz (by omega)

namespace CrossProduct.Shrink

private abbrev Code := ℕ ⊕ ℕ ⊕ (ℕ × (ℕ ⊕ ℕ))

private noncomputable def codes (r : X → X → Prop) (x y z : X) (k l : ℕ) : Finset Code :=
  (Icc 1 (min k (downFactor (swap r) x))).disjSum
    ((Icc 1 (min k (downFactor r z - 1))).disjSum
      ((Icc 1 (min (intervalSize r x y - 1) (downFactor r y))) ×ˢ
        (Icc 1 (min (l-1) (min (downFactor r z) (position r z - position r y)))).disjSum
        (Icc 1 (min (l-1) (min (downFactor (swap r) x - 1)
            (position (swap r) x - position (swap r) z - (k+1)))))))

private def Trace (r : X → X → Prop) (x y z : X) (k l : ℕ)
    (s t : X → X → Prop) : Code → Prop
  | .inl d => LeftStep r s t x d
  | .inr (.inl d) => RightStep r s t z (d+l)
  | .inr (.inr (d, .inl e)) => ∃ u, RightStep r s u y d ∧ RightStep r u t z e
  | .inr (.inr (d, .inr e)) => ∃ u, RightStep r s u y d ∧ LeftStep r u t x (k+1+e)

private theorem trace_injective {s' : X → X → Prop} {c : Code}
    (h : Trace r x y z k l s t c) (h' : Trace r x y z k l s' t c) : s = s' := by
  rcases c with d | d | ⟨d, e | e⟩
  · exact LeftStep.uniq h h'
  · exact RightStep.uniq h h'
  · obtain ⟨u,hs,hu⟩ := h
    obtain ⟨v,hs',hv⟩ := h'
    obtain rfl := hu.uniq hv
    exact hs.uniq hs'
  · obtain ⟨u,hs,hu⟩ := h
    obtain ⟨v,hs',hv⟩ := h'
    obtain rfl := hu.uniq hv
    exact hs.uniq hs'

private def Encoded (r : X → X → Prop) (x y z : X) (k l : ℕ) (s : X → X → Prop) : Prop :=
  ∃ t c, t ∈ linearExtensions r ∧ (position t y : ℤ) - position t x = k ∧
    (position t z : ℤ) - position t y = l ∧ c ∈ codes r x y z k l ∧ Trace r x y z k l s t c

variable [IsPartialOrder X r]

/-- Both subcases first slide a point past the middle mark. -/
private theorem two_steps (hs : s ∈ linearExtensions r) (hxy : r x y) (hyz : r y z)
    (h₁ : (position s y : ℤ) - position s x = k + 1)
    (h₂ : (position s z : ℤ) - position s y = l)
    (hsize : intervalSize r x y ≤ k + 1)
    (hall : ∀ a, position s x < position s a → position s a < position s y → r x a)
    {v : X} (hv : position s y < position s v) (hv' : position s v < position s z)
    (hn : ¬ (r x v ∧ r v z)) :
    Encoded r x y z k l s := by
  obtain ⟨a, ha, hb, hn'⟩ := exists_escape hs hxy (by omega)
  obtain ⟨u, d, hd, hle⟩ := rightStep_of_before hs hb (fun h => hn' ⟨hall a ha hb,h⟩)
  have hd' : d ∈ Icc 1 (min (intervalSize r x y - 1) (downFactor r y)) :=
    mem_Icc.2 ⟨hd.pos, le_min (hd.bound_interval hxy (by omega) hall) hd.bound⟩
  have hx := hd.before (a := x) (by omega)
  have hy := hd.move
  have hz := hd.after (a := z) (by omega)
  have hvu := hd.after hv
  by_cases hc : r x v
  · obtain ⟨t, e, he, hle'⟩ := rightStep_of_before hd.ht
      (show position u v < position u z by omega) (fun h => hn ⟨hc, h⟩)
    have hx' := he.before (a := x) (by omega)
    have hy' := he.before (a := y) (by omega)
    have hz' := he.move
    refine ⟨t,.inr (.inr (d,.inl e)),he.ht,by omega,by omega,?_,u,hd,he⟩
    rw [codes, inr_mem_disjSum, inr_mem_disjSum, mem_product, inl_mem_disjSum]
    exact ⟨hd', mem_Icc.2 ⟨he.pos, le_min (by omega)
      (le_min he.bound (he.bound_diff hyz (by omega)))⟩⟩
  · obtain ⟨t, e, he, hle'⟩ := leftStep_of_after hd.ht
      (show position u x < position u v by omega) hc
    have hmid : k + 1 < e := by
      obtain ⟨b,hb₁,hb₂⟩ := he.witness
      have hpos := he.pos
      by_contra! h
      apply hb₂
      rcases lt_trichotomy (position s b + d) (position s y) with hlt | heq | hgt
      · have := hd.before hlt
        exact hall b (by omega) (by omega)
      · exact hall b (by omega) (by have := hd.pos; omega)
      · by_cases hby : position s b ≤ position s y
        · have := hd.between hgt hby
          by_cases h' : b = y
          · exact h'.symm ▸ hxy
          exact hall b (by omega) (by
            have := (mem_linearExtensions.1 hs).1
            have : position s b ≠ position s y := fun he => h' (position_injective s he)
            omega)
        · have := hd.after (a := b) (by omega)
          omega
    have hx' := he.move
    have hy' := he.between (a := y) (by omega) (by omega)
    have hz' := he.after (a := z) (by omega)
    refine ⟨t,.inr (.inr (d,.inr (e-(k+1)))),he.ht,by omega,by omega,?_,u,hd,?_⟩
    · rw [codes, inr_mem_disjSum, inr_mem_disjSum, mem_product, inr_mem_disjSum]
      have := he.bound
      have := he.bound_diff (trans_of r hxy hyz) (by omega)
      exact ⟨hd', mem_Icc.2 (by omega)⟩
    · rwa [Nat.add_sub_of_le hmid.le]

private theorem step (hs : s ∈ linearExtensions r) (hxy : r x y) (hyz : r y z) (hl : 0 < l)
    (h₁ : (position s y : ℤ) - position s x = k + 1)
    (h₂ : (position s z : ℤ) - position s y = l)
    (hsize : intervalSize r x y ≤ k + 1) (hsize' : intervalSize r x z ≤ k + l + 1) :
    Encoded r x y z k l s := by
  by_cases h : ∃ a, position s x < position s a ∧ position s a < position s y ∧ ¬ r x a
  · obtain ⟨a,ha,hb,hn⟩ := h
    obtain ⟨t,d,hd,hle⟩ := leftStep_of_after hs ha hn
    have hx := hd.move
    have hy := hd.after (a := y) (by omega)
    have hz := hd.after (a := z) (by omega)
    refine ⟨t,.inl d,hd.ht,by omega,by omega,?_,hd⟩
    rw [codes, inl_mem_disjSum, mem_Icc]
    exact ⟨hd.pos,le_min (by omega) hd.bound⟩
  have hall (a : X) (ha : position s x < position s a) (hb : position s a < position s y) :
      r x a := Classical.byContradiction fun hn => h ⟨a,ha,hb,hn⟩
  by_cases h' : ∃ v, position s y < position s v ∧ position s v < position s z ∧ ¬ (r x v ∧ r v z)
  · obtain ⟨v,hv,hv',hn⟩ := h'
    exact two_steps hs hxy hyz h₁ h₂ hsize hall hv hv' hn
  have := (mem_linearExtensions.1 hs).1
  have htail (v : X) (hv : position s y ≤ position s v) (hv' : position s v < position s z) :
      r x v ∧ r v z := by
    rcases hv.eq_or_lt with hv|hv
    · rw [← position_injective s hv]
      exact ⟨hxy,hyz⟩
    · exact Classical.byContradiction fun hn => h' ⟨v,hv,hv',hn⟩
  obtain ⟨a,ha,hb,hn⟩ := exists_escape hs (trans_of r hxy hyz) (by omega)
  have hlt : position s a < position s y := lt_of_not_ge fun hc => hn (htail a hc hb)
  obtain ⟨t,d,hd,hle⟩ := rightStep_of_before hs hb (fun h => hn ⟨hall a ha hlt,h⟩)
  have hmid : l < d := by
    obtain ⟨b,hb₁,hb₂⟩ := hd.witness
    have := hd.pos
    by_contra! hn
    exact hb₂ (htail b (by omega) (by omega)).2
  have hx := hd.before (a := x) (by omega)
  have hy := hd.between (a := y) (by omega) (by omega)
  have hz := hd.move
  refine ⟨t,.inr (.inl (d-l)),hd.ht,by omega,by omega,?_,?_⟩
  · rw [codes, inr_mem_disjSum, inl_mem_disjSum, mem_Icc]
    have := hd.bound
    omega
  · change RightStep r s t z (d-l+l)
    rwa [Nat.sub_add_cancel hmid.le]

end CrossProduct.Shrink

open CrossProduct.Shrink

variable [IsPartialOrder X r]

/-- Shortening the first gap using only the parts of the principal
ideals and filters available for the second slide. -/
theorem signedGapCount_shrink_factor_diff (hxy : r x y) (hyz : r y z) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l) :
    signedGapCount r x y z ((k : ℤ) + 1) l ≤
      (min k (downFactor (swap r) x) + min k (downFactor r z - 1) +
        min (intervalSize r x y - 1) (downFactor r y) *
          (min (l-1) (min (downFactor r z) (position r z - position r y)) + min (l-1) (min (downFactor (swap r) x - 1)
            (position (swap r) x - position (swap r) z - (k+1))))) *
        signedGapCount r x y z k l := by
  classical
  obtain ⟨u,hu⟩ := card_pos.1 hp
  obtain ⟨hu,hu₁,hu₂⟩ := mem_filter.1 hu
  have hxy' := (gapBounds_of_extension hu hxy).1
  have hxz' := (gapBounds_of_extension hu (trans_of r hxy hyz)).1
  have hsize : intervalSize r x y ≤ k + 1 := by omega
  have hsize' : intervalSize r x z ≤ k + l + 1 := by omega
  let S := {s ∈ linearExtensions r | (position s y : ℤ) - position s x = k + 1 ∧
    (position s z : ℤ) - position s y = l}
  let T := codes r x y z k l ×ˢ
    {t ∈ linearExtensions r | (position t y : ℤ) - position t x = k ∧
      (position t z : ℤ) - position t y = l}
  have hmap : ∀ s ∈ S, ∃ p ∈ T, Trace r x y z k l s p.2 p.1 := by
    intro s hs
    obtain ⟨hs,hk',hl'⟩ := mem_filter.1 hs
    obtain ⟨t,c,ht,htk,htl,hc,h⟩ := step hs hxy hyz hl hk' hl' hsize hsize'
    exact ⟨(c,t),mem_product.2 ⟨hc,mem_filter.2 ⟨ht,htk,htl⟩⟩,h⟩
  choose! f hf he using hmap
  have hinj : Set.InjOn f ↑S := by
    intro s hs s' hs' h
    have h₁ := he s hs
    rw [h] at h₁
    exact trace_injective h₁ (he s' hs')
  have h : #S ≤ #T := card_le_card_of_injOn f hf hinj
  rw [add_assoc]
  simpa only [signedGapCount, S, T, codes, card_product, card_disjSum,
    Nat.card_Icc, Nat.add_sub_cancel] using h

/-- **Chan–Pak–Panova, Lemma 6.1.** A displacement bound for shortening
the first gap while preserving the second. -/
theorem signedGapCount_shrink_factor (hxy : r x y) (hyz : r y z) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l) :
    signedGapCount r x y z ((k : ℤ) + 1) l ≤
      (min k (downFactor (swap r) x) + min k (downFactor r z - 1) +
        min (intervalSize r x y - 1) (downFactor r y) *
          (min (l-1) (downFactor r z) + min (l-1) (downFactor (swap r) x - 1))) *
        signedGapCount r x y z k l := by
  refine (signedGapCount_shrink_factor_diff hxy hyz hl hp).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.add_le_add le_rfl
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (min_le_min_left _ (min_le_left _ _))
    (min_le_min_left _ (min_le_left _ _))

/-- **Equation (6.4)** with Lemma 6.1. The three local bounds suffice,
both for thin and for flat orders. -/
theorem signedGapCount_shrink_bounded (hxy : r x y) (hyz : r y z) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l) {b : ℕ}
    (hx : downFactor (swap r) x ≤ b) (hy : downFactor r y ≤ b) (hz : downFactor r z ≤ b) :
    signedGapCount r x y z ((k : ℤ) + 1) l ≤
      2 * b * (b+1) * signedGapCount r x y z k l := by
  refine (signedGapCount_shrink_factor hxy hyz hl hp).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ b+b + b*(b+b) := by
      apply Nat.add_le_add (Nat.add_le_add (min_le_of_right_le hx) (min_le_of_right_le (by omega)))
      apply Nat.mul_le_mul (min_le_of_right_le hy)
      exact Nat.add_le_add (min_le_of_right_le hz) (min_le_of_right_le (by omega))
    _ = 2 * b * (b+1) := by ring

/-- **Equation (6.1)** with Lemma 6.1. On the support of the gap
distribution shortening the first gap costs a factor at most `2*k*l`. -/
theorem signedGapCount_shrink (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l) :
    signedGapCount r x y z ((k : ℤ) + 1) l ≤ 2 * k * l * signedGapCount r x y z k l := by
  have hko : (0 : ℤ) < k := by omega
  have hlo : (0 : ℤ) < l := by omega
  obtain ⟨ha,hbounds,_⟩ := (signedGapCount_pos_iff_unrestricted r x y z hko hlo).mp hp
  obtain ⟨hp₀, hxy, hyz, _, _⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hko hlo] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0:ℤ) < (k : ℤ) + 1 by omega) hlo]
  refine (signedGapCount_shrink_factor hxy hyz hl hp).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ k+k + k*((l-1)+(l-1)) := by
      apply Nat.add_le_add (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
      have := hbounds.1
      exact Nat.mul_le_mul (min_le_of_left_le (by omega))
        (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
    _ = 2 * k * l := by
      conv => rhs; rw [← Nat.sub_add_cancel hl]
      ring

end TopComb.PosetSorting
