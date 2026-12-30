module

public import TopComb.PosetSorting.CrossProductSupport

/-!
# Cross-product equality in the vanishing case

If the two outer counts vanish but both diagonal counts are positive, the support bounds
force every point to be comparable with the middle mark after adding the two comparisons.
Two extensions can then exchange their portions above this mark. This involution proves
the cross-product equality directly on pairs of extensions.

## References

* S. H. Chan, I. Pak, G. Panova, *On the cross-product conjecture for the number of linear
  extensions*, arXiv:2306.09240, Lemma 4.4 and Theorem 1.2, equation (1.4).
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s t : X → X → Prop} {x y z : X}

namespace CrossProduct

variable (hc : ∀ a, r a y ∨ r y a)

open Classical in
private noncomputable def splice (r : X → X → Prop) (y : X) (s t : X → X → Prop)
    (a b : X) : Prop := if r b y then s a b else t a b

omit [Fintype X] in
private theorem splice_left (h : r x y) : splice r y s t z x ↔ s z x := by
  simp [splice, h]

omit [Fintype X] in
private theorem splice_right (h : ¬ r x y) : splice r y s t z x ↔ t z x := by
  simp [splice, h]

omit [Fintype X] in
private theorem splice_twice (r : X → X → Prop) (y : X) (s t : X → X → Prop) :
    splice r y (splice r y s t) (splice r y t s) = s := by
  ext a b
  by_cases h : r b y <;> simp [splice, h]

variable [IsPartialOrder X r]

include hc in
private theorem lower_closed (hs : s ∈ linearExtensions r) {a b : X}
    (hab : s a b) (hb : r b y) : r a y := by
  obtain ⟨hlin, hs⟩ := mem_linearExtensions.1 hs
  rcases hc a with h | h
  · exact h
  · exact (antisymm_of s hab (hs _ _ (trans_of r hb h))).symm ▸ hb

include hc in
private theorem splice_mem (hs : s ∈ linearExtensions r) (ht : t ∈ linearExtensions r) :
    splice r y s t ∈ linearExtensions r := by
  obtain ⟨hs', hsle⟩ := mem_linearExtensions.1 hs
  obtain ⟨ht', htle⟩ := mem_linearExtensions.1 ht
  have cross {a b} (ha : r a y) (hb : ¬ r b y) : r a b :=
    trans_of r ha ((hc b).resolve_left hb)
  refine mem_linearExtensions.2 ⟨?_, ?_⟩
  · refine { refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }
    · intro a
      by_cases h : r a y
      · exact (splice_left h).2 (refl_of s a)
      · exact (splice_right h).2 (refl_of t a)
    · intro a b c hab hbc
      by_cases h : r c y
      · have hbc' := (splice_left h).1 hbc
        have hb := lower_closed hc hs hbc' h
        exact (splice_left h).2 (trans_of s ((splice_left hb).1 hab) hbc')
      · refine (splice_right h).2 ?_
        by_cases hb : r b y
        · have ha := lower_closed hc hs ((splice_left hb).1 hab) hb
          exact htle _ _ (cross ha h)
        · exact trans_of t ((splice_right hb).1 hab) ((splice_right h).1 hbc)
    · intro a b hab hba
      by_cases hb : r b y
      · have ha := lower_closed hc hs ((splice_left hb).1 hab) hb
        exact antisymm_of s ((splice_left hb).1 hab) ((splice_left ha).1 hba)
      · have ha : ¬ r a y := fun h => hb (lower_closed hc hs ((splice_left h).1 hba) h)
        exact antisymm_of t ((splice_right hb).1 hab) ((splice_right ha).1 hba)
    · intro a b
      by_cases ha : r a y <;> by_cases hb : r b y
      · rw [splice_left hb, splice_left ha]
        exact total_of s _ _
      · exact .inl ((splice_right hb).2 (htle _ _ (cross ha hb)))
      · exact .inr ((splice_right ha).2 (htle _ _ (cross hb ha)))
      · rw [splice_right hb, splice_right ha]
        exact total_of t _ _
  · intro a b h
    by_cases hb : r b y
    · exact (splice_left hb).2 (hsle _ _ h)
    · exact (splice_right hb).2 (htle _ _ h)

include hc in
private theorem fixed_position (hs : s ∈ linearExtensions r) : position s y = position r y := by
  classical
  unfold position
  congr 1
  refine filter_congr fun a _ => ?_
  exact ⟨fun h => lower_closed hc hs h (refl_of r _), (mem_linearExtensions.1 hs).2 _ _⟩

private noncomputable def fiber (r : X → X → Prop) (x y z : X) (k l : ℤ) :=
  {s ∈ linearExtensions r | (position s y : ℤ) - position s x = k ∧
    (position s z : ℤ) - position s y = l}

include hc in
private theorem splice_fiber (hx : r x y) (hz : ¬ r z y) {k l p q : ℤ}
    (hs : s ∈ fiber r x y z k l) (ht : t ∈ fiber r x y z p q) :
    splice r y s t ∈ fiber r x y z k q := by
  classical
  obtain ⟨hs, hk, _⟩ := mem_filter.1 hs
  obtain ⟨ht, _, hq⟩ := mem_filter.1 ht
  have hm := splice_mem hc hs ht
  have hx' : position (splice r y s t) x = position s x := by
    unfold position
    congr 1
    exact filter_congr fun _ _ => splice_left hx
  have hz' : position (splice r y s t) z = position t z := by
    unfold position
    congr 1
    exact filter_congr fun _ _ => splice_right hz
  refine mem_filter.2 ⟨hm, ?_⟩
  rw [hx', hz', fixed_position hc hm]
  rw [fixed_position hc hs] at hk
  rw [fixed_position hc ht] at hq
  exact ⟨hk, hq⟩

end CrossProduct

open CrossProduct in
/-- If every point is comparable to the middle mark, all two-by-two minors of the
gap table for a triple straddling that mark are zero. -/
theorem signedGapCount_mul_eq_of_comparable [IsPartialOrder X r]
    (hc : ∀ a, r a y ∨ r y a) (hx : r x y) (hz : ¬ r z y) (k l p q : ℤ) :
    signedGapCount r x y z k l * signedGapCount r x y z p q =
      signedGapCount r x y z k q * signedGapCount r x y z p l := by
  change #(fiber r x y z k l) * #(fiber r x y z p q) =
    #(fiber r x y z k q) * #(fiber r x y z p l)
  rw [← card_product, ← card_product]
  refine card_bij' (fun e _ => (splice r y e.1 e.2, splice r y e.2 e.1))
    (fun e _ => (splice r y e.1 e.2, splice r y e.2 e.1)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨h₁, h₂⟩ := mem_product.1 he
    exact mem_product.2 ⟨splice_fiber hc hx hz h₁ h₂, splice_fiber hc hx hz h₂ h₁⟩
  · intro e he
    obtain ⟨h₁, h₂⟩ := mem_product.1 he
    exact mem_product.2 ⟨splice_fiber hc hx hz h₁ h₂, splice_fiber hc hx hz h₂ h₁⟩
  · intro e _
    simp only [splice_twice]
  · intro e _
    simp only [splice_twice]

variable [IsPartialOrder X r] {k l : ℤ}

private theorem comparable_of_position_sum
    (h : Fintype.card X + 1 ≤ position r y + position (swap r) y) :
    ∀ a, r a y ∨ r y a := by
  classical
  let S := univ.filter fun a => r a y
  let T := univ.filter fun a => swap r a y
  have hi : S ∩ T = {y} := by
    ext a
    simp only [S, T, mem_inter, mem_filter_univ, mem_singleton, swap]
    exact ⟨fun h => antisymm_of r h.1 h.2, by rintro rfl; exact ⟨refl_of r _, refl_of r _⟩⟩
  have hsum := card_union_add_card_inter S T
  rw [hi, card_singleton] at hsum
  change Fintype.card X + 1 ≤ #S + #T at h
  have hu : S ∪ T = univ :=
    (card_eq_iff_eq_univ _).1 (le_antisymm (card_le_univ _) (by omega))
  intro a
  have ha : a ∈ S ∪ T := hu.symm ▸ mem_univ a
  simpa only [S, T, mem_union, mem_filter_univ, swap] using ha

/-- Lemma 4.4 for a marked chain. The zero assumptions force equality in the bound on
the combined size of the principal ideal and principal filter of the middle point. -/
theorem crossProduct_eq_of_zero_chain (hxy : r x y) (hyz : r y z) (hne : x ≠ y) (hne' : y ≠ z)
    (h₁ : signedGapCount r x y z k (l + 2) = 0) (h₂ : signedGapCount r x y z (k + 2) l = 0)
    (hp : 0 < signedGapCount r x y z k l * signedGapCount r x y z (k + 1) (l + 1)) :
    signedGapCount r x y z (k + 1) l * signedGapCount r x y z k (l + 1) =
      signedGapCount r x y z k l * signedGapCount r x y z (k + 1) (l + 1) := by
  have hiff := signedGapCount_pos_iff hxy hyz hne hne'
  have hlo := (hiff k l).1 (Nat.pos_of_mul_pos_right hp)
  have hhi := (hiff (k + 1) (l + 1)).1 (Nat.pos_of_mul_pos_left hp)
  have h₃ := mt (hiff k (l + 2)).2 (not_lt_of_ge h₁.le)
  have h₄ := mt (hiff (k + 2) l).2 (not_lt_of_ge h₂.le)
  have hc : ∀ a, r a y ∨ r y a := by
    apply comparable_of_position_sum
    unfold GapBounds at hlo hhi h₃ h₄
    omega
  rw [mul_comm]
  exact signedGapCount_mul_eq_of_comparable hc hxy (fun h => hne' (antisymm_of r hyz h))
    k (l + 1) (k + 1) l

/-- Theorem 1.2, equation (1.4), for arbitrary marked points and positive gaps. -/
theorem crossProduct_eq_of_zero (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l)
    (h₁ : signedGapCount r x y z k (l + 2) = 0) (h₂ : signedGapCount r x y z (k + 2) l = 0)
    (hp : 0 < signedGapCount r x y z k l * signedGapCount r x y z (k + 1) (l + 1)) :
    signedGapCount r x y z (k + 1) l * signedGapCount r x y z k (l + 1) =
      signedGapCount r x y z k l * signedGapCount r x y z (k + 1) (l + 1) := by
  have h := ((signedGapCount_pos_iff_unrestricted r x y z hk hl).1
    (Nat.pos_of_mul_pos_right hp)).1
  obtain ⟨hp', hxy, hyz, hne, hne'⟩ := chainOrder_spec h
  have hh {a b : ℤ} (ha : 0 < a) (hb : 0 < b) := signedGapCount_chainOrder h.1 z ha hb
  have hk' : 0 < k + 1 := by omega
  have hl' : 0 < l + 1 := by omega
  rw [← hh hk (show 0 < l + 2 by omega)] at h₁
  rw [← hh (show 0 < k + 2 by omega) hl] at h₂
  rw [← hh hk hl, ← hh hk' hl'] at hp
  rw [← hh hk' hl, ← hh hk hl', ← hh hk hl, ← hh hk' hl']
  exact crossProduct_eq_of_zero_chain hxy hyz hne hne' h₁ h₂ hp

end TopComb.PosetSorting
