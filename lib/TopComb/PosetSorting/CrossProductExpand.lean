module

public import TopComb.PosetSorting.CrossProductShrinkSlides
public import TopComb.PosetSorting.CrossProductSupport

/-!
# Increasing the first gap of a linear extension

If the first mark can move one place earlier, we move the last preceding
incomparable point across it. Otherwise both later marks have room to move
one place later. The first slide at the middle mark either shifts both
of them or stops inside the second gap. In the latter case a further
slide at the last mark restores the length of the second gap.

## References

* S. H. Chan, I. Pak, G. Panova, *On the cross-product conjecture for the
  number of linear extensions*, arXiv:2306.09240, Lemma 6.2 and (6.2).
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s t : X → X → Prop} {x y z : X} {k l m : ℕ}

namespace CrossProduct.Expand

/-- One displacement for a slide at the first or middle mark, or two
displacements for consecutive slides at the middle and last marks. -/
private abbrev Code (r : X → X → Prop) (x y z : X) (m l : ℕ) :=
  Fin (downFactor r x) ⊕ Fin (downFactor (swap r) y - l) ⊕
    Fin m × Fin (downFactor (swap r) z)

private theorem card_bound {A B : Type*} [Fintype B]
    (S T : Finset A) (R : A → A → B → Prop)
    (hm : ∀ s ∈ S, ∃ c t, t ∈ T ∧ R s t c)
    (hu : ∀ {s s' t c}, R s t c → R s' t c → s = s') :
    #S ≤ Fintype.card B * #T := by
  have h (s : S) : ∃ f : B × T, R s f.2 f.1 := by
    obtain ⟨c, t, ht, he⟩ := hm s s.property
    exact ⟨(c, ⟨t, ht⟩), he⟩
  let f (s : S) := Classical.choose (h s)
  have hf (s : S) : R s (f s).2 (f s).1 := Classical.choose_spec (h s)
  have hinj : Injective f := by
    intro s s' he
    apply Subtype.ext
    exact hu (hf s) (by rw [he]; exact hf s')
  simpa only [Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_injective f hinj

/-- Having a realization of the longer gap gives upper bounds on the two
later ranks in every word with the first mark in its earliest position. -/
private theorem room (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l) :
    position r x + k + position (swap r) y ≤ Fintype.card X ∧
    position r x + k + l + position (swap r) z ≤ Fintype.card X := by
  obtain ⟨u, hu⟩ := card_pos.mp hp
  obtain ⟨hu, hxy, hyz⟩ := mem_filter.mp hu
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.mp hu
  have hx := position_mono_rel hsub x
  have hsub' : ∀ a b, swap r a b → swap u a b := fun a b => hsub b a
  have hy := position_mono_rel hsub' y
  have hz := position_mono_rel hsub' z
  have hy' := position_add_swap u y
  have hz' := position_add_swap u z
  omega

private theorem size [IsPartialOrder X r] (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l) :
    downFactor r x + (downFactor (swap r) y - 1 +
      min (l - 1) (downFactor (swap r) y) * downFactor (swap r) z) ≤ Fintype.card X * l := by
  have : IsPartialOrder X (swap r) := partial_swap
  obtain ⟨hy,hz⟩ := room hp
  have hxy : downFactor r x + (downFactor (swap r) y - 1) ≤ Fintype.card X := by
    have := downFactor_le_position r x
    have := downFactor_le_position (swap r) y
    omega
  have hz' : downFactor (swap r) z ≤ Fintype.card X :=
    (downFactor_le_position _ z).trans (by omega)
  have he : Fintype.card X + (l - 1) * Fintype.card X = Fintype.card X * l := by
    rw [add_comm, ← Nat.succ_mul, show (l - 1).succ = l by omega, mul_comm]
  rw [← add_assoc, ← he]
  exact Nat.add_le_add hxy (Nat.mul_le_mul (min_le_left _ _) hz')


private def Encodes (s t : X → X → Prop) : Code r x y z m l → Prop
  | .inl i => RightStep r s t x (i.val + 1)
  | .inr (.inl j) => LeftStep r s t y (j.val + l + 1)
  | .inr (.inr (j, k)) =>
    ∃ u, LeftStep r s u y (j.val + 1) ∧ LeftStep r u t z (k.val + 1)

private theorem unique {s' : X → X → Prop} {c : Code r x y z m l}
    (h : Encodes s t c) (h' : Encodes s' t c) : s = s' := by
  rcases c with i | j | ⟨j,k⟩
  · exact RightStep.uniq h h'
  · exact LeftStep.uniq h h'
  · obtain ⟨u, hu, ht⟩ := h
    obtain ⟨u', hu', ht'⟩ := h'
    obtain rfl := ht.uniq ht'
    exact hu.uniq hu'

variable [IsPartialOrder X r]

private theorem increase (hyz : r y z) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l)
    (hm : ∀ {s u d}, LeftStep r s u y d → position s y + d < position s z →
      (position s z : ℤ) - position s y = l → d ≤ m)
    (hs : s ∈ linearExtensions r)
    (hxy : (position s y : ℤ) - position s x = k)
    (hyz' : (position s z : ℤ) - position s y = l) :
    ∃ (c : Code r x y z m l) (t : X → X → Prop), t ∈ linearExtensions r ∧
      (position t y : ℤ) - position t x = (k : ℤ) + 1 ∧
      (position t z : ℤ) - position t y = l ∧ Encodes s t c := by
  by_cases hx : position r x < position s x
  · obtain ⟨t, d, h⟩ := rightStep_of_lt hs hx
    have hd := h.pos
    have hd' := h.bound
    refine ⟨.inl ⟨d - 1, by omega⟩, t, h.ht, ?_, ?_, ?_⟩
    · have hx' := h.move
      rw [h.after (show position s x < position s y by omega)]
      omega
    · rw [h.after (show position s x < position s z by omega),
        h.after (show position s x < position s y by omega)]
      exact hyz'
    · change RightStep r s t x (d - 1 + 1)
      rwa [show d - 1 + 1 = d by omega]
  obtain ⟨hy, hz⟩ := room hp
  have := (mem_linearExtensions.mp hs).1
  have hys := position_add_swap s y
  obtain ⟨u, d, h⟩ := leftStep_of_lt hs (x := y) (by omega)
  have hd := h.pos
  have hd' := h.bound
  have hux := h.before (show position s x < position s y by omega)
  have huy := h.move
  have hne : position s y + d ≠ position s z := fun he => h.not_rel he hyz
  rcases lt_or_gt_of_ne hne with he|he
  · have huz := h.after he
    have := (mem_linearExtensions.mp h.ht).1
    have hzu := position_add_swap u z
    obtain ⟨t, e, h'⟩ := leftStep_of_lt h.ht (x := z) (by omega)
    have hdm := hm h he hyz'
    have he₁ := h'.pos
    have he₂ := h'.bound
    refine ⟨.inr (.inr (⟨d - 1, by omega⟩, ⟨e - 1, by omega⟩)), t, h'.ht, ?_, ?_, ?_⟩
    · rw [h'.before (show position u y < position u z by omega),
        h'.before (show position u x < position u z by omega)]
      omega
    · rw [h'.move, h'.before (show position u y < position u z by omega)]
      omega
    · refine ⟨u, ?_, ?_⟩
      · change LeftStep r s u y (d - 1 + 1)
        rwa [show d - 1 + 1 = d by omega]
      · change LeftStep r u t z (e - 1 + 1)
        rwa [show e - 1 + 1 = e by omega]
  · have huz := h.between (by omega) he
    refine ⟨.inr (.inl ⟨d - (l+1), by omega⟩), u, h.ht, by omega, by omega, ?_⟩
    change LeftStep r s u y (d - (l+1) + l + 1)
    rwa [show d - (l+1) + l + 1 = d by omega]

end CrossProduct.Expand

variable [IsPartialOrder X r]

open CrossProduct CrossProduct.Expand in
/-- A bound for increasing the first gap with a separate limit on slides
at the middle mark that stop strictly before the last mark. -/
theorem signedGapCount_expand_factor_of_inside_diff (hyz : r y z) (hk : 0 < k) (hl : 0 < l)
    (hm : ∀ {s u d}, LeftStep r s u y d → position s y + d < position s z →
      (position s z : ℤ) - position s y = l → d ≤ m)
    (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l) :
    signedGapCount r x y z k l ≤
      (downFactor r x + (downFactor (swap r) y - l) +
        m * downFactor (swap r) z) *
        signedGapCount r x y z ((k : ℤ) + 1) l := by
  unfold signedGapCount
  rw [add_assoc]
  let R (s t : X → X → Prop) (c : Code r x y z m l) := Encodes s t c
  have h (S T : Finset (X → X → Prop))
      (hm : ∀ s ∈ S, ∃ c t, t ∈ T ∧ R s t c) :
      #S ≤ (downFactor r x + (downFactor (swap r) y - l +
        m * downFactor (swap r) z)) * #T := by
    simpa only [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
      card_bound S T R hm unique
  apply h
  intro s hs
  obtain ⟨hs, h₁, h₂⟩ := mem_filter.mp hs
  obtain ⟨c, t, ht, g₁, g₂, hc⟩ := increase hyz hk hl hp hm hs h₁ h₂
  exact ⟨c, t, mem_filter.mpr ⟨ht, g₁, g₂⟩, hc⟩

open CrossProduct in
/-- A bound for increasing the first gap with a separate limit on slides
at the middle mark that stop strictly before the last mark. -/
theorem signedGapCount_expand_factor_of_inside (hyz : r y z) (hk : 0 < k) (hl : 0 < l)
    (hm : ∀ {s u d}, LeftStep r s u y d → position s y + d < position s z →
      (position s z : ℤ) - position s y = l → d ≤ m)
    (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l) :
    signedGapCount r x y z k l ≤
      (downFactor r x + (downFactor (swap r) y - 1) +
        m * downFactor (swap r) z) *
        signedGapCount r x y z ((k : ℤ) + 1) l := by
  refine (signedGapCount_expand_factor_of_inside_diff hyz hk hl hm hp).trans
    (Nat.mul_le_mul_right _ ?_)
  exact Nat.add_le_add (Nat.add_le_add le_rfl (by omega)) le_rfl

/-- **Lemma 6.2**. When the middle mark precedes the last one in the order,
the displacements of the slides bound the ratio for increasing the first gap. -/
theorem signedGapCount_expand_factor (hyz : r y z) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l) :
    signedGapCount r x y z k l ≤
      (downFactor r x + (downFactor (swap r) y - 1) +
        min (l - 1) (downFactor (swap r) y) * downFactor (swap r) z) *
        signedGapCount r x y z ((k : ℤ) + 1) l := by
  refine signedGapCount_expand_factor_of_inside hyz hk hl ?_ hp
  intro s u d hs he hgap
  exact le_min (by omega) hs.bound

/-- **Equation (6.2)** of Chan–Pak–Panova with Lemma 6.2. This bound
holds for all triples of marks and all positive gaps, including `k = 1`. -/
theorem signedGapCount_expand (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z ((k : ℤ) + 1) l) :
    signedGapCount r x y z k l ≤
      Fintype.card X * l * signedGapCount r x y z ((k : ℤ) + 1) l := by
  have hlo : (0 : ℤ) < l := by omega
  have hko : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have ha := ((signedGapCount_pos_iff_unrestricted r x y z hko hlo).mp hp).1
  obtain ⟨hp₀, _, hyz, _, _⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hko hlo] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k by omega) hlo]
  refine (signedGapCount_expand_factor hyz hk hl hp).trans (Nat.mul_le_mul_right _ ?_)
  rw [add_assoc]
  exact CrossProduct.Expand.size hl hp

end TopComb.PosetSorting
