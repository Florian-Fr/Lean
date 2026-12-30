module

public import TopComb.PosetSorting.CrossProductSupport
public import TopComb.PosetSorting.CrossProductShrinkSlides
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Choose

/-!
# Transferring a position between two gaps

Consider a linear extension with gaps `k+1,l+1` between three marks `x,y,z`.
Moving a point across the middle mark can give the desired gaps `k,l+2`
in one step. If that move starts before `x`, one further slide corrects
the first gap. If no such move is possible, one can move the third mark
later and then correct the first gap. The directions and displacements of
the slides determine the original extension.

## References

* S. H. Chan, I. Pak and G. Panova, *On the cross-product conjecture for the
  number of linear extensions*, arXiv:2306.09240, Section 5.3.
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s t : X → X → Prop} {x y z : X} {k l : ℕ}

namespace CrossProduct.Transfer

private abbrev Label := ℕ ⊕ (ℕ × (ℕ ⊕ ℕ))

private noncomputable def labels (r : X → X → Prop) (x y z : X) (k : ℕ) : Finset Label :=
  (Icc 1 (min k (downFactor r y))).disjSum
    ((Icc 1 (min k (downFactor (swap r) x))) ×ˢ
      (Icc 1 (downFactor r y)).disjSum (Icc 1 (downFactor (swap r) z)))

variable [IsPartialOrder X r]

/-- A gap wider than the closed interval leaves room for a slide.
If every point in the gap lies below `y`, one must be incomparable with `x`. -/
private theorem free_point (hs : s ∈ linearExtensions r) (hxy : r x y)
    (hsize : intervalSize r x y + position s x ≤ position s y)
    (hall : ∀ b, position s x < position s b → position s b < position s y → r b y) :
    ∃ a, position s x < position s a ∧ position s a < position s y ∧ ¬ r x a := by
  classical
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.1 hs
  by_contra h
  have hincl : intervalSize s x y ≤ intervalSize r x y := by
    unfold intervalSize
    apply card_le_card
    intro b hb
    rw [mem_filter_univ] at hb ⊢
    by_cases hbx : x = b
    · subst b
      exact ⟨refl_of r _, hxy⟩
    by_cases hby : b = y
    · subst b
      exact ⟨hxy, refl_of r _⟩
    have h₁ := position_add_one_le hb.1 hbx
    have h₂ := position_add_one_le hb.2 hby
    exact ⟨Classical.byContradiction (fun hn => h ⟨b,h₁,h₂,hn⟩),hall b h₁ h₂⟩
  have := intervalSize_linear (hsub _ _ hxy)
  omega

omit [IsPartialOrder X r] in
private theorem all_before (hs : s ∈ linearExtensions r) (h : position s y ≤ position r y)
    {a : X} (ha : position s a < position s y) : r a y := by
  classical
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.1 hs
  have he : (univ.filter fun b => r b y) = (univ.filter fun b => s b y) := by
    apply eq_of_subset_of_card_le _ h
    intro b hb
    rw [mem_filter_univ] at hb ⊢
    exact hsub _ _ hb
  suffices h : a ∈ (univ.filter fun b => r b y) by exact (mem_filter_univ a).mp h
  rw [he, mem_filter_univ]
  rcases total_of s a y with h | h
  · exact h
  have hne : y ≠ a := by rintro rfl; exact lt_irrefl _ ha
  have := position_add_one_le h hne
  omega

private def Trace (r : X → X → Prop) (x y z : X) (s t : X → X → Prop) : Label → Prop
  | .inl d => RightStep r s t y d
  | .inr (e,.inl d) => ∃ u, RightStep r s u y d ∧ LeftStep r u t x e
  | .inr (e,.inr d) => ∃ u, LeftStep r s u z d ∧ LeftStep r u t x e

omit [IsPartialOrder X r] in
private theorem trace_injective {s' : X → X → Prop} {a : Label}
    (h : Trace r x y z s t a) (h' : Trace r x y z s' t a) : s = s' := by
  rcases a with d | ⟨e, d | d⟩
  · exact RightStep.uniq h h'
  · obtain ⟨u,hs,hu⟩ := h
    obtain ⟨v,hs',hv⟩ := h'
    obtain rfl := hu.uniq hv
    exact hs.uniq hs'
  · obtain ⟨u,hs,hu⟩ := h
    obtain ⟨v,hs',hv⟩ := h'
    obtain rfl := hu.uniq hv
    exact hs.uniq hs'


private theorem step (hs : s ∈ linearExtensions r) (hxy : r x y)
    (hk : (position s y : ℤ) - position s x = k + 1)
    (hl : (position s z : ℤ) - position s y = l + 1)
    (hsize : intervalSize r x y ≤ k + 1)
    (hub : position r y + (l+2) + position (swap r) z ≤ Fintype.card X + 1) :
    ∃ t a, t ∈ linearExtensions r ∧ (position t y : ℤ) - position t x = k ∧
      (position t z : ℤ) - position t y = l + 2 ∧
      a ∈ labels r x y z k ∧ Trace r x y z s t a := by
  rcases lt_or_ge (position r y) (position s y) with hyv | hyv
  · obtain ⟨u,d,hsu⟩ := rightStep_of_lt hs hyv
    have hy := hsu.move
    have hz := hsu.after (a := z) (by omega)
    by_cases hd : d ≤ k
    · have hx := hsu.before (a := x) (by omega)
      refine ⟨u,.inl d,hsu.ht,by omega,by omega,?_,hsu⟩
      rw [labels, inl_mem_disjSum, mem_Icc]
      exact ⟨hsu.pos, le_min hd hsu.bound⟩
    · have hne : position s x + d ≠ position s y := fun h => hsu.not_rel h hxy
      have hx := hsu.between (a := x) (by omega) (by omega)
      obtain ⟨a,ha,hb,hn⟩ := free_point hs hxy (by omega)
        (fun b h₁ h₂ => hsu.covered (by omega) h₂.le)
      have hu := hsu.between (a := a) (by omega) hb.le
      obtain ⟨t,e,hut,he⟩ := leftStep_of_after hsu.ht
        (x := x) (u := a) (by omega) hn
      have hx' := hut.move
      have hy' := hut.after (a := y) (by omega)
      have hz' := hut.after (a := z) (by omega)
      refine ⟨t,.inr (e,.inl d),hut.ht,by omega,by omega,?_,u,hsu,hut⟩
      rw [labels, inr_mem_disjSum, mem_product, mem_Icc, inl_mem_disjSum, mem_Icc]
      exact ⟨⟨hut.pos,le_min (by omega) hut.bound⟩,hsu.pos,hsu.bound⟩
  · have := (mem_linearExtensions.1 hs).1
    have hz := position_add_swap s z
    obtain ⟨u,d,hsu⟩ := leftStep_of_lt hs
      (x := z) (by omega)
    have hz' := hsu.move
    have hy := hsu.before (a := y) (by omega)
    have hx := hsu.before (a := x) (by omega)
    obtain ⟨a,ha,hb,hn⟩ := free_point hs hxy (by omega)
      (fun _ _ hb => all_before hs hyv hb)
    have hu := hsu.before (a := a) (by omega)
    obtain ⟨t,e,hut,he⟩ := leftStep_of_after hsu.ht
      (x := x) (u := a) (by omega) hn
    have hx' := hut.move
    have hy' := hut.after (a := y) (by omega)
    have hz'' := hut.after (a := z) (by omega)
    refine ⟨t,.inr (e,.inr d),hut.ht,by omega,by omega,?_,u,hsu,hut⟩
    rw [labels, inr_mem_disjSum, mem_product, mem_Icc, inr_mem_disjSum, mem_Icc]
    exact ⟨⟨hut.pos,le_min (by omega) hut.bound⟩,hsu.pos,hsu.bound⟩


omit [IsPartialOrder X r] in
private theorem last_bound (hp : 0 < signedGapCount r x y z k (l + 2)) :
    position r y + (l+2) + position (swap r) z ≤ Fintype.card X + 1 := by
  obtain ⟨u, hu⟩ := card_pos.1 hp
  obtain ⟨hu,_,hl⟩ := mem_filter.1 hu
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.1 hu
  have := position_mono_rel hsub y
  have := position_mono_rel (r := swap r) (s := swap u) (fun _ _ h => hsub _ _ h) z
  have := position_add_swap u z
  omega

end CrossProduct.Transfer

open CrossProduct.Transfer

variable [IsPartialOrder X r]

/-- A displacement bound for transferring one slot from the first gap to the
second. In the two-slide cases the displacement across `x` is at most `k`. -/
theorem signedGapCount_transfer_factor (hxy : r x y)
    (hp : 0 < signedGapCount r x y z k (l + 2)) :
    signedGapCount r x y z (k + 1) (l + 1) ≤
      (min k (downFactor r y) +
        min k (downFactor (swap r) x) * (downFactor r y + downFactor (swap r) z)) *
        signedGapCount r x y z k (l + 2) := by
  classical
  have hub := last_bound hp
  have hsize : intervalSize r x y ≤ k + 1 := by
    obtain ⟨s, hs⟩ := card_pos.1 hp
    obtain ⟨hs,hk,_⟩ := mem_filter.1 hs
    have := (gapBounds_of_extension hs hxy).1
    omega
  let S := {s ∈ linearExtensions r | (position s y : ℤ) - position s x = k + 1 ∧
    (position s z : ℤ) - position s y = l + 1}
  let T := labels r x y z k ×ˢ
    {t ∈ linearExtensions r | (position t y : ℤ) - position t x = k ∧
      (position t z : ℤ) - position t y = l + 2}
  have hmap : ∀ s ∈ S, ∃ p ∈ T, Trace r x y z s p.2 p.1 := by
    intro s hs
    obtain ⟨hs,hk,hl⟩ := mem_filter.1 hs
    obtain ⟨t,a,ht,htk,htl,ha,h⟩ := step hs hxy hk hl hsize hub
    exact ⟨(a,t),mem_product.2 ⟨ha,mem_filter.2 ⟨ht,htk,htl⟩⟩,h⟩
  choose! f hf he using hmap
  have hinj : Set.InjOn f ↑S := by
    intro s hs s' hs' h
    have h₁ := he s hs
    rw [h] at h₁
    exact trace_injective h₁ (he s' hs')
  have h : #S ≤ #T := card_le_card_of_injOn f hf hinj
  simpa only [signedGapCount, S, T, labels, card_product, card_disjSum,
    Nat.card_Icc, Nat.add_sub_cancel] using h


/-- The two simultaneously relevant factors for moves across `y` and `z`
are bounded by the sizes of disjoint principal sets. The support bound
leaves at least one slot for the first case of the injection. -/
theorem signedGapCount_transfer_chain (hxy : r x y)
    (hp : 0 < signedGapCount r x y z k (l + 2)) :
    signedGapCount r x y z (k + 1) (l + 1) ≤
      Fintype.card X * k * signedGapCount r x y z k (l + 2) := by
  have : IsPartialOrder X (swap r) := partial_swap
  have hsum : 1 + (downFactor r y + downFactor (swap r) z) ≤ Fintype.card X := by
    have h₁ := last_bound hp
    have h₂ := downFactor_le_position r y
    have h₃ := downFactor_le_position (swap r) z
    omega
  refine (signedGapCount_transfer_factor hxy hp).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ k + k * (downFactor r y + downFactor (swap r) z) :=
      Nat.add_le_add (min_le_left _ _) (Nat.mul_le_mul_right _ (min_le_left _ _))
    _ = k * (1 + (downFactor r y + downFactor (swap r) z)) := by rw [mul_add k 1, mul_one]
    _ ≤ Fintype.card X * k := by rw [mul_comm (Fintype.card X)]; exact Nat.mul_le_mul_left k hsum

/-- For arbitrary marks, transfer a slot from the first gap to the second,
assuming that the target gaps occur. -/
theorem signedGapCount_transfer (hk : 0 < k)
    (hp : 0 < signedGapCount r x y z k (l + 2)) :
    signedGapCount r x y z (k + 1) (l + 1) ≤
      Fintype.card X * k * signedGapCount r x y z k (l + 2) := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l + 2 := by omega
  have h := ((signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp).1
  obtain ⟨hpo,hxy,_,_,_⟩ := chainOrder_spec h
  rw [← signedGapCount_chainOrder h.1 z hk' hl'] at hp ⊢
  rw [← signedGapCount_chainOrder h.1 z (show (0:ℤ) < k + 1 by omega)
    (show (0:ℤ) < l + 1 by omega)]
  exact signedGapCount_transfer_chain hxy hp

/-- Transfer in the opposite direction by reversal of the order. -/
theorem signedGapCount_transfer_dual (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z (k + 2) l) :
    signedGapCount r x y z (k + 1) (l + 1) ≤
      Fintype.card X * l * signedGapCount r x y z (k + 2) l := by
  have : IsPartialOrder X (swap r) := partial_swap
  rw [← signedGapCount_dual] at hp
  rw [← signedGapCount_dual, ← signedGapCount_dual r]
  exact signedGapCount_transfer hl hp


/-- Corollary 5.4 in terms of the three displacement limits it uses. -/
theorem signedGapCount_transfer_bounded (hxy : r x y) {t : ℕ}
    (hx : downFactor (swap r) x ≤ t) (hy : downFactor r y ≤ t)
    (hz : downFactor (swap r) z ≤ t) (hp : 0 < signedGapCount r x y z k (l + 2)) :
    signedGapCount r x y z (k + 1) (l + 1) ≤
      min k t * (2*t+1) * signedGapCount r x y z k (l + 2) := by
  refine (signedGapCount_transfer_factor hxy hp).trans (Nat.mul_le_mul_right _ ?_)
  rw [mul_add (min k t) (2*t), mul_one, add_comm _ (min k t)]
  exact Nat.add_le_add (min_le_min_left k hy)
    (Nat.mul_le_mul (min_le_min_left k hx) (by omega))

end TopComb.PosetSorting
