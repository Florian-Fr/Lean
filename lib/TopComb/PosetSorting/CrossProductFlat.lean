module

public import TopComb.PosetSorting.CrossProductLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Flatness before imposing the marked chain

Forcing the three marked points into a chain preserves the gap table but
may enlarge their principal ideals and filters. We control the enlargement
by unions of the original sets. When only one of the two outer entries is
positive, the support inequalities bound the first gap in terms of the
original lower set of the middle mark. A slide stopping before the last
mark crosses only points in the original upper set of the middle mark.
The combined cost therefore still satisfies the bound for flat posets.
-/

@[expose] public section

open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapFlat
open CrossProduct

variable {X : Type*} [Fintype X] {r s t : X → X → Prop} {x y z : X} {b k l : ℕ}

theorem dual (h : GapFlat r x y z b) : GapFlat (swap r) z y x b := by
  intro a ha
  refine le_trans (card_le_card ?_) (h a (by tauto))
  intro u hu
  rw [mem_filter_univ] at hu ⊢
  exact hu.symm

private theorem union_bound {p q : X → X → Prop} (h : ∀ a, r a x → p a y ∨ q a z) :
    position r x ≤ position p y + position q z := by
  unfold position
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro a ha
  simp only [mem_union, mem_filter_univ] at ha ⊢
  exact h a ha

theorem chain_sets [IsPartialOrder X r] (ha : ¬ r y x ∧ ¬ r z y ∧ ¬ r z x) :
    let R := chainOrder r x y z
    position R x ≤ position r x ∧
    position R y ≤ position r x + position r y ∧
    position R z ≤ position R y + position r z ∧
    position (swap R) z ≤ position (swap r) z ∧
    position (swap R) y ≤ position (swap r) y + position (swap r) z ∧
    position (swap R) x ≤ position (swap r) x + position (swap R) y := by
  dsimp only
  have hyy := refl_of r y
  refine ⟨?_, union_bound ?_, union_bound ?_, ?_, union_bound ?_, union_bound ?_⟩
  · unfold position
    apply card_le_card
    intro a ht
    rw [mem_filter_univ] at ht ⊢
    simp only [chainOrder, addPair] at ht
    tauto
  · simp only [chainOrder, addPair]
    intro a ht
    tauto
  · simp only [chainOrder, addPair]
    intro a ht
    tauto
  · unfold position
    apply card_le_card
    intro a ht
    rw [mem_filter_univ] at ht ⊢
    simp only [chainOrder, addPair, swap] at ht ⊢
    tauto
  · simp only [chainOrder, addPair, swap]
    intro a ht
    tauto
  · simp only [chainOrder, addPair, swap]
    intro a ht
    tauto

variable [IsPartialOrder X r]

theorem sizes (h : GapFlat r x y z b) (a : X) (ha : a = x ∨ a = y ∨ a = z) :
    position r a ≤ b ∧ position (swap r) a ≤ b ∧
      position r a + position (swap r) a ≤ b + 1 := by
  have hp : 0 < position r a := card_pos.2 ⟨a, (mem_filter_univ _).2 (refl_of r _)⟩
  have hq : 0 < position (swap r) a := card_pos.2 ⟨a, (mem_filter_univ _).2 (refl_of r _)⟩
  have hl : position r a + position (swap r) a ≤ b + 1 := by
    unfold position
    rw [add_comm, ← card_union_add_card_inter, ← filter_and]
    apply Nat.add_le_add _ (intervalSize_self r a).le
    refine le_trans (card_le_card ?_) (h a ha)
    intro u hu
    simp only [mem_union, mem_filter_univ] at hu ⊢
    exact hu.symm
  omega


/-- A transfer estimate using flatness in the original order, without
requiring the marks to be comparable there. -/
theorem transfer_bound (h : GapFlat r x y z b) (hk : 0 < k)
    (hp : 0 < signedGapCount r x y z k (l+2)) :
    signedGapCount r x y z (k+1) (l+1) ≤
      (2*b + 3*b*(2*b+b)) * signedGapCount r x y z k (l+2) := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l+2 := by omega
  have ha := ((signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp).1
  obtain ⟨hpo,hxy,_,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k+1 by omega)
    (show (0 : ℤ) < l+1 by omega)]
  refine (signedGapCount_transfer_factor hxy hp).trans (Nat.mul_le_mul_right _ ?_)
  let R := chainOrder r x y z
  have : IsPartialOrder X (swap R) := partial_swap
  obtain ⟨_,hyr,_,hzs,hys,hxs⟩ := chain_sets ha
  have hx := h.sizes x (.inl rfl)
  have hy := h.sizes y (.inr (.inl rfl))
  have hz := h.sizes z (.inr (.inr rfl))
  have bx : downFactor (swap R) x ≤ 3*b :=
    (downFactor_le_position _ _).trans (by unfold R; omega)
  have by' : downFactor R y ≤ 2*b := (downFactor_le_position _ _).trans (by unfold R; omega)
  have bz : downFactor (swap R) z ≤ b := (downFactor_le_position _ _).trans (hzs.trans hz.2.1)
  calc
    _ ≤ 2*b + 3*b*(2*b+b) :=
      Nat.add_le_add (min_le_of_right_le by')
        (Nat.mul_le_mul (min_le_of_right_le bx) (Nat.add_le_add by' bz))
/-- A transfer estimate using flatness in the original order, without
requiring the marks to be comparable there. -/
theorem transfer (h : GapFlat r x y z b) (hk : 0 < k) (hb : 0 < b)
    (hp : 0 < signedGapCount r x y z k (l+2)) :
    signedGapCount r x y z (k+1) (l+1) ≤
      8*b*(b+1)^3 * signedGapCount r x y z k (l+2) := by
  refine (h.transfer_bound hk hp).trans (Nat.mul_le_mul_right _ ?_)
  rw [show 2*b + 3*b*(2*b+b) = b*(2+9*b) by ring, mul_comm 8, mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.zero_le (b^3)]


omit [IsPartialOrder X r] in
private theorem weak [IsLinearOrder X s] (h : s x y) : position s x ≤ position s y := by
  by_cases e : x = y
  · rw [e]
  · exact Nat.le_of_succ_le (position_add_one_le h e)

omit [IsPartialOrder X r] in
/-- If a slide at the middle mark finishes inside the second gap, each
point crossed was already above the middle mark in the original order. -/
theorem inside {d : ℕ} (h : LeftStep (chainOrder r x y z) s t y d)
    (he : position s y + d < position s z) : d ≤ position (swap r) y := by
  obtain ⟨hlin,hsub⟩ := mem_linearExtensions.1 h.hs
  obtain ⟨v,hv,_⟩ := h.witness
  have hd := h.pos
  have hyv : s y v := (total_of s y v).resolve_right fun h => by have := weak h; omega
  let A := univ.filter fun a => s y a
  let B := univ.filter fun a => s v a
  have hba : B ⊆ A := by
    intro a ha
    simp only [A, B, mem_filter_univ] at ha ⊢
    exact trans_of s hyv ha
  have hcard : #(A \ B) = d := by
    rw [card_sdiff_of_subset hba]
    change position (swap s) y - position (swap s) v = d
    have := position_add_swap s y
    have := position_add_swap s v
    omega
  rw [← hcard]
  unfold position
  apply card_le_card
  intro a ha
  simp only [A, B, mem_sdiff, mem_filter_univ] at ha ⊢
  have hav : position s a < position s v :=
    position_add_one_le ((total_of s v a).resolve_left ha.2)
      (by rintro rfl; exact ha.2 (refl_of s _))
  have hya := h.covered (weak ha.1) (by omega)
  have hn : ¬ r z a := fun hz => by
    have := weak (hsub z a (.inl (.inl hz)))
    omega
  simp only [chainOrder, addPair] at hya
  change r y a
  tauto

/-- If the gap from the middle mark to the last cannot be increased by
two places, then the first gap is short enough to fit inside the original
lower set of the middle mark. -/
theorem short (h : GapFlat r x y z b) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l)
    (h0 : signedGapCount r x y z k (l+2) = 0)
    (hd : 0 < signedGapCount r x y z (k+1) (l+1)) :
    k + position (swap r) y ≤ b := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l := by omega
  obtain ⟨ha,g₁,g₂,_⟩ := (signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp
  obtain ⟨_,_,_,g₃⟩ := (signedGapCount_pos_iff_unrestricted r x y z
    (show (0 : ℤ) < k+1 by omega) (show (0 : ℤ) < l+1 by omega)).1 hd
  obtain ⟨_,hxy,_,_,_,_⟩ := chain_sets ha
  have hx := position_mono_rel (s := chainOrder r x y z)
    (r := r) (fun _ _ h => .inl (.inl h)) x
  have hy := (h.sizes y (.inr (.inl rfl))).2.2
  by_contra! hlt
  apply Nat.ne_of_gt _ h0
  apply (signedGapCount_pos_iff_unrestricted r x y z hk' (show (0 : ℤ) < l+2 by omega)).2
  refine ⟨ha,g₁,?_,?_⟩ <;> unfold GapBounds at * <;> omega


private theorem shrink (h : GapFlat r x y z b) (hk : 0 < k) (hl : 0 < l)
    (hb : 0 < b) (hp : 0 < signedGapCount r x y z k l) :
    signedGapCount r x y z (k+1) l ≤ 4*(b+1)*k * signedGapCount r x y z k l := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l := by omega
  obtain ⟨ha,g₁,_,_⟩ := (signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp
  obtain ⟨hpo,hxy,hyz,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k+1 by omega) hl']
  refine (signedGapCount_shrink_factor hxy hyz hl hp).trans (Nat.mul_le_mul_right _ ?_)
  let R := chainOrder r x y z
  have : IsPartialOrder X (swap R) := partial_swap
  have hsum : downFactor R z + downFactor (swap R) x ≤ 3*(b+1) := by
    refine (Nat.add_le_add (downFactor_le_position _ _) (downFactor_le_position _ _)).trans ?_
    obtain ⟨_,hyr,hzr,_,hys,hxs⟩ := chain_sets ha
    have hx := (h.sizes x (.inl rfl)).2.2
    have hy := (h.sizes y (.inr (.inl rfl))).2.2
    have hz := (h.sizes z (.inr (.inr rfl))).2.2
    unfold R
    omega
  have hi : intervalSize R x y - 1 ≤ k := by
    unfold R
    unfold GapBounds at g₁
    omega
  calc
    _ ≤ k+k + k*(3*(b+1)) := by
      apply Nat.add_le_add (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
      apply Nat.mul_le_mul (min_le_of_left_le hi)
      refine le_trans ?_ hsum
      exact Nat.add_le_add (min_le_right _ _) (min_le_of_right_le (Nat.sub_le _ _))
    _ ≤ 4*(b+1)*k := by nlinarith [Nat.mul_le_mul_left k hb]

private theorem expand (h : GapFlat r x y z b) (hl : 0 < l)
    (hq : 0 < signedGapCount r x y z (k+2) l) :
    signedGapCount r x y z (k+1) l ≤
      (position (swap r) y + 2)*(b+1) * signedGapCount r x y z (k+2) l := by
  have hk' : (0 : ℤ) < k+2 := by omega
  have hl' : (0 : ℤ) < l := by omega
  have ha := ((signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hq).1
  obtain ⟨hpo,_,hyz,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hq ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k+1 by omega) hl']
  rw [show (k:ℤ)+2 = ((k+1 : ℕ) : ℤ)+1 by omega] at hq ⊢
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
  refine (signedGapCount_expand_factor_of_inside (m := position (swap r) y)
    hyz (Nat.succ_pos k) hl (fun hs he _ => inside hs he) hq).trans (Nat.mul_le_mul_right _ ?_)
  let R := chainOrder r x y z
  have : IsPartialOrder X (swap R) := partial_swap
  obtain ⟨hxr,_,_,hzs,hys,_⟩ := chain_sets ha
  have hx : downFactor R x ≤ b :=
    (downFactor_le_position _ _).trans (hxr.trans (h.sizes x (.inl rfl)).1)
  have hz := (h.sizes z (.inr (.inr rfl))).2.1
  have hz' : downFactor (swap R) z ≤ b := (downFactor_le_position _ _).trans (hzs.trans hz)
  have hy : downFactor (swap R) y ≤ position (swap r) y + b :=
    (downFactor_le_position _ _).trans (hys.trans (Nat.add_le_add_left hz _))
  calc
    _ ≤ b + (position (swap r) y + b) + position (swap r) y * b :=
      Nat.add_le_add (Nat.add_le_add hx ((Nat.sub_le _ _).trans hy))
        (Nat.mul_le_mul_left _ hz')
    _ ≤ (position (swap r) y + 2)*(b+1) := by nlinarith


private theorem product {c : ℕ} (hk : 0 < k) (hc : 0 < c) (h : k+c ≤ b) :
    4*(b+1)*k * ((c+2)*(b+1)) ≤ 2*b*(b+1)^3 := by
  have hk' : 3*k ≤ k*k + 2 := by
    by_cases h₁ : k = 1
    · subst k
      decide
    have h₂ : 2 ≤ k := by omega
    nlinarith
  have hc' : 2 ≤ c*c+c := by nlinarith
  have h' : 2*k*(c+2) ≤ b*(b+1) := by
    refine le_trans ?_ (Nat.mul_le_mul h (Nat.add_le_add_right h 1))
    nlinarith
  calc
    _ = 2*(b+1)^2 * (2*k*(c+2)) := by ring
    _ ≤ 2*(b+1)^2 * (b*(b+1)) := Nat.mul_le_mul_left _ h'
    _ = 2*b*(b+1)^3 := by ring

/-- The one-sided square estimate for flat posets when exactly one outer
entry vanishes. Flatness is imposed before adjoining the marked chain. -/
theorem sq_le (h : GapFlat r x y z b) (hk : 0 < k) (hl : 0 < l) (hb : 0 < b)
    (hp : 0 < signedGapCount r x y z k l)
    (hq : 0 < signedGapCount r x y z (k+2) l)
    (h0 : signedGapCount r x y z k (l+2) = 0)
    (hd : 0 < signedGapCount r x y z (k+1) (l+1)) :
    signedGapCount r x y z (k+1) l ^ 2 ≤
      2*b*(b+1)^3 * (signedGapCount r x y z k l * signedGapCount r x y z (k+2) l) := by
  have hc : 0 < position (swap r) y := card_pos.2 ⟨y, (mem_filter_univ _).2 (refl_of r _)⟩
  have hprod := product hk hc (h.short hk hl hp h0 hd)
  rw [sq]
  refine le_trans (Nat.mul_le_mul (h.shrink hk hl hb hp) (h.expand hl hq)) ?_
  rw [mul_mul_mul_comm (4*(b+1)*k)]
  exact Nat.mul_le_mul_right _ hprod

end TopComb.PosetSorting.GapFlat
