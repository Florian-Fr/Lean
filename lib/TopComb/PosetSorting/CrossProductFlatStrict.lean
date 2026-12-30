module

public import TopComb.PosetSorting.CrossProductThin
public import TopComb.PosetSorting.GapInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The flat bound counting other comparable elements

The incidence-poset examples preceding Theorem 1.3 of Chan–Pak–Panova
count strict comparisons. Here we prove the same constant under that
convention. We restrict the labels for a second slide to the corresponding
difference of ideals or filters. We also record only the excess over the
second gap when a slide passes the last mark.
-/

@[expose] public section

open Finset Function
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {x y z : X} {k l t : ℕ}

/-- Each mark is comparable with at most `t` other elements. -/
def GapFlatStrict (r : X → X → Prop) (x y z : X) (t : ℕ) : Prop :=
  ∀ a, a = x ∨ a = y ∨ a = z → #{u | u ≠ a ∧ (r u a ∨ r a u)} ≤ t

namespace GapFlatStrict

theorem flat (h : GapFlatStrict r x y z t) : GapFlat r x y z (t+1) := by
  intro a ha
  refine le_trans (card_le_card ?_) ((card_insert_le a _).trans
    (Nat.add_le_add_right (h a ha) 1))
  intro u hu
  simp only [mem_insert, mem_filter_univ] at hu ⊢
  by_cases e : u = a
  · exact .inl e
  · exact .inr ⟨e,hu⟩

private theorem amgm (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  have h : (4:ℤ)*(a*b) ≤ ((a:ℤ)+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

private theorem large {c : ℕ} (hk : 0 < k) (hc : 0 < c) (ht : 2 ≤ t) (h : k+c ≤ t+1) :
    k*(3*t+4-2*k) * (t+(c+1)*(t+1)) ≤ 2*t*(t+1)^3 := by
  rcases show t = 2 ∨ t = 3 ∨ 4 ≤ t by omega with rfl|rfl|ht
  · rcases show k = 1 ∨ k = 2 by omega with rfl|rfl <;> omega
  · rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl <;> omega
  have h₁ : 4*(k*(c+2)) ≤ (t+3)^2 :=
    (amgm k (c+2)).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : (3*t+2)*(t+3)^2 ≤ 8*t*(t+1)^2 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    _ ≤ 4 * (k*(3*t+2) * ((c+2)*(t+1))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      rw [show (c+2)*(t+1) = t+(c+1)*(t+1)+1 by ring]
      omega
    _ = ((3*t+2) * (4*(k*(c+2))))*(t+1) := by ring
    _ ≤ (8*t*(t+1)^2)*(t+1) :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ h₁).trans h₂)
    _ = 4 * (2*t*(t+1)^3) := by ring

private theorem product {a u c d v : ℕ}
    (hk : 0 < k) (hc : 0 < c) (ht : 0 < t) (h : k+c ≤ t+1)
    (ha : a ≤ t+1) (hu : u ≤ t+1) (hx : a+u ≤ t+2)
    (hd : d ≤ t+1) (hv : v ≤ t+1) (hz : d+v ≤ t+2) :
    k*(d + (a+c-(k+1)) + 2) * (u + (c+1)*v - 1) ≤ 2*t*(t+1)^3 := by
  rcases show t = 1 ∨ 2 ≤ t by omega with rfl|ht
  · have h₁ : k = 1 := by omega
    have h₂ : c = 1 := by omega
    subst k c
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    refine (amgm _ _).trans ?_
    change _ ≤ 8^2
    exact Nat.pow_le_pow_left (by omega) _
  refine le_trans ?_ (large hk hc ht h)
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
  have := Nat.mul_le_mul_left (c+1) hv
  omega

private theorem slide_count {c v : ℕ} (hl : 0 < l) (hv : 0 < v) :
    c+v-l + min (l-1) c * v + 1 ≤ (c+1)*v := by
  let m := min (l-1) c
  have h₁ : m ≤ l-1 := min_le_left _ _
  have h₂ : m ≤ c := min_le_right _ _
  have h₃ : c-m ≤ (c-m)*v := by simpa using Nat.mul_le_mul_left (c-m) hv
  have h₄ : (c+1)*v = m*v + (c-m)*v + v := by
    rw [← add_mul, Nat.add_sub_of_le h₂, Nat.add_mul, one_mul]
  change c+v-l + m*v + 1 ≤ _
  omega


variable [IsPartialOrder X r]

private theorem shrink (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l) :
    signedGapCount r x y z (k+1) l ≤
      k * (position r z + (position (swap r) x + position (swap r) y - (k+1)) + 2) *
        signedGapCount r x y z k l := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l := by omega
  obtain ⟨ha,g₁,_,_⟩ := (signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp
  obtain ⟨hpo,hxy,hyz,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k+1 by omega) hl']
  refine (signedGapCount_shrink_factor_diff hxy hyz hl hp).trans (Nat.mul_le_mul_right _ ?_)
  let R := chainOrder r x y z
  obtain ⟨_,_,hzr,_,hys,hxs⟩ := GapFlat.chain_sets ha
  have hz := position_mono_rel (r := swap r) (s := swap R)
    (fun _ _ h => .inl (.inl h)) z
  have hi : intervalSize R x y - 1 ≤ k := by
    unfold R
    unfold GapBounds at g₁
    omega
  rw [Nat.mul_add k _ 2, mul_two, add_comm (k*_)]
  apply Nat.add_le_add (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
  apply Nat.mul_le_mul (min_le_of_left_le hi)
  apply Nat.add_le_add
  · exact min_le_of_right_le (min_le_of_right_le (by omega))
  · unfold R at hz
    exact min_le_of_right_le (min_le_of_right_le (by omega))

private theorem expand (hl : 0 < l)
    (hq : 0 < signedGapCount r x y z (k+2) l) :
    signedGapCount r x y z (k+1) l ≤
      (position r x + (position (swap r) y + 1) * position (swap r) z - 1) *
        signedGapCount r x y z (k+2) l := by
  have hk' : (0 : ℤ) < k+2 := by omega
  have hl' : (0 : ℤ) < l := by omega
  have ha := ((signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hq).1
  obtain ⟨hpo,_,hyz,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hq ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k+1 by omega) hl']
  rw [show (k:ℤ)+2 = ((k+1 : ℕ) : ℤ)+1 by omega] at hq ⊢
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
  refine (signedGapCount_expand_factor_of_inside_diff (m := min (l-1) (position (swap r) y))
    hyz (Nat.succ_pos k) hl (fun hs he hg => le_min (by omega) (GapFlat.inside hs he)) hq).trans
    (Nat.mul_le_mul_right _ ?_)
  let R := chainOrder r x y z
  have : IsPartialOrder X (swap R) := partial_swap
  obtain ⟨hxr,_,_,hzs,hys,_⟩ := GapFlat.chain_sets ha
  have hx : downFactor R x ≤ position r x := (downFactor_le_position _ _).trans hxr
  have hz : downFactor (swap R) z ≤ position (swap r) z :=
    (downFactor_le_position _ _).trans hzs
  have hy : downFactor (swap R) y ≤ position (swap r) y + position (swap r) z :=
    (downFactor_le_position _ _).trans hys
  have hp : 0 < position (swap r) z := card_pos.2 ⟨z, (mem_filter_univ _).2 (refl_of r _)⟩
  refine le_trans (Nat.add_le_add (Nat.add_le_add hx (Nat.sub_le_sub_right hy l))
    (Nat.mul_le_mul_left _ hz)) ?_
  have := slide_count (c := position (swap r) y) hl hp
  omega


private theorem sq_le (h : GapFlat r x y z (t+1)) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hp : 0 < signedGapCount r x y z k l)
    (hq : 0 < signedGapCount r x y z (k+2) l)
    (h0 : signedGapCount r x y z k (l+2) = 0)
    (hd : 0 < signedGapCount r x y z (k+1) (l+1)) :
    signedGapCount r x y z (k+1) l ^ 2 ≤
      2*t*(t+1)^3 * (signedGapCount r x y z k l * signedGapCount r x y z (k+2) l) := by
  have hx := h.sizes x (.inl rfl)
  have hz := h.sizes z (.inr (.inr rfl))
  have hc : 0 < position (swap r) y := card_pos.2 ⟨y, (mem_filter_univ _).2 (refl_of r _)⟩
  have hprod := product hk hc ht (h.short hk hl hp h0 hd) hx.2.1 hx.1
    (by have := hx.2.2; omega) hz.1 hz.2.1 hz.2.2
  rw [sq]
  refine le_trans (Nat.mul_le_mul (shrink hk hl hp) (expand hl hq)) ?_
  rw [mul_mul_mul_comm (k*_)]
  exact Nat.mul_le_mul_right _ hprod

private theorem transfer (h : GapFlat r x y z (t+1)) (hk : 0 < k) (ht : 0 < t)
    (hp : 0 < signedGapCount r x y z k (l+2)) :
    signedGapCount r x y z (k+1) (l+1) ≤
      8*t*(t+1)^3 * signedGapCount r x y z k (l+2) := by
  refine (h.transfer_bound hk hp).trans (Nat.mul_le_mul_right _ ?_)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t from ht)
  ring_nf
  omega

end GapFlatStrict

/-- **Chan–Pak–Panova, Theorem 1.3** for the convention in the incidence-poset
examples. Only elements distinct from the mark count toward its bound. -/
theorem crossProduct_flat_strict (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l) (ht : 0 < t) (h : GapFlatStrict r x y z t) :
    (1/2 + 1/(16*(t:ℝ)*(t+1)^3)) * signedGapCount r x y z k l *
      signedGapCount r x y z (k+1) (l+1) ≤
        (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  have : IsPartialOrder X (swap r) := partial_swap
  have hk' : (0:ℤ) < k := by omega
  have hl' : (0:ℤ) < l := by omega
  refine crossProduct_improvement ht (hasGapForm r x y z hk hl)
    (signedGapCount_mul_eq_zero r x y z hk' hl') (crossProduct_eq_of_zero r x y z hk' hl')
    (GapFlatStrict.sq_le h.flat hk hl ht) ?_ (GapFlatStrict.transfer h.flat hk ht) ?_
  · simpa only [signedGapCount_dual] using GapFlatStrict.sq_le h.flat.dual hl hk ht
  · simpa only [signedGapCount_dual] using GapFlatStrict.transfer (l := k) h.flat.dual hl ht

end TopComb.PosetSorting
