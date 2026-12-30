module

public import TopComb.PosetSorting.CrossProductScalar
public import TopComb.PosetSorting.CrossProductFlat
public import TopComb.PosetSorting.CrossProductEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross products in thin and flat posets

For thin posets the displacements can be estimated after adjoining the
two relations making the marks into a chain. For flat posets adjoining
relations may increase the bound. We use estimates that account for the
increase and only depend on flatness in the original order.

## References

* S. H. Chan, I. Pak and G. Panova, *On the cross-product conjecture for
  the number of linear extensions*, Theorem 1.3.
-/

@[expose] public section

open Function Finset

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {x y z : X} {k l t : ℕ}

theorem GapThin.dual (h : GapThin r x y z t) : GapThin (swap r) z y x t := by
  classical
  intro u hz hy hx
  refine le_trans (card_le_card ?_) (h u hx hy hz)
  intro a ha
  rw [mem_filter_univ] at ha ⊢
  exact ha.symm

variable [IsPartialOrder X r]

/-- For arbitrary marked points of a thin poset, both ratio estimates of
Proposition 6.4 apply in the order obtained by requiring the marked chain. -/
theorem GapThin.sq_le (h : GapThin r x y z t) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hp : 0 < signedGapCount r x y z k l) (hq : 0 < signedGapCount r x y z (k+2) l) :
    signedGapCount r x y z (k+1) l ^ 2 ≤
      min (2*k*l*(l+1)*t) (2*t*(t+1)^3) *
        (signedGapCount r x y z k l * signedGapCount r x y z (k+2) l) := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l := by omega
  have ha := ((signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp).1
  obtain ⟨hpo,hxy,hyz,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k + 2 by omega) hl'] at hq ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k + 1 by omega) hl']
  exact signedGapCount_sq_le_bounded hxy hyz hk hl hp hq (h.chainOrder.factors hxy hyz ht)

/-- Corollary 5.4 applies to the same order. -/
theorem GapThin.transfer (h : GapThin r x y z t) (hk : 0 < k) (ht : 0 < t)
    (hp : 0 < signedGapCount r x y z k (l+2)) :
    signedGapCount r x y z (k+1) (l+1) ≤
      min k t * (2*t+1) * signedGapCount r x y z k (l+2) := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l + 2 := by omega
  have ha := ((signedGapCount_pos_iff_unrestricted r x y z hk' hl').1 hp).1
  obtain ⟨hpo,hxy,hyz,_,_⟩ := chainOrder_spec ha
  rw [← signedGapCount_chainOrder ha.1 z hk' hl'] at hp ⊢
  rw [← signedGapCount_chainOrder ha.1 z (show (0 : ℤ) < k + 1 by omega)
    (show (0 : ℤ) < l + 1 by omega)]
  have hf := h.chainOrder.factors hxy hyz ht
  exact signedGapCount_transfer_bounded hxy (hf x (.inl rfl)).2 (hf y (.inr (.inl rfl))).1
    (hf z (.inr (.inr rfl))).2 hp

theorem crossProduct_improvement {a b c p q d : ℕ}
    (ht : 0 < t) (h : GapForm a b c p q d)
    (hzero : p*q = 0 → c*d = 0) (heq : b = 0 → a = 0 → 0 < c*d → p*q = c*d)
    (h₁ : 0 < c → 0 < a → b = 0 → 0 < d → p^2 ≤ 2*t*(t+1)^3 * (c*a))
    (h₂ : 0 < c → 0 < b → a = 0 → 0 < d → q^2 ≤ 2*t*(t+1)^3 * (c*b))
    (h₃ : 0 < b → d ≤ 8*t*(t+1)^3 * b)
    (h₄ : 0 < a → d ≤ 8*t*(t+1)^3 * a) :
    (1/2 + 1/(16*(t:ℝ)*(t+1)^3))*c*d ≤ (p:ℝ)*q := by
  rcases Nat.eq_zero_or_pos (c*d) with hcd|hcd
  · rw [mul_assoc, ← Nat.cast_mul, hcd, Nat.cast_zero, mul_zero]
    positivity
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hpq : 0 < (p:ℝ)*q := by
    exact_mod_cast Nat.pos_of_ne_zero (mt hzero hcd.ne')
  have hc := Nat.pos_of_mul_pos_right hcd
  have hd := Nat.pos_of_mul_pos_left hcd
  have hone : (p^2 ≤ 2*t*(t+1)^3 * (c*a) ∨ q^2 ≤ 2*t*(t+1)^3 * (c*b)) →
      (1/2 + 1/(16*(t:ℝ)*(t+1)^3))*c*d ≤ (p:ℝ)*q := by
    intro hor
    rw [show 16*(t:ℝ)*(t+1)^3 = 8 * (2*t*(t+1)^3) by ring]
    apply h.oneSide (by positivity) (by positivity) (by positivity) hpq (by positivity)
    exact_mod_cast hor
  rcases Nat.eq_zero_or_pos a with ha|ha <;> rcases Nat.eq_zero_or_pos b with hb|hb
  · have hle : 1/2 + 1/(16*(t:ℝ)*(t+1)^3) ≤ 1 := by
      have hu : (1:ℝ) ≤ t := by exact_mod_cast ht
      have hv : (1:ℝ) ≤ (t+1)^3 := one_le_pow₀ (by linarith)
      have hw := one_le_mul_of_one_le_of_one_le hu hv
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith
    rw [mul_assoc, ← Nat.cast_mul c, ← heq hb ha hcd, Nat.cast_mul]
    exact mul_le_of_le_one_left hpq.le hle
  · exact hone (.inr (h₂ hc hb ha hd))
  · exact hone (.inl (h₁ hc ha hb hd))
  · rw [show 16*(t:ℝ)*(t+1)^3 = 2 * (8*t*(t+1)^3) by ring]
    apply h.twoSides (by positivity) (by positivity) (by positivity) hpq (by positivity)
    have hm : d^2 ≤ (8*t*(t+1)^3)^2 * (a*b) := by
      rw [sq d, sq (8*t*(t+1)^3), mul_mul_mul_comm (8*t*(t+1)^3)]
      exact Nat.mul_le_mul (h₄ ha) (h₃ hb)
    exact_mod_cast hm

private theorem sq_control (h : GapThin r x y z t ∨ GapFlat r x y z t)
    (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hp : 0 < signedGapCount r x y z k l)
    (hq : 0 < signedGapCount r x y z (k+2) l)
    (h₀ : signedGapCount r x y z k (l+2) = 0)
    (hd : 0 < signedGapCount r x y z (k+1) (l+1)) :
    signedGapCount r x y z (k+1) l ^ 2 ≤
      2*t*(t+1)^3 * (signedGapCount r x y z k l * signedGapCount r x y z (k+2) l) := by
  rcases h with h|h
  · exact (h.sq_le hk hl ht hp hq).trans (Nat.mul_le_mul_right _ (min_le_right _ _))
  · exact h.sq_le hk hl ht hp hq h₀ hd

private theorem transfer_control (h : GapThin r x y z t ∨ GapFlat r x y z t)
    (hk : 0 < k) (ht : 0 < t)
    (hp : 0 < signedGapCount r x y z k (l+2)) :
    signedGapCount r x y z (k+1) (l+1) ≤
      8*t*(t+1)^3 * signedGapCount r x y z k (l+2) := by
  rcases h with h|h
  case inr => exact h.transfer hk ht hp
  refine (h.transfer hk ht hp).trans (Nat.mul_le_mul_right _ ?_)
  rw [show 8*t*(t+1)^3 = t * (8*(t+1)^3) by ring]
  apply Nat.mul_le_mul (min_le_right _ _)
  rw [show 8*(t+1)^3 = 8*t^3 + 24*t^2 + 24*t + 8 by ring]
  omega

/-- Chan–Pak–Panova, Theorem 1.3, reduced to the mixed quadratic inequality.
The constant is independent of the size of the poset. -/
theorem HasGapForm.thin_flat (h : HasGapForm r x y z k l)
    (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hs : GapThin r x y z t ∨ GapFlat r x y z t) :
    (1/2 + 1/(16*(t:ℝ)*(t+1)^3)) * signedGapCount r x y z k l *
      signedGapCount r x y z (k+1) (l+1) ≤
        (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  have : IsPartialOrder X (swap r) := partial_swap
  have hk' : (0:ℤ) < k := by omega
  have hl' : (0:ℤ) < l := by omega
  have hs' := hs.imp GapThin.dual GapFlat.dual
  refine crossProduct_improvement ht h (signedGapCount_mul_eq_zero r x y z hk' hl')
    (crossProduct_eq_of_zero r x y z hk' hl') (sq_control hs hk hl ht) ?_
    (transfer_control hs hk ht) ?_
  · simpa only [signedGapCount_dual] using sq_control hs' hl hk ht
  · simpa only [signedGapCount_dual] using transfer_control (l := k) hs' hl ht

end TopComb.PosetSorting
