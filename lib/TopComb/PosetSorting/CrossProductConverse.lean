module

public import TopComb.PosetSorting.CrossProductShrink
public import TopComb.PosetSorting.CrossProductExpand
import Mathlib.Tactic.Ring

/-!
# The converse cross-product inequality

One slide estimate shortens the first gap and the other lengthens it.
Applying them to different rows of the gap table controls a cross product.
Applying them to the same row controls the ratio of three adjacent counts.

## References

* S. H. Chan, I. Pak and G. Panova, *On the cross-product conjecture for
  the number of linear extensions*, Theorem 1.4 and Propositions 6.3 and 6.4.
-/

@[expose] public section

open Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {x y z : X} {k l b : ℕ}
    [IsPartialOrder X r]

private theorem converse_one_side (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l)
    (hq : 0 < signedGapCount r x y z (k+1) (l+1)) :
    signedGapCount r x y z (k+1) l * signedGapCount r x y z k (l+1) ≤
      2 * k * l * (l+1) * Fintype.card X *
        (signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1)) := by
  have h₁ := signedGapCount_shrink r x y z hk hl hp
  have h₂ := signedGapCount_expand r x y z hk (Nat.succ_pos l) (by simpa using hq)
  rw [Nat.cast_succ] at h₂
  rw [show 2 * k * l * (l+1) * Fintype.card X =
    2 * k * l * (Fintype.card X * (l+1)) by ring, mul_mul_mul_comm (2*k*l)]
  exact Nat.mul_le_mul h₁ h₂

/-- **Chan–Pak–Panova, Theorem 1.4 (converse cross-product inequality).**
If the diagonal product is positive, the off-diagonal product is at most
`2*k*l*(min k l+1)*n` times as large. -/
theorem crossProduct_converse (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1)) :
    signedGapCount r x y z (k+1) l * signedGapCount r x y z k (l+1) ≤
      2 * k * l * (min k l + 1) * Fintype.card X *
        (signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1)) := by
  have h₁ := Nat.pos_of_mul_pos_right hp
  have h₂ := Nat.pos_of_mul_pos_left hp
  rcases le_total l k with h|h
  · rw [min_eq_right h]
    exact converse_one_side hk hl h₁ h₂
  · have : IsPartialOrder X (swap r) := partial_swap
    rw [← signedGapCount_dual] at h₁ h₂
    have h' := converse_one_side hl hk h₁ h₂
    simp only [signedGapCount_dual] at h'
    rw [min_eq_left h, mul_comm (signedGapCount _ _ _ _ _ _),
      show 2*k*l = 2*l*k by ring]
    exact h'

/-- **Chan–Pak–Panova, Proposition 6.3**, after multiplication by
the denominators. -/
theorem signedGapCount_sq_le (r : X → X → Prop) [IsPartialOrder X r] (x y z : X)
    (hk : 0 < k) (hl : 0 < l) (hp : 0 < signedGapCount r x y z k l)
    (hq : 0 < signedGapCount r x y z (k+2) l) :
    signedGapCount r x y z (k+1) l ^ 2 ≤
      2 * Fintype.card X * l ^ 2 * k *
        (signedGapCount r x y z k l * signedGapCount r x y z (k+2) l) := by
  have h₁ := signedGapCount_shrink r x y z hk hl hp
  have hq' : 0 < signedGapCount r x y z (((k+1 : ℕ) : ℤ)+1) l := by
    rw [show ((k+1 : ℕ) : ℤ)+1 = (k:ℤ)+2 by omega]
    exact hq
  have h₂ := signedGapCount_expand r x y z (Nat.succ_pos k) hl hq'
  rw [Nat.cast_succ, show (k:ℤ)+1+1 = (k:ℤ)+2 by omega] at h₂
  rw [sq, show 2 * Fintype.card X * l ^ 2 * k = 2 * k * l * (Fintype.card X * l) by ring,
    mul_mul_mul_comm (2*k*l)]
  exact Nat.mul_le_mul h₁ h₂

/-- The six local displacement parameters at the marked points are at most `b`. -/
def GapFactors (r : X → X → Prop) (x y z : X) (b : ℕ) : Prop :=
  ∀ a, a = x ∨ a = y ∨ a = z → downFactor r a ≤ b ∧ downFactor (swap r) a ≤ b

omit [IsPartialOrder X r] in
theorem GapFactors.dual (h : GapFactors r x y z b) : GapFactors (swap r) z y x b := by
  intro a ha
  exact (h a (by tauto)).symm

/-- The two choices of parameters in (6.3) and (6.5). -/
theorem signedGapCount_expand_bounded (hyz : r y z) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z ((k:ℤ)+1) l) (hb : GapFactors r x y z b) :
    signedGapCount r x y z k l ≤
      min ((l+1)*b) ((b+1)^2) * signedGapCount r x y z ((k:ℤ)+1) l := by
  have hx := (hb x (.inl rfl)).1
  have hy := (hb y (.inr (.inl rfl))).2
  have hz := (hb z (.inr (.inr rfl))).2
  refine (signedGapCount_expand_factor hyz hk hl hp).trans (Nat.mul_le_mul_right _ ?_)
  apply le_min
  · calc
      _ ≤ b+b + (l-1)*b := Nat.add_le_add (Nat.add_le_add hx (by omega))
          (Nat.mul_le_mul (min_le_left _ _) hz)
      _ = (l+1)*b := by
        conv => rhs; rw [← Nat.sub_add_cancel hl]
        ring
  · calc
      _ ≤ b+b + b*b := Nat.add_le_add (Nat.add_le_add hx (by omega))
          (Nat.mul_le_mul (min_le_of_right_le hy) hz)
      _ ≤ (b+1)^2 := by
        rw [show (b+1)^2 = b+b+b*b+1 by ring]
        omega

/-- **Chan–Pak–Panova, Proposition 6.4.** The minimum of the two
denominators yields both estimates on the ratio of consecutive entries. -/
theorem signedGapCount_sq_le_bounded (hxy : r x y) (hyz : r y z) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < signedGapCount r x y z k l) (hq : 0 < signedGapCount r x y z (k+2) l)
    (hb : GapFactors r x y z b) :
    signedGapCount r x y z (k+1) l ^ 2 ≤
      min (2 * k * l * (l+1) * b) (2 * b * (b+1)^3) *
        (signedGapCount r x y z k l * signedGapCount r x y z (k+2) l) := by
  have h₁ := signedGapCount_shrink r x y z hk hl hp
  have h₁' := signedGapCount_shrink_bounded hxy hyz hl hp
    (hb x (.inl rfl)).2 (hb y (.inr (.inl rfl))).1 (hb z (.inr (.inr rfl))).1
  have hq' : 0 < signedGapCount r x y z (((k+1 : ℕ) : ℤ)+1) l := by
    rw [show ((k+1 : ℕ) : ℤ)+1 = (k:ℤ)+2 by omega]
    exact hq
  have h₂ := signedGapCount_expand_bounded hyz (Nat.succ_pos k) hl hq' hb
  rw [Nat.cast_succ, show (k:ℤ)+1+1 = (k:ℤ)+2 by omega] at h₂
  rw [sq, min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · rw [mul_assoc (2*k*l) (l+1) b, mul_mul_mul_comm (2*k*l)]
    exact Nat.mul_le_mul h₁ (h₂.trans (Nat.mul_le_mul_right _ (min_le_left _ _)))
  · rw [show 2*b*(b+1)^3 = 2*b*(b+1) * (b+1)^2 by ring, mul_mul_mul_comm (2*b*(b+1))]
    exact Nat.mul_le_mul h₁' (h₂.trans (Nat.mul_le_mul_right _ (min_le_right _ _)))

end TopComb.PosetSorting
