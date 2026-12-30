module

public import TopComb.PosetSorting.CrossProductScalar
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative cross-product bounds

These results combine the mixed inequality for six counts with discrete
bounds on the transfer of positions between the two gaps. They apply to
the three nondegenerate cases in Chan–Pak–Panova, Theorem 1.2. The paired
inequalities of Theorem 1.7 need only the log-concavity part of the form.
-/

@[expose] public section
noncomputable section

open Function

namespace TopComb.PosetSorting.HasGapForm

variable {X : Type*} [Fintype X] {r : X → X → Prop} {x y z : X} {k l : ℕ}

/-- At least two of the three cross-product inequalities hold. -/
theorem variants (h : HasGapForm r x y z k l) :
    (CrossProductInequality r x y z k l ∧ CrossProductOne r x y z k l) ∨
    (CrossProductInequality r x y z k l ∧ CrossProductTwo r x y z k l) ∨
    (CrossProductOne r x y z k l ∧ CrossProductTwo r x y z k l) := by
  unfold HasGapForm at h
  unfold CrossProductInequality CrossProductOne CrossProductTwo
  exact_mod_cast h.variants (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Reversal of the order interchanges the two sides of the form. -/
theorem dual (h : HasGapForm r x y z k l) : HasGapForm (swap r) z y x l k := by
  unfold HasGapForm at *
  simp only [signedGapCount_dual]
  refine ⟨h.bc, h.ac, ?_, fun s t => ?_⟩
  · rw [mul_comm]
    exact h.ab
  · linarith only [h.mixed t s]

variable [IsPartialOrder X r]

private theorem mixed_pos (hk : 0 < k) (hl : 0 < l)
    (hcr : 0 < signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1)) :
    0 < (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  have hk' : (0 : ℤ) < k := by omega
  have hl' : (0 : ℤ) < l := by omega
  have hne := mt (signedGapCount_mul_eq_zero r x y z hk' hl') hcr.ne'
  exact_mod_cast Nat.pos_of_ne_zero hne

private theorem trivial_of_zero {p q c r : ℕ} {D : ℝ} (h : c*r = 0) :
    D * c * r ≤ (p : ℝ) * q := by
  rw [mul_assoc, ← Nat.cast_mul, h, Nat.cast_zero, mul_zero]
  positivity

/-- Theorem 1.2, inequality (1.2). Only positivity of the first outer
count is needed. -/
theorem left (h : HasGapForm r x y z k l) (hk : 0 < k) (hl : 0 < l)
    (ha : 0 < signedGapCount r x y z (k+2) l) :
    (1/2 + 1/(16*(Fintype.card X : ℝ)*k*l^2)) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  rcases Nat.eq_zero_or_pos (signedGapCount r x y z k l *
      signedGapCount r x y z (k+1) (l+1)) with hz | hcr
  · exact trivial_of_zero hz
  let : Nonempty X := ⟨x⟩
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc := Nat.pos_of_mul_pos_right hcr
  unfold HasGapForm at h
  rw [show 16*(Fintype.card X : ℝ)*k*l^2 = 8*(2*(Fintype.card X : ℝ)*l^2*k) by ring]
  apply h.oneSide (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (mixed_pos hk hl hcr) (by positivity)
  left
  exact_mod_cast signedGapCount_sq_le r x y z hk hl hc ha

/-- Theorem 1.2, inequality (1.3), by order duality. -/
theorem right (h : HasGapForm r x y z k l) (hk : 0 < k) (hl : 0 < l)
    (hb : 0 < signedGapCount r x y z k (l+2)) :
    (1/2 + 1/(16*(Fintype.card X : ℝ)*k^2*l)) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  have : IsPartialOrder X (swap r) := partial_swap
  rw [← signedGapCount_dual] at hb
  have hright := h.dual.left hl hk hb
  simp only [signedGapCount_dual] at hright
  rw [show 16*(Fintype.card X : ℝ)*k^2*l = 16*(Fintype.card X : ℝ)*l*k^2 by ring,
    mul_comm (signedGapCount r x y z (k+1) l : ℝ)]
  exact hright


/-- The two transfer estimates, one in each direction, give a factor
of two improvement in the second summand of (1.1). -/
theorem both_strong (h : HasGapForm r x y z k l) (hk : 0 < k) (hl : 0 < l)
    (ha : 0 < signedGapCount r x y z (k+2) l)
    (hb : 0 < signedGapCount r x y z k (l+2)) :
    (1/2 + 1/(2*(Fintype.card X : ℝ)*Real.sqrt ((k : ℝ)*l))) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  rcases Nat.eq_zero_or_pos (signedGapCount r x y z k l *
      signedGapCount r x y z (k+1) (l+1)) with hz | hcr
  · exact trivial_of_zero hz
  let : Nonempty X := ⟨x⟩
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := Nat.mul_le_mul (signedGapCount_transfer_dual hl ha) (signedGapCount_transfer hk hb)
  unfold HasGapForm at h
  rw [mul_assoc 2]
  apply h.twoSides (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (mixed_pos hk hl hcr) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have bound : (signedGapCount r x y z (k+1) (l+1) : ℝ) *
      signedGapCount r x y z (k+1) (l+1) ≤
      ((Fintype.card X : ℝ)*l*signedGapCount r x y z (k+2) l) *
      (Fintype.card X*k*signedGapCount r x y z k (l+2) : ℝ) := by exact_mod_cast ht
  linarith only [bound]

/-- Theorem 1.2, inequality (1.1). -/
theorem both (h : HasGapForm r x y z k l) (hk : 0 < k) (hl : 0 < l)
    (ha : 0 < signedGapCount r x y z (k+2) l)
    (hb : 0 < signedGapCount r x y z k (l+2)) :
    (1/2 + 1/(4*(Fintype.card X : ℝ)*Real.sqrt ((k : ℝ)*l))) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) := by
  let : Nonempty X := ⟨x⟩
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (h.both_strong hk hl ha hb)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine add_le_add_right (one_div_le_one_div_of_le (by positivity) ?_) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hn.le) (Real.sqrt_nonneg _)

end TopComb.PosetSorting.HasGapForm
