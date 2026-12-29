module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Separation by the mean of a spherical code

For two large sets with cross inner products all equal to `a` and all other off-diagonal
inner products at most `a`, the means are close. One unit vector separating the two
sets by a fixed margin therefore bounds the smaller cardinality.
-/

noncomputable section

namespace TopComb.OneAngle

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {n : ℕ} {A X : Finset E}

/-- The average of the vectors in a finite set. -/
def center (A : Finset E) : E := (A.card : ℝ)⁻¹ • ∑ x ∈ A, x

lemma center_dot_eq (h : A.Nonempty) {v : E} (hv : ∀ x ∈ A, ⟪x, v⟫ = a) :
    ⟪center A, v⟫ = a := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast h.card_pos
  rw [center, real_inner_smul_left, sum_inner, sum_congr rfl hv, sum_const, nsmul_eq_mul]
  field_simp

lemma center_dot_le (h : A.Nonempty) {v : E} (hv : ∀ x ∈ A, ⟪x, v⟫ ≤ a) :
    ⟪center A, v⟫ ≤ a := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast h.card_pos
  rw [center, real_inner_smul_left, sum_inner, inv_mul_le_iff₀ hp]
  simpa using sum_le_sum hv

/-- Bound the squared length of a mean using the diagonal and off-diagonal entries. -/
lemma center_sq_lt (hn : 32 < b ^ 2 * n) (ha : -1 ≤ a) (hA : n ≤ A.card)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪x, y⟫ ≤ a) :
    ⟪center A, center A⟫ < a + b ^ 2 / 16 := by
  classical
  have hm : 32 < b ^ 2 * A.card :=
    hn.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (sq_nonneg b))
  have hp : (0 : ℝ) < A.card := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) he]
  have hr (x : E) (hx : x ∈ A) : ∑ y ∈ A, ⟪y, x⟫ ≤ (A.card : ℝ) * a + 2 := calc
    _ ≤ ∑ y ∈ A, (a + if x = y then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      split
      next he =>
        subst y
        rw [real_inner_self_eq_norm_sq, hu x hx]
        linarith
      next he => simpa using h y hy x hx (Ne.symm he)
    _ = _ := by simp [sum_add_distrib, hx]
  have hl : ⟪center A, center A⟫ ≤ (A.card : ℝ)⁻¹ * (A.card * a + 2) := by
    apply center_dot_le (card_pos.mp (by exact_mod_cast hp))
    intro x hx
    rw [real_inner_comm, center, real_inner_smul_left, sum_inner]
    exact mul_le_mul_of_nonneg_left (hr x hx) (by positivity)
  apply hl.trans_lt
  rw [inv_mul_lt_iff₀ hp]
  linarith

/-- A fixed negative upper bound on inner products bounds cardinality uniformly. -/
lemma negative_card (hb : 0 < b) (hb' : b ≤ 1) (hn : 32 < b ^ 2 * n)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪x, y⟫ ≤ -b) :
    A.card < n := by
  by_contra! hm
  have lt := center_sq_lt hn (neg_le_neg hb') hm hu h
  nlinarith [@real_inner_self_nonneg E _ _ (center A)]

/-- A unit vector having inner product `a` with all of `A` and at most `-b` with all of
`X` bounds the size of `X` if `A` is large and all cross inner products equal `a`. -/
lemma separated_card (hb : 0 < b) (hb' : b ≤ 1) (hn : 32 < b ^ 2 * n)
    (ha : -b ≤ a) (hA : n ≤ A.card)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (hv : ∀ x ∈ X, ‖x‖ = 1)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪x, y⟫ ≤ a)
    (g : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x, y⟫ ≤ a)
    (cross : ∀ x ∈ A, ∀ y ∈ X, ⟪x, y⟫ = a)
    {i : E} (hi : ‖i‖ = 1) (hip : ∀ x ∈ A, ⟪x, i⟫ = a)
    (hin : ∀ x ∈ X, ⟪x, i⟫ ≤ -b) :
    X.card < n := by
  by_contra! hX
  have hp : 0 < n := by
    by_contra! he
    norm_num [Nat.eq_zero_of_le_zero he] at hn
  have pa := card_pos.mp (hp.trans_le hA)
  have px := card_pos.mp (hp.trans_le hX)
  have aa := center_sq_lt hn ((neg_le_neg hb').trans ha) hA hu h
  have xx := center_sq_lt hn ((neg_le_neg hb').trans ha) hX hv g
  have ax : ⟪center X, center A⟫ = a := by
    apply center_dot_eq px
    intro y hy
    rw [real_inner_comm]
    exact center_dot_eq pa (fun x hx => cross x hx y hy)
  have sep : b / 2 ≤ ⟪center A - center X, i⟫ := by
    rw [inner_sub_left, center_dot_eq pa hip]
    nlinarith [center_dot_le px hin, @real_inner_self_nonneg E _ _ (center A)]
  have cs := real_inner_mul_inner_self_le (center A - center X) i
  rw [inner_sub_right, inner_sub_left _ _ (center A), inner_sub_left _ _ (center X),
    real_inner_comm (center X) (center A),
    ax, real_inner_self_eq_norm_sq i, hi] at cs
  nlinarith [sq_pos_of_pos hb]

end TopComb.OneAngle
