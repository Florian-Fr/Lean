module

public import AdmissiblePrescribable.PLTop.PLKit.GLChain
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Clamped one-column steps (C2♭)

A frame that changes one column, from `v` to `v'`, along a parameter `t` cannot be interpolated by
`y ↦ (1 - λ t) y_j v + λ t y_j v'`: the product `λ t · y_j` is not piecewise affine. Instead the
`j`-th coordinate is split as `y_j = (y_j - m) + m` with the clamp
`m = clampSym a y_j = max (-a) (min y_j a)`, `a = λ t · ε ≥ 0`, which is PL in `(t, y)`. Both parts
have the sign of `y_j`.

`mulVec_split_eq_zero`: if `A` and `A'` have positive determinant and agree off column `j`, then
`A (y with y_j replaced by y_j - β) + A' (β e_j) = 0` forces `y = 0`, whenever `β` and `y_j - β`
have the sign of `y_j`. This is the avoidance estimate of a clamped step: the vector lies on the
segment between the two frames (`GLChain.det_lineMap_pos`).
-/

noncomputable section

open Matrix

namespace AdmissiblePrescribable

namespace GLChain

/-- The symmetric clamp `max (-a) (min x a)` of `x` to `[-a, a]`. -/
def clampSym (a x : ℝ) : ℝ := max (-a) (min x a)

theorem clampSym_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clampSym a x = x := by
  rw [abs_le] at h
  simp [clampSym, min_eq_left h.2, max_eq_right h.1]

theorem clampSym_zero_left (x : ℝ) : clampSym 0 x = 0 := by
  rcases le_total x 0 with h | h
  · simp [clampSym, h]
  · simp [clampSym, min_eq_right h]

/-- The clamp has the sign of `x` and is at most `x` in absolute value: `0 ≤ m * x` and
`0 ≤ (x - m) * x`. -/
theorem clampSym_mul_nonneg {a x : ℝ} (ha : 0 ≤ a) : 0 ≤ clampSym a x * x := by
  unfold clampSym
  rcases le_total x 0 with h | h
  · have h1 : min x a = x := min_eq_left (h.trans ha)
    rw [h1]
    rcases le_total (-a) x with h2 | h2
    · rw [max_eq_right h2]
      nlinarith
    · rw [max_eq_left h2]
      nlinarith
  · rcases le_total x a with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith)]
      nlinarith
    · rw [min_eq_right h2, max_eq_right (by linarith)]
      nlinarith

theorem abs_clampSym_le {a x : ℝ} (ha : 0 ≤ a) : |clampSym a x| ≤ |x| := by
  unfold clampSym
  refine abs_le.2 ⟨le_max_of_le_right (le_min (neg_abs_le x) (by linarith [abs_nonneg x])), ?_⟩
  exact max_le (by linarith [abs_nonneg x]) ((min_le_left _ _).trans (le_abs_self x))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two frames with positive determinant that agree off column `j` differ by a one-column
matrix. -/
theorem inv_mul_mem_oneCol {A A' : Matrix n n ℝ} (hA : 0 < A.det) (hA' : 0 < A'.det) {j : n}
    (hcol : ∀ a b, b ≠ j → A a b = A' a b) : A⁻¹ * A' ∈ (OneCol : Set (Matrix n n ℝ)) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.ne'
  have hcol' : ∀ a b, b ≠ j → (A⁻¹ * A') a b = (1 : Matrix n n ℝ) a b := by
    intro a b hb
    have hAb : (fun k => A' k b) = fun k => A k b := funext fun k => (hcol k b hb).symm
    have : (A⁻¹ * A') a b = (A⁻¹ * A) a b := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [show A' k b = A k b from congrFun hAb k]
    rw [this, nonsing_inv_mul A hAu]
  refine ⟨j, hcol', ?_⟩
  have hdet := det_of_oneCol hcol'
  rw [← hdet, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (inv_pos.2 hA) hA'

/-- **The avoidance estimate of a clamped one-column step.** Let `A`, `A'` have positive
determinant and agree off column `j`. If `β` has the sign of `y_j` and `|β| ≤ |y_j|`, then
`A (update y j (y_j - β)) + A' (β e_j) = 0` forces `y = 0`. -/
theorem mulVec_split_eq_zero {A A' : Matrix n n ℝ} (hA : 0 < A.det) (hA' : 0 < A'.det) {j : n}
    (hcol : ∀ a b, b ≠ j → A a b = A' a b) {y : n → ℝ} {β : ℝ} (hβ : 0 ≤ β * y j)
    (hβ' : |β| ≤ |y j|)
    (h0 : A *ᵥ Function.update y j (y j - β) + A' *ᵥ Pi.single j β = 0) : y = 0 := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.ne'
  set E := A⁻¹ * A' with hE
  have hEmem := inv_mul_mem_oneCol hA hA' hcol
  have hAE : A * E = A' := by rw [hE, ← Matrix.mul_assoc, mul_nonsing_inv A hAu, Matrix.one_mul]
  by_cases hyj : y j = 0
  · -- then `β = 0`, and `A y = 0`
    have hβ0 : β = 0 := by
      rw [hyj, abs_zero] at hβ'
      exact abs_nonpos_iff.1 hβ'
    subst hβ0
    have hupd : Function.update y j (y j - 0) = y := by simp
    rw [hupd, Pi.single_zero, mulVec_zero, add_zero] at h0
    exact (Matrix.mulVec_injective_of_isUnit (A := A) ((isUnit_iff_isUnit_det A).2 hAu)) (by
      rw [h0, mulVec_zero])
  · exfalso
    -- `μ = β / y_j ∈ [0, 1]`, and the vector is `((1 - μ) A + μ A') y`
    set μ := β / y j with hμ
    have hysq : 0 < y j * y j := mul_self_pos.2 hyj
    have hμ0 : 0 ≤ μ := by
      rw [hμ, div_eq_mul_inv]
      have : β * (y j)⁻¹ = β * y j / (y j * y j) := by field_simp
      rw [this]
      exact div_nonneg hβ hysq.le
    have hμ1 : μ ≤ 1 := by
      have hμ' : μ = β * y j / (y j * y j) := by rw [hμ]; field_simp
      rw [hμ', div_le_one hysq]
      have h1 : β * y j ≤ |β| * |y j| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : |β| * |y j| ≤ |y j| * |y j| := mul_le_mul_of_nonneg_right hβ' (abs_nonneg _)
      rw [abs_mul_abs_self] at h2
      linarith
    have hβeq : β = μ * y j := by rw [hμ]; field_simp
    have hvec : A *ᵥ Function.update y j (y j - β) + A' *ᵥ Pi.single j β =
        ((1 - μ) • A + μ • (A * E)) *ᵥ y := by
      rw [hAE, add_mulVec, smul_mulVec, smul_mulVec]
      have hy : y = Function.update y j 0 + Pi.single j (y j) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      -- `A'` and `A` agree on vectors supported off `j`
      have hoff : A' *ᵥ Function.update y j 0 = A *ᵥ Function.update y j 0 := by
        ext a
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b = j
        · subst hb; simp
        · rw [hcol a b hb]
      have hupd : Function.update y j (y j - β) = Function.update y j 0 + Pi.single j (y j - β) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      conv_rhs => rw [hy]
      rw [hupd, mulVec_add, mulVec_add, mulVec_add, hoff, hβeq]
      have hs : ∀ (M : Matrix n n ℝ) (c : ℝ), M *ᵥ Pi.single j c = c • (M *ᵥ Pi.single j 1) := by
        intro M c
        rw [← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hs A (y j - μ * y j), hs A' (μ * y j), hs A (y j), hs A' (y j)]
      module
    rw [hvec] at h0
    have hdet := det_lineMap_pos hA hEmem hμ0 hμ1
    have hinj := Matrix.mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet.ne'))
    have : y = 0 := hinj (by rw [h0, mulVec_zero])
    exact hyj (by rw [this]; rfl)

end GLChain

end AdmissiblePrescribable
