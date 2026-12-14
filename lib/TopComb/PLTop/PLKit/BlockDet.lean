module

public import TopComb.PLTop.PLVocab
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Block determinants `det [N | L]` (C2♭)

For `N : ℝ^p → ℝ^d` and `L : ℝ^q → ℝ^d` with `p + q = d`, `blk h N L` is the square matrix
`[N | L]`, with the column order of `sign₂`. It is linear in `N` and in `L`, and a change of one
column of `N` (or of `L`) is a change of one column of `blk`, along which the determinant is affine
(`det_lineMap_of_eqOff`). A nonzero determinant makes `(z, w) ↦ N z + L w` injective.
-/

noncomputable section

open Matrix

namespace TopComb

/-- **The determinant is affine along a change of one column.** -/
theorem det_lineMap_of_eqOff {n : Type*} [Fintype n] [DecidableEq n] {A A' : Matrix n n ℝ}
    {c : n} (hc : ∀ a b, b ≠ c → A a b = A' a b) (μ : ℝ) :
    ((1 - μ) • A + μ • A').det = (1 - μ) * A.det + μ * A'.det := by
  have h1 : (1 - μ) • A + μ • A' =
      A.updateCol c ((1 - μ) • (fun a => A a c) + μ • fun a => A' a c) := by
    ext a b
    by_cases hb : b = c
    · subst hb; simp
    · simp [updateCol_ne hb, ← hc a b hb]
      ring
  have h2 : A' = A.updateCol c fun a => A' a c := by
    ext a b
    by_cases hb : b = c
    · subst hb; simp
    · simp [updateCol_ne hb, hc a b hb]
  have h3 : A = A.updateCol c fun a => A a c := by
    ext a b
    by_cases hb : b = c
    · subst hb; simp
    · simp [updateCol_ne hb]
  rw [h1, det_updateCol_add, det_updateCol_smul, det_updateCol_smul, ← h2, ← h3]

/-- Along a change of one column, positivity of the determinant at both ends persists. -/
theorem det_pos_lineMap_of_eqOff {n : Type*} [Fintype n] [DecidableEq n] {A A' : Matrix n n ℝ}
    {c : n} (hc : ∀ a b, b ≠ c → A a b = A' a b) (hA : 0 < A.det) (hA' : 0 < A'.det) {μ : ℝ}
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : 0 < ((1 - μ) • A + μ • A').det := by
  rw [det_lineMap_of_eqOff hc]
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simpa using hA'
  · have : 0 < 1 - μ := by linarith
    positivity

variable {p q d : ℕ}

/-- The column order of `sign₂`: `Fin d ≃ Fin p ⊕ Fin q`. -/
def blkEquiv (h : p + q = d) : Fin d ≃ Fin p ⊕ Fin q :=
  (finCongr h.symm).trans finSumFinEquiv.symm

/-- The square matrix `[N | L]`. -/
def blk (h : p + q = d) (N : Matrix (Fin d) (Fin p) ℝ) (L : Matrix (Fin d) (Fin q) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (fromCols N L).submatrix id (blkEquiv h)

theorem sign₂_eq_sign_det (h : p + q = d) (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) :
    sign₂ A B = ((SignType.sign (blk h (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)).det :
      SignType) : ℤ) := by
  rw [sign₂, dite_eq_left h]
  rfl

theorem blk_mulVec (h : p + q = d) (N : Matrix (Fin d) (Fin p) ℝ) (L : Matrix (Fin d) (Fin q) ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) :
    blk h N L *ᵥ (Sum.elim z w ∘ blkEquiv h) = N *ᵥ z + L *ᵥ w := by
  rw [blk, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- A nonzero block determinant makes `(z, w) ↦ N z + L w` injective. -/
theorem eq_zero_of_det_blk_ne_zero (h : p + q = d) {N : Matrix (Fin d) (Fin p) ℝ}
    {L : Matrix (Fin d) (Fin q) ℝ} (hdet : (blk h N L).det ≠ 0) {z : Fin p → ℝ}
    {w : Fin q → ℝ} (hzw : N *ᵥ z + L *ᵥ w = 0) : z = 0 ∧ w = 0 := by
  have hu : IsUnit (blk h N L) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hinj := mulVec_injective_iff_isUnit.2 hu
  have hx : Sum.elim z w ∘ blkEquiv h = 0 := by
    apply hinj
    rw [blk_mulVec, hzw, mulVec_zero]
  constructor
  · ext i
    have := congrFun hx ((blkEquiv h).symm (Sum.inl i))
    simpa using this
  · ext i
    have := congrFun hx ((blkEquiv h).symm (Sum.inr i))
    simpa using this

theorem blk_lineMap_left (h : p + q = d) (N N' : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (μ : ℝ) :
    blk h ((1 - μ) • N + μ • N') L = (1 - μ) • blk h N L + μ • blk h N' L := by
  ext a b
  simp only [blk, submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases (blkEquiv h) b with j | j <;> simp [fromCols]; ring

theorem blk_lineMap_right (h : p + q = d) (N : Matrix (Fin d) (Fin p) ℝ)
    (L L' : Matrix (Fin d) (Fin q) ℝ) (μ : ℝ) :
    blk h N ((1 - μ) • L + μ • L') = (1 - μ) • blk h N L + μ • blk h N L' := by
  ext a b
  simp only [blk, submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases (blkEquiv h) b with j | j <;> simp [fromCols]; ring

theorem blk_eqOff_left (h : p + q = d) {N N' : Matrix (Fin d) (Fin p) ℝ} {j : Fin p}
    (hN : ∀ a b, b ≠ j → N a b = N' a b) (L : Matrix (Fin d) (Fin q) ℝ) :
    ∀ a b, b ≠ (blkEquiv h).symm (Sum.inl j) → blk h N L a b = blk h N' L a b := by
  intro a b hb
  simp only [blk, submatrix_apply, id_eq]
  rcases hk : (blkEquiv h) b with k | k
  · have hkj : k ≠ j := by
      rintro rfl
      exact hb (by rw [← hk, Equiv.symm_apply_apply])
    simp [fromCols, hN a k hkj]
  · simp [fromCols]

theorem blk_eqOff_right (h : p + q = d) (N : Matrix (Fin d) (Fin p) ℝ)
    {L L' : Matrix (Fin d) (Fin q) ℝ} {j : Fin q} (hL : ∀ a b, b ≠ j → L a b = L' a b) :
    ∀ a b, b ≠ (blkEquiv h).symm (Sum.inr j) → blk h N L a b = blk h N L' a b := by
  intro a b hb
  simp only [blk, submatrix_apply, id_eq]
  rcases hk : (blkEquiv h) b with k | k
  · simp [fromCols]
  · have hkj : k ≠ j := by
      rintro rfl
      exact hb (by rw [← hk, Equiv.symm_apply_apply])
    simp [fromCols, hL a k hkj]

/-- **Positivity on a square.** If `N, N'` differ in one column and `L, L'` differ in one column,
and `det [N | L]` is positive at the four corners, it is positive on the whole square of
interpolations. -/
theorem det_blk_pos_square (h : p + q = d) {N N' : Matrix (Fin d) (Fin p) ℝ}
    {L L' : Matrix (Fin d) (Fin q) ℝ} {j : Fin p} {k : Fin q}
    (hN : ∀ a b, b ≠ j → N a b = N' a b) (hL : ∀ a b, b ≠ k → L a b = L' a b)
    (h₀₀ : 0 < (blk h N L).det) (h₀₁ : 0 < (blk h N L').det) (h₁₀ : 0 < (blk h N' L).det)
    (h₁₁ : 0 < (blk h N' L').det) {μ l : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : 0 < (blk h ((1 - μ) • N + μ • N') ((1 - l) • L + l • L')).det := by
  have hL0 : 0 < (blk h ((1 - μ) • N + μ • N') L).det := by
    rw [blk_lineMap_left]
    exact det_pos_lineMap_of_eqOff (blk_eqOff_left h hN L) h₀₀ h₁₀ hμ0 hμ1
  have hL1 : 0 < (blk h ((1 - μ) • N + μ • N') L').det := by
    rw [blk_lineMap_left]
    exact det_pos_lineMap_of_eqOff (blk_eqOff_left h hN L') h₀₁ h₁₁ hμ0 hμ1
  rw [blk_lineMap_right]
  exact det_pos_lineMap_of_eqOff (blk_eqOff_right h _ hL) hL0 hL1 hl0 hl1

end TopComb
