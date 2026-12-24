module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Equivariant Clifford matrices

For `n ≥ 0` consider Hermitian matrices `J(z, s)`, which depend real linearly on
`(z, s) ∈ ℂⁿ × ℝ`, with `J(z, s)² = ‖z‖² + s²`, and a diagonal matrix `D(t)` with the entries
`t^{u_i}`, `t` in the circle group, such that `J(t z, s) D(t) = D(t) J(z, s)`
(`TopComb.CliffordMatrices`). The matrices

`c(t, z, s) = D(t) ((1 + t) / 2 + (1 - t) / 2 · J(z, s))`

are unitary for `‖z‖² + s² = 1`, and `c(t t', z, s) = c(t, t' z, s) c(t', z, s)`
(`TopComb.CliffordMatrices.cocycle_mul`).

* `TopComb.CliffordMatrices.trace_cocycle_sub`: the difference of the traces of `c(t, 0, 1)` and
  `c(t, 0, -1)` is `(1 - t) tr (D(t) J(0, 1))`;
* `TopComb.exists_cliffordMatrices`: for each integral polynomial `Q` there are such matrices with
  `tr (D(t) J(0, 1)) = (1 - t)ⁿ Q(t)`. They are constructed by induction on `n`: from `J` one
  obtains the matrix `[[J(z, s), w̄], [w, -J(z, s)]]` for `(w, z) ∈ ℂ × ℂⁿ`.

These statements are used for Exercise VI.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (p. 367).
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ContDiff

namespace TopComb

/-- **Equivariant Clifford matrices**: matrices `J(z, s)`, for `z ∈ ℂⁿ` and `s ∈ ℝ`, with
`J(z, s)² = ∑ |z_j|² + s²`, and exponents `u_i` such that `J` commutes with the actions of the
circle group on `ℂⁿ` by scalars and on the space of the matrices by the characters `t^{u_i}`. -/
structure CliffordMatrices (n : ℕ) where
  /-- The index set of the rows. -/
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  /-- The exponents of the characters. -/
  weight : ι → ℕ
  /-- The matrices. -/
  mat : (Fin n → ℂ) → ℝ → Matrix ι ι ℂ
  contDiff_mat : ∀ i j, ContDiff ℝ ∞ fun p : (Fin n → ℂ) × ℝ => mat p.1 p.2 i j
  conjTranspose_mat : ∀ z s, (mat z s)ᴴ = mat z s
  mat_mul_mat : ∀ z s, mat z s * mat z s = ((∑ j, z j * conj (z j) + (s : ℂ) ^ 2 : ℂ)) • 1
  mat_neg : ∀ s, mat 0 (-s) = -mat 0 s
  mat_smul : ∀ (t : Circle) z s, mat (fun j => t * z j) s * diagonal (fun i => (t : ℂ) ^ weight i) =
    diagonal (fun i => (t : ℂ) ^ weight i) * mat z s

namespace CliffordMatrices

attribute [instance] CliffordMatrices.fintype CliffordMatrices.decidableEq

theorem circle_mul_conj (t : Circle) : (t : ℂ) * conj (t : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

theorem circle_conj_mul (t : Circle) : conj (t : ℂ) * (t : ℂ) = 1 := by
  rw [mul_comm, circle_mul_conj]

/-! ### The cocycle -/

section Cocycle

variable {n : ℕ} (c : CliffordMatrices n)

/-- The diagonal matrix with the entries `t^{u_i}`. -/
def diag (t : Circle) : Matrix c.ι c.ι ℂ := diagonal fun i => (t : ℂ) ^ c.weight i

theorem diag_mul (t t' : Circle) : c.diag (t * t') = c.diag t * c.diag t' := by
  rw [diag, diag, diag, diagonal_mul_diagonal]
  exact congrArg _ (funext fun i => by rw [Circle.coe_mul, mul_pow])

theorem diag_one : c.diag 1 = 1 := by simp [diag]

theorem conjTranspose_diag_mul (t : Circle) : (c.diag t)ᴴ * c.diag t = 1 := by
  rw [diag, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg _ (funext fun i => ?_)
  change conj ((t : ℂ) ^ c.weight i) * (t : ℂ) ^ c.weight i = 1
  rw [map_pow, ← mul_pow, circle_conj_mul, one_pow]

/-- The matrix `D(t) ((1 + t) / 2 + (1 - t) / 2 · J(z, s))`. -/
def cocycle (t : Circle) (z : Fin n → ℂ) (s : ℝ) : Matrix c.ι c.ι ℂ :=
  c.diag t * (((1 + (t : ℂ)) / 2) • 1 + ((1 - (t : ℂ)) / 2) • c.mat z s)

theorem cocycle_one (z : Fin n → ℂ) (s : ℝ) : c.cocycle 1 z s = 1 := by
  simp [cocycle, diag_one]

theorem contDiff_cocycle (t : Circle) (i j : c.ι) :
    ContDiff ℝ ∞ fun p : (Fin n → ℂ) × ℝ => c.cocycle t p.1 p.2 i j := by
  simp only [cocycle, diag, diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul (c.contDiff_mat i j)))

variable {z : Fin n → ℂ} {s : ℝ} (h : ∑ j, z j * conj (z j) + (s : ℂ) ^ 2 = 1)

include h in
/-- The product of two matrices `a + b J` with `J² = 1`. -/
theorem linear_mul_linear (a b a' b' : ℂ) :
    (a • 1 + b • c.mat z s) * (a' • 1 + b' • c.mat z s) =
      (a * a' + b * b') • 1 + (a * b' + b * a') • c.mat z s := by
  have h1 := c.mat_mul_mat z s
  rw [h, one_smul] at h1
  simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, h1, add_smul]
  abel

include h in
/-- **The cocycle is unitary** over the unit sphere. -/
theorem conjTranspose_cocycle_mul (t : Circle) :
    (c.cocycle t z s)ᴴ * c.cocycle t z s = 1 := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h3 := circle_conj_mul t
  rw [cocycle, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c.diag t),
    conjTranspose_diag_mul, Matrix.one_mul, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, c.conjTranspose_mat, c.linear_mul_linear h]
  simp only [star_div₀, star_add, star_sub, star_one, Complex.star_def, h2]
  rw [show (1 + conj (t : ℂ)) / 2 * ((1 + t) / 2) + (1 - conj (t : ℂ)) / 2 * ((1 - t) / 2) = 1 by
      linear_combination h3 / 2,
    show (1 + conj (t : ℂ)) / 2 * ((1 - t) / 2) + (1 - conj (t : ℂ)) / 2 * ((1 + t) / 2) = 0 by
      linear_combination -h3 / 2, zero_smul, one_smul, add_zero]

include h in
/-- **The cocycle identity** `c(t t', z, s) = c(t, t' z, s) c(t', z, s)` over the unit sphere. -/
theorem cocycle_mul (t t' : Circle) :
    c.cocycle (t * t') z s = c.cocycle t (fun j => t' * z j) s * c.cocycle t' z s := by
  have h1 : (((1 + (t : ℂ)) / 2) • 1 + ((1 - (t : ℂ)) / 2) • c.mat (fun j => t' * z j) s) *
      c.diag t' = c.diag t' * (((1 + (t : ℂ)) / 2) • 1 + ((1 - (t : ℂ)) / 2) • c.mat z s) := by
    have h2 : c.mat (fun j => t' * z j) s * c.diag t' = c.diag t' * c.mat z s :=
      c.mat_smul t' z s
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, h2, mul_smul_comm, mul_smul_comm,
      one_mul, mul_one]
  rw [cocycle, cocycle, cocycle, Matrix.mul_assoc (c.diag t), ← Matrix.mul_assoc _ (c.diag t'),
    h1, Matrix.mul_assoc (c.diag t'), c.linear_mul_linear h, diag_mul, Matrix.mul_assoc]
  congr 4
  · rw [Circle.coe_mul]
    ring
  · rw [Circle.coe_mul]
    ring

/-- The difference of the traces of the cocycle at the poles `(0, 1)` and `(0, -1)`. -/
theorem trace_cocycle_sub (t : Circle) : (c.cocycle t 0 1).trace - (c.cocycle t 0 (-1)).trace =
    (1 - (t : ℂ)) * (c.diag t * c.mat 0 1).trace := by
  rw [← trace_sub, cocycle, cocycle, ← mul_sub, add_sub_add_left_eq_sub, c.mat_neg, ← smul_sub,
    sub_neg_eq_add, ← two_smul ℂ, smul_smul, mul_smul_comm, trace_smul, smul_eq_mul]
  congr 1
  ring

end Cocycle

/-! ### The construction -/

/-- The matrices for `n = 0`: the diagonal matrix with the entries `ε_i s`, `ε_i = ± 1`. -/
def base {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → ℕ) (ε : κ → ℤˣ) : CliffordMatrices 0 where
  ι := κ
  weight := w
  mat _ s := diagonal fun i => ((ε i : ℤ) : ℂ) * (s : ℂ)
  contDiff_mat i j := by
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    · simp only [diagonal_apply_ne _ hij]
      exact contDiff_const
  conjTranspose_mat _ s := by
    rw [diagonal_conjTranspose]
    exact congrArg _ (funext fun i => by simp)
  mat_mul_mat _ s := by
    rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
    refine congrArg _ (funext fun i => ?_)
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, sq]
  mat_neg s := by
    rw [diagonal_neg]
    exact congrArg _ (funext fun i => by simp)
  mat_smul t z s := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => mul_comm _ _)

theorem diagonal_elim {n : ℕ} (c : CliffordMatrices n) (t : Circle) :
    (diagonal fun i => (t : ℂ) ^ Sum.elim c.weight (fun i => c.weight i + 1) i) =
      fromBlocks (c.diag t) 0 0 ((t : ℂ) • c.diag t) := by
  rw [diag, ← diagonal_smul, fromBlocks_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rcases i with i | i
  · rfl
  · exact pow_succ' _ _

/-- The induction step: the matrices `[[J(z, s), w̄], [w, -J(z, s)]]` for `(w, z) ∈ ℂ × ℂⁿ`. -/
def step {n : ℕ} (c : CliffordMatrices n) : CliffordMatrices (n + 1) where
  ι := c.ι ⊕ c.ι
  weight := Sum.elim c.weight fun i => c.weight i + 1
  mat z s := fromBlocks (c.mat (Fin.tail z) s) (conj (z 0) • 1) (z 0 • 1) (-c.mat (Fin.tail z) s)
  contDiff_mat i j := by
    have h0 : ContDiff ℝ ∞ fun p : (Fin (n + 1) → ℂ) × ℝ => p.1 0 :=
      contDiff_pi.1 contDiff_fst 0
    have ht : ContDiff ℝ ∞ fun p : (Fin (n + 1) → ℂ) × ℝ => (Fin.tail p.1, p.2) :=
      (contDiff_pi.2 fun j => contDiff_pi.1 contDiff_fst j.succ).prodMk contDiff_snd
    rcases i with i | i <;> rcases j with j | j
    · exact (c.contDiff_mat i j).comp ht
    · exact (Complex.conjCLE.contDiff.comp h0).mul contDiff_const
    · exact h0.mul contDiff_const
    · exact ((c.contDiff_mat i j).comp ht).neg
  conjTranspose_mat z s := by
    rw [fromBlocks_conjTranspose, c.conjTranspose_mat, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_neg, c.conjTranspose_mat, conjTranspose_one, Complex.star_def,
      Complex.conj_conj]
  mat_mul_mat z s := by
    have h := c.mat_mul_mat (Fin.tail z) s
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, Fin.sum_univ_succ]
    simp only [neg_mul, mul_neg, neg_neg, h, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      smul_neg, add_neg_cancel, smul_zero, Fin.tail]
    congr 1 <;> module
  mat_neg s := by
    have h : Fin.tail (0 : Fin (n + 1) → ℂ) = 0 := rfl
    rw [h, c.mat_neg, fromBlocks_neg]
    simp
  mat_smul t z s := by
    have h : c.mat (Fin.tail fun j => (t : ℂ) * z j) s * c.diag t =
      c.diag t * c.mat (Fin.tail z) s := c.mat_smul t (Fin.tail z) s
    rw [c.diagonal_elim, fromBlocks_multiply, fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, h, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, neg_mul, mul_neg, smul_smul, smul_neg, smul_zero]
    congr 1
    · rw [neg_zero, add_zero, map_mul, ← mul_assoc, circle_mul_conj, one_mul]
    · rw [mul_comm]

theorem trace_step {n : ℕ} (c : CliffordMatrices n) (t : Circle) :
    (c.step.diag t * c.step.mat 0 1).trace = (1 - (t : ℂ)) * (c.diag t * c.mat 0 1).trace := by
  change trace ((diagonal fun i => (t : ℂ) ^ Sum.elim c.weight (fun i => c.weight i + 1) i) *
    fromBlocks (c.mat 0 1) (conj (0 : ℂ) • 1) ((0 : ℂ) • 1) (-c.mat 0 1)) = _
  rw [c.diagonal_elim, fromBlocks_multiply]
  have h (A B C D : Matrix c.ι c.ι ℂ) : trace (fromBlocks A B C D) = trace A + trace D :=
    Fintype.sum_sum_type _
  rw [h]
  simp only [add_zero, map_zero, zero_smul, mul_zero, zero_add, mul_neg, trace_neg,
    smul_mul_assoc, trace_smul, smul_eq_mul]
  ring

end CliffordMatrices

/-! ### Prescribed traces -/

open Polynomial in
/-- An integral polynomial is a sum `∑ ε_i X^{w_i}` with signs `ε_i`. -/
theorem exists_signed_powers (Q : ℤ[X]) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (w : κ → ℕ) (ε : κ → ℤˣ), ∀ z : ℂ, ∑ i, ((ε i : ℤ) : ℂ) * z ^ w i = aeval z Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨κ, _, _, w, ε, h⟩ := hP
    obtain ⟨κ', _, _, w', ε', h'⟩ := hQ
    refine ⟨κ ⊕ κ', inferInstance, inferInstance, Sum.elim w w', Sum.elim ε ε', fun z => ?_⟩
    rw [Fintype.sum_sum_type, map_add, ← h, ← h']
    rfl
  | monomial n a =>
    refine ⟨Fin a.natAbs, inferInstance, inferInstance, fun _ => n,
      fun _ => if 0 ≤ a then 1 else -1, fun z => ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, aeval_monomial, nsmul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [← Int.cast_natCast, ← Int.cast_mul, eq_intCast, Int.cast_inj]
    split_ifs with h
    · rw [Units.val_one, mul_one, Int.natAbs_of_nonneg h]
    · rw [Units.val_neg, Units.val_one, mul_neg, mul_one, Int.ofNat_natAbs_of_nonpos (by omega),
        neg_neg]

open Polynomial in
/-- **Clifford matrices with prescribed traces**: for each `n` and each integral polynomial `Q`
there are equivariant Clifford matrices with `tr (D(t) J(0, 1)) = (1 - t)ⁿ Q(t)`. -/
theorem exists_cliffordMatrices (n : ℕ) (Q : ℤ[X]) : ∃ c : CliffordMatrices n, ∀ t : Circle,
    (c.diag t * c.mat 0 1).trace = (1 - (t : ℂ)) ^ n * aeval (t : ℂ) Q := by
  induction n with
  | zero =>
    obtain ⟨κ, _, _, w, ε, h⟩ := exists_signed_powers Q
    refine ⟨.base w ε, fun t => ?_⟩
    rw [pow_zero, one_mul, ← h]
    change trace (diagonal (fun i => (t : ℂ) ^ w i) *
      diagonal fun i => ((ε i : ℤ) : ℂ) * ((1 : ℝ) : ℂ)) = _
    rw [diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_one, mul_one, mul_comm]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c.step, fun t => by rw [c.trace_step, hc, pow_succ', mul_assoc]⟩

end TopComb
