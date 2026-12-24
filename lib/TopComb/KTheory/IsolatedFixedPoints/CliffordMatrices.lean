module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Instances.Matrix

/-!
# Clifford matrices of a complex vector space

For `v ∈ ℂⁿ` we define a hermitian matrix `c(v)` of size `2ⁿ` with `c(v)² = ‖v‖²`
(`TopComb.Clifford.cl`, `TopComb.Clifford.cl_mul_self`), by
`c(z, v) = c(v) ⊗ σ₃ + 1 ⊗ (0 z̄; z 0)`. These are the matrices of the Clifford module `Λ^*(ℂⁿ)`.

* The matrices which commute with all `c(v)` are the scalar matrices
  (`TopComb.Clifford.exists_eq_smul_one`).
* The grading `Γ` of the module anticommutes with all `c(v)` (`TopComb.Clifford.gam_mul_cl`).
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace TopComb.Clifford

/-! ### Definition -/

/-- The index set of the Clifford matrices, with `2ⁿ` elements. -/
def Index : ℕ → Type
  | 0 => Unit
  | n + 1 => Index n × Fin 2

instance Index.instFintype : ∀ n, Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ (Index.instFintype n) _

instance Index.instDecidableEq : ∀ n, DecidableEq (Index n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd _ _ (Index.instDecidableEq n) _

/-- The matrix `σ₃ = diag(1, -1)`. -/
def sigma : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix `(0 z̄; z 0)`. -/
def off (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, conj z; z, 0]

theorem sigma_mul_self : sigma * sigma = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma]

theorem off_mul_off (z w : ℂ) : off z * off w = !![conj z * w, 0; 0, z * conj w] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [off]

theorem off_mul_self (z : ℂ) : off z * off z = ((‖z‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  rw [off_mul_off, mul_comm z, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sigma_mul_off (z : ℂ) : sigma * off z = -(off z * sigma) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma, off]

theorem off_add (z w : ℂ) : off (z + w) = off z + off w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [off]

theorem off_smul (a : ℝ) (z : ℂ) : off (a * z) = (a : ℂ) • off z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [off]

theorem continuous_off : Continuous off := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [off] <;> simp <;> fun_prop

/-- The Clifford matrices as a function on `Fin n → ℂ`. -/
def pre : ∀ n, (Fin n → ℂ) → Matrix (Index n) (Index n) ℂ
  | 0, _ => 0
  | n + 1, v => (pre n (Fin.tail v) ⊗ₖ sigma + 1 ⊗ₖ off (v 0) :
      Matrix (Index n × Fin 2) (Index n × Fin 2) ℂ)

/-- The Clifford matrix `c(v)` of a vector `v ∈ ℂⁿ`. -/
def cl {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) : Matrix (Index n) (Index n) ℂ := pre n v.ofLp

theorem pre_succ {n : ℕ} (v : Fin (n + 1) → ℂ) : pre (n + 1) v =
    (pre n (Fin.tail v) ⊗ₖ sigma + 1 ⊗ₖ off (v 0) :
      Matrix (Index n × Fin 2) (Index n × Fin 2) ℂ) := rfl

theorem pre_add : ∀ {n : ℕ} (v w : Fin n → ℂ), pre n (v + w) = pre n v + pre n w
  | 0, _, _ => (add_zero _).symm
  | n + 1, v, w => by
    have h : Fin.tail (v + w) = Fin.tail v + Fin.tail w := rfl
    rw [pre_succ, pre_succ, pre_succ, h, pre_add, Pi.add_apply, off_add, add_kronecker,
      kronecker_add]
    abel

theorem pre_smul : ∀ {n : ℕ} (a : ℝ) (v : Fin n → ℂ), pre n ((a : ℂ) • v) = (a : ℂ) • pre n v
  | 0, _, _ => (smul_zero _).symm
  | n + 1, a, v => by
    have h : Fin.tail ((a : ℂ) • v) = (a : ℂ) • Fin.tail v := rfl
    rw [pre_succ, pre_succ, h, pre_smul, Pi.smul_apply, smul_eq_mul, off_smul, smul_kronecker,
      kronecker_smul]
    exact (smul_add _ _ _).symm

theorem continuous_pre : ∀ n : ℕ, Continuous (pre n)
  | 0 => continuous_const
  | n + 1 => by
    refine continuous_matrix fun i j ↦ ?_
    have h1 : Continuous fun v : Fin (n + 1) → ℂ ↦ pre n (Fin.tail v) :=
      (continuous_pre n).comp (continuous_pi fun k ↦ continuous_apply k.succ)
    have h2 : Continuous fun v : Fin (n + 1) → ℂ ↦ off (v 0) :=
      continuous_off.comp (continuous_apply 0)
    exact ((h1.matrix_elem i.1 j.1).mul continuous_const).add
      (continuous_const.mul (h2.matrix_elem i.2 j.2))

/-! ### The doubling step -/

section Doubling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `C ⊗ σ₃ + 1 ⊗ (0 z̄; z 0)`. -/
def dbl (C : Matrix ι ι ℂ) (z : ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  C ⊗ₖ sigma + 1 ⊗ₖ off z

theorem dbl_mul_self {C : Matrix ι ι ℂ} {a : ℝ} (h : C * C = (a : ℂ) • 1) (z : ℂ) :
    dbl C z * dbl C z = ((‖z‖ ^ 2 + a : ℝ) : ℂ) • 1 := by
  have h2 : C ⊗ₖ sigma * (1 : Matrix ι ι ℂ) ⊗ₖ off z +
      (1 : Matrix ι ι ℂ) ⊗ₖ off z * C ⊗ₖ sigma = 0 := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, sigma_mul_off, Matrix.mul_one, Matrix.one_mul,
      ← kronecker_add, neg_add_cancel, kronecker_zero]
  have h3 : C ⊗ₖ sigma * C ⊗ₖ sigma = (a : ℂ) • 1 := by
    rw [← mul_kronecker_mul, h, sigma_mul_self, smul_kronecker, one_kronecker_one]
  have h4 : (1 : Matrix ι ι ℂ) ⊗ₖ off z * (1 : Matrix ι ι ℂ) ⊗ₖ off z =
      ((‖z‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← mul_kronecker_mul, off_mul_self, kronecker_smul, Matrix.one_mul, one_kronecker_one]
  rw [dbl, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h3, h4, ofReal_add, add_smul]
  linear_combination (norm := abel) h2

theorem grade_mul_dbl {C Γ : Matrix ι ι ℂ} (h : Γ * C = -(C * Γ)) (z : ℂ) :
    Γ ⊗ₖ sigma * dbl C z = -(dbl C z * Γ ⊗ₖ sigma) := by
  rw [dbl, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, h, sigma_mul_off, Matrix.mul_one,
    Matrix.one_mul, neg_add]
  congr 1 <;> ext i j <;> simp

/-- A matrix which commutes with all matrices `1 ⊗ (0 z̄; z 0)` has the form `X ⊗ 1`. -/
theorem exists_eq_kronecker_one {X : Matrix (ι × Fin 2) (ι × Fin 2) ℂ}
    (h : ∀ z, X * ((1 : Matrix ι ι ℂ) ⊗ₖ off z) = ((1 : Matrix ι ι ℂ) ⊗ₖ off z) * X) :
    X = (X.submatrix (fun i ↦ (i, 0)) fun i ↦ (i, 0)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 (z : ℂ) (i j : ι) (a b : Fin 2) :
      ∑ c, X (i, a) (j, c) * off z c b = ∑ c, off z a c * X (i, c) (j, b) := by
    have h2 := congrFun (congrFun (h z) (i, a)) (j, b)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
    simp only [kronecker_apply, Matrix.one_apply] at h2
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)] at h2
    simpa using h2
  have e1 (i j : ι) : X (i, 0) (j, 0) = X (i, 1) (j, 1) := by
    simpa [off, Fin.sum_univ_two] using h1 1 i j 0 1
  have e2 (i j : ι) : X (i, 0) (j, 1) = X (i, 1) (j, 0) := by
    simpa [off, Fin.sum_univ_two] using h1 1 i j 0 0
  have e3 (i j : ι) : X (i, 0) (j, 1) = -X (i, 1) (j, 0) := by
    have h2 := h1 I i j 0 0
    simp only [off, Fin.sum_univ_two] at h2
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_zero,
      cons_val_one, zero_add, conj_I, zero_mul] at h2
    refine mul_right_cancel₀ I_ne_zero (h2.trans ?_)
    ring
  have e4 (i j : ι) : X (i, 1) (j, 0) = 0 := by
    have h2 := (e2 i j).symm.trans (e3 i j)
    exact self_eq_neg.1 h2
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [kronecker_apply, submatrix_apply]
  fin_cases a <;> fin_cases b
  · simp
  · simp [e2, e4]
  · simp [e4]
  · simp [e1]

omit [Fintype ι] [DecidableEq ι] in
theorem kronecker_left_cancel {A B : Matrix ι ι ℂ} (h : A ⊗ₖ sigma = B ⊗ₖ sigma) : A = B := by
  ext i j
  have h1 := congrFun (congrFun h (i, 0)) (j, 0)
  simpa [kronecker_apply, sigma] using h1

/-- The commutant of a doubled family of matrices. -/
theorem exists_eq_kronecker_one_of_dbl {V : Type*} {C : V → Matrix ι ι ℂ} {v₀ : V} (h0 : C v₀ = 0)
    {X : Matrix (ι × Fin 2) (ι × Fin 2) ℂ} (h : ∀ v z, X * dbl (C v) z = dbl (C v) z * X) :
    ∃ Y : Matrix ι ι ℂ, X = Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ ∀ v, Y * C v = C v * Y := by
  have h2 (z : ℂ) : X * (1 ⊗ₖ off z) = (1 ⊗ₖ off z) * X := by
    have h3 := h v₀ z
    rwa [dbl, h0, zero_kronecker, zero_add] at h3
  have h3 := exists_eq_kronecker_one h2
  refine ⟨_, h3, fun v ↦ kronecker_left_cancel ?_⟩
  have h4 := h v 0
  rw [dbl, Matrix.mul_add, Matrix.add_mul, h2, add_left_inj] at h4
  rw [h3, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h4
  exact h4

end Doubling

/-! ### The Clifford relations -/

theorem pre_mul_self : ∀ {n : ℕ} (v : Fin n → ℂ),
    pre n v * pre n v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) • 1
  | 0, v => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, ofReal_zero, zero_smul]
    exact Matrix.mul_zero _
  | n + 1, v => by
    rw [Fin.sum_univ_succ]
    exact dbl_mul_self (pre_mul_self (Fin.tail v)) (v 0)

variable {n : ℕ}

theorem cl_add (v w : EuclideanSpace ℂ (Fin n)) : cl (v + w) = cl v + cl w := pre_add _ _

theorem cl_real_smul (a : ℝ) (v : EuclideanSpace ℂ (Fin n)) : cl (a • v) = (a : ℂ) • cl v :=
  (congrArg (pre n) (funext fun _ ↦ Complex.real_smul)).trans (pre_smul a v.ofLp)

theorem cl_zero : cl (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  have h := cl_real_smul 0 (0 : EuclideanSpace ℂ (Fin n))
  rwa [zero_smul, ofReal_zero, zero_smul] at h

theorem continuous_cl : Continuous (cl : EuclideanSpace ℂ (Fin n) → _) :=
  (continuous_pre n).comp (PiLp.continuous_ofLp 2 _)

/-- **The Clifford relation** `c(v)² = ‖v‖²`. -/
theorem cl_mul_self (v : EuclideanSpace ℂ (Fin n)) : cl v * cl v = ((‖v‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact pre_mul_self v.ofLp

/-- The polarized Clifford relation `c(v) c(w) + c(w) c(v) = 2 ⟨v, w⟩`. -/
theorem cl_mul_add (v w : EuclideanSpace ℂ (Fin n)) :
    cl v * cl w + cl w * cl v = ((2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • 1 := by
  have h := cl_mul_self (v + w)
  rw [cl_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, cl_mul_self, cl_mul_self,
    norm_add_sq_real] at h
  have h2 : ((‖v‖ ^ 2 + 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Index n) (Index n) ℂ) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) • 1 + ((2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • 1 + ((‖w‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← add_smul, ← add_smul, ofReal_add, ofReal_add]
  rw [h2] at h
  linear_combination (norm := abel) h

theorem cl_mul_eq_neg {v w : EuclideanSpace ℂ (Fin n)} (h : ⟪v, w⟫_ℝ = 0) :
    cl v * cl w = -(cl w * cl v) := by
  have h1 := cl_mul_add v w
  rw [h, mul_zero, ofReal_zero, zero_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-! ### The commutant -/

/-- **The commutant of the Clifford matrices** consists of the scalar matrices. -/
theorem exists_eq_smul_one : ∀ {n : ℕ} {X : Matrix (Index n) (Index n) ℂ}
    (_ : ∀ v : EuclideanSpace ℂ (Fin n), X * cl v = cl v * X), ∃ a : ℂ, X = a • 1
  | 0, X, _ => ⟨X () (), by
      ext i j
      change X () () = X () () * (1 : Matrix Unit Unit ℂ) () ()
      rw [Matrix.one_apply_eq, mul_one]⟩
  | n + 1, X, h => by
    obtain ⟨Y, h1, h2⟩ := exists_eq_kronecker_one_of_dbl (C := pre n) (v₀ := 0) cl_zero
      (X := X) fun v z ↦ h (WithLp.toLp 2 (Fin.cons z v))
    obtain ⟨a, ha⟩ := exists_eq_smul_one (X := Y) fun v ↦ h2 v.ofLp
    refine ⟨a, h1.trans ?_⟩
    rw [ha, smul_kronecker, one_kronecker_one]
    rfl

/-! ### The grading -/

/-- The grading `Γ` of the Clifford module. -/
def gam : ∀ n, Matrix (Index n) (Index n) ℂ
  | 0 => 1
  | n + 1 => (gam n ⊗ₖ sigma : Matrix (Index n × Fin 2) (Index n × Fin 2) ℂ)

theorem gam_mul_self : ∀ n, gam n * gam n = 1
  | 0 => Matrix.one_mul _
  | n + 1 => (mul_kronecker_mul (gam n) (gam n) sigma sigma).symm.trans (by
      rw [gam_mul_self, sigma_mul_self]
      exact one_kronecker_one)

theorem gam_mul_pre : ∀ {n : ℕ} (v : Fin n → ℂ), gam n * pre n v = -(pre n v * gam n)
  | 0, v => by
    change _ * (0 : Matrix _ _ ℂ) = -((0 : Matrix _ _ ℂ) * _)
    rw [Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  | _ + 1, v => grade_mul_dbl (gam_mul_pre (Fin.tail v)) (v 0)

theorem gam_mul_cl (v : EuclideanSpace ℂ (Fin n)) : gam n * cl v = -(cl v * gam n) :=
  gam_mul_pre _

end TopComb.Clifford
