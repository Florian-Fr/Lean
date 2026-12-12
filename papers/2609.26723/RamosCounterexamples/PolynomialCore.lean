module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

/-!
# The algebra of modified complex polynomial multiplication

Complex multiplication of coefficient polynomials supplies symmetric real bilinear forms.
Replacing the real coefficient of `X` by a positive definite form preserves
nonsingularity. This file proves the coefficient estimates and the algebraic obstruction
used in Lemma 4.1 of arXiv:2609.26723.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Polynomial LinearMap

namespace RamosCounterexamples.PolynomialConstruction

variable {n : ℕ}

/-- Regard a finite coefficient vector as a complex polynomial. -/
def polynomial (p : Fin n → ℂ) : ℂ[X] :=
  ∑ i : Fin n, Polynomial.monomial (i : ℕ) (p i)

@[simp] theorem polynomial_add (p q : Fin n → ℂ) :
    polynomial (p + q) = polynomial p + polynomial q := by
  simp [polynomial, Finset.sum_add_distrib]

@[simp] theorem polynomial_smul (a : ℝ) (p : Fin n → ℂ) :
    polynomial (a • p) = a • polynomial p := by
  simp [polynomial, Polynomial.smul_monomial, Finset.smul_sum]

@[simp] theorem polynomial_zero : polynomial (0 : Fin n → ℂ) = 0 := by
  simp [polynomial]

@[simp] theorem coeff_polynomial (p : Fin n → ℂ) (i : Fin n) :
    (polynomial p).coeff i = p i := by
  classical
  simp only [polynomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hji]
  · simp

theorem coeff_polynomial_of_ge (p : Fin n → ℂ) {k : ℕ} (hk : n ≤ k) :
    (polynomial p).coeff k = 0 := by
  classical
  simp only [polynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (i : ℕ) ≠ k := by omega
  simp [Polynomial.coeff_monomial, hi]

theorem polynomial_injective : Function.Injective (polynomial (n := n)) := by
  intro p q h
  funext i
  simpa using congrArg (fun f : ℂ[X] => f.coeff i) h

@[simp] theorem polynomial_eq_zero_iff (p : Fin n → ℂ) :
    polynomial p = 0 ↔ p = 0 := by
  rw [← polynomial_zero]
  exact polynomial_injective.eq_iff

/-- A product has no coefficients beyond the prescribed output range. -/
theorem coeff_product_of_ge (p q : Fin n → ℂ) {k : ℕ} (hk : 2 * n - 1 ≤ k) :
    (polynomial p * polynomial q).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij' := Finset.mem_antidiagonal.mp hij
  by_cases hi : n ≤ ij.1
  · simp [coeff_polynomial_of_ge p hi]
  · have hj : n ≤ ij.2 := by omega
    simp [coeff_polynomial_of_ge q hj]

/-- The coefficientwise Hermitian pairing is zero when a product is supported only at `X`.
The proof only needs the ordinary degree: one nonzero factor must be constant. -/
theorem coeff_mul_conj_eq_zero_of_product_monomial
    (p q : ℂ[X]) (a : ℂ) (h : p * q = Polynomial.monomial 1 a) (k : ℕ) :
    p.coeff k * star (q.coeff k) = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hd : p.natDegree + q.natDegree ≤ 1 := by
    rw [← Polynomial.natDegree_mul hp hq, h]
    exact Polynomial.natDegree_monomial_le a
  have hzero : p.coeff 0 * q.coeff 0 = 0 := by
    have hh := congrArg (fun f : ℂ[X] => f.coeff 0) h
    simpa using hh
  by_cases hk : k = 0
  · subst k
    rcases mul_eq_zero.mp hzero with hp0 | hq0
    · simp [hp0]
    · simp [hq0]
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hd' : p.natDegree = 0 ∨ q.natDegree = 0 := by omega
    rcases hd' with hp0 | hq0
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]
      simp

/-- The real or imaginary part of a product coefficient, as a real bilinear form. -/
def coefficientForm (k : ℕ) (imaginary : Bool) :
    LinearMap.BilinForm ℝ (Fin n → ℂ) :=
  LinearMap.mk₂ ℝ
    (fun p q => if imaginary then ((polynomial p * polynomial q).coeff k).im
      else ((polynomial p * polynomial q).coeff k).re)
    (by intro p q r; cases imaginary <;> simp [add_mul])
    (by intro a p q; cases imaginary <;> simp)
    (by intro p q r; cases imaginary <;> simp [mul_add])
    (by intro a p q; cases imaginary <;> simp)

@[simp] theorem coefficientForm_apply (k : ℕ) (imaginary : Bool) (p q : Fin n → ℂ) :
    coefficientForm k imaginary p q =
      if imaginary then ((polynomial p * polynomial q).coeff k).im
      else ((polynomial p * polynomial q).coeff k).re := rfl

theorem coefficientForm_symm (k : ℕ) (imaginary : Bool) (p q : Fin n → ℂ) :
    coefficientForm k imaginary p q = coefficientForm k imaginary q p := by
  simp only [coefficientForm_apply, mul_comm]

/-- Real part of the Hermitian coefficient pairing. -/
def coefficientInner : LinearMap.BilinForm ℝ (Fin n → ℂ) :=
  LinearMap.mk₂ ℝ (fun p q => ∑ i : Fin n, ((p i).re * (q i).re + (p i).im * (q i).im))
    (by intro p q r; simp [add_mul, Finset.sum_add_distrib]; ring)
    (by intro a p q; simp [mul_add, Finset.mul_sum]; congr 1; ext i; ring)
    (by intro p q r; simp [mul_add, Finset.sum_add_distrib]; ring)
    (by intro a p q; simp [mul_add, Finset.mul_sum]; congr 1; ext i; ring)

@[simp] theorem coefficientInner_apply (p q : Fin n → ℂ) :
    coefficientInner p q = ∑ i, ((p i).re * (q i).re + (p i).im * (q i).im) := rfl

theorem coefficientInner_symm (p q : Fin n → ℂ) :
    coefficientInner p q = coefficientInner q p := by
  simp only [coefficientInner_apply, mul_comm]

/-- The positive definite replacement for the real coefficient of `X`. -/
def definiteForm : LinearMap.BilinForm ℝ (Fin n → ℂ) :=
  coefficientInner + (1 / 2 : ℝ) • coefficientForm 1 false

@[simp] theorem definiteForm_apply (p q : Fin n → ℂ) :
    definiteForm p q = coefficientInner p q + (1 / 2 : ℝ) * coefficientForm 1 false p q := rfl

theorem definiteForm_symm (p q : Fin n → ℂ) : definiteForm p q = definiteForm q p := by
  simp only [definiteForm_apply, coefficientInner_symm p q, coefficientForm_symm 1 false p q]

/-- The squared Euclidean norm of a coefficient vector. -/
def squareNorm (p : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (p i)

theorem squareNorm_nonneg (p : Fin n → ℂ) : 0 ≤ squareNorm p :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (p i))

theorem squareNorm_pos {p : Fin n → ℂ} (hp : p ≠ 0) : 0 < squareNorm p := by
  classical
  have hex : ∃ i, p i ≠ 0 := by contrapose! hp; ext i; exact hp i
  obtain ⟨i, hi⟩ := hex
  apply Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (p j))
  exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

@[simp] theorem coefficientInner_self (p : Fin n → ℂ) :
    coefficientInner p p = squareNorm p := by
  simp [coefficientInner_apply, squareNorm, Complex.normSq_apply]

/-- The replacement form dominates half the squared coefficient norm. -/
theorem definiteForm_lower_bound (hn : 2 ≤ n) (p : Fin n → ℂ) :
    (1 / 2 : ℝ) * squareNorm p ≤ definiteForm p p := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o]
  have hsum : Complex.normSq (p z) + Complex.normSq (p o) ≤ squareNorm p := by
    calc
      _ = ∑ i ∈ ({z, o} : Finset (Fin n)), Complex.normSq (p i) := by simp [hzo]
      _ ≤ ∑ i, Complex.normSq (p i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
          intro i _ _
          exact Complex.normSq_nonneg (p i))
  have h0 : (polynomial p).coeff 0 = p z := coeff_polynomial p z
  have h1 : (polynomial p).coeff 1 = p o := coeff_polynomial p o
  have hD : definiteForm p p = squareNorm p + (p z * p o).re := by
    simp only [definiteForm_apply, coefficientInner_self, coefficientForm_apply,
      Bool.false_eq_true, ↓reduceIte, Polynomial.mul_coeff_one, h0, h1,
      Complex.add_re, Complex.mul_re]
    ring
  rw [hD]
  simp only [Complex.normSq_apply, Complex.mul_re] at *
  nlinarith [sq_nonneg ((p z).re + (p o).re), sq_nonneg ((p z).im - (p o).im)]

theorem definiteForm_pos (hn : 2 ≤ n) {p : Fin n → ℂ} (hp : p ≠ 0) :
    0 < definiteForm p p :=
  lt_of_lt_of_le (mul_pos (by norm_num) (squareNorm_pos hp)) (definiteForm_lower_bound hn p)

theorem coeff_norm_sq_le (p : Fin n → ℂ) (k : ℕ) :
    ‖(polynomial p).coeff k‖ ^ 2 ≤ squareNorm p := by
  by_cases hk : k < n
  · rw [show k = (⟨k, hk⟩ : Fin n).val from rfl, coeff_polynomial, Complex.sq_norm]
    exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (p i)) (Finset.mem_univ _)
  · rw [coeff_polynomial_of_ge p (Nat.le_of_not_gt hk)]
    simpa using squareNorm_nonneg p

/-- A coarse convolution estimate, sufficient for the positive definite perturbation. -/
theorem product_coeff_norm_le (p : Fin n → ℂ) (k : ℕ) :
    ‖(polynomial p * polynomial p).coeff k‖ ≤ (k + 1 : ℝ) * squareNorm p := by
  rw [Polynomial.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ Finset.antidiagonal k,
        ‖(polynomial p).coeff ij.1 * (polynomial p).coeff ij.2‖ := norm_sum_le _ _
    _ ≤ ∑ _ij ∈ Finset.antidiagonal k, squareNorm p := by
      apply Finset.sum_le_sum
      intro ij _
      rw [norm_mul]
      have h₁ := coeff_norm_sq_le p ij.1
      have h₂ := coeff_norm_sq_le p ij.2
      nlinarith [sq_nonneg (‖(polynomial p).coeff ij.1‖ - ‖(polynomial p).coeff ij.2‖)]
    _ = (k + 1 : ℝ) * squareNorm p := by simp

theorem abs_coefficientForm_le (p : Fin n → ℂ) (k : ℕ) (imaginary : Bool) :
    |coefficientForm k imaginary p p| ≤ (k + 1 : ℝ) * squareNorm p := by
  cases imaginary
  · exact (Complex.abs_re_le_norm _).trans (product_coeff_norm_le p k)
  · exact (Complex.abs_im_le_norm _).trans (product_coeff_norm_le p k)

/-- All output coordinates of ordinary complex multiplication. -/
abbrev Output (n : ℕ) := Fin (2 * n - 1) × Bool

/-- Replace the real coefficient of `X` and retain every other coordinate. -/
def modifiedForm (i : Output n) : LinearMap.BilinForm ℝ (Fin n → ℂ) :=
  if (i.1 : ℕ) = 1 ∧ i.2 = false then definiteForm
  else coefficientForm i.1 i.2

theorem modifiedForm_symm (i : Output n) (p q : Fin n → ℂ) :
    modifiedForm i p q = modifiedForm i q p := by
  unfold modifiedForm
  split
  · exact definiteForm_symm p q
  · exact coefficientForm_symm _ _ p q

/-- Vanishing of the retained coordinates restricts the product to a real multiple of `X`. -/
theorem product_monomial_of_modified_zero (hn : 2 ≤ n) (p q : Fin n → ℂ)
    (h : ∀ i, modifiedForm i p q = 0) :
    polynomial p * polynomial q = Polynomial.monomial 1
      (((polynomial p * polynomial q).coeff 1).re : ℂ) := by
  have him (k : Fin (2 * n - 1)) : ((polynomial p * polynomial q).coeff k).im = 0 := by
    simpa [modifiedForm, coefficientForm_apply] using h (k, true)
  have hre (k : Fin (2 * n - 1)) (hk : (k : ℕ) ≠ 1) :
      ((polynomial p * polynomial q).coeff k).re = 0 := by
    simpa [modifiedForm, coefficientForm_apply, hk] using h (k, false)
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  by_cases hk : k < 2 * n - 1
  · let j : Fin (2 * n - 1) := ⟨k, hk⟩
    by_cases h1 : k = 1
    · subst k
      apply Complex.ext
      · simp
      · simpa using him j
    · have hreal := hre j h1
      have himag := him j
      apply Complex.ext
      · simpa [Polynomial.coeff_monomial, h1, Ne.symm h1] using hreal
      · simpa [Polynomial.coeff_monomial, h1, Ne.symm h1] using himag
  · have h1 : 1 ≠ k := by omega
    simp [coeff_product_of_ge p q (Nat.le_of_not_gt hk), Polynomial.coeff_monomial, h1]

/-- The modified family is nonsingular over the reals. -/
theorem modifiedForm_nonsingular (hn : 2 ≤ n) (p q : Fin n → ℂ)
    (h : ∀ i, modifiedForm i p q = 0) : p = 0 ∨ q = 0 := by
  let oneIndex : Fin (2 * n - 1) := ⟨1, by omega⟩
  have hD : definiteForm p q = 0 := by
    simpa [modifiedForm, oneIndex] using h (oneIndex, false)
  have hprod := product_monomial_of_modified_zero hn p q h
  have hinner : coefficientInner p q = 0 := by
    rw [coefficientInner_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi := coeff_mul_conj_eq_zero_of_product_monomial
      (polynomial p) (polynomial q) _ hprod i
    have hi' := congrArg Complex.re hi
    simpa [Complex.mul_re] using hi'
  have hre : ((polynomial p * polynomial q).coeff 1).re = 0 := by
    simp only [definiteForm_apply, hinner, coefficientForm_apply, Bool.false_eq_true,
      ↓reduceIte, zero_add] at hD
    linarith
  rw [hre, Complex.ofReal_zero, map_zero] at hprod
  rcases mul_eq_zero.mp hprod with hp | hq
  · exact Or.inl ((polynomial_eq_zero_iff p).mp hp)
  · exact Or.inr ((polynomial_eq_zero_iff q).mp hq)

/-- Positive definite versions of the modified forms. The coefficient `4n+1` permits
the coarse convolution estimate above; the output count is unchanged. -/
def positiveForm (i : Output n) : LinearMap.BilinForm ℝ (Fin n → ℂ) :=
  if (i.1 : ℕ) = 1 ∧ i.2 = false then definiteForm
  else coefficientForm i.1 i.2 + (4 * (n : ℝ) + 1) • definiteForm

theorem positiveForm_symm (i : Output n) (p q : Fin n → ℂ) :
    positiveForm i p q = positiveForm i q p := by
  unfold positiveForm
  split
  · exact definiteForm_symm p q
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      coefficientForm_symm _ _ p q, definiteForm_symm p q]

theorem positiveForm_pos (hn : 2 ≤ n) (i : Output n) {p : Fin n → ℂ} (hp : p ≠ 0) :
    0 < positiveForm i p p := by
  unfold positiveForm
  split
  · exact definiteForm_pos hn hp
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hS := squareNorm_pos hp
    have hD := definiteForm_lower_bound hn p
    have hB := (abs_le.mp (abs_coefficientForm_le p i.1 i.2)).1
    have hi : (i.1.val + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : i.1.val + 1 ≤ 2 * n)
    have hmul := mul_le_mul_of_nonneg_right hi hS.le
    have hDmul := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4 * (n : ℝ) + 1)
    nlinarith

theorem positiveForm_nonsingular (hn : 2 ≤ n) (p q : Fin n → ℂ)
    (h : ∀ i, positiveForm i p q = 0) : p = 0 ∨ q = 0 := by
  let oneIndex : Fin (2 * n - 1) := ⟨1, by omega⟩
  have hD : definiteForm p q = 0 := by
    simpa [positiveForm, oneIndex] using h (oneIndex, false)
  apply modifiedForm_nonsingular hn p q
  intro i
  have hi := h i
  unfold positiveForm at hi
  unfold modifiedForm
  split_ifs with hspecial
  · exact hD
  · simpa [hspecial, hD] using hi

end RamosCounterexamples.PolynomialConstruction
