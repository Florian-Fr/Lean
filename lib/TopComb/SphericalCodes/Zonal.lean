module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Zonal harmonics and Gegenbauer kernels

For `y ∈ ℝⁿ` the zonal harmonic `zonal y k` is built as an explicit polynomial in
`X₀, …, Xₙ₋₁` by the Gegenbauer three-term recurrence. It is homogeneous and harmonic.
Its Fischer pairing `∑ α! pₐ qₐ` with another zonal harmonic is a positive multiple of the
Gegenbauer polynomial `geg n ⟨x, y⟩ k` when `x` and `y` are unit vectors. This writes the
Gegenbauer kernel on the sphere as a Gram matrix with at most `C(n+k-1, k)` coordinates.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ZonalHarmonic.lean`.
-/

noncomputable section
namespace TopComb.Zonal

open MvPolynomial Finset

variable {n : ℕ}

/-- The linear form `X ↦ ⟨y, X⟩`. -/
def lin (y : Fin n → ℝ) : MvPolynomial (Fin n) ℝ := ∑ i, C (y i) * X i

/-- The quadratic form `|X|²`. -/
def quad (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, X i * X i

/-- The squared length of a vector. -/
def sq (y : Fin n → ℝ) : ℝ := ∑ i, y i * y i

/-- The derivative in the direction `y`. -/
def dir (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (y i) * pderiv i p

/-- The Laplacian. -/
def lap (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ := ∑ i, pderiv i (pderiv i p)

/-- The zonal harmonic of degree `k` with pole `y`. -/
def zonal (y : Fin n → ℝ) : ℕ → MvPolynomial (Fin n) ℝ
  | 0 => 1
  | 1 => lin y
  | k + 2 => C ((k + n - 1 : ℝ)⁻¹) *
      (C (2 * k + n : ℝ) * (lin y * zonal y (k + 1)) - C ((k + 1) * sq y) * (quad n * zonal y k))

/-- The Gegenbauer polynomial for `ℝⁿ`, normalized by `geg n 1 k = 1`. -/
def geg (n : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | k + 2 => (k + n - 1 : ℝ)⁻¹ * ((2 * k + n) * (t * geg n t (k + 1)) - (k + 1) * geg n t k)

/-- The leading coefficient of `zonal y k` in powers of `lin y`. -/
def lead (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + n - 1 : ℝ)⁻¹ * (2 * k + n) * lead n (k + 1)

/-! ### Derivatives -/

theorem pderiv_lin (y : Fin n → ℝ) (i : Fin n) : pderiv i (lin y) = C (y i) := by
  simp [lin, map_sum, pderiv_X, Pi.single_apply]

theorem pderiv_quad (i : Fin n) : pderiv i (quad n) = 2 * X i := by
  simp only [quad, map_sum, pderiv_mul, pderiv_X, Pi.single_apply]
  simp [Finset.sum_add_distrib, two_mul]

theorem pderiv_two_mul_X (i : Fin n) : pderiv i (2 * X i : MvPolynomial (Fin n) ℝ) = 2 := by
  rw [show (2 : MvPolynomial (Fin n) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C_mul,
    pderiv_X_self, mul_one]

theorem dir_add (y : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    dir y (p + q) = dir y p + dir y q := by
  simp [dir, mul_add, Finset.sum_add_distrib]

theorem dir_sub (y : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    dir y (p - q) = dir y p - dir y q := by
  simp [dir, mul_sub, Finset.sum_sub_distrib]

theorem dir_C_mul (y : Fin n → ℝ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    dir y (C c * p) = C c * dir y p := by
  simp only [dir, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dir_mul (y : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    dir y (p * q) = dir y p * q + p * dir y q := by
  simp only [dir, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem dir_lin (y : Fin n → ℝ) : dir y (lin y) = C (sq y) := by
  simp [dir, pderiv_lin, sq, map_sum, map_mul]

theorem dir_quad (y : Fin n → ℝ) : dir y (quad n) = 2 * lin y := by
  simp only [dir, pderiv_quad, lin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dir_one (y : Fin n → ℝ) : dir y 1 = 0 := by simp [dir]

theorem lap_add (p q : MvPolynomial (Fin n) ℝ) : lap (p + q) = lap p + lap q := by
  simp [lap, Finset.sum_add_distrib]

theorem lap_sub (p q : MvPolynomial (Fin n) ℝ) : lap (p - q) = lap p - lap q := by
  simp [lap, Finset.sum_sub_distrib]

theorem lap_C_mul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) : lap (C c * p) = C c * lap p := by
  simp [lap, Finset.mul_sum]

theorem lap_mul (p q : MvPolynomial (Fin n) ℝ) :
    lap (p * q) = lap p * q + 2 * ∑ i, pderiv i p * pderiv i q + p * lap q := by
  unfold lap
  simp only [pderiv_mul, map_add]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euler {q : MvPolynomial (Fin n) ℝ} {m : ℕ} (hq : q.IsHomogeneous m) :
    ∑ i, X i * pderiv i q = (m : MvPolynomial (Fin n) ℝ) * q := by
  rw [hq.sum_X_mul_pderiv, nsmul_eq_mul]

theorem lap_lin_mul (y : Fin n → ℝ) (q : MvPolynomial (Fin n) ℝ) :
    lap (lin y * q) = 2 * dir y q + lin y * lap q := by
  rw [lap_mul]
  simp [lap, pderiv_lin, dir]

theorem lap_quad_mul {q : MvPolynomial (Fin n) ℝ} {m : ℕ} (hq : q.IsHomogeneous m) :
    lap (quad n * q) = (2 * n + 4 * m) * q + quad n * lap q := by
  rw [lap_mul]
  have h₁ : lap (quad n) = 2 * n := by
    simp only [lap, pderiv_quad, pderiv_two_mul_X, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h₂ : ∑ i, pderiv i (quad n) * pderiv i q = 2 * ((m : MvPolynomial (Fin n) ℝ) * q) := by
    rw [← euler hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pderiv_quad]; ring
  rw [h₁, h₂]
  ring

theorem lap_one : lap (1 : MvPolynomial (Fin n) ℝ) = 0 := by simp [lap]

theorem lap_lin (y : Fin n → ℝ) : lap (lin y) = 0 := by
  simp [lap, pderiv_lin]

/-! ### The recurrence -/

theorem coef_pos (hn : 2 ≤ n) (k : ℕ) : 0 < (k + n - 1 : ℝ) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

theorem zonal_rec (hn : 2 ≤ n) (y : Fin n → ℝ) (k : ℕ) :
    C (k + n - 1 : ℝ) * zonal y (k + 2) =
      C (2 * k + n : ℝ) * (lin y * zonal y (k + 1)) - C ((k + 1) * sq y) * (quad n * zonal y k) := by
  rw [zonal, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (coef_pos hn k).ne', map_one, one_mul]

theorem lin_hom (y : Fin n → ℝ) : (lin y).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem quad_hom : (quad n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

theorem zonal_hom (y : Fin n → ℝ) : ∀ k, (zonal y k).IsHomogeneous k
  | 0 => isHomogeneous_one _ _
  | 1 => lin_hom y
  | k + 2 => by
    have h₁ := ((lin_hom y).mul (zonal_hom y (k + 1))).C_mul (2 * k + n : ℝ)
    have h₂ := (quad_hom.mul (zonal_hom y k)).C_mul ((k + 1) * sq y)
    rw [show 1 + (k + 1) = k + 2 by ring] at h₁
    rw [show 2 + k = k + 2 by ring] at h₂
    simp only [zonal]
    exact (h₁.sub h₂).C_mul _

theorem coef_ne (hn : 2 ≤ n) (k : ℕ) : C (k + n - 1 : ℝ) ≠ (0 : MvPolynomial (Fin n) ℝ) := by
  rw [Ne, C_eq_zero]
  exact (coef_pos hn k).ne'

/-- Harmonicity together with the directional derivative of the zonal harmonics. -/
theorem zonal_main (hn : 2 ≤ n) (y : Fin n → ℝ) : ∀ k,
    lap (zonal y k) = 0 ∧ lap (zonal y (k + 1)) = 0 ∧
    dir y (zonal y (k + 1)) = C (((k + 1 : ℕ) : ℝ) * sq y) * zonal y k ∧
    dir y (zonal y (k + 2)) = C (((k + 2 : ℕ) : ℝ) * sq y) * zonal y (k + 1) := by
  intro k
  induction k with
  | zero =>
    have h2 := zonal_rec hn y 0
    refine ⟨lap_one, lap_lin y, ?_, ?_⟩
    · simp [zonal, dir_lin]
    · apply mul_left_cancel₀ (coef_ne hn 0)
      have d2 := congrArg (dir y) h2
      rw [dir_C_mul, dir_sub, dir_C_mul, dir_C_mul, dir_mul, dir_mul] at d2
      rw [d2]
      simp only [zonal, dir_lin, dir_quad, dir_one]
      simp only [map_add, map_sub, map_mul, map_natCast, map_one, map_zero, map_ofNat,
        Nat.cast_zero, Nat.cast_ofNat, Nat.cast_add]
      ring
  | succ k ih =>
    obtain ⟨hl0, hl1, hd1, hd2⟩ := ih
    have hrec1 := zonal_rec hn y k
    have hrec2 := zonal_rec hn y (k + 1)
    have hl2 : lap (zonal y (k + 2)) = 0 := by
      apply mul_left_cancel₀ (coef_ne hn k)
      have e := congrArg lap hrec1
      rw [lap_C_mul, lap_sub, lap_C_mul, lap_C_mul, lap_lin_mul, lap_quad_mul (zonal_hom y k),
        hl0, hl1, hd1] at e
      rw [e]
      simp only [map_add, map_sub, map_mul, map_natCast, map_one, map_ofNat, Nat.cast_add,
        Nat.cast_one]
      ring
    refine ⟨hl1, hl2, hd2, ?_⟩
    show dir y (zonal y (k + 1 + 2)) = C (((k + 1 + 2 : ℕ) : ℝ) * sq y) * zonal y (k + 2)
    apply mul_left_cancel₀ (coef_ne hn (k + 1))
    have d := congrArg (dir y) hrec2
    rw [dir_C_mul, dir_sub, dir_C_mul, dir_C_mul, dir_mul, dir_mul, dir_lin, dir_quad] at d
    rw [d, show k + 1 + 1 = k + 2 by ring, hd2, hd1]
    simp only [map_add, map_sub, map_mul, map_natCast, map_one, map_ofNat, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] at hrec1 ⊢
    linear_combination (-((k : MvPolynomial (Fin n) ℝ) + 2) * C (sq y)) * hrec1

theorem lap_zonal (hn : 2 ≤ n) (y : Fin n → ℝ) (k : ℕ) : lap (zonal y k) = 0 :=
  (zonal_main hn y k).1

theorem lead_pos (hn : 2 ≤ n) : ∀ k, 0 < lead n k
  | 0 => one_pos
  | 1 => one_pos
  | k + 2 => by
    have := coef_pos hn k
    have := lead_pos hn (k + 1)
    have : (0 : ℝ) < 2 * k + n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    simp only [lead]
    positivity

theorem zonal_decomp (y : Fin n → ℝ) :
    ∀ k, ∃ u, zonal y k = C (lead n k) * lin y ^ k + quad n * u
  | 0 => ⟨0, by simp [zonal, lead]⟩
  | 1 => ⟨0, by simp [zonal, lead]⟩
  | k + 2 => by
    obtain ⟨u, hu⟩ := zonal_decomp y (k + 1)
    refine ⟨C ((k + n - 1 : ℝ)⁻¹) * (C (2 * k + n : ℝ) * (lin y * u) - C ((k + 1) * sq y) *
      zonal y k), ?_⟩
    rw [zonal, hu, lead]
    simp only [map_mul]
    ring

/-! ### Evaluation -/

theorem eval_lin (x y : Fin n → ℝ) : eval x (lin y) = ∑ i, x i * y i := by
  simp [lin, mul_comm]

theorem eval_quad (x : Fin n → ℝ) : eval x (quad n) = sq x := by
  simp [quad, sq]

theorem eval_zonal {x y : Fin n → ℝ} (hx : sq x = 1) (hy : sq y = 1) :
    ∀ k, eval x (zonal y k) = geg n (∑ i, x i * y i) k
  | 0 => by simp [zonal, geg]
  | 1 => by simp [zonal, geg, eval_lin]
  | k + 2 => by
    simp only [zonal, geg, map_mul, map_sub, eval_C, eval_lin, eval_quad, hx, hy,
      eval_zonal hx hy (k + 1), eval_zonal hx hy k]
    ring

theorem geg_one (hn : 2 ≤ n) : ∀ k, geg n 1 k = 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [geg, geg_one hn (k + 1), geg_one hn k]
    rw [inv_mul_eq_iff_eq_mul₀ (coef_pos hn k).ne']
    ring

/-- The three-term recurrence `t Gₖ = αₖ Gₖ₊₁ + γₖ Gₖ₋₁` at index `k + 1`. -/
theorem geg_three (hn : 2 ≤ n) (t : ℝ) (k : ℕ) :
    t * geg n t (k + 1) = (k + n - 1) / (2 * k + n) * geg n t (k + 2) +
      (k + 1) / (2 * k + n) * geg n t k := by
  have h₁ := coef_pos hn k
  have h₂ : (0 : ℝ) < 2 * k + n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [show geg n t (k + 2) = (k + n - 1 : ℝ)⁻¹ * ((2 * k + n) * (t * geg n t (k + 1)) -
    (k + 1) * geg n t k) from rfl]
  field_simp
  ring

/-! ### The Fischer pairing -/

/-- The Fischer weight `α! = ∏ᵢ αᵢ!`. -/
def fw (α : Fin n →₀ ℕ) : ℝ := ∏ i, ((α i).factorial : ℝ)

/-- The Fischer pairing `∑ α! pₐ qₐ`. -/
def fischer (p q : MvPolynomial (Fin n) ℝ) : ℝ := ∑ α ∈ p.support, fw α * p.coeff α * q.coeff α

theorem fw_pos (α : Fin n →₀ ℕ) : 0 < fw α :=
  Finset.prod_pos fun i _ => by exact_mod_cast (α i).factorial_pos

theorem fischer_eq {p : MvPolynomial (Fin n) ℝ} {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s)
    (q : MvPolynomial (Fin n) ℝ) : fischer p q = ∑ α ∈ s, fw α * p.coeff α * q.coeff α :=
  Finset.sum_subset hs fun α _ h => by simp [notMem_support_iff.mp h]

theorem fischer_add_left (p p' q : MvPolynomial (Fin n) ℝ) :
    fischer (p + p') q = fischer p q + fischer p' q := by
  rw [fischer_eq (s := p.support ∪ p'.support) support_add,
    fischer_eq (s := p.support ∪ p'.support) subset_union_left,
    fischer_eq (s := p.support ∪ p'.support) subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

theorem fischer_C_mul_left (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    fischer (C c * p) q = c * fischer p q := by
  have hs : (C c * p).support ⊆ p.support := fun α h => by
    rw [mem_support_iff, coeff_C_mul] at h
    exact mem_support_iff.mpr (right_ne_zero_of_mul h)
  rw [fischer_eq hs, fischer, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_C_mul]; ring

theorem fischer_zero_left (q : MvPolynomial (Fin n) ℝ) : fischer 0 q = 0 := by simp [fischer]

theorem fischer_sum_left {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) : fischer (∑ i ∈ s, p i) q = ∑ i ∈ s, fischer (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_left, ih]

theorem fischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin n) ℝ)
    (q : ι → MvPolynomial (Fin n) ℝ) : fischer p (∑ i ∈ s, q i) = ∑ i ∈ s, fischer p (q i) := by
  simp only [fischer, coeff_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem fischer_C_mul_right (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    fischer p (C c * q) = c * fischer p q := by
  simp only [fischer, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem fischer_monomial_left (β : Fin n →₀ ℕ) (c : ℝ) (q : MvPolynomial (Fin n) ℝ) :
    fischer (monomial β c) q = fw β * c * q.coeff β := by
  rw [fischer_eq support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem fw_add_single (β : Fin n →₀ ℕ) (i : Fin n) :
    fw (β + Finsupp.single i 1) = fw β * (β i + 1) := by
  unfold fw
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have : ∏ j ∈ univ.erase i, (((β + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ) =
      ∏ j ∈ univ.erase i, ((β j).factorial : ℝ) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
  rw [this, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

/-- Multiplication by `Xᵢ` is adjoint to `∂ᵢ`. -/
theorem fischer_X_mul (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [← pow_one (X i), ← monomial_single_add, fischer_monomial_left, fischer_monomial_left,
      coeff_pderiv, add_comm (Finsupp.single i 1) β, fw_add_single]
    ring
  | add p p' hp hp' => rw [mul_add, fischer_add_left, fischer_add_left, hp, hp']

theorem fischer_one_left (q : MvPolynomial (Fin n) ℝ) : fischer 1 q = q.coeff 0 := by
  rw [one_def, fischer_monomial_left]
  simp [fw]

theorem dir_hom (x : Fin n → ℝ) {q : MvPolynomial (Fin n) ℝ} {k : ℕ}
    (hq : q.IsHomogeneous (k + 1)) : (dir x q).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ fun _ _ => hq.pderiv.C_mul _

theorem eval_dir (x : Fin n → ℝ) {q : MvPolynomial (Fin n) ℝ} {m : ℕ} (hq : q.IsHomogeneous m) :
    eval x (dir x q) = m * eval x q := by
  have h := congrArg (eval x) (euler hq)
  simp only [map_sum, map_mul, eval_X, map_natCast] at h
  simp only [dir, map_sum, map_mul, eval_C]
  exact h

/-- Reproducing property of the powers of a linear form. -/
theorem fischer_lin_pow (x : Fin n → ℝ) : ∀ k (q : MvPolynomial (Fin n) ℝ), q.IsHomogeneous k →
    fischer (lin x ^ k) q = k.factorial * eval x q
  | 0, q, hq => by
    have h := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hq)
    rw [pow_zero, fischer_one_left]
    conv_rhs => rw [h]
    simp
  | k + 1, q, hq => by
    have e : lin x ^ (k + 1) = ∑ i, C (x i) * (X i * lin x ^ k) := by
      rw [pow_succ, mul_comm, lin, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h : ∑ i, x i * fischer (lin x ^ k) (pderiv i q) = fischer (lin x ^ k) (dir x q) := by
      rw [dir, fischer_sum_right]
      exact Finset.sum_congr rfl fun i _ => (fischer_C_mul_right _ _ _).symm
    rw [e, fischer_sum_left]
    simp only [fischer_C_mul_left, fischer_X_mul]
    rw [h, fischer_lin_pow x k _ (dir_hom x hq), eval_dir x hq, Nat.factorial_succ]
    push_cast
    ring

theorem fischer_quad_mul (u q : MvPolynomial (Fin n) ℝ) :
    fischer (quad n * u) q = fischer u (lap q) := by
  rw [quad, Finset.sum_mul, fischer_sum_left, lap, fischer_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, fischer_X_mul, fischer_X_mul]

theorem fischer_zonal (hn : 2 ≤ n) (x y : Fin n → ℝ) (k : ℕ) :
    fischer (zonal x k) (zonal y k) = lead n k * k.factorial * eval x (zonal y k) := by
  obtain ⟨u, hu⟩ := zonal_decomp x k
  have h0 : fischer u (0 : MvPolynomial (Fin n) ℝ) = 0 := by simp [fischer]
  rw [hu, fischer_add_left, fischer_C_mul_left, fischer_lin_pow x k _ (zonal_hom y k),
    fischer_quad_mul, lap_zonal hn, h0]
  ring

/-! ### Gram coordinates for the Gegenbauer kernel -/

/-- The weights of the Gram coordinates. -/
def wt (n k : ℕ) (α : Fin n →₀ ℕ) : ℝ := fw α / (lead n k * k.factorial)

theorem wt_nonneg (hn : 2 ≤ n) (k : ℕ) (α : Fin n →₀ ℕ) : 0 ≤ wt n k α := by
  have := lead_pos hn k
  have := fw_pos α
  unfold wt
  positivity

theorem support_sub {p : MvPolynomial (Fin n) ℝ} {k : ℕ} (hp : p.IsHomogeneous k) :
    p.support ⊆ univ.finsuppAntidiag k := by
  intro α hα
  have h : α.degree = k := by
    by_contra h
    exact mem_support_iff.mp hα (hp.coeff_eq_zero h)
  rw [Finsupp.degree_eq_sum] at h
  simp only [mem_finsuppAntidiag]
  exact ⟨h, subset_univ _⟩

/-- For unit vectors the Gegenbauer kernel is a Gram matrix. -/
theorem geg_gram (hn : 2 ≤ n) (k : ℕ) {x y : Fin n → ℝ} (hx : sq x = 1) (hy : sq y = 1) :
    geg n (∑ i, x i * y i) k = ∑ α ∈ univ.finsuppAntidiag k,
      wt n k α * (zonal x k).coeff α * (zonal y k).coeff α := by
  have h := fischer_zonal hn x y k
  rw [fischer_eq (support_sub (zonal_hom x k)), eval_zonal hx hy] at h
  have hl := lead_pos hn k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have e : ∑ α ∈ univ.finsuppAntidiag k, wt n k α * (zonal x k).coeff α * (zonal y k).coeff α =
      (∑ α ∈ univ.finsuppAntidiag k, fw α * (zonal x k).coeff α * (zonal y k).coeff α) /
        (lead n k * k.factorial) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => by unfold wt; ring
  rw [e, h]
  field_simp

theorem card_coords (k : ℕ) :
    (univ.finsuppAntidiag k : Finset (Fin n →₀ ℕ)).card = (n + k - 1).choose k := by
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]

end TopComb.Zonal
