module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

public section

/-!
# Acyclic models for products of forms on simplices

Acyclic models for the product of forms on simplices. A model is a family of graded real
vector spaces `A n k` (forms of degree `k` on the `n`-simplex) with a differential, face maps, a
contracting homotopy and a bilinear "defect" `D` that satisfies a Leibniz rule with respect to the
faces. A homotopy `h` is built by recursion on the dimension; for closed forms the defect on an
`(n+1)`-simplex is the alternating sum of `h` over its faces (`defect_eq`). Applied to the integral
of a wedge product minus the Alexander–Whitney product of integrals, this shows that integration
of forms takes the wedge product to the cup product in cohomology.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/AcyclicModels.lean`.
-/

noncomputable section
namespace TopComb.AcyclicModels
open Finset

/-- Graded vector spaces `A n k` (degree-`k` forms on the `n`-simplex) with a differential,
face restrictions, a contraction and a bilinear defect `D`. -/
structure Models where
  A : ℕ → ℕ → Type
  [grp : ∀ n k, AddCommGroup (A n k)]
  [mod : ∀ n k, Module ℝ (A n k)]
  d : ∀ {n k}, A n k →ₗ[ℝ] A n (k + 1)
  face : ∀ {n k} (_ : Fin (n + 2)), A (n + 1) k →ₗ[ℝ] A n k
  K : ∀ {n k}, A n (k + 1) →ₗ[ℝ] A n k
  π : ∀ {n}, A n 0 →ₗ[ℝ] A n 0
  D : ∀ {n p q}, A n p →ₗ[ℝ] A n q →ₗ[ℝ] ℝ
  face_d : ∀ {n k} (i : Fin (n + 2)) (x : A (n + 1) k), face i (d x) = d (face i x)
  face_face : ∀ {n k} (i j : Fin (n + 2)) (x : A (n + 2) k), i ≤ j →
    face i (face j.succ x) = face j (face i.castSucc x)
  K_d : ∀ {n k} (x : A n (k + 1)), K (d x) + d (K x) = x
  K_d_zero : ∀ {n} (x : A n 0), K (d x) = x - π x
  d_π : ∀ {n} (x : A n 0), d (π x) = 0
  D_zero : ∀ (x y : A 0 0), D x y = 0
  D_chain : ∀ {n p q} (x : A (n + 1) p) (y : A (n + 1) q), p + q = n →
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * D (face i x) (face i y) =
      D (d x) y + (-1 : ℝ) ^ p * D x (d y)

attribute [instance] Models.grp Models.mod

variable (M : Models)

/-- One step of the recursion: contract the first form, or the second when the first has
degree zero. -/
def step (n : ℕ) (R : ∀ p q, M.A n p →ₗ[ℝ] M.A n q →ₗ[ℝ] ℝ) :
    ∀ p q, M.A n p →ₗ[ℝ] M.A n q →ₗ[ℝ] ℝ
  | 0, 0 => 0
  | 0, q + 1 => (R 0 q).compl₁₂ M.π M.K
  | p + 1, q => (R p q).compl₁₂ M.K LinearMap.id

mutual
/-- The homotopy on the `n`-simplex. -/
def h : ∀ n p q, M.A n p →ₗ[ℝ] M.A n q →ₗ[ℝ] ℝ
  | n => step M n (R n)
/-- The defect left by the homotopy on the faces. -/
def R : ∀ n p q, M.A n p →ₗ[ℝ] M.A n q →ₗ[ℝ] ℝ
  | 0 => fun _ _ => M.D
  | n + 1 => fun p q => M.D - ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
      (h n p q).compl₁₂ (M.face i) (M.face i)
end

theorem h_eq (n p q : ℕ) : h M n p q = step M n (R M n) p q := by rw [h]

theorem R_zero (p q : ℕ) : R M 0 p q = M.D := by rw [R]

theorem R_succ (n p q : ℕ) : R M (n + 1) p q = M.D - ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) •
    (h M n p q).compl₁₂ (M.face i) (M.face i) := by rw [R]

theorem h_succ_apply (n p q : ℕ) (x : M.A n (p + 1)) (y : M.A n q) :
    h M n (p + 1) q x y = R M n p q (M.K x) y := by
  rw [h_eq]; rfl

theorem h_zero_succ_apply (n q : ℕ) (x : M.A n 0) (y : M.A n (q + 1)) :
    h M n 0 (q + 1) x y = R M n 0 q (M.π x) (M.K y) := by
  rw [h_eq]; rfl

theorem h_zero_zero_apply (n : ℕ) (x y : M.A n 0) : h M n 0 0 x y = 0 := by
  rw [h_eq]; rfl

/-- Alternating double sums over faces of faces vanish. -/
theorem double_sum (n p q : ℕ) (f : M.A n p →ₗ[ℝ] M.A n q →ₗ[ℝ] ℝ) (x : M.A (n + 2) p)
    (y : M.A (n + 2) q) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), (-1 : ℝ) ^ ((i : ℕ) + j) *
      f (M.face j (M.face i x)) (M.face j (M.face i y)) = 0 := by
  rw [← Finset.sum_product']
  let T : Fin (n + 3) × Fin (n + 2) → ℝ := fun ij => (-1 : ℝ) ^ ((ij.1 : ℕ) + ij.2) *
    f (M.face ij.2 (M.face ij.1 x)) (M.face ij.2 (M.face ij.1 y))
  change ∑ ij ∈ univ ×ˢ univ, T ij = 0
  let σ : Fin (n + 3) × Fin (n + 2) → Fin (n + 3) × Fin (n + 2) := fun ij =>
    if h : (ij.2 : ℕ) < ij.1 then (ij.2.castSucc, ij.1.pred (by
      intro e; rw [e] at h; exact Nat.not_lt_zero _ h))
    else (ij.2.succ, ij.1.castPred (by
      intro e; rw [e] at h; simp at h))
  refine Finset.sum_involution (fun ij _ => σ ij) ?_ ?_ (fun _ _ => by simp) ?_
  · rintro ⟨i, j⟩ -
    by_cases h : (j : ℕ) < i
    · have hσ : σ (i, j) = (j.castSucc, i.pred (by
          intro e; rw [e] at h; exact Nat.not_lt_zero _ h)) := dite_eq_left h
      rw [hσ]
      simp only [T]
      have hij : j ≤ i.pred (by intro e; rw [e] at h; exact Nat.not_lt_zero _ h) := by
        rw [Fin.le_iff_val_le_val, Fin.val_pred]; omega
      have e1 := M.face_face j (i.pred (by intro e; rw [e] at h; exact Nat.not_lt_zero _ h)) x hij
      have e2 := M.face_face j (i.pred (by intro e; rw [e] at h; exact Nat.not_lt_zero _ h)) y hij
      rw [Fin.succ_pred] at e1 e2
      rw [e1, e2, Fin.val_castSucc, Fin.val_pred]
      have hs : (-1 : ℝ) ^ ((i : ℕ) + j) = -(-1) ^ ((j : ℕ) + ((i : ℕ) - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]
        ring
      rw [hs]
      ring
    · have hσ : σ (i, j) = (j.succ, i.castPred (by
          intro e; rw [e] at h; simp at h)) := dite_eq_right h
      rw [hσ]
      simp only [T]
      have hij : i.castPred (by intro e; rw [e] at h; simp at h) ≤ j := by
        rw [Fin.le_iff_val_le_val, Fin.coe_castPred]; omega
      have e1 := M.face_face _ j x hij
      have e2 := M.face_face _ j y hij
      rw [Fin.castSucc_castPred] at e1 e2
      rw [e1, e2, Fin.val_succ, Fin.coe_castPred, pow_add, pow_add, pow_add]
      ring
  · rintro ⟨i, j⟩ - - heq
    by_cases h : (j : ℕ) < i
    · have hσ : σ (i, j) = (j.castSucc, i.pred (by
          intro e; rw [e] at h; exact Nat.not_lt_zero _ h)) := dite_eq_left h
      rw [hσ, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at heq
      omega
    · have hσ : σ (i, j) = (j.succ, i.castPred (by
          intro e; rw [e] at h; simp at h)) := dite_eq_right h
      rw [hσ, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at heq
      omega
  · rintro ⟨i, j⟩ -
    by_cases h : (j : ℕ) < i
    · have hσ : σ (i, j) = (j.castSucc, i.pred (by
          intro e; rw [e] at h; exact Nat.not_lt_zero _ h)) := dite_eq_left h
      rw [hσ]
      have h' : ¬ ((i.pred (by intro e; rw [e] at h; exact Nat.not_lt_zero _ h) : ℕ) <
          (j.castSucc : ℕ)) := by rw [Fin.val_pred, Fin.val_castSucc]; omega
      change (if h : _ then _ else _) = _
      rw [dite_eq_right h']
      simp
    · have hσ : σ (i, j) = (j.succ, i.castPred (by
          intro e; rw [e] at h; simp at h)) := dite_eq_right h
      rw [hσ]
      have h' : ((i.castPred (by intro e; rw [e] at h; simp at h) : ℕ) <
          (j.succ : ℕ)) := by rw [Fin.coe_castPred, Fin.val_succ]; omega
      change (if h : _ then _ else _) = _
      rw [dite_eq_left h']
      simp

theorem R_succ_apply (n p q : ℕ) (x : M.A (n + 1) p) (y : M.A (n + 1) q) :
    R M (n + 1) p q x y = M.D x y - ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
      h M n p q (M.face i x) (M.face i y) := by
  rw [R_succ]
  simp [LinearMap.sum_apply]

theorem P_zero (p q : ℕ) (x : M.A 0 p) (y : M.A 0 q) (hpq : p + q = 0) :
    h M 0 (p + 1) q (M.d x) y + (-1 : ℝ) ^ p * h M 0 p (q + 1) x (M.d y) = R M 0 p q x y := by
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
  rw [h_succ_apply, h_zero_succ_apply]
  simp only [R_zero, M.D_zero]
  simp

theorem P_succ (n : ℕ) (hQ : ∀ p q (x : M.A (n + 1) p) (y : M.A (n + 1) q), p + q = n →
      R M (n + 1) (p + 1) q (M.d x) y + (-1 : ℝ) ^ p * R M (n + 1) p (q + 1) x (M.d y) = 0)
    (p q : ℕ) (x : M.A (n + 1) p) (y : M.A (n + 1) q) (hpq : p + q = n + 1) :
    h M (n + 1) (p + 1) q (M.d x) y + (-1 : ℝ) ^ p * h M (n + 1) p (q + 1) x (M.d y) =
      R M (n + 1) p q x y := by
  cases p with
  | zero =>
    obtain rfl : q = n + 1 := by omega
    have e := hQ 0 n (M.π x) (M.K y) (by omega)
    rw [M.d_π, map_zero, LinearMap.zero_apply, zero_add, pow_zero, one_mul] at e
    rw [h_succ_apply, h_zero_succ_apply, M.K_d_zero, pow_zero, one_mul]
    have hy : M.K (M.d y) = y - M.d (M.K y) := eq_sub_of_add_eq (M.K_d y)
    rw [hy, map_sub, LinearMap.sub_apply, map_sub, e]
    ring
  | succ p =>
    have e := hQ p q (M.K x) y (by omega)
    rw [h_succ_apply, h_succ_apply]
    have hx : M.K (M.d x) = x - M.d (M.K x) := eq_sub_of_add_eq (M.K_d x)
    rw [hx, map_sub, LinearMap.sub_apply, pow_succ]
    linear_combination -e

theorem Q_of_P (n : ℕ) (hP : ∀ p q (x : M.A n p) (y : M.A n q), p + q = n →
      h M n (p + 1) q (M.d x) y + (-1 : ℝ) ^ p * h M n p (q + 1) x (M.d y) = R M n p q x y)
    (p q : ℕ) (x : M.A (n + 1) p) (y : M.A (n + 1) q) (hpq : p + q = n) :
    R M (n + 1) (p + 1) q (M.d x) y + (-1 : ℝ) ^ p * R M (n + 1) p (q + 1) x (M.d y) = 0 := by
  rw [R_succ_apply, R_succ_apply]
  have hD := M.D_chain x y hpq
  have hsum : ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        h M n (p + 1) q (M.face i (M.d x)) (M.face i y) +
      (-1 : ℝ) ^ p * ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        h M n p (q + 1) (M.face i x) (M.face i (M.d y)) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * R M n p q (M.face i x) (M.face i y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M.face_d, M.face_d, ← hP p q _ _ hpq]
    ring
  have hrest : ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * R M n p q (M.face i x) (M.face i y) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * M.D (M.face i x) (M.face i y) := by
    cases n with
    | zero => simp only [R_zero]
    | succ m =>
      simp only [R_succ_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have := double_sum M m p q (h M m p q) x y
      simp only [pow_add, mul_assoc] at this
      rw [this, sub_zero]
  linear_combination -hsum - hrest - hD

theorem P (n : ℕ) : ∀ p q (x : M.A n p) (y : M.A n q), p + q = n →
    h M n (p + 1) q (M.d x) y + (-1 : ℝ) ^ p * h M n p (q + 1) x (M.d y) = R M n p q x y := by
  induction n with
  | zero => exact P_zero M
  | succ n ih => exact P_succ M n (Q_of_P M n ih)

/-- **Acyclic models.** For a pair of closed forms on the `n`-simplex, the defect is the
alternating sum of the homotopy over the faces. -/
theorem defect_eq (n p q : ℕ) (x : M.A (n + 1) p) (y : M.A (n + 1) q) (hpq : p + q = n + 1)
    (hx : M.d x = 0) (hy : M.d y = 0) :
    M.D x y = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * h M n p q (M.face i x) (M.face i y) := by
  have := P M (n + 1) p q x y hpq
  rw [hx, hy, map_zero, LinearMap.zero_apply, map_zero, mul_zero, add_zero, R_succ_apply] at this
  linarith

end TopComb.AcyclicModels
