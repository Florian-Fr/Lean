module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Gram matrices of tetrahedra about the origin

For Remark 5.7 of arXiv:2301.00246, multiply each vertex of an ordered tetrahedron by
its positive weight in a relation with sum zero. The resulting four vectors are the
images of the reference vectors `p` by an invertible matrix `M`. The lower bounds on
the inner products of the unit directions are convex constraints on `Mᵀ * M`.
-/

noncomputable section
namespace GHSpheres.Katz.Gram

open Matrix

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- The reference tetrahedron, with its vertices at alternate corners of a cube. -/
def p : Fin 4 → Fin 3 → ℝ :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

theorem p_sum : ∑ i, p i = 0 := by
  ext j
  fin_cases j <;> norm_num [Fin.sum_univ_four, p]

theorem p_ne_zero (i : Fin 4) : p i ≠ 0 := by
  intro he
  have := congrFun he 0
  fin_cases i <;> norm_num [p] at this

/-- The pairing between two reference vectors for the form `G`. -/
def pairing (G : Mat) (i j : Fin 4) : ℝ := p i ⬝ᵥ (G *ᵥ p j)

theorem pairing_gram (M : Mat) (i j : Fin 4) :
    pairing (Mᵀ * M) i j = (M *ᵥ p i) ⬝ᵥ (M *ᵥ p j) := by
  rw [pairing, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem pairing_pos {G : Mat} (hG : G.PosDef) (i : Fin 4) : 0 < pairing G i i := by
  simpa only [pairing, star_trivial] using hG.dotProduct_mulVec_pos (p_ne_zero i)

theorem pairing_one (i j : Fin 4) : pairing 1 i j = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [pairing, p, dotProduct, Fin.sum_univ_three]

/-- Positive definite forms with angular diameters strictly below `arccos (-q)`. -/
def Admissible (q : ℝ) (G : Mat) : Prop :=
  G.PosDef ∧ ∀ i j, -(q * Real.sqrt (pairing G i i) * Real.sqrt (pairing G j j)) <
    pairing G i j

/-- Weighted tetrahedra in matrix coordinates. -/
abbrev Weighted (q : ℝ) := {M : Mat // Admissible q (Mᵀ * M)}

variable {q t : ℝ} {G : Mat}

theorem admissible_one (hq : 1 / 3 < q) : Admissible q 1 := by
  refine ⟨PosDef.one, fun i j => ?_⟩
  simp only [pairing_one, ite_true, mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  split <;> linarith

private theorem gm_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * (Real.sqrt x * Real.sqrt y) + t * 3 ≤
    Real.sqrt ((1 - t) * x + t * 3) * Real.sqrt ((1 - t) * y + t * 3) := by
  have h := sub_nonneg.mpr ht.2
  have h' := ht.1
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hxy : 0 ≤ x + y - 2 * (Real.sqrt x * Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, sq_nonneg (Real.sqrt x - Real.sqrt y)]
  have he : (Real.sqrt x * Real.sqrt y) ^ 2 = x * y := by
    rw [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hprod := mul_nonneg (mul_nonneg h h') hxy
  linear_combination 3 * hprod + (1 - t) ^ 2 * he

/-- The segment to the identity stays in the admissible domain. -/
theorem Admissible.segment (hG : Admissible q G) (hq : 1 / 3 < q)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Admissible q ((1 - t) • G + t • (1 : Mat)) := by
  rcases ht.1.eq_or_lt with h | ht'
  · simpa [← h] using hG
  have hs := sub_nonneg.mpr ht.2
  have hq' : 0 < q := by linarith
  refine ⟨PosDef.posSemidef_add (hG.1.posSemidef.smul hs) (PosDef.one.smul ht'), ?_⟩
  intro i j
  have he (a b : Fin 4) :
      pairing ((1 - t) • G + t • (1 : Mat)) a b =
      (1 - t) * pairing G a b + t * pairing 1 a b := by
    simp only [pairing, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hG.2 i j).le hs
  have h₂ := mul_lt_mul_of_pos_left ((admissible_one hq).2 i j) ht'
  have h₃ := mul_le_mul_of_nonneg_left (gm_lower (pairing_pos hG.1 i)
    (pairing_pos hG.1 j) ht) hq'.le
  rw [he i i, he j j, he i j]
  simp only [pairing_one, ite_true, mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    at h₂ ⊢
  linarith

end GHSpheres.Katz.Gram
