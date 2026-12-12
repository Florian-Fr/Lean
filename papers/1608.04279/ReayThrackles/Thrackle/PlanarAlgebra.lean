module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Determinants and segments in the plane

These elementary determinant identities express the half-plane arguments for linear
thrackles and convex thrackles in arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles

/-- The Euclidean plane containing the convex sets in Section 4 of arXiv:1608.04279. -/
abbrev PlanarPoint := EuclideanSpace ℝ (Fin 2)

/-- The oriented area of two planar vectors. -/
def planeCross (x y : PlanarPoint) : ℝ := x 0 * y 1 - x 1 * y 0

@[simp] theorem planeCross_self (x : PlanarPoint) : planeCross x x = 0 := by
  simp [planeCross, mul_comm]

@[simp] theorem planeCross_zero_left (x : PlanarPoint) : planeCross 0 x = 0 := by
  simp [planeCross]

@[simp] theorem planeCross_zero_right (x : PlanarPoint) : planeCross x 0 = 0 := by
  simp [planeCross]

theorem planeCross_swap (x y : PlanarPoint) : planeCross x y = -planeCross y x := by
  simp only [planeCross]
  ring

@[simp] theorem planeCross_add_left (x y z : PlanarPoint) :
    planeCross (x + y) z = planeCross x z + planeCross y z := by
  simp only [planeCross, PiLp.add_apply]
  ring

@[simp] theorem planeCross_add_right (x y z : PlanarPoint) :
    planeCross x (y + z) = planeCross x y + planeCross x z := by
  simp only [planeCross, PiLp.add_apply]
  ring

@[simp] theorem planeCross_sub_left (x y z : PlanarPoint) :
    planeCross (x - y) z = planeCross x z - planeCross y z := by
  simp only [planeCross, PiLp.sub_apply]
  ring

@[simp] theorem planeCross_sub_right (x y z : PlanarPoint) :
    planeCross x (y - z) = planeCross x y - planeCross x z := by
  simp only [planeCross, PiLp.sub_apply]
  ring

@[simp] theorem planeCross_smul_left (t : ℝ) (x y : PlanarPoint) :
    planeCross (t • x) y = t * planeCross x y := by
  simp only [planeCross, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp] theorem planeCross_smul_right (t : ℝ) (x y : PlanarPoint) :
    planeCross x (t • y) = t * planeCross x y := by
  simp only [planeCross, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp] theorem planeCross_neg_left (x y : PlanarPoint) :
    planeCross (-x) y = -planeCross x y := by
  simpa only [neg_one_smul, neg_mul, one_mul] using planeCross_smul_left (-1) x y

@[simp] theorem planeCross_neg_right (x y : PlanarPoint) :
    planeCross x (-y) = -planeCross x y := by
  simpa only [neg_one_smul, neg_mul, one_mul] using planeCross_smul_right (-1) x y

/-- Vanishing determinant means that two planar vectors are linearly dependent. -/
theorem exists_smul_eq_of_planeCross_eq_zero {x y : PlanarPoint} (hx : x ≠ 0)
    (hxy : planeCross x y = 0) : ∃ t : ℝ, y = t • x := by
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro h
      apply hx
      ext i
      fin_cases i <;> simp [hx0, h]
    have hy0 : y 0 = 0 := by
      have h : x 1 * y 0 = 0 := by simpa [planeCross, hx0] using hxy
      exact (mul_eq_zero.mp h).resolve_left hx1
    refine ⟨y 1 / x 1, ?_⟩
    ext i
    fin_cases i
    · simp [PiLp.smul_apply, hx0, hy0]
    · simp [PiLp.smul_apply, div_mul_cancel₀ _ hx1]
  · refine ⟨y 0 / x 0, ?_⟩
    ext i
    fin_cases i
    · simp [PiLp.smul_apply, div_mul_cancel₀ _ hx0]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change y 1 = y 0 / x 0 * x 1
      have h : x 0 * y 1 = x 1 * y 0 := sub_eq_zero.mp hxy
      rw [div_mul_eq_mul_div, eq_div_iff hx0]
      simpa only [mul_comm] using h

end ReayThrackles
