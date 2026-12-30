module

public import TopComb.SphereTable.Coefficients
public import TopComb.SphereTable.Square
import Mathlib.Tactic.LinearCombination

/-!
# A counterexample to the table conjecture on the sphere

Theorem 1 of P. Soberón, hexagon:2610.00484v1. For every rotation of the prescribed
square, the polynomial `H` takes at least two distinct values on its vertices.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.RotationGroup

namespace TopComb.SphereTable

open Real

/-- Soberón's cubic, defined on the ambient Euclidean space. -/
def H (p : Space) : ℝ := 14*(p 2)^3 - 6*p 2 + p 1 + p 0*p 2

theorem continuous_H : Continuous H := by unfold H; fun_prop

variable (R : SO3)

theorem row_norm (i : Fin 3) : (R.val i 0)^2 + (R.val i 1)^2 + (R.val i 2)^2 = 1 := by
  have h := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp R.2).1
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrArg (fun M => M i i) h

theorem rows_orthogonal :
    R.val 2 0 * R.val 0 0 + R.val 2 1 * R.val 0 1 + R.val 2 2 * R.val 0 2 = 0 := by
  have h := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp R.2).1
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using
    congrArg (fun M => M 2 0) h

/-- The middle row is the cross product of the last row and the first. -/
theorem row_cross : R.val 1 0 = R.val 2 1 * R.val 0 2 - R.val 2 2 * R.val 0 1 ∧
    R.val 1 1 = R.val 2 2 * R.val 0 0 - R.val 2 0 * R.val 0 2 := by
  have h : R.valᵀ ∈ SO3 := by
    apply mem_specialOrthogonalGroup_iff.mpr
    refine ⟨(mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · rw [transpose_transpose, transpose_mul_self]
    · rw [det_transpose]
      exact (mem_specialOrthogonalGroup_iff.mp R.2).2
  have he : (Pi.single 2 (1:ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [cross_apply]
  have hx := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup h
    (Pi.single 2 1) (Pi.single 0 1)
  rw [he, mulVec_single_one, mulVec_single_one, mulVec_single_one] at hx
  exact ⟨(congrFun hx 0).symm, (congrFun hx 1).symm⟩

/-- Evaluation in the rotated frame of Equation (1). -/
theorem rotated_value (i j : Bool) :
    H (R.val.toEuclideanLin (corner i j)) =
      height * value height (R.val 0 0) (R.val 0 1) (R.val 0 2)
        (R.val 1 0) (R.val 1 1) (R.val 1 2) (R.val 2 0) (R.val 2 1) (R.val 2 2)
        (offset i) (offset j) := by
  have hx (m : Fin 3) : (R.val.toEuclideanLin (corner i j)) m =
      height*(R.val m 0*offset i + R.val m 1*offset j + R.val m 2) := by
    change (R.val *ᵥ (corner i j).ofLp) m = _
    simp only [mulVec, vec3_dotProduct]
    simp [corner]
    ring
  unfold H value
  rw [hx, hx, hx]
  linear_combination 14*height*(R.val 2 0*offset i + R.val 2 1*offset j + R.val 2 2)^3 *
    height_sq

/-- **Theorem 1.** No rotation places all four corners on one level of `H`. -/
theorem not_constant : ¬ ∃ w : ℝ, ∀ x ∈ Q, H (R.val.toEuclideanLin x) = w := by
  rintro ⟨w, hw⟩
  have hv (i j : Bool) := (rotated_value R i j).symm.trans (hw _ (corner_mem i j))
  have hv' (i j : Bool) := (eq_div_iff height_pos.ne').mpr
    ((mul_comm _ _).trans (hv i j))
  obtain ⟨h₁,h₂,h₃⟩ := coefficients (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
    (row_norm R 2) (hv' true true) (hv' true false) (hv' false true) (hv' false false)
  have hp := product_small height_sq (row_norm R 0) (row_norm R 1) (row_norm R 2)
    (rows_orthogonal R) h₁ h₂ h₃
  obtain ⟨ha,hb⟩ := row_cross R
  rw [hb] at h₁
  rw [ha] at h₂
  exact (det_pos height_sq (row_norm R 2) hp).ne'
    (det_zero (row_norm R 0) (rows_orthogonal R) h₁ h₂ h₃)

/-- Counterexample with domain restricted to the unit sphere as in Conjecture 1. -/
theorem counterexample :
    ∃ f : Metric.sphere (0 : Space) 1 → ℝ, Continuous f ∧
      ∀ A : SO3, ¬ ∃ w : ℝ, ∀ x, ∀ hx : x ∈ Q,
        f ⟨A.val.toEuclideanLin x, rotated_on_sphere A x hx⟩ = w := by
  exact ⟨fun x => H x.val, continuous_H.comp continuous_subtype_val, not_constant⟩

end TopComb.SphereTable
