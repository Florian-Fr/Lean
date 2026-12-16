module

public import TopComb.TopObstruction.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Homogeneous coordinates and the orientation determinants

Rules for `hdet` and `rdet`:

* `hdet_eq_det`: `hdet b Y = det_b (Y 1 - Y 0, …, Y (m + 1) - Y 0)`;
* `rdet_eq_det`: `rdet b w Q = -det_b (w, Q 1 - Q 0, …, Q m - Q 0)`;
* `hdet_comp_linear`, `rdet_comp_linear`: a linear map multiplies both by its determinant;
* `rdet_facet`: if `w = ∑ βᵢ Yᵢ` with `∑ βᵢ = 0`, the ray determinant of the facet opposite to
  `Y j` is `(-1)ʲ βⱼ hdet b Y`;
* `hdet_insertNth`: if `P = ∑ λᵢ qᵢ`, then inserting `P` at position `j` into `q` gives the
  orientation `(-1)ʲ (1 - ∑ λᵢ) det_b q`;
* `exists_unique_hcoord_comb`: if `hdet b Y ≠ 0`, every vector of `ℝ^{m+2}` is a unique
  combination of the homogeneous coordinates of the `Y i`.
-/

noncomputable section

open Finset Matrix

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

@[simp] theorem hcoord_zero (P : V) : hcoord b P 0 = 1 := rfl

@[simp] theorem hcoord_succ (P : V) (i : Fin (m + 1)) : hcoord b P i.succ = b.repr P i := rfl

@[simp] theorem vcoord_zero (w : V) : vcoord b w 0 = 0 := rfl

@[simp] theorem vcoord_succ (w : V) (i : Fin (m + 1)) : vcoord b w i.succ = b.repr w i := rfl

/-- A combination of homogeneous coordinates. -/
theorem sum_smul_hcoord {k : ℕ} (α : Fin k → ℝ) (Y : Fin k → V) :
    ∑ i, α i • hcoord b (Y i) = vecCons (∑ i, α i) fun j => b.repr (∑ i, α i • Y i) j := by
  funext r
  cases r using Fin.cases with
  | zero => simp [Finset.sum_apply]
  | succ r => simp [Finset.sum_apply, map_sum]

theorem vcoord_eq_sum {k : ℕ} {β : Fin k → ℝ} {Y : Fin k → V} {w : V} (hβ : ∑ i, β i = 0)
    (hw : ∑ i, β i • Y i = w) : vcoord b w = ∑ i, β i • hcoord b (Y i) := by
  rw [sum_smul_hcoord, hβ, hw]
  rfl

theorem hcoord_eq_sum {k : ℕ} {α : Fin k → ℝ} {Y : Fin k → V} {P : V} (hα : ∑ i, α i = 1)
    (hP : ∑ i, α i • Y i = P) : hcoord b P = ∑ i, α i • hcoord b (Y i) := by
  rw [sum_smul_hcoord, hα, hP]
  rfl

/-- The orientation as a determinant of differences. -/
theorem hdet_eq_det (Y : Fin (m + 2) → V) : hdet b Y = b.det fun i => Y i.succ - Y 0 := by
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun i => hcoord b (Y i)
  let c : Fin (m + 2) → ℝ := Fin.cases 0 fun _ => -1
  let M' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun i j => M i j + c i * M 0 j
  have h1 : M'.det = M.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  have hminor : (M'.submatrix (Fin.succAbove 0) Fin.succ).det =
      b.det fun i => Y i.succ - Y 0 := by
    rw [Module.Basis.det_apply, ← det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Matrix.submatrix,
      Fin.succAbove_zero]
    simp [M', M, c, sub_eq_add_neg]
  have hz : ∀ i : Fin (m + 1), M' i.succ 0 = 0 := by
    intro i
    simp [M', M, c]
  have h0 : M' 0 0 = 1 := by simp [M', M, c]
  rw [hdet, ← h1, det_succ_column_zero, Fin.sum_univ_succ, hminor, h0]
  simp [hz]

/-- The ray determinant as a determinant of the direction and the differences. -/
theorem rdet_eq_det (w : V) (Q : Fin (m + 1) → V) :
    rdet b w Q = -b.det (Fin.cons w fun i : Fin m => Q i.succ - Q 0) := by
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of (vecCons (vcoord b w) fun i => hcoord b (Q i))
  let c : Fin (m + 2) → ℝ := fun i => if (i : ℕ) < 2 then 0 else -1
  let M' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun i j => M i j + c i * M 1 j
  have h1 : M'.det = M.det :=
    det_eq_of_forall_row_eq_smul_add_const c 1 (by simp [c]) fun i j => rfl
  have hminor : (M'.submatrix (Fin.succAbove 1) Fin.succ).det =
      b.det (Fin.cons w fun i : Fin m => Q i.succ - Q 0) := by
    rw [Module.Basis.det_apply, ← det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Module.Basis.toMatrix_apply]
    cases j using Fin.cases with
    | zero => simp [M', M, c, vcoord]
    | succ j =>
      have h1j : (Fin.succAbove 1 j.succ : Fin (m + 2)) = j.succ.succ := by
        ext
        simp [Fin.succAbove, Fin.lt_def]
      rw [h1j]
      simp [M', M, c, hcoord, sub_eq_add_neg]
  have hz0 : M' 0 0 = 0 := by simp [M', M, c, vcoord]
  have hz : ∀ i : Fin m, M' i.succ.succ 0 = 0 := by
    intro i
    simp [M', M, c, hcoord]
  have h11 : M' (Fin.succ 0) 0 = 1 := by simp [M', M, c, hcoord]
  rw [rdet, ← h1, det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hz0, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, h11]
  rw [show (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) from rfl, hminor]
  simp

/-- A linear map multiplies the orientation by its determinant. -/
theorem hdet_comp_linear (L : V →ₗ[ℝ] V) (Y : Fin (m + 2) → V) :
    hdet b (fun i => L (Y i)) = LinearMap.det L * hdet b Y := by
  rw [hdet_eq_det, hdet_eq_det, ← Module.Basis.det_comp]
  congr 1
  funext i
  simp

/-- A linear map multiplies the ray determinant by its determinant. -/
theorem rdet_comp_linear (L : V →ₗ[ℝ] V) (w : V) (Q : Fin (m + 1) → V) :
    rdet b (L w) (fun i => L (Q i)) = LinearMap.det L * rdet b w Q := by
  rw [rdet_eq_det, rdet_eq_det, mul_neg, ← Module.Basis.det_comp]
  congr 2
  funext i
  cases i using Fin.cases <;> simp

/-- **The ray determinant of a facet.** If `w = ∑ βᵢ Yᵢ` with `∑ βᵢ = 0`, the facet opposite to
`Y j` has ray determinant `(-1)ʲ βⱼ hdet b Y`. -/
theorem rdet_facet (Y : Fin (m + 2) → V) {β : Fin (m + 2) → ℝ} (hβ : ∑ i, β i = 0) {w : V}
    (hw : ∑ i, β i • Y i = w) (j : Fin (m + 2)) :
    rdet b w (fun i => Y (j.succAbove i)) = (-1) ^ (j : ℕ) * β j * hdet b Y := by
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun i => hcoord b (Y i)
  have hrow : vcoord b w = ∑ k, β k • M k := vcoord_eq_sum b hβ hw
  have hperm : (Matrix.of (vecCons (vcoord b w) fun i => hcoord b (Y (j.succAbove i)))) =
      (M.updateRow j (vcoord b w)).submatrix j.cycleRange.symm id := by
    ext r s
    cases r using Fin.cases with
    | zero => simp [Fin.cycleRange_symm_zero]
    | succ r =>
      simp [Fin.cycleRange_symm_succ, M]
  rw [rdet, hperm, det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange, hrow,
    det_updateRow_sum, hdet]
  simp [M, smul_eq_mul, mul_assoc]

/-- The orientation of `m + 2` points with first point `P = ∑ λᵢ qᵢ`. -/
theorem hdet_cons (P : V) (q : Fin (m + 1) → V) {lam : Fin (m + 1) → ℝ}
    (hP : ∑ i, lam i • q i = P) :
    hdet b (Fin.cons P q) = (1 - ∑ i, lam i) * b.det q := by
  set N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i => hcoord b ((Fin.cons (0 : V) q : Fin (m + 2) → V) i)
  let c : Fin (m + 2) → ℝ := Fin.cons (1 - ∑ i, lam i) lam
  have hrow : hcoord b P = ∑ k, c k • N k := by
    rw [Fin.sum_univ_succ]
    have h := hcoord_eq_sum b (α := c) (Y := Fin.cons (0 : V) q) (P := P)
      (by simp [c, Fin.sum_univ_succ]) (by simp [c, Fin.sum_univ_succ, hP])
    rw [h, Fin.sum_univ_succ]
    rfl
  have hN : (Matrix.of fun i => hcoord b ((Fin.cons P q : Fin (m + 2) → V) i)) =
      N.updateRow 0 (∑ k, c k • N k) := by
    ext r s
    cases r using Fin.cases with
    | zero => simp [hrow]
    | succ r => simp [N]
  have hN0 : N.det = b.det q := by
    rw [show N.det = hdet b (Fin.cons (0 : V) q) from rfl, hdet_eq_det]
    simp
  rw [hdet, hN, det_updateRow_sum, hN0]
  simp [c]

/-- Inserting a point at position `j` multiplies the orientation by `(-1)ʲ`. -/
theorem hdet_insertNth (j : Fin (m + 2)) (P : V) (q : Fin (m + 1) → V) :
    hdet b (j.insertNth P q) = (-1) ^ (j : ℕ) * hdet b (Fin.cons P q) := by
  have h := Fin.insertNth_comp_cycleRange_symm j P q
  have hM : (Matrix.of fun i => hcoord b ((Fin.cons P q : Fin (m + 2) → V) i)) =
      (Matrix.of fun i => hcoord b ((j.insertNth P q : Fin (m + 2) → V) i)).submatrix
        j.cycleRange.symm id := by
    ext r s
    rw [← h]
    rfl
  rw [hdet, hdet, hM, det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- If `hdet b Y ≠ 0`, the homogeneous coordinates of the `Y i` form a basis. -/
theorem existsUnique_hcoord_comb {Y : Fin (m + 2) → V} (hY : hdet b Y ≠ 0)
    (v : Fin (m + 2) → ℝ) : ∃! α : Fin (m + 2) → ℝ, ∑ i, α i • hcoord b (Y i) = v := by
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun i => hcoord b (Y i)
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hY)
  have hvm : ∀ α : Fin (m + 2) → ℝ, vecMul α M = ∑ i, α i • hcoord b (Y i) := by
    intro α
    funext s
    simp [vecMul, dotProduct, M, Finset.sum_apply]
  obtain ⟨α, hα⟩ := (Matrix.vecMul_surjective_iff_isUnit.2 hu) v
  simp only at hα
  refine ⟨α, (hvm α).symm.trans hα, fun α' hα' => ?_⟩
  apply (Matrix.vecMul_injective_iff_isUnit.2 hu)
  show α' ᵥ* M = α ᵥ* M
  rw [hα, hvm, hα']

end TopComb.TopObstruction
