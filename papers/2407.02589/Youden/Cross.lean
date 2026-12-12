module

public import Youden.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Instances.Matrix

/-! # The oriented normal to an ordered family of Euclidean rows

The generalized cross product is the Riesz vector of the determinant of
the row family with one final row left free. This definition includes the
empty family in the oriented real line.
-/

@[expose] public section

noncomputable section
namespace Youden

open Set Submodule Module
open scoped InnerProductSpace

variable {d : ℕ}

private abbrev std (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

/-- The square matrix formed by appending a final row to the given rows. -/
def crossMatrix (w : Fin d → Pt (d+1)) (y : Pt (d+1)) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => (Fin.snoc w y : Fin (d+1) → Pt (d+1)) i j

private theorem det_rows (w : Fin d → Pt (d+1)) (y : Pt (d+1)) :
    (std (d+1)).toBasis.det (Fin.snoc w y) = (crossMatrix w y).det := by
  rw [Basis.det_apply, ← Matrix.det_transpose (crossMatrix w y)]
  rfl

/-- The determinant with the final row left free, as a real linear functional. -/
def lastRowFunctional (w : Fin d → Pt (d+1)) : Pt (d+1) →L[ℝ] ℝ :=
  ((EuclideanSpace.basisFun (Fin (d+1)) ℝ).toBasis.det.toMultilinearMap.toLinearMap
    (Fin.snoc w 0) (Fin.last d)).toContinuousLinearMap

/-- The generalized cross product with the standard orientation. -/
def cross (w : Fin d → Pt (d+1)) : Pt (d+1) :=
  (InnerProductSpace.toDual ℝ (Pt (d+1))).symm (lastRowFunctional w)

private theorem inner_cross_basis_det (w : Fin d → Pt (d+1)) (y : Pt (d+1)) :
    inner ℝ (cross w) y = (std (d+1)).toBasis.det (Fin.snoc w y) := by
  change (InnerProductSpace.toDual ℝ (Pt (d+1)) ((InnerProductSpace.toDual ℝ (Pt (d+1))).symm _)) y = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (std (d+1)).toBasis.det (Function.update (Fin.snoc w 0) (Fin.last d) y) = _
  rw [Fin.update_snoc_last]

/-- Pairing the cross product with a free vector computes the determinant. -/
theorem inner_cross (w : Fin d → Pt (d+1)) (y : Pt (d+1)) :
    inner ℝ (cross w) y = (crossMatrix w y).det :=
  (inner_cross_basis_det w y).trans (det_rows w y)

/-- Each coordinate is the determinant obtained by appending its unit vector. -/
theorem cross_apply (w : Fin d → Pt (d+1)) (i : Fin (d+1)) :
    cross w i = (crossMatrix w (EuclideanSpace.basisFun (Fin (d+1)) ℝ i)).det :=
  (EuclideanSpace.inner_basisFun_real _ _ _).symm.trans (inner_cross w _)

/-- Repeating one of the original rows makes the determinant vanish. -/
theorem inner_cross_row (w : Fin d → Pt (d+1)) (i : Fin d) : inner ℝ (cross w) (w i) = 0 := by
  rw [inner_cross_basis_det]
  exact (std (d+1)).toBasis.det.map_eq_zero_of_eq _ (by rw [Fin.snoc_castSucc, Fin.snoc_last]) i.castSucc_ne_last

private theorem det_ne_zero_iff (v : Fin (d+1) → Pt (d+1)) :
    (std (d+1)).toBasis.det v ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [← isUnit_iff_ne_zero, ← (std (d+1)).toBasis.is_basis_iff_det]
  exact ⟨And.left, fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp)⟩⟩

/-- The normal is nonzero precisely for full row rank. -/
theorem cross_ne_zero_iff (w : Fin d → Pt (d+1)) : cross w ≠ 0 ↔ LinearIndependent ℝ w := by
  constructor
  · intro nz
    by_contra dep
    apply nz
    apply ext_inner_right ℝ
    intro y
    rw [inner_cross_basis_det, inner_zero_left]
    exact not_ne_iff.mp fun h => dep (linearIndependent_finSnoc.1 ((det_ne_zero_iff _).1 h)).1
  · intro hw hz
    obtain ⟨y,hy⟩ := exists_linearIndependent_snoc_of_lt_finrank hw (by simp)
    apply (det_ne_zero_iff _).2 hy
    rw [← inner_cross_basis_det, hz, inner_zero_left]

/-- In full row rank the cross product spans the entire normal line. -/
theorem cross_orthogonal_span {w : Fin d → Pt (d+1)} (hw : LinearIndependent ℝ w) :
    (span ℝ (range w))ᗮ = ℝ ∙ cross w := by
  have dim := (span ℝ (range w)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hw, Fintype.card_fin, finrank_euclideanSpace_fin] at dim
  apply eq_span_singleton_of_mem_of_finrank_eq_one (by omega) _ ((cross_ne_zero_iff w).2 hw)
  have inc : span ℝ (range w) ≤ (ℝ ∙ cross w)ᗮ := span_le.2 (by
    rintro _ ⟨i,rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.2 (inner_cross_row w i))
  exact (mem_orthogonal' _ _).2 fun y hy => mem_orthogonal_singleton_iff_inner_right.1 (inc hy)

/-- An orthogonal change of coordinates takes the normal to the transformed
normal with its orientation multiplied by the determinant. -/
theorem cross_isometry (Q : Pt (d+1) ≃ₗᵢ[ℝ] Pt (d+1)) (w : Fin d → Pt (d+1)) :
    cross (fun i => Q (w i)) = LinearMap.det Q.toLinearEquiv.toLinearMap • Q (cross w) := by
  apply ext_inner_right ℝ
  intro u
  obtain ⟨y,rfl⟩ := Q.surjective u
  rw [real_inner_smul_left, Q.inner_map_map, inner_cross_basis_det, inner_cross_basis_det]
  exact (congrArg (std (d+1)).toBasis.det (Fin.comp_snoc Q w y).symm).trans
    ((std (d+1)).toBasis.det_comp Q.toLinearEquiv.toLinearMap (Fin.snoc w y))

/-- The sign of the orthogonal change of coordinates is independent of the rows. -/
theorem det_isometry_eq_one_or_neg_one (Q : Pt (d+1) ≃ₗᵢ[ℝ] Pt (d+1)) :
    LinearMap.det Q.toLinearEquiv.toLinearMap = 1 ∨ LinearMap.det Q.toLinearEquiv.toLinearMap = -1 := by
  let b := std (d+1)
  have eq := b.toBasis.det_comp Q.toLinearEquiv.toLinearMap b.toBasis
  rw [b.toBasis.det_self, mul_one] at eq
  rw [← eq]
  exact b.det_to_matrix_orthonormalBasis_real (b.map Q)

theorem cross_isometry_eq_or_neg (Q : Pt (d+1) ≃ₗᵢ[ℝ] Pt (d+1)) (w : Fin d → Pt (d+1)) :
    cross (fun i => Q (w i)) = Q (cross w) ∨ cross (fun i => Q (w i)) = -Q (cross w) := by
  rw [cross_isometry]
  rcases det_isometry_eq_one_or_neg_one Q with h | h <;> simp [h]

/-- Every coordinate is a polynomial in the input rows. -/
theorem continuous_cross (d : ℕ) : Continuous (cross (d:=d)) := by
  have coord (i : Fin (d+1)) : Continuous fun w : Fin d → Pt (d+1) => cross w i := by
    simp only [cross_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro j k
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [crossMatrix, Matrix.of_apply, Fin.snoc_last] using
        (continuous_const : Continuous fun _ : Fin d → Pt (d+1) => (std (d+1) i) k)
    · simpa only [crossMatrix, Matrix.of_apply, Fin.snoc_castSucc, Function.comp_def] using
        (PiLp.continuous_apply (p:=2) (β:=fun _ : Fin (d+1) => ℝ) k).comp
          (continuous_apply l : Continuous fun w : Fin d → Pt (d+1) => w l)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).comp (continuous_pi coord)

end Youden
