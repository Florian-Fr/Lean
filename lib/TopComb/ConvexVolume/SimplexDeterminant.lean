module
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume of a simplex as a determinant

## Main results

* `TopComb.height_eq_norm_sub`: the height of a simplex from the foot of a perpendicular.
* `TopComb.factorial_mul_volume_simplex`: the simplex with the vertices `s₀, …, sₙ` in an
  `n`-dimensional Euclidean space has the volume `|det (s₁ - s₀, …, sₙ - s₀)| / n!`.
* `TopComb.abs_det_liftedVertexMatrix`: the determinant with the rows `(t, sᵢ - c)` has the absolute
  value `|t| n! vol`, for every point `c`.

The volume is `Affine.Simplex.volume`, which is defined by the heights. The first formula follows
from the simplex with the vertices `0, e₁, …, eₙ` for an orthonormal basis, whose volume is `1 / n!`
by induction on `n`.
-/

@[expose] public section

open Module Set Metric MeasureTheory Affine
open scoped RealInnerProductSpace Nat
namespace TopComb
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- If `y` lies in the affine hull of the facet opposite to the vertex `sᵢ` and `sᵢ - y` is
orthogonal to this facet, then `‖sᵢ - y‖` is the height of the simplex at `sᵢ`. -/
theorem height_eq_norm_sub [NeZero n] (s : Simplex ℝ E n) (i : Fin (n + 1)) {y : E}
    (hy : y ∈ affineSpan ℝ (range (s.faceOpposite i).points))
    (h : ∀ j k, j ≠ i → k ≠ i → ⟪s.points i - y, s.points j - s.points k⟫ = 0) :
    s.height i = ‖s.points i - y‖ := by
  have h1 : s.altitudeFoot i = y := by
    rw [Simplex.altitudeFoot, Simplex.orthogonalProjectionSpan,
      EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
    refine ⟨hy, ?_⟩
    rw [vsub_eq_sub, direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rw [Simplex.range_faceOpposite_points] at hx
      obtain ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩ := hx
      rw [real_inner_comm]
      exact h j k hj hk
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  rw [Simplex.height, h1, dist_eq_norm]

/-- The simplex with the vertices `0, e₀, …, eₙ₋₁` for orthonormal vectors. -/
private noncomputable def cornerSimplex {e : Fin n → E} (he : Orthonormal ℝ e) : Simplex ℝ E n where
  points := Fin.cons 0 e
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin (n + 1))]
    have h := he.linearIndependent.comp
      (fun i : {x : Fin (n + 1) // x ≠ 0} ↦ (i : Fin (n + 1)).pred i.2)
      fun a b hab ↦ Subtype.ext (Fin.pred_inj.1 hab)
    convert! h using 2 with i
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 i.2
    simp only [Function.comp_apply, Fin.cons_zero, vsub_eq_sub, sub_zero]
    simp [← hj]

private theorem factorial_mul_volume_cornerSimplex {e : Fin n → E} (he : Orthonormal ℝ e) :
    n ! * (cornerSimplex he).volume = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (cornerSimplex he).height (Fin.last _) = 1 := by
      rw [height_eq_norm_sub (y := 0)]
      · simp [cornerSimplex, ← Fin.succ_last, he.1]
      · refine subset_affineSpan ℝ _ ?_
        rw [Simplex.range_faceOpposite_points]
        exact ⟨0, (Fin.last_pos).ne, by simp [cornerSimplex]⟩
      · have h (j : Fin (n + 2)) (hj : j ≠ Fin.last _) :
            ⟪(cornerSimplex he).points (Fin.last _), (cornerSimplex he).points j⟫ = 0 := by
          refine Fin.cases ?_ (fun j hj ↦ ?_) j hj
          · simp [cornerSimplex]
          · simp only [cornerSimplex, ← Fin.succ_last, Fin.cons_succ]
            exact he.2 fun h ↦ hj (by rw [← h, Fin.succ_last])
        intro j k hj hk
        rw [sub_zero, inner_sub_right, h j hj, h k hk, sub_zero]
    have h1 : (cornerSimplex he).faceOpposite (Fin.last _) =
        cornerSimplex (he.comp _ (Fin.castSucc_injective n)) := by
      ext j
      rw [Simplex.faceOpposite_point_eq_point_succAbove]
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp [cornerSimplex]
      · rw [Fin.succAbove_last]
        exact Fin.cons_succ (α := fun _ ↦ E) 0 e (Fin.castSucc j)
    have h2 := ih (he.comp _ (Fin.castSucc_injective n))
    rw [Simplex.volume_eq _ (Fin.last _), h0, h1, Nat.factorial_succ]
    push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (n + 1 - 1) = n := rfl
    field_simp
    linear_combination h2

/-- **The volume of a simplex.** The volume of the simplex with the vertices `s₀, …, sₙ` in an
`n`-dimensional Euclidean space is `|det (s₁ - s₀, …, sₙ - s₀)| / n!`. -/
theorem factorial_mul_volume_simplex (o : OrthonormalBasis (Fin n) ℝ E) (s : Simplex ℝ E n) :
    n ! * s.volume = |o.toBasis.det fun i ↦ s.points i.succ - s.points 0| := by
  borelize E
  have : FiniteDimensional ℝ E := o.toBasis.finiteDimensional_of_finite
  have hfin : finrank ℝ E = n := by rw [finrank_eq_card_basis o.toBasis, Fintype.card_fin]
  set v : Fin n → E := fun i ↦ s.points i.succ - s.points 0
  set L : E →ₗ[ℝ] E := o.toBasis.constr ℝ v with hL
  have hLo (i) : L (o i) = v i := by rw [← o.coe_toBasis, hL, Basis.constr_basis]
  have hdet : LinearMap.det L = o.toBasis.det v := by
    have h := o.toBasis.det_comp L o.toBasis
    rw [o.toBasis.det_self, mul_one] at h
    rw [← h]
    congr 1
    ext i
    simp [hLo]
  have himg : s.closedInterior = (fun x ↦ x + s.points 0) ''
      (L '' (cornerSimplex o.orthonormal).closedInterior) := by
    let f : E →ᵃ[ℝ] E := L.toAffineMap + AffineMap.const ℝ E (s.points 0)
    have h1 : (fun x ↦ x + s.points 0) '' (L '' (cornerSimplex o.orthonormal).closedInterior) =
        f '' (cornerSimplex o.orthonormal).closedInterior := by
      rw [image_image]
      rfl
    rw [h1, ← Simplex.convexHull_eq_closedInterior, ← Simplex.convexHull_eq_closedInterior,
      f.image_convexHull, ← range_comp]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [f, cornerSimplex]
    · simp [f, cornerSimplex, hLo, v]
  rw [s.volume_eq_volume_real_closedInterior hfin, measureReal_def, himg, image_add_right,
    measure_preimage_add_right, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ← measureReal_def, ← Simplex.volume_eq_volume_real_closedInterior hfin,
    ENNReal.toReal_ofReal (abs_nonneg _), mul_left_comm, factorial_mul_volume_cornerSimplex,
    mul_one, hdet]

/-- The square matrix whose rows are the vectors `(t, sᵢ - c)` in the coordinates of an orthonormal
basis, for the vertices `sᵢ` of a simplex. -/
noncomputable def liftedVertexMatrix (o : OrthonormalBasis (Fin n) ℝ E) (v : Fin (n + 1) → E)
    (c : E) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i ↦ Fin.cons t fun k ↦ ⟪o k, v i - c⟫

/-- The determinant of the matrix with the rows `(t, sᵢ - c)` is `± t n! vol`. -/
theorem abs_det_liftedVertexMatrix (o : OrthonormalBasis (Fin n) ℝ E) (s : Simplex ℝ E n)
    (c : E) (t : ℝ) : |(liftedVertexMatrix o s.points c t).det| = |t| * (n ! * s.volume) := by
  set A := liftedVertexMatrix o s.points c t with hA
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    .of (Fin.cons (A 0) fun i ↦ A i.succ - A 0)
  have h1 : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ ↦ 1) 0 rfl fun i j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [B]
  have h2 : B.det = t * (o.toBasis.det fun i ↦ s.points i.succ - s.points 0) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · rw [Module.Basis.det_apply, ← Matrix.det_transpose (o.toBasis.toMatrix _)]
      have h3 : B 0 0 = t := by simp [B, A, liftedVertexMatrix]
      rw [h3, Fin.val_zero, pow_zero, one_mul]
      congr 2
      ext i j
      simp [B, A, liftedVertexMatrix, Module.Basis.toMatrix_apply, o.repr_apply_apply,
        ← inner_sub_right]
    · intro i _
      simp [B, A, liftedVertexMatrix]
  rw [h1, h2, abs_mul, factorial_mul_volume_simplex o]

end TopComb
