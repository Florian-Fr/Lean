module

public import TopComb.Homotopy.Sphere
public import TopComb.Homotopy.Cube
public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.HomotopyGroup
public import TauCeti.Topology.Homotopy.Extension.Ball

@[expose] public section

/-!
# `π₂(GL⁺(3, ℝ)) = 0`: maps from a 2-sphere into `GL⁺₃` extend over the ball

Gap G-π₂ of REVIEW-LINEAR-FRAME §3.5 (linear-frame route, H6's Step 4): every continuous map from
the boundary of a 3-dimensional ball (for instance `∂[-1,1]³`) into `GL⁺(3, ℝ)` extends over the
ball.

* `TopComb.GLPos n`: the real `n × n` matrices with positive determinant.
* `TopComb.GLPos.gsRetract : C(GLPos n, SO(n))` (**Gram–Schmidt**): the orthonormalized columns,
  and `TopComb.GLPos.homotopic_incl_gsRetract`: the inclusion of `SO(n)` after it is homotopic to
  the identity of `GL⁺(n)`, by the straight line `A ↦ (1 − t) A + t Q(A)`. It stays in `GL⁺(n)`
  because `A = Q R` with `R` upper triangular with positive diagonal, so
  `(1 − t) A + t Q = Q ((1 − t) R + t)`. This holds for all `n`.
* `TopComb.GLPos.nullhomotopic_three`: for `dim E = 3`, every map `S(E) → GL⁺(3)` is
  null-homotopic. Its Gram–Schmidt retraction is a map `S² → SO(3)`, null since `π₂(SO(3)) = 0`
  (Tau Ceti's `TauCeti.subsingleton_homotopyGroup_specialOrthogonalGroup_three`, from the
  double cover `S³ = Spin(3) → SO(3)`).
* `TopComb.GLPos.exists_extension_three` (unbundled, any 3-dimensional normed space, any norm) and
  `TopComb.GLPos.exists_extension_cube_three` (`∂[-1,1]³ → GL⁺₃` extends over `[-1,1]³`).
-/

noncomputable section

namespace TopComb

open Matrix Metric Set ContinuousMap Module InnerProductSpace

/-- `GL⁺(n, ℝ)`: real `n × n` matrices with positive determinant. -/
def GLPos (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {A | 0 < A.det}

namespace GLPos

variable {n : ℕ}

/-- The `j`-th column of `A`, as a Euclidean vector. -/
def colVec (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => A i j

theorem linearIndependent_colVec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    LinearIndependent ℝ (colVec A) :=
  (linearIndependent_cols_of_det_ne_zero hA).map'
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

theorem inner_eq_sum (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ x y = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

/-- The Gram–Schmidt matrix: the orthonormalized columns of `A`. -/
def gsQ (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (gramSchmidtNormed ℝ (colVec A) j : EuclideanSpace ℝ (Fin n)) i

theorem gsQ_transpose_mul_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    (gsQ A)ᵀ * gsQ A = 1 := by
  have ho := (orthonormal_iff_ite.1 (gramSchmidtNormed_orthonormal (linearIndependent_colVec hA)))
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← ho i j, inner_eq_sum]
  rfl

theorem gsQ_mul_transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    gsQ A * (gsQ A)ᵀ = 1 :=
  mul_eq_one_comm.1 (gsQ_transpose_mul_self hA)

/-- `R = Qᵀ A`, the triangular factor. -/
def gsR (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (gsQ A)ᵀ * A

theorem gsR_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gsR A i j = inner ℝ (gramSchmidtNormed ℝ (colVec A) i) (colVec A j) := by
  rw [gsR, Matrix.mul_apply, inner_eq_sum]
  rfl

theorem gsQ_mul_gsR {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) : gsQ A * gsR A = A := by
  rw [gsR, ← Matrix.mul_assoc, gsQ_mul_transpose hA, Matrix.one_mul]

theorem gsR_lower {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} (hij : j < i) : gsR A i j = 0 := by
  rw [gsR_apply, gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular _ _ hij,
    mul_zero]

theorem gsR_diag_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (i : Fin n) :
    0 < gsR A i i := by
  rw [gsR_apply, inner_gramSchmidtNormed_eq_norm]
  exact norm_pos_iff.2 (gramSchmidt_ne_zero i (linearIndependent_colVec hA))

/-- `(1 − t) R + t` is upper triangular with positive diagonal for `t ∈ [0, 1]`. -/
theorem det_interp_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 0 < ((1 - t) • gsR A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_pos fun i _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have := gsR_diag_pos hA i
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [h]; norm_num
    · nlinarith
  · intro i j hij
    have h : j < i := hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gsR_lower h,
      Matrix.one_apply_ne (ne_of_lt h).symm, mul_zero, add_zero]

theorem det_gsQ_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) : 0 < (gsQ A).det := by
  have hR : 0 < (gsR A).det := by
    simpa using det_interp_pos hA.ne' le_rfl zero_le_one
  have h := hA
  rw [← gsQ_mul_gsR hA.ne', det_mul] at h
  exact (mul_pos_iff_of_pos_right hR).1 h

theorem gsQ_mem_specialOrthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) :
    gsQ A ∈ specialOrthogonalGroup (Fin n) ℝ := by
  have hO := gsQ_transpose_mul_self hA.ne'
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).2 hO, ?_⟩
  have h := congrArg det hO
  rw [det_mul, det_transpose, det_one] at h
  have hpos := det_gsQ_pos hA
  nlinarith

/-- The straight line from `A` to its Gram–Schmidt matrix stays in `GL⁺(n)`. -/
theorem det_line_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 0 < ((1 - t) • A + t • gsQ A).det := by
  have h : (1 - t) • A + t • gsQ A = gsQ A * ((1 - t) • gsR A + t • 1) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, gsQ_mul_gsR hA.ne', Matrix.mul_one]
  rw [h, det_mul]
  exact mul_pos (det_gsQ_pos hA) (det_interp_pos hA.ne' ht0 ht1)

theorem continuous_gsQ : Continuous fun A : GLPos n => gsQ (A : Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hcol : ∀ k, Continuous fun A : GLPos n => colVec (A : Matrix (Fin n) (Fin n) ℝ) k :=
    fun k => (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (continuous_apply_apply i k).comp continuous_subtype_val)
  have hgs := Continuous.gramSchmidtNormed (𝕜 := ℝ) j (fun k _ => hcol k)
    (fun A => (linearIndependent_colVec (ne_of_gt A.2)).linearIndepOn _)
  exact (PiLp.continuous_apply 2 _ i).comp hgs

/-- **The Gram–Schmidt retraction** `GL⁺(n) → SO(n)`. -/
def gsRetract : C(GLPos n, specialOrthogonalGroup (Fin n) ℝ) where
  toFun A := ⟨gsQ A, gsQ_mem_specialOrthogonalGroup A.2⟩
  continuous_toFun := continuous_gsQ.subtype_mk _

theorem det_pos_of_mem {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ specialOrthogonalGroup (Fin n) ℝ) :
    0 < A.det := by
  rw [(mem_specialOrthogonalGroup_iff.1 hA).2]
  exact one_pos

/-- The inclusion `SO(n) → GL⁺(n)`. -/
def inclSO : C(specialOrthogonalGroup (Fin n) ℝ, GLPos n) where
  toFun A := ⟨A.1, det_pos_of_mem A.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- **`GL⁺(n)` deformation retracts onto `SO(n)`**: the inclusion after the Gram–Schmidt
retraction is homotopic to the identity. -/
theorem homotopic_incl_gsRetract :
    (inclSO.comp gsRetract : C(GLPos n, GLPos n)).Homotopic (ContinuousMap.id _) :=
  ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • gsQ (p.2 : Matrix (Fin n) (Fin n) ℝ) +
        (p.1 : ℝ) • (p.2 : Matrix (Fin n) (Fin n) ℝ), by
        have := det_line_pos p.2.2 (t := 1 - (p.1 : ℝ)) (by linarith [p.1.2.2])
          (by linarith [p.1.2.1])
        rwa [sub_sub_cancel, add_comm] at this⟩
     continuous_toFun := by
       refine Continuous.subtype_mk ?_ _
       exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
         (continuous_gsQ.comp continuous_snd)).add
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_subtype_val.comp continuous_snd))
     map_zero_left := fun A => by ext1; simp [gsRetract, inclSO]
     map_one_left := fun A => by ext1; simp }⟩

/-! ### `n = 3`: maps from a 2-sphere -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Every map from a 2-sphere into `GL⁺(3)` is null-homotopic** (`π₂(GL⁺₃) = 0`), for the unit
sphere of any 3-dimensional real normed space. -/
theorem nullhomotopic_three (hE : finrank ℝ E = 3) (f : C(sphere (0 : E) 1, GLPos 3)) :
    f.Nullhomotopic := by
  have h1 : (gsRetract.comp f).Nullhomotopic :=
    nullhomotopic_of_subsingleton_homotopyGroup (n := 2) hE _ fun y =>
      TauCeti.subsingleton_homotopyGroup_specialOrthogonalGroup_three (by simp) y
  obtain ⟨y, hy⟩ := h1.comp_right inclSO
  refine ⟨y, Homotopic.trans ?_ hy⟩
  have := (homotopic_incl_gsRetract (n := 3)).comp (Homotopic.refl f)
  rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc] at this
  exact this.symm

/-- **Maps from a 2-sphere into `GL⁺(3)` extend over the ball** (unbundled form): for a
3-dimensional real normed space `E` (any norm), a map `f` continuous on the unit sphere with
`det f > 0` there extends to a continuous `F` with `det F > 0` on the closed unit ball. -/
theorem exists_extension_three (hE : finrank ℝ E = 3) (f : E → Matrix (Fin 3) (Fin 3) ℝ)
    (hf : ContinuousOn f (sphere 0 1)) (hpos : ∀ x ∈ sphere (0 : E) 1, 0 < (f x).det) :
    ∃ F : E → Matrix (Fin 3) (Fin 3) ℝ, Continuous F ∧
      (∀ x ∈ closedBall (0 : E) 1, 0 < (F x).det) ∧ EqOn F f (sphere 0 1) := by
  let g : C(sphere (0 : E) 1, GLPos 3) :=
    ⟨fun x => ⟨f x, hpos x x.2⟩, (hf.comp_continuous continuous_subtype_val
      fun x => x.2).subtype_mk _⟩
  obtain ⟨G, hG⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).1
    (nullhomotopic_three hE g)
  let r : E → closedBall (0 : E) 1 := fun x =>
    ⟨(max 1 ‖x‖)⁻¹ • x, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le one_pos (le_max_left 1 ‖x‖))]
      exact inv_mul_le_one_of_le₀ (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))⟩
  have hr : Continuous r := Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
    fun x => (lt_of_lt_of_le one_pos (le_max_left 1 ‖x‖)).ne').smul continuous_id) _
  have hr' : ∀ x (hx : x ∈ closedBall (0 : E) 1), r x = ⟨x, hx⟩ :=
    fun x hx => Subtype.ext (by
      rw [mem_closedBall_zero_iff] at hx
      simp [r, max_eq_left hx])
  refine ⟨fun x => (G (r x) : Matrix (Fin 3) (Fin 3) ℝ),
    continuous_subtype_val.comp (G.continuous.comp hr), fun x _ => (G (r x)).2, fun x hx => ?_⟩
  change ((G (r x) : GLPos 3) : Matrix (Fin 3) (Fin 3) ℝ) = f x
  rw [hr' x (sphere_subset_closedBall hx)]
  exact congrArg Subtype.val (hG ⟨x, hx⟩)

/-- **`∂[-1,1]³ → GL⁺(3)` extends over `[-1,1]³`** (gap G-π₂ of REVIEW-LINEAR-FRAME §3.5). -/
theorem exists_extension_cube_three (f : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hf : ContinuousOn f (CubeBd 3)) (hpos : ∀ x ∈ CubeBd 3, 0 < (f x).det) :
    ∃ F : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ, Continuous F ∧
      (∀ x ∈ Cube 3, 0 < (F x).det) ∧ EqOn F f (CubeBd 3) :=
  exists_extension_three (by simp) f hf hpos

end GLPos

end TopComb
