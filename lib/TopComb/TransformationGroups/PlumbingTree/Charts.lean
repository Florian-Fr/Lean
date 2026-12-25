module

public import TopComb.TransformationGroups.PlumbingChain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Disjoint equivariant charts of the tangent disk bundle on a circle of fixed points

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 267–269. For the plumbing along a graph other than a chain one needs more than two
centres on the same sphere. The subgroup `O(n - 1)` of `O(n)` fixes a circle of `Sⁿ`, and `k` points
of it are the centres of `k` disjoint invariant disks.

Here `n = m + 1`, `Sⁿ ⊆ ℝ × ℝⁿ`, `O(m)` acts on the last `m` coordinates, and the circle consists of
the points `(cos θ, sin θ e₀)`.

* `TopComb.TangentDisk.poleChart`: the chart `ℝⁿ × Dⁿ → E(τ_n)` over the complement of `-x₀`,
  stereographic in the base and parallel transport from `x₀` in the fibre.
* `TopComb.TangentDisk.rotate θ`: the rotation of `E(τ_n)` by the angle `θ` along the circle.
* `TopComb.TangentDisk.nodeChart k j`: the chart at the `j`-th of `k` centres, `(x, y) ↦
  R_θ φ(x/(5k), y)` with `θ = π j / k`. The disks `|x| ≤ 2` of different centres are disjoint
  (`TopComb.TangentDisk.nodeChart_disjoint`).
* `TopComb.orthogonalSucc`: the inclusion `O(m) → O(m + 1)`, `B ↦ 1 ⊕ B`; the charts are equivariant
  for it (`TopComb.TangentDisk.nodeChart_smul`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### The chart over the complement of a point -/

namespace TangentDisk

variable {n : ℕ}

/-- The height `(1 - |w|²)/(1 + |w|²)` of the point of `Sⁿ` with stereographic coordinate `w`. -/
def stereoHeight (w : EuclideanSpace ℝ (Fin n)) : ℝ := (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)

theorem one_add_norm_sq_pos (w : EuclideanSpace ℝ (Fin n)) : 0 < 1 + ‖w‖ ^ 2 := by positivity

theorem one_add_stereoHeight (w : EuclideanSpace ℝ (Fin n)) :
    1 + stereoHeight w = 2 / (1 + ‖w‖ ^ 2) := by
  have := (one_add_norm_sq_pos w).ne'
  rw [stereoHeight]
  field_simp
  ring

theorem one_add_stereoHeight_pos (w : EuclideanSpace ℝ (Fin n)) : 0 < 1 + stereoHeight w := by
  rw [one_add_stereoHeight]
  exact div_pos two_pos (one_add_norm_sq_pos w)

theorem stereoHeight_sq (w : EuclideanSpace ℝ (Fin n)) :
    stereoHeight w ^ 2 + ‖(2 / (1 + ‖w‖ ^ 2)) • w‖ ^ 2 = 1 := by
  have := (one_add_norm_sq_pos w).ne'
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, stereoHeight]
  field_simp
  ring

theorem continuous_stereoHeight : Continuous (stereoHeight (n := n)) := by
  unfold stereoHeight
  exact (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin n) => 1 - ‖w‖ ^ 2).div
    (by fun_prop) fun w => (one_add_norm_sq_pos w).ne'

/-- **The chart over the complement of `-x₀`**: `(w, y)` goes to the parallel transport of the
tangent vector `y` at `x₀` to the point of `Sⁿ` with stereographic coordinate `w`. -/
def poleChart (p : EuclideanSpace ℝ (Fin n) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TangentDisk n :=
  ofCoord (stereoHeight p.1) ((2 / (1 + ‖p.1‖ ^ 2)) • p.1) p.2.1 (stereoHeight_sq p.1)
    (one_add_stereoHeight_pos p.1).ne' (mem_closedBall_zero_iff.1 p.2.2)

section PoleChart

variable (p : EuclideanSpace ℝ (Fin n) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

@[simp] theorem height_poleChart : (poleChart p).height = stereoHeight p.1 := rfl

@[simp] theorem base_poleChart : (poleChart p).base = (2 / (1 + ‖p.1‖ ^ 2)) • p.1 := rfl

@[simp] theorem coord_poleChart : (poleChart p).coord = p.2.1 := coord_ofCoord ..

theorem height_poleChart_ne : (poleChart p).height ≠ -1 := fun h => by
  have := one_add_stereoHeight_pos p.1
  rw [height_poleChart] at h
  linarith

/-- The stereographic coordinate `x/(1 + a)` of the base point `(a, x)`. -/
def stereo (q : TangentDisk n) : EuclideanSpace ℝ (Fin n) := (1 + q.height)⁻¹ • q.base

@[simp] theorem stereo_poleChart : (poleChart p).stereo = p.1 := by
  have := (one_add_norm_sq_pos p.1).ne'
  rw [stereo, height_poleChart, base_poleChart, one_add_stereoHeight, smul_smul, inv_div,
    div_mul_div_cancel₀ two_ne_zero, div_self this, one_smul]

omit p in
theorem poleChart_injective : Function.Injective (poleChart (n := n)) := fun p q h => by
  have h₁ := congrArg stereo h
  have h₂ := congrArg coord h
  rw [stereo_poleChart, stereo_poleChart] at h₁
  rw [coord_poleChart, coord_poleChart] at h₂
  exact Prod.ext h₁ (Subtype.ext h₂)

theorem isUnit_poleChart_iff : (poleChart p).IsUnit ↔ ‖p.2.1‖ = 1 := by
  rw [isUnit_iff_norm_coord (height_poleChart_ne p), coord_poleChart]

end PoleChart

theorem continuous_poleChart : Continuous (poleChart (n := n)) := by
  have h₀ : Continuous fun w : EuclideanSpace ℝ (Fin n) => 2 / (1 + ‖w‖ ^ 2) :=
    Continuous.div continuous_const (by fun_prop) fun w => (one_add_norm_sq_pos w).ne'
  have h₁ : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => (2 / (1 + ‖p.1‖ ^ 2)) • p.1 :=
    (h₀.comp continuous_fst).smul continuous_fst
  have h₂ : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => p.2.1 := by fun_prop
  have h₃ : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => stereoHeight p.1 :=
    continuous_stereoHeight.comp continuous_fst
  exact continuous_mk ((h₃.prodMk h₁).prodMk ((h₁.inner h₂).neg.prodMk (h₂.sub (Continuous.smul
    ((h₁.inner h₂).div (continuous_const.add h₃) fun p => (one_add_stereoHeight_pos p.1).ne')
      h₁)))) _

theorem norm_coord_le {q : TangentDisk n} (h : q.height ≠ -1) : ‖q.coord‖ ≤ 1 := by
  have := norm_coord h
  have := q.norm_sq_le
  nlinarith [norm_nonneg q.coord]

theorem norm_stereo_sq {q : TangentDisk n} (h : q.height ≠ -1) :
    ‖q.stereo‖ ^ 2 = (1 - q.height) / (1 + q.height) := by
  have h₁ : 1 + q.height ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_right h')
  rw [stereo, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, eq_sub_of_add_eq' q.height_sq_add]
  field_simp
  ring

/-- Every point over the complement of `-x₀` is in the image of the chart. -/
theorem poleChart_stereo_coord {q : TangentDisk n} (h : q.height ≠ -1) :
    poleChart (q.stereo, ⟨q.coord, mem_closedBall_zero_iff.2 (norm_coord_le h)⟩) = q := by
  have h₁ : 1 + q.height ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_right h')
  have h₂ : 1 + ‖q.stereo‖ ^ 2 = 2 / (1 + q.height) := by
    rw [norm_stereo_sq h]
    field_simp
    ring
  refine ext_coord (height_poleChart_ne _) ?_ ?_ (coord_poleChart _)
  · rw [height_poleChart, stereoHeight, h₂, norm_stereo_sq h]
    field_simp
    ring
  · rw [base_poleChart, h₂, stereo, smul_smul, div_div_cancel₀ two_ne_zero, mul_inv_cancel₀ h₁,
      one_smul]

theorem range_poleChart : range (poleChart (n := n)) = {q | q.height ≠ -1} := by
  ext q
  exact ⟨by rintro ⟨p, rfl⟩; exact height_poleChart_ne p, fun h => ⟨_, poleChart_stereo_coord h⟩⟩

theorem continuousOn_stereo : ContinuousOn (stereo (n := n)) {q | q.height ≠ -1} :=
  ((continuous_const.add continuous_height).continuousOn.inv₀
    fun q (h : q.height ≠ -1) h' => h (eq_neg_of_add_eq_zero_right h')).smul
      continuous_base.continuousOn

theorem isOpen_height_ne : IsOpen {q : TangentDisk n | q.height ≠ -1} :=
  isOpen_ne_fun continuous_height continuous_const

variable (n) in
/-- **The chart over the complement of `-x₀` as a homeomorphism** of `ℝⁿ × Dⁿ` onto the open subset
`{a ≠ -1}` of `E(τ_n)`. -/
def poleHomeomorph : EuclideanSpace ℝ (Fin n) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    {q : TangentDisk n | q.height ≠ -1} where
  toFun p := ⟨poleChart p, height_poleChart_ne p⟩
  invFun q := (q.1.stereo, ⟨q.1.coord, mem_closedBall_zero_iff.2 (norm_coord_le q.2)⟩)
  left_inv p := Prod.ext (stereo_poleChart p) (Subtype.ext (coord_poleChart p))
  right_inv q := Subtype.ext (poleChart_stereo_coord q.2)
  continuous_toFun := continuous_poleChart.subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 continuousOn_stereo).prodMk
    ((continuousOn_iff_continuous_domRestrict.1 continuousOn_coord).subtype_mk _)

theorem isOpenEmbedding_poleChart : Topology.IsOpenEmbedding (poleChart (n := n)) :=
  isOpen_height_ne.isOpenEmbedding_subtypeVal.comp (poleHomeomorph n).isOpenEmbedding

theorem poleChart_smul (A : orthogonalGroup (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    poleChart (A • p.1, ballSmul A p.2) = A • poleChart p := by
  refine ext_coord (height_poleChart_ne _) ?_ ?_ ?_
  · rw [height_smul, height_poleChart, height_poleChart]
    change stereoHeight (A • p.1) = _
    rw [stereoHeight, norm_orthogonalGroup_smul]
    rfl
  · rw [base_smul, base_poleChart, base_poleChart, orthogonalGroup_smul_real_smul,
      norm_orthogonalGroup_smul]
  · rw [coord_smul, coord_poleChart, coord_poleChart]
    rfl

end TangentDisk

/-! ### The rotations along the circle of fixed points -/

variable {m : ℕ}

/-- **The rotation of `ℝ × ℝⁿ`** by the angle `θ` in the plane of the first two coordinates. -/
def circleRotate (θ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
  (Real.cos θ * p.1 - Real.sin θ * p.2 0,
    p.2 + (Real.sin θ * p.1 + (Real.cos θ - 1) * p.2 0) • sphereBasePoint m)

theorem inner_sphereBasePoint (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪sphereBasePoint m, x⟫ = x 0 := by
  simp [sphereBasePoint]

theorem inner_sphereBasePoint' (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, sphereBasePoint m⟫ = x 0 := by
  rw [real_inner_comm, inner_sphereBasePoint]

theorem sphereBasePoint_zero : sphereBasePoint m 0 = 1 := by simp [sphereBasePoint]

theorem circleRotate_snd_zero (θ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    (circleRotate θ p).2 0 = Real.sin θ * p.1 + Real.cos θ * p.2 0 := by
  change p.2 0 + (Real.sin θ * p.1 + (Real.cos θ - 1) * p.2 0) * sphereBasePoint m 0 = _
  rw [sphereBasePoint_zero]
  ring

/-- The rotation preserves the inner product of `ℝ × ℝⁿ`. -/
theorem circleRotate_inner (θ : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    (circleRotate θ p).1 * (circleRotate θ q).1 + ⟪(circleRotate θ p).2, (circleRotate θ q).2⟫ =
      p.1 * q.1 + ⟪p.2, q.2⟫ := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [circleRotate, circleRotate, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_sphereBasePoint, inner_sphereBasePoint', inner_sphereBasePoint, sphereBasePoint_zero]
  linear_combination (p.1 * q.1 + p.2 0 * q.2 0) * h

theorem circleRotate_norm_sq (θ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    (circleRotate θ p).1 ^ 2 + ‖(circleRotate θ p).2‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  have h := circleRotate_inner θ p p
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq, ← sq] at h

theorem circleRotate_add (θ η : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    circleRotate (θ + η) p = circleRotate θ (circleRotate η p) := by
  refine Prod.ext ?_ ?_
  · change _ = Real.cos θ * (circleRotate η p).1 - Real.sin θ * (circleRotate η p).2 0
    rw [circleRotate_snd_zero]
    change Real.cos (θ + η) * p.1 - Real.sin (θ + η) * p.2 0 =
      Real.cos θ * (Real.cos η * p.1 - Real.sin η * p.2 0) - _
    rw [Real.cos_add, Real.sin_add]
    ring
  · change _ = (circleRotate η p).2 +
      (Real.sin θ * (circleRotate η p).1 + (Real.cos θ - 1) * (circleRotate η p).2 0) • _
    rw [circleRotate_snd_zero]
    change p.2 + _ • _ = p.2 + _ • _ +
      (Real.sin θ * (Real.cos η * p.1 - Real.sin η * p.2 0) + _) • _
    rw [add_assoc, ← add_smul, Real.cos_add, Real.sin_add]
    congr 2
    ring

theorem circleRotate_zero (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) : circleRotate 0 p = p := by
  refine Prod.ext ?_ ?_
  · change Real.cos 0 * p.1 - Real.sin 0 * p.2 0 = _
    rw [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero]
  · change p.2 + (Real.sin 0 * p.1 + (Real.cos 0 - 1) * p.2 0) • _ = _
    rw [Real.cos_zero, Real.sin_zero, sub_self, zero_mul, zero_mul, add_zero, zero_smul, add_zero]

theorem continuous_circleRotate :
    Continuous fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin (m + 1))) => circleRotate q.1 q.2 := by
  unfold circleRotate
  fun_prop

/-- **The inclusion `O(m) → O(m + 1)`**, `B ↦ 1 ⊕ B`: its image is the isotropy group of `e₀`. -/
def orthogonalSucc (m : ℕ) : orthogonalGroup (Fin m) ℝ →* orthogonalGroup (Fin (m + 1)) ℝ :=
  (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m)).subtype.comp
    (stabilizerSphereMulEquiv (n := m)).symm.toMonoidHom

theorem orthogonalSucc_mem (B : orthogonalGroup (Fin m) ℝ) :
    orthogonalSucc m B ∈ stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m) :=
  Subtype.prop _

theorem coe_orthogonalSucc (B : orthogonalGroup (Fin m) ℝ) :
    (orthogonalSucc m B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      blockExtend (B : Matrix (Fin m) (Fin m) ℝ) := by
  have h : (⟨⟨blockExtend (B : Matrix (Fin m) (Fin m) ℝ), blockExtend_mem_orthogonalGroup B⟩,
      blockExtend_mem_stabilizer B⟩ : stabilizer (orthogonalGroup (Fin (m + 1)) ℝ)
        (sphereBasePoint m)) = stabilizerSphereMulEquiv.symm B := by
    rw [MulEquiv.eq_symm_apply]
    exact Subtype.ext (Matrix.ext fun i j => rfl)
  exact (congrArg (fun A => (A.1.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) h).symm

theorem orthogonalSucc_smul_basePoint (B : orthogonalGroup (Fin m) ℝ) :
    orthogonalSucc m B • sphereBasePoint m = sphereBasePoint m :=
  mem_stabilizer_iff.1 (orthogonalSucc_mem B)

theorem orthogonalSucc_smul_zero (B : orthogonalGroup (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : (orthogonalSucc m B • x) 0 = x 0 := by
  have h := inner_orthogonalGroup_smul (orthogonalSucc m B) (sphereBasePoint m) x
  rwa [orthogonalSucc_smul_basePoint, inner_sphereBasePoint, inner_sphereBasePoint] at h

theorem continuous_orthogonalSucc : Continuous (orthogonalSucc m) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  have h (B : orthogonalGroup (Fin m) ℝ) :
      (orthogonalSucc m B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j =
        blockExtend (B : Matrix (Fin m) (Fin m) ℝ) i j := by rw [coe_orthogonalSucc]
  refine (continuous_congr h).2 ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply_apply i j).comp continuous_subtype_val

theorem circleRotate_smul (θ : ℝ) (B : orthogonalGroup (Fin m) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    circleRotate θ (p.1, orthogonalSucc m B • p.2) =
      ((circleRotate θ p).1, orthogonalSucc m B • (circleRotate θ p).2) := by
  refine Prod.ext ?_ ?_
  · change _ - _ * (orthogonalSucc m B • p.2) 0 = _
    rw [orthogonalSucc_smul_zero]
    rfl
  · change _ + (_ + _ * (orthogonalSucc m B • p.2) 0) • _ = orthogonalSucc m B • (p.2 + _ • _)
    rw [orthogonalSucc_smul_zero, smul_add, orthogonalGroup_smul_real_smul,
      orthogonalSucc_smul_basePoint]

namespace TangentDisk

/-- **The rotation of `E(τ_n)`** along the circle of fixed points of `O(n - 1)`. -/
def rotate (θ : ℝ) (p : TangentDisk (m + 1)) : TangentDisk (m + 1) :=
  mk (circleRotate θ p.val.1, circleRotate θ p.val.2)
    ⟨(circleRotate_norm_sq θ _).trans p.val_mem.1,
      (circleRotate_norm_sq θ _).trans_le p.val_mem.2.1,
      (circleRotate_inner θ _ _).trans p.val_mem.2.2⟩

@[simp] theorem val_rotate (θ : ℝ) (p : TangentDisk (m + 1)) :
    (rotate θ p).val = (circleRotate θ p.val.1, circleRotate θ p.val.2) := rfl

theorem rotate_add (θ η : ℝ) (p : TangentDisk (m + 1)) :
    rotate (θ + η) p = rotate θ (rotate η p) :=
  val_injective (Prod.ext (circleRotate_add θ η _) (circleRotate_add θ η _))

theorem rotate_zero (p : TangentDisk (m + 1)) : rotate 0 p = p :=
  val_injective (Prod.ext (circleRotate_zero _) (circleRotate_zero _))

theorem continuous_rotate :
    Continuous fun q : ℝ × TangentDisk (m + 1) => rotate q.1 q.2 := by
  have h : Continuous fun q : ℝ × TangentDisk (m + 1) => q.2.val :=
    continuous_val.comp continuous_snd
  exact continuous_mk ((continuous_circleRotate.comp (continuous_fst.prodMk h.fst)).prodMk
    (continuous_circleRotate.comp (continuous_fst.prodMk h.snd))) _

/-- The rotation as a homeomorphism. -/
def rotateHomeomorph (θ : ℝ) : TangentDisk (m + 1) ≃ₜ TangentDisk (m + 1) where
  toFun := rotate θ
  invFun := rotate (-θ)
  left_inv p := by rw [← rotate_add, neg_add_cancel, rotate_zero]
  right_inv p := by rw [← rotate_add, add_neg_cancel, rotate_zero]
  continuous_toFun := continuous_rotate.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_rotate.comp (continuous_const.prodMk continuous_id)

@[simp] theorem rotateHomeomorph_apply (θ : ℝ) (p : TangentDisk (m + 1)) :
    rotateHomeomorph θ p = rotate θ p := rfl

@[simp] theorem rotateHomeomorph_symm_apply (θ : ℝ) (p : TangentDisk (m + 1)) :
    (rotateHomeomorph θ).symm p = rotate (-θ) p := rfl

theorem isUnit_rotate_iff (θ : ℝ) {p : TangentDisk (m + 1)} : (rotate θ p).IsUnit ↔ p.IsUnit := by
  rw [IsUnit, IsUnit, val_rotate, circleRotate_norm_sq]

theorem rotate_smul (θ : ℝ) (B : orthogonalGroup (Fin m) ℝ) (p : TangentDisk (m + 1)) :
    rotate θ (orthogonalSucc m B • p) = orthogonalSucc m B • rotate θ p :=
  val_injective (Prod.ext (circleRotate_smul θ B p.val.1) (circleRotate_smul θ B p.val.2))

theorem height_rotate (θ : ℝ) (p : TangentDisk (m + 1)) :
    (rotate θ p).height = Real.cos θ * p.height - Real.sin θ * p.base 0 := rfl

theorem height_sq_add_le (p : TangentDisk (m + 1)) : p.height ^ 2 + p.base 0 ^ 2 ≤ 1 := by
  have h := p.height_sq_add
  have h₁ : p.base 0 ^ 2 ≤ ‖p.base‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le p.base 0) 2
  linarith

/-! ### The charts at `k` centres -/

/-- The angle `π j / k` of the `j`-th of `k` centres on the circle of fixed points. -/
def nodeAngle (k : ℕ) (j : Fin k) : ℝ := Real.pi * j / k

/-- The angles of two different centres are separated: `1 - 2/k² ≥ cos (θ - θ')`. -/
theorem cos_nodeAngle_sub_le {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    Real.cos (nodeAngle k i - nodeAngle k j) ≤ 1 - 2 / (k : ℝ) ^ 2 := by
  wlog hij : j < i generalizing i j
  · rw [← neg_sub, Real.cos_neg]
    exact this h.symm (lt_of_le_of_ne (not_lt.1 hij) h)
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) i.2)
  have h₁ : (1 : ℝ) ≤ (i : ℝ) - j := by
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hij
    linarith
  have h₂ : (i : ℝ) - j ≤ k := by
    have : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast i.2.le
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith
  set t := ((i : ℝ) - j) / k with ht
  have ht₀ : 0 ≤ Real.pi / 2 * t := by positivity
  have ht₁ : Real.pi / 2 * t ≤ Real.pi / 2 :=
    mul_le_of_le_one_right (by positivity) ((div_le_one hk).2 h₂)
  have h₃ := Real.mul_le_sin ht₀ ht₁
  have h₄ : 2 / Real.pi * (Real.pi / 2 * t) = t := by
    field_simp
  rw [h₄] at h₃
  have h₅ : 1 / (k : ℝ) ≤ t := by rw [ht]; gcongr
  have h₆ : nodeAngle k i - nodeAngle k j = 2 * (Real.pi / 2 * t) := by
    rw [nodeAngle, nodeAngle, ht]
    field_simp
  rw [h₆, Real.cos_two_mul, Real.cos_sq']
  have h₇ : (1 / (k : ℝ)) ^ 2 ≤ Real.sin (Real.pi / 2 * t) ^ 2 := by
    gcongr
    exact h₅.trans h₃
  rw [_root_.one_div_pow] at h₇
  have h₈ : 2 / (k : ℝ) ^ 2 = 2 * (1 / (k : ℝ) ^ 2) := by ring
  rw [h₈]
  linarith

/-- The scaling `x ↦ x/(5k)` of the base. -/
def nodeScale (k : ℕ) : ℝ := 1 / (5 * k)

theorem nodeScale_pos {k : ℕ} (hk : 0 < k) : 0 < nodeScale k := by
  unfold nodeScale
  positivity

/-- **The chart at the `j`-th of `k` centres** on the circle of fixed points of `O(n - 1)`:
`(x, y) ↦ R_θ φ(x/(5k), y)`, `θ = π j / k`. The disk `Dⁿ` of Bredon, p. 268, is `|x| ≤ 1`. -/
def nodeChart (k : ℕ) (j : Fin k)
    (p : EuclideanSpace ℝ (Fin (m + 1)) × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    TangentDisk (m + 1) :=
  rotate (nodeAngle k j) (poleChart (nodeScale k • p.1, p.2))

variable {k : ℕ}

theorem isOpenEmbedding_nodeChart (j : Fin k) :
    Topology.IsOpenEmbedding (nodeChart (m := m) k j) := by
  have hk := nodeScale_pos (lt_of_le_of_lt (Nat.zero_le _) j.2)
  exact (rotateHomeomorph (nodeAngle k j)).isOpenEmbedding.comp (isOpenEmbedding_poleChart.comp
    ((Homeomorph.smulOfNeZero _ hk.ne').prodCongr (Homeomorph.refl _)).isOpenEmbedding)

theorem continuous_nodeChart (j : Fin k) : Continuous (nodeChart (m := m) k j) :=
  (isOpenEmbedding_nodeChart j).continuous

theorem nodeChart_injective (j : Fin k) : Function.Injective (nodeChart (m := m) k j) :=
  (isOpenEmbedding_nodeChart j).injective

theorem isUnit_nodeChart_iff (j : Fin k)
    (p : EuclideanSpace ℝ (Fin (m + 1)) × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (nodeChart k j p).IsUnit ↔ ‖p.2.1‖ = 1 := by
  rw [nodeChart, isUnit_rotate_iff, isUnit_poleChart_iff]

/-- **The charts are equivariant** for the diagonal action of `O(n - 1)` on `ℝⁿ × Dⁿ`. -/
theorem nodeChart_smul (j : Fin k) (B : orthogonalGroup (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1)) × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    nodeChart k j (orthogonalSucc m B • p.1, ballSmul (orthogonalSucc m B) p.2) =
      orthogonalSucc m B • nodeChart k j p := by
  rw [nodeChart, nodeChart, ← rotate_smul, ← poleChart_smul, orthogonalGroup_smul_real_smul]

/-- The points of the disk `|x| ≤ 2` of the `j`-th chart are close to the `j`-th centre. -/
theorem height_nodeChart (hk : 0 < k) (j : Fin k)
    {p : EuclideanSpace ℝ (Fin (m + 1)) × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hp : ‖p.1‖ ≤ 2) : 0 < (rotate (-nodeAngle k j) (nodeChart k j p)).height ∧
      1 - 1 / (k : ℝ) ^ 2 < (rotate (-nodeAngle k j) (nodeChart k j p)).height ^ 2 := by
  rw [nodeChart, ← rotate_add, neg_add_cancel, rotate_zero, height_poleChart]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set w := nodeScale k • p.1
  have hw : ‖w‖ ^ 2 ≤ 4 / 25 * (1 / (k : ℝ) ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, nodeScale]
    have : ‖p.1‖ ^ 2 ≤ 2 ^ 2 := by gcongr
    calc (1 / (5 * (k : ℝ))) ^ 2 * ‖p.1‖ ^ 2 ≤ (1 / (5 * (k : ℝ))) ^ 2 * 2 ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  have hk₂ : 1 / (k : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hk'
  have hk₃ : 0 < 1 / (k : ℝ) ^ 2 := by positivity
  set c := 1 / (k : ℝ) ^ 2
  have h₀ := sq_nonneg ‖w‖
  set t := ‖w‖ ^ 2 with ht
  have h₁ := one_add_norm_sq_pos w
  rw [← ht] at h₁
  rw [stereoHeight, ← ht]
  refine ⟨div_pos (by linarith) h₁, ?_⟩
  rw [div_pow, lt_div_iff₀ (by positivity)]
  have h₂ : 0 ≤ c * (t * (2 + t)) := by positivity
  nlinarith

/-- **The disks `|x| ≤ 2` of the charts at different centres are disjoint.** -/
theorem nodeChart_disjoint {i j : Fin k} {x x' : EuclideanSpace ℝ (Fin (m + 1))}
    {y y' : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1} (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (h : nodeChart k i (x, y) = nodeChart k j (x', y')) : i = j := by
  by_contra hij
  set p := (x, y) with hp'
  set q := (x', y') with hq'
  have hp : ‖p.1‖ ≤ 2 := hx
  have hq : ‖q.1‖ ≤ 2 := hx'
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2
  have h₁ := height_nodeChart hk i hp
  have h₂ := height_nodeChart hk j hq
  rw [← h] at h₂
  have h₃ := cos_nodeAngle_sub_le hij
  have h₄ := height_sq_add_le (nodeChart k i p)
  rw [Real.cos_sub] at h₃
  simp only [height_rotate, Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add] at h₁ h₂
  have h₅ := Real.sin_sq_add_cos_sq (nodeAngle k i)
  have h₆ := Real.sin_sq_add_cos_sq (nodeAngle k j)
  set a := (nodeChart k i p).height
  set b := (nodeChart k i p).base 0
  set c := Real.cos (nodeAngle k i)
  set s := Real.sin (nodeAngle k i)
  set c' := Real.cos (nodeAngle k j)
  set s' := Real.sin (nodeAngle k j)
  set e := 1 / (k : ℝ) ^ 2 with he
  have h₇ : 2 / (k : ℝ) ^ 2 = 2 * e := by rw [he]; ring
  rw [h₇] at h₃
  obtain ⟨h₁₀, h₁₁⟩ := h₁
  obtain ⟨h₂₀, h₂₁⟩ := h₂
  set u := c * a + s * b
  set v := c' * a + s' * b
  have h₈ : (u + v) ^ 2 ≤ (c + c') ^ 2 + (s + s') ^ 2 := by
    have : (u + v) ^ 2 + ((c + c') * b - (s + s') * a) ^ 2 =
        ((c + c') ^ 2 + (s + s') ^ 2) * (a ^ 2 + b ^ 2) := by ring
    nlinarith [sq_nonneg ((c + c') * b - (s + s') * a),
      add_nonneg (sq_nonneg (c + c')) (sq_nonneg (s + s'))]
  have h₉ : 1 - e < u * v := by
    by_cases he' : 1 - e ≤ 0
    · exact he'.trans_lt (mul_pos h₁₀ h₂₀)
    · push Not at he'
      nlinarith [mul_pos h₁₀ h₂₀, mul_lt_mul'' h₁₁ h₂₁ he'.le he'.le]
  nlinarith

attribute [irreducible] nodeChart

end TangentDisk

end TopComb
