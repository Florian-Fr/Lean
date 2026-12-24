module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import TopComb.TransformationGroups.ProjectiveManifolds.HyperbolicMetric

/-!
# The Lorentz group acting on the sphere at infinity

T. tom Dieck, *Transformation Groups*, Exercise I.(2.19).16: the isometry group `O(n, 1)⁺` of
hyperbolic `n`-space also acts on the sphere `Sⁿ⁻¹`, the boundary of the Poincaré model.

* `TopComb.lorentzVector x t` is the vector `(x, t)` of `ℝⁿ⁺¹ = ℝⁿ × ℝ`.
* `TopComb.lorentzSphereMulAction`: the group `O(n, 1)` acts on `Sⁿ⁻¹` through the lines of the null
  cone: `A (x, 1) = t (A • x, 1)`. The action is continuous.
* `TopComb.norm_sub_lorentzSphere_sq`: `|A • x - A • y|² s t = |x - y|²`, where `s` and `t` are the
  last coordinates of `A (x, 1)` and `A (y, 1)`.
* `TopComb.poincareHomeomorph`: the homeomorphism `x ↦ (1 + xₙ₊₁)⁻¹ (x₁, …, xₙ)` of the sheet `Q`
  with the open unit ball, the Poincaré model.
* `TopComb.poincareBallMulAction`: the action of `O(n, 1)⁺` on the closed unit ball, which extends
  the action on the Poincaré model (`TopComb.poincareBall_smul_homeomorph`) and the action on the
  boundary sphere (`TopComb.poincareBall_smul_sphere`).
-/

@[expose] public section

noncomputable section

open Matrix MulAction Metric Set Topology

namespace TopComb

variable {n : ℕ}

/-! ### Vectors `(x, t)` -/

/-- The vector `(x, t)` of `ℝⁿ × ℝ`. -/
def lorentzVector (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin n ⊕ Unit → ℝ :=
  Sum.elim x.ofLp fun _ => t

@[simp]
theorem lorentzSpatialPart_lorentzVector (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lorentzSpatialPart n (lorentzVector x t) = x := rfl

@[simp]
theorem lorentzVector_time (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (u : Unit) :
    lorentzVector x t (.inr u) = t := rfl

theorem lorentzVector_eta (v : Fin n ⊕ Unit → ℝ) :
    lorentzVector (lorentzSpatialPart n v) (v (.inr ())) = v := by
  ext (i | ⟨⟩) <;> rfl

theorem smul_lorentzVector (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    c • lorentzVector x t = lorentzVector (c • x) (c * t) := by
  ext (i | ⟨⟩) <;> rfl

theorem lorentzVector_add (x y : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    lorentzVector (x + y) (s + t) = lorentzVector x s + lorentzVector y t := by
  ext (i | ⟨⟩) <;> rfl

/-- The invariant form is `B(v, w) = ⟨v', w'⟩ - vₙ₊₁ wₙ₊₁`. -/
theorem lorentzForm_eq_inner (v w : Fin n ⊕ Unit → ℝ) :
    lorentzForm v w = inner ℝ (lorentzSpatialPart n v) (lorentzSpatialPart n w) -
      v (.inr ()) * w (.inr ()) := by
  rw [lorentzForm, PiLp.inner_apply]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- The invariant quadratic form is `q(v) = |v'|² - vₙ₊₁²`. -/
theorem lorentzSq_eq_norm (v : Fin n ⊕ Unit → ℝ) :
    lorentzSq v = ‖lorentzSpatialPart n v‖ ^ 2 - v (.inr ()) ^ 2 := by
  rw [← lorentzForm_self, lorentzForm_eq_inner, real_inner_self_eq_norm_sq, sq (v _)]

theorem lorentzSq_lorentzVector (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lorentzSq (lorentzVector x t) = ‖x‖ ^ 2 - t ^ 2 :=
  lorentzSq_eq_norm _

theorem continuous_lorentzVector :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ => lorentzVector p.1 p.2 := by
  refine continuous_pi ?_
  rintro (i | ⟨⟩)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_fst
  · exact continuous_snd

/-! ### The action on the sphere -/

/-- For a point `x` of the sphere, the last coordinate of `A (x, 1)` is not zero. -/
theorem lorentz_mulVec_time_ne_zero {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (A.1 *ᵥ lorentzVector x.1 1) (.inr ()) ≠ 0 := by
  intro h
  have h1 := hA (lorentzVector x.1 1)
  rw [lorentzSq_lorentzVector, norm_eq_of_mem_sphere, sub_self, lorentzSq_eq_norm, h, zero_pow
    two_ne_zero, sub_zero, sq_eq_zero_iff, norm_eq_zero] at h1
  have h2 : A.1 *ᵥ lorentzVector x.1 1 = 0 := by
    rw [← lorentzVector_eta (A.1 *ᵥ _), h1, h]
    ext (i | ⟨⟩) <;> rfl
  have h3 : lorentzVector x.1 1 = 0 := by
    have h4 := congrArg (A⁻¹.1 *ᵥ ·) h2
    simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      mulVec_zero] using h4
  exact one_ne_zero (congrFun h3 (.inr ()))

theorem norm_lorentz_mulVec {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖lorentzSpatialPart n (A.1 *ᵥ lorentzVector x.1 1)‖ =
      |(A.1 *ᵥ lorentzVector x.1 1) (.inr ())| := by
  have h1 := hA (lorentzVector x.1 1)
  rw [lorentzSq_lorentzVector, norm_eq_of_mem_sphere, sub_self, lorentzSq_eq_norm, sub_eq_zero,
    ← sq_abs (_ : ℝ)] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
  rwa [abs_norm] at h1

/-- The point `y` of the sphere with `A (x, 1) = t (y, 1)`. -/
def lorentzSphereMap (A : lorentzGroup n) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨((A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()))⁻¹ •
    lorentzSpatialPart n (A.1.1 *ᵥ lorentzVector x.1 1), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_lorentz_mulVec A.2, norm_inv, Real.norm_eq_abs,
      inv_mul_cancel₀ (abs_ne_zero.2 (lorentz_mulVec_time_ne_zero A.2 x))]⟩

/-- The defining property of the action on the sphere: `A (x, 1) = t (A • x, 1)`. -/
theorem mulVec_lorentzVector_sphere (A : lorentzGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    A.1.1 *ᵥ lorentzVector x.1 1 =
      (A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) • lorentzVector (lorentzSphereMap A x).1 1 := by
  rw [smul_lorentzVector, lorentzSphereMap, smul_inv_smul₀ (lorentz_mulVec_time_ne_zero A.2 x),
    mul_one, lorentzVector_eta]

/-- The point `A • x` is determined by `A (x, 1) = t (A • x, 1)`. -/
theorem lorentzSphereMap_eq_of_mulVec_eq {A : lorentzGroup n}
    {x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {t : ℝ}
    (h : A.1.1 *ᵥ lorentzVector x.1 1 = t • lorentzVector y.1 1) : lorentzSphereMap A x = y := by
  have ht := lorentz_mulVec_time_ne_zero A.2 x
  refine Subtype.ext ?_
  rw [smul_lorentzVector, mul_one] at h
  rw [h, lorentzVector_time] at ht
  rw [lorentzSphereMap]
  simp only [h, lorentzVector_time, lorentzSpatialPart_lorentzVector]
  exact inv_smul_smul₀ ht _

/-- **The action of `O(n, 1)` on the sphere `Sⁿ⁻¹`**, by the lines of the null cone. -/
instance lorentzSphereMulAction :
    MulAction (lorentzGroup n) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) where
  smul := lorentzSphereMap
  one_smul x := lorentzSphereMap_eq_of_mulVec_eq (t := 1) (by
    rw [one_smul]
    exact one_mulVec _)
  mul_smul A B x := lorentzSphereMap_eq_of_mulVec_eq
    (t := (B.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) *
      (A.1.1 *ᵥ lorentzVector (lorentzSphereMap B x).1 1) (.inr ())) (by
    change (A.1.1 * B.1.1) *ᵥ _ = _ • lorentzVector (lorentzSphereMap A (lorentzSphereMap B x)).1 1
    rw [mul_smul, ← mulVec_lorentzVector_sphere A, ← mulVec_smul, ← mulVec_lorentzVector_sphere B,
      mulVec_mulVec])

theorem lorentzSphere_smul_def (A : lorentzGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (A • x).1 = ((A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()))⁻¹ •
      lorentzSpatialPart n (A.1.1 *ᵥ lorentzVector x.1 1) := rfl

theorem mulVec_lorentzVector_smul (A : lorentzGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    A.1.1 *ᵥ lorentzVector x.1 1 =
      (A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) • lorentzVector (A • x).1 1 :=
  mulVec_lorentzVector_sphere A x

theorem lorentzSphere_smul_eq_iff {A : lorentzGroup n}
    {x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    A • x = y ↔ ∃ t : ℝ, A.1.1 *ᵥ lorentzVector x.1 1 = t • lorentzVector y.1 1 :=
  ⟨fun h => ⟨_, h ▸ mulVec_lorentzVector_smul A x⟩,
    fun ⟨_, h⟩ => lorentzSphereMap_eq_of_mulVec_eq h⟩

/-- The action of `O(n, 1)` on `Sⁿ⁻¹` is continuous. -/
instance continuousSMul_lorentzSphere :
    ContinuousSMul (lorentzGroup n) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h : Continuous fun p : lorentzGroup n × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      p.1.1.1 *ᵥ lorentzVector p.2.1 1 :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
      (continuous_lorentzVector.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))
  exact ⟨(((continuous_apply _).comp h).inv₀ fun p => lorentz_mulVec_time_ne_zero p.1.2 p.2).smul
    ((lorentzSpatialPart n).continuous.comp h) |>.subtype_mk _⟩

/-- **The change of the distances** under the action on the sphere:
`|A • x - A • y|² s t = |x - y|²`, where `s` and `t` are the last coordinates of `A (x, 1)` and
`A (y, 1)`. -/
theorem norm_sub_lorentzSphere_sq (A : lorentzGroup n)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(A • x).1 - (A • y).1‖ ^ 2 * ((A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) *
      (A.1.1 *ᵥ lorentzVector y.1 1) (.inr ())) = ‖x.1 - y.1‖ ^ 2 := by
  have key : ∀ (a b : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ‖a.1 - b.1‖ ^ 2 = -2 * lorentzForm (lorentzVector a.1 1) (lorentzVector b.1 1) :=
    fun a b => by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, lorentzForm_eq_inner]
      simp only [lorentzSpatialPart_lorentzVector, lorentzVector_time]
      ring
  have hsmul : ∀ (s t : ℝ) (v w : Fin n ⊕ Unit → ℝ),
      lorentzForm (s • v) (t • w) = s * t * lorentzForm v w := fun s t v w => by
    simp only [lorentzForm_eq_inner, map_smul, inner_smul_left, inner_smul_right, Pi.smul_apply,
      smul_eq_mul, RCLike.conj_to_real]
    ring
  have h := lorentzForm_mulVec A.2 (lorentzVector x.1 1) (lorentzVector y.1 1)
  rw [mulVec_lorentzVector_smul A x, mulVec_lorentzVector_smul A y, hsmul] at h
  rw [key, key, ← h]
  ring

/-! ### The group `O(n, 1)⁺` -/

/-- The inclusion of `O(n, 1)⁺` into `O(n, 1)`. -/
def orthochronousInclusion (n : ℕ) : orthochronousGroup n →* lorentzGroup n :=
  Subgroup.inclusion fun _ h => h.1

/-- **The action of `O(n, 1)⁺` on the sphere `Sⁿ⁻¹`.** -/
instance orthochronousSphereMulAction :
    MulAction (orthochronousGroup n) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  MulAction.compHom _ (orthochronousInclusion n)

theorem orthochronousSphere_smul_def (A : orthochronousGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : A • x = orthochronousInclusion n A • x := rfl

/-- The action of `O(n, 1)⁺` on `Sⁿ⁻¹` is continuous. -/
instance continuousSMul_orthochronousSphere :
    ContinuousSMul (orthochronousGroup n) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨(continuous_smul (M := lorentzGroup n)).comp
    (((continuous_subtype_val.subtype_mk _).comp continuous_fst).prodMk continuous_snd)⟩

/-- The matrices of `O(n, 1)⁺` leave invariant the set of the vectors `v ≠ 0` with `q(v) ≤ 0` and
positive last coordinate. -/
theorem orthochronous_time_pos {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ orthochronousGroup n)
    {v : Fin n ⊕ Unit → ℝ} (hv : lorentzSq v ≤ 0) (ht : 0 < v (.inr ())) :
    0 < (A.1 *ᵥ v) (.inr ()) := by
  by_contra hneg
  push Not at hneg
  have h1 : lorentzForm (A.1 *ᵥ v) (A.1 *ᵥ lorentzBasePoint n) = -v (.inr ()) := by
    rw [lorentzForm_mulVec hA.1, lorentzForm_basePoint]
  obtain ⟨hwq, hwt⟩ := (mem_orthochronousGroup_iff hA.1).1 hA _ lorentzBasePoint_mem_sheet
  have hvq := hA.1 v
  generalize A.1 *ᵥ lorentzBasePoint n = w at h1 hwq hwt
  generalize A.1 *ᵥ v = u at h1 hneg hvq
  rw [lorentzSq_eq_norm] at hwq hvq
  rw [lorentzForm_eq_inner] at h1
  have h2 : ‖lorentzSpatialPart n u‖ ≤ -u (.inr ()) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 (by rw [neg_sq]; linarith)
  have h3 : ‖lorentzSpatialPart n w‖ ≤ w (.inr ()) :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 (by linarith)
  have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (lorentzSpatialPart n u)
    (lorentzSpatialPart n w))
  have h5 := mul_le_mul h2 h3 (norm_nonneg _) (by linarith)
  linarith

/-! ### The Poincaré model -/

/-- The vector `(2 p, 1 + |p|²)`, for a point `p` of the closed unit ball. Its value under `q` is
`-(1 - |p|²)²`. -/
def poincareVector (p : EuclideanSpace ℝ (Fin n)) : Fin n ⊕ Unit → ℝ :=
  lorentzVector ((2 : ℝ) • p) (1 + ‖p‖ ^ 2)

theorem lorentzSq_poincareVector (p : EuclideanSpace ℝ (Fin n)) :
    lorentzSq (poincareVector p) = -(1 - ‖p‖ ^ 2) ^ 2 := by
  rw [poincareVector, lorentzSq_lorentzVector, norm_smul, Real.norm_ofNat]
  ring

/-- The point `(t + d)⁻¹ v'` of `ℝⁿ`, for a vector `v = (v', t)` and a number `d`. -/
def poincareProj (v : Fin n ⊕ Unit → ℝ) (d : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (v (.inr ()) + d)⁻¹ • lorentzSpatialPart n v

theorem poincareProj_smul {k : ℝ} (hk : k ≠ 0) (v : Fin n ⊕ Unit → ℝ) (d : ℝ) :
    poincareProj (k • v) (k * d) = poincareProj v d := by
  rw [poincareProj, poincareProj, map_smul, smul_smul, Pi.smul_apply, smul_eq_mul, ← mul_add,
    mul_inv, mul_assoc, mul_comm k⁻¹, mul_assoc, mul_inv_cancel₀ hk, mul_one]

/-- `|(t + d)⁻¹ v'|² = (t - d) / (t + d)` for `q(v', t) = -d²`. -/
theorem one_sub_norm_poincareProj_sq {v : Fin n ⊕ Unit → ℝ} {d : ℝ} (hv : lorentzSq v = -d ^ 2)
    (h : v (.inr ()) + d ≠ 0) :
    1 - ‖poincareProj v d‖ ^ 2 = 2 * (v (.inr ()) + d)⁻¹ * d := by
  rw [lorentzSq_eq_norm] at hv
  have h1 : ‖lorentzSpatialPart n v‖ ^ 2 = (v (.inr ()) - d) * (v (.inr ()) + d) := by linarith
  rw [poincareProj, norm_smul, mul_pow, h1, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  field_simp
  ring

/-- The vector of the point `(t + d)⁻¹ v'` is a multiple of `v = (v', t)`, for `q(v) = -d²`. -/
theorem poincareVector_poincareProj {v : Fin n ⊕ Unit → ℝ} {d : ℝ} (hv : lorentzSq v = -d ^ 2)
    (h : v (.inr ()) + d ≠ 0) :
    poincareVector (poincareProj v d) = (2 * (v (.inr ()) + d)⁻¹) • v := by
  have h1 := one_sub_norm_poincareProj_sq hv h
  rw [show (2 * (v (.inr ()) + d)⁻¹) • v = lorentzVector ((2 * (v (.inr ()) + d)⁻¹) •
    lorentzSpatialPart n v) (2 * (v (.inr ()) + d)⁻¹ * v (.inr ())) by
      rw [← smul_lorentzVector, lorentzVector_eta], poincareVector]
  congr 1
  · rw [poincareProj, smul_smul]
  · rw [show 1 + ‖poincareProj v d‖ ^ 2 = 2 - (1 - ‖poincareProj v d‖ ^ 2) by ring, h1]
    field_simp
    ring

/-- The point of the ball is recovered from its vector. -/
theorem poincareProj_poincareVector (p : EuclideanSpace ℝ (Fin n)) :
    poincareProj (poincareVector p) (1 - ‖p‖ ^ 2) = p := by
  rw [poincareProj, poincareVector, lorentzSpatialPart_lorentzVector, lorentzVector_time, smul_smul]
  norm_num

theorem continuous_poincareVector :
    Continuous (poincareVector : EuclideanSpace ℝ (Fin n) → Fin n ⊕ Unit → ℝ) :=
  continuous_lorentzVector.comp (f := fun p : EuclideanSpace ℝ (Fin n) =>
    ((2 : ℝ) • p, 1 + ‖p‖ ^ 2)) (by fun_prop)

variable (n) in
/-- **The Poincaré model** of hyperbolic space: the homeomorphism `x ↦ (1 + xₙ₊₁)⁻¹ (x₁, …, xₙ)` of
the sheet `Q` with the open unit ball. Its inverse is `p ↦ (1 - |p|²)⁻¹ (2 p, 1 + |p|²)`. -/
def poincareHomeomorph : lorentzSheet n ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨poincareProj x.1 1, by
    have h1 : 0 < x.1 (.inr ()) + 1 := by linarith [x.2.2]
    have h2 := one_sub_norm_poincareProj_sq (d := 1) (by rw [x.2.1]; norm_num) h1.ne'
    have h3 : 0 < 2 * (x.1 (.inr ()) + 1)⁻¹ * 1 := by positivity
    rw [mem_ball_zero_iff]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by linarith)⟩
  invFun p := ⟨(1 - ‖p.1‖ ^ 2)⁻¹ • poincareVector p.1, by
    have h1 : 0 < 1 - ‖p.1‖ ^ 2 := by
      have := (sq_lt_one_iff₀ (norm_nonneg p.1)).2 (mem_ball_zero_iff.1 p.2)
      linarith
    refine mem_lorentzSheet_iff.2 ⟨?_, ?_⟩
    · have h2 := lorentzSq_add_smul 0 (poincareVector p.1) (1 - ‖p.1‖ ^ 2)⁻¹
      rw [zero_add, lorentzSq_poincareVector] at h2
      refine h2.trans ?_
      have h3 : lorentzSq (0 : Fin n ⊕ Unit → ℝ) = 0 := by simp [lorentzSq]
      have h4 : lorentzForm (0 : Fin n ⊕ Unit → ℝ) (poincareVector p.1) = 0 := by
        simp [lorentzForm]
      rw [h3, h4]
      field_simp
      ring
    · change 0 < (1 - ‖p.1‖ ^ 2)⁻¹ * (1 + ‖p.1‖ ^ 2)
      positivity⟩
  left_inv x := by
    have h1 : x.1 (.inr ()) + 1 ≠ 0 := by linarith [x.2.2]
    have h2 : lorentzSq x.1 = -1 ^ 2 := by rw [x.2.1]; norm_num
    refine Subtype.ext ?_
    change (1 - ‖poincareProj x.1 1‖ ^ 2)⁻¹ • poincareVector (poincareProj x.1 1) = x.1
    rw [one_sub_norm_poincareProj_sq h2 h1, poincareVector_poincareProj h2 h1, mul_one,
      inv_smul_smul₀ (mul_ne_zero two_ne_zero (inv_ne_zero h1))]
  right_inv p := by
    have h1 : 1 - ‖p.1‖ ^ 2 ≠ 0 := by
      have := (sq_lt_one_iff₀ (norm_nonneg p.1)).2 (mem_ball_zero_iff.1 p.2)
      linarith
    refine Subtype.ext ?_
    change poincareProj ((1 - ‖p.1‖ ^ 2)⁻¹ • poincareVector p.1) 1 = p.1
    have h2 := poincareProj_smul (inv_ne_zero h1) (poincareVector p.1) (1 - ‖p.1‖ ^ 2)
    rwa [inv_mul_cancel₀ h1, poincareProj_poincareVector] at h2
  continuous_toFun := by
    have h : Continuous fun x : lorentzSheet n => x.1 (.inr ()) :=
      (continuous_apply _).comp continuous_subtype_val
    exact (((h.add continuous_const).inv₀ fun x => (by linarith [x.2.2] :
      x.1 (.inr ()) + 1 ≠ 0)).smul
      ((lorentzSpatialPart n).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun p : ball (0 : EuclideanSpace ℝ (Fin n)) 1 => 1 - ‖p.1‖ ^ 2 := by
      fun_prop
    refine ((h.inv₀ fun p => ?_).smul (continuous_poincareVector.comp
      continuous_subtype_val)).subtype_mk _
    have := (sq_lt_one_iff₀ (norm_nonneg p.1)).2 (mem_ball_zero_iff.1 p.2)
    linarith

theorem coe_poincareHomeomorph (x : lorentzSheet n) :
    (poincareHomeomorph n x).1 = (1 + x.1 (.inr ()))⁻¹ • lorentzSpatialPart n x.1 := by
  rw [add_comm]
  rfl

theorem coe_poincareHomeomorph_symm (p : ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((poincareHomeomorph n).symm p).1 =
      (1 - ‖p.1‖ ^ 2)⁻¹ • lorentzVector ((2 : ℝ) • p.1) (1 + ‖p.1‖ ^ 2) := rfl

/-! ### The action on the closed ball -/

theorem poincare_time_add_pos (A : orthochronousGroup n)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < (A.1.1 *ᵥ poincareVector p.1) (.inr ()) + (1 - ‖p.1‖ ^ 2) := by
  have h1 : 0 < (A.1.1 *ᵥ poincareVector p.1) (.inr ()) :=
    orthochronous_time_pos A.2 (by
      rw [lorentzSq_poincareVector]
      exact neg_nonpos.2 (sq_nonneg _)) (by
      change 0 < 1 + ‖p.1‖ ^ 2
      positivity)
  have h2 : ‖p.1‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 p.2)
  linarith

theorem lorentzSq_mulVec_poincareVector (A : orthochronousGroup n)
    (p : EuclideanSpace ℝ (Fin n)) :
    lorentzSq (A.1.1 *ᵥ poincareVector p) = -(1 - ‖p‖ ^ 2) ^ 2 := by
  rw [A.2.1, lorentzSq_poincareVector]

/-- **The action of `O(n, 1)⁺` on the closed unit ball.** For `(v, t) = A (2 p, 1 + |p|²)` one has
`A • p = (t + 1 - |p|²)⁻¹ v`. -/
instance poincareBallMulAction :
    MulAction (orthochronousGroup n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) where
  smul A p := ⟨poincareProj (A.1.1 *ᵥ poincareVector p.1) (1 - ‖p.1‖ ^ 2), by
    have h1 := poincare_time_add_pos A p
    have h2 := one_sub_norm_poincareProj_sq (lorentzSq_mulVec_poincareVector A p.1) h1.ne'
    have h3 : 0 ≤ 1 - ‖p.1‖ ^ 2 :=
      sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 p.2))
    have h4 := mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 h1.le)) h3
    rw [mem_closedBall_zero_iff]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)⟩
  one_smul p := Subtype.ext (by
    change poincareProj ((1 : Matrix _ _ ℝ) *ᵥ poincareVector p.1) _ = p.1
    rw [one_mulVec, poincareProj_poincareVector])
  mul_smul A B p := Subtype.ext (by
    have h1 := (poincare_time_add_pos B p).ne'
    have h2 := lorentzSq_mulVec_poincareVector B p.1
    change poincareProj ((A.1.1 * B.1.1) *ᵥ poincareVector p.1) _ =
      poincareProj (A.1.1 *ᵥ poincareVector (poincareProj (B.1.1 *ᵥ poincareVector p.1) _))
        (1 - ‖poincareProj (B.1.1 *ᵥ poincareVector p.1) (1 - ‖p.1‖ ^ 2)‖ ^ 2)
    rw [poincareVector_poincareProj h2 h1, one_sub_norm_poincareProj_sq h2 h1, mulVec_smul,
      poincareProj_smul (mul_ne_zero two_ne_zero (inv_ne_zero h1)), mulVec_mulVec])

theorem poincareBall_smul_def (A : orthochronousGroup n)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (A • p).1 = poincareProj (A.1.1 *ᵥ poincareVector p.1) (1 - ‖p.1‖ ^ 2) := rfl

/-- The action of `O(n, 1)⁺` on the closed unit ball is continuous. -/
instance continuousSMul_poincareBall :
    ContinuousSMul (orthochronousGroup n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h : Continuous fun p : orthochronousGroup n × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      p.1.1.1 *ᵥ poincareVector p.2.1 :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
      (continuous_poincareVector.comp (continuous_subtype_val.comp continuous_snd))
  have h' : Continuous fun p : orthochronousGroup n ×
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => 1 - ‖p.2.1‖ ^ 2 := by fun_prop
  exact ⟨((((continuous_apply _).comp h).add h').inv₀ fun p =>
    (poincare_time_add_pos p.1 p.2).ne').smul
      ((lorentzSpatialPart n).continuous.comp h) |>.subtype_mk _⟩

/-- **The action on the closed ball extends the action on the Poincaré model.** -/
theorem poincareBall_smul_homeomorph (A : orthochronousGroup n) (x : lorentzSheet n) :
    A • (⟨poincareHomeomorph n x, ball_subset_closedBall (poincareHomeomorph n x).2⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ⟨poincareHomeomorph n (A • x), ball_subset_closedBall (poincareHomeomorph n (A • x)).2⟩ := by
  have h1 : x.1 (.inr ()) + 1 ≠ 0 := by linarith [x.2.2]
  have h2 : lorentzSq x.1 = -1 ^ 2 := by rw [x.2.1]; norm_num
  refine Subtype.ext ?_
  change poincareProj (A.1.1 *ᵥ poincareVector (poincareProj x.1 1))
    (1 - ‖poincareProj x.1 1‖ ^ 2) = poincareProj (A.1.1 *ᵥ x.1) 1
  rw [poincareVector_poincareProj h2 h1, one_sub_norm_poincareProj_sq h2 h1, mulVec_smul,
    poincareProj_smul (mul_ne_zero two_ne_zero (inv_ne_zero h1))]

/-- **On the boundary of the closed ball the action is the action on the sphere.** -/
theorem poincareBall_smul_sphere (A : orthochronousGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    A • (⟨x.1, sphere_subset_closedBall x.2⟩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ⟨(A • x).1, sphere_subset_closedBall (A • x).2⟩ := by
  refine Subtype.ext ?_
  have h1 : poincareVector x.1 = (2 : ℝ) • lorentzVector x.1 1 := by
    rw [poincareVector, smul_lorentzVector, norm_eq_of_mem_sphere]
    norm_num
  rw [poincareBall_smul_def, norm_eq_of_mem_sphere, h1, mulVec_smul, one_pow, sub_self,
    ← mul_zero (2 : ℝ), poincareProj_smul two_ne_zero, poincareProj, add_zero]
  rfl

/-- A continuous map of the closed ball which extends the action of `A` on the Poincaré model is the
action of `A` on the closed ball. -/
theorem poincareBall_smul_unique (A : orthochronousGroup n)
    {F : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hF : Continuous F)
    (h : ∀ x : lorentzSheet n, F ⟨poincareHomeomorph n x,
      ball_subset_closedBall (poincareHomeomorph n x).2⟩ = poincareHomeomorph n (A • x))
    (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : F p = (A • p).1 := by
  have hd : Dense {p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | p.1 ∈ ball 0 1} := by
    intro p
    rw [closure_subtype]
    have h1 : Subtype.val '' {p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | p.1 ∈ ball 0 1} =
        ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subset.antisymm (image_subset_iff.2 fun _ h => h) fun q hq =>
        ⟨⟨q, ball_subset_closedBall hq⟩, hq, rfl⟩
    rw [h1, closure_ball _ one_ne_zero]
    exact p.2
  refine congrFun (Continuous.ext_on hd hF
    (continuous_subtype_val.comp (continuous_const_smul A)) ?_) p
  intro q hq
  obtain ⟨x, hx⟩ := (poincareHomeomorph n).surjective ⟨q.1, hq⟩
  have hq' : q = ⟨poincareHomeomorph n x, ball_subset_closedBall (poincareHomeomorph n x).2⟩ :=
    Subtype.ext (congrArg Subtype.val hx).symm
  rw [hq']
  exact (h x).trans (congrArg Subtype.val (poincareBall_smul_homeomorph A x)).symm

end TopComb
