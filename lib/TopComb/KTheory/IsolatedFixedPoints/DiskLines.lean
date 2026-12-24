module

public import TopComb.KTheory.IsolatedFixedPoints.MatrixClasses
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The Bott class of a disk in the plane

The complex plane is the complement of the point `N = (0, 0, 1)` in the 2-sphere
(`TopComb.planeChart`). For a disk with centre `c` and radius `δ` we consider the family of the
lines `ℂ (z - c, max (0, δ - |z - c|)) ⊆ ℂ²` for `z ∈ ℂ`, which is constant outside of the disk, and
the corresponding family of projections on the 2-sphere. Its class in `K_G(X × S²)` is `1 + b` with
the Bott class `b` (`TopComb.toK_diskLine`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Matrix Complex
open scoped ComplexConjugate Classical

namespace TopComb

open BurnsideRing IdemRep SphereKernel
open KTheory (Sphere2)

universe u v

/-! ### Projections on lines in `ℂ²` -/

/-- The projection of `ℂ²` onto the line spanned by `(b, a)`, for a real number `a`. -/
def lineProj (b : ℂ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) • !![b * conj b, b * a; a * conj b, a * a]

theorem mul_conj_eq (b : ℂ) : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_conj, normSq_eq_norm_sq]

theorem lineProj_mul_self {b : ℂ} {a : ℝ} (h : ‖b‖ ^ 2 + a ^ 2 ≠ 0) :
    lineProj b a * lineProj b a = lineProj b a := by
  have h1 : ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have h2 : b * conj b + a * a = ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj_eq]; push_cast; ring
  rw [lineProj, smul_mul_smul_comm, mul_smul]
  congr 1
  rw [inv_smul_eq_iff₀ h1, ← h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem lineProj_zero {b : ℂ} (h : b ≠ 0) : lineProj b 0 = Matrix.single 0 0 1 := by
  have h1 : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [lineProj, mul_conj_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, h]

/-- The projection onto the line spanned by `(b̄, a)` is conjugate to the complement of the
projection onto the line spanned by `(b, a)`. -/
theorem lineProj_conj {b : ℂ} {a : ℝ} (h : ‖b‖ ^ 2 + a ^ 2 ≠ 0) :
    !![0, -1; 1, 0] * lineProj (conj b) a * !![0, 1; -1, 0] = 1 - lineProj b a := by
  have h1 : ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have h2 : b * conj b + a * a = ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj_eq]; push_cast; ring
  have h3 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) •
      (((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) • 1) := (inv_smul_smul₀ h1 _).symm
  rw [h3, lineProj, lineProj, norm_conj, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← h2]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem continuousOn_lineProj :
    ContinuousOn (fun p : ℂ × ℝ ↦ lineProj p.1 p.2) {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≠ 0} := by
  refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ ofReal_ne_zero.2 hp) ?_
  refine Continuous.continuousOn (continuous_matrix fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The projection of `ℂ²` onto the line spanned by `(1, w)`. -/
def slopeProj (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 + ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • !![1, conj w; w, w * conj w]

theorem continuous_slopeProj : Continuous slopeProj := by
  refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun w ↦ ofReal_ne_zero.2 (by positivity)) ?_
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem slopeProj_zero : slopeProj 0 = Matrix.single 0 0 1 := by
  rw [single_zero_eq, slopeProj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem lineProj_eq_slopeProj {b : ℂ} (hb : b ≠ 0) (a : ℝ) : lineProj b a = slopeProj (a / b) := by
  have h1 : ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hb' : conj b ≠ 0 := (map_ne_zero _).2 hb
  have h2 : ((1 + ‖(a / b : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) / (b * conj b) := by
    rw [ofReal_add, ← mul_conj_eq, ofReal_add, ← mul_conj_eq, map_div₀, conj_ofReal]
    field_simp
    push_cast
    ring
  rw [lineProj, slopeProj, h2, inv_div, div_eq_inv_mul, mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-! ### The plane in the 2-sphere -/

/-- The point `(0, 0, 1)` of the 2-sphere. -/
def northPole : Sphere2 := ⟨!₂[0, 0, 1], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp⟩

/-- The coordinate `(y₀ - i y₁) / (1 - y₂)` of a point of the 2-sphere. -/
def planeOfSphere (y : Sphere2) : ℂ := ((y.1 0 : ℂ) - I * y.1 1) / (1 - y.1 2 : ℝ)

/-- The coordinate `(y₀ + i y₁) / (1 + y₂)` of a point of the 2-sphere. -/
def inftyCoord (y : Sphere2) : ℂ := ((y.1 0 : ℂ) + I * y.1 1) / (1 + y.1 2 : ℝ)

theorem sum_sq_real (y : Sphere2) : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
  exact_mod_cast sum_sq_sphere y

theorem eq_northPole {y : Sphere2} (h : y.1 2 = 1) : y = northPole := by
  have h1 := sum_sq_real y
  have h2 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
  have h3 : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · exact h2
  · exact h3
  · exact h

theorem apply_two_ne {y : Sphere2} (h : y ≠ northPole) : y.1 2 ≠ 1 := fun h1 ↦ h (eq_northPole h1)

theorem northPole_apply_two : northPole.1 2 = 1 := rfl

theorem continuous_sphereEntry (i : Fin 3) : Continuous fun y : Sphere2 ↦ y.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The embedding of the plane into the 2-sphere, the inverse of a stereographic projection. -/
def planeChart (z : ℂ) : Sphere2 :=
  ⟨!₂[2 * z.re / (‖z‖ ^ 2 + 1), -(2 * z.im / (‖z‖ ^ 2 + 1)), (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)], by
    have h : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val]
    field_simp
    linear_combination (4 : ℝ) * h⟩

theorem planeChart_apply_two (z : ℂ) :
    (planeChart z).1 2 = (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := rfl

theorem planeChart_ne (z : ℂ) : planeChart z ≠ northPole := fun h ↦ by
  have h1 := congrArg (fun y : Sphere2 ↦ y.1 2) h
  change (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) = 1 at h1
  rw [div_eq_one_iff_eq (by positivity)] at h1
  linarith

theorem planeOfSphere_planeChart (z : ℂ) : planeOfSphere (planeChart z) = z := by
  have h : (planeChart z).1 0 = 2 * z.re / (‖z‖ ^ 2 + 1) := rfl
  have h1 : (planeChart z).1 1 = -(2 * z.im / (‖z‖ ^ 2 + 1)) := rfl
  have h2 : (0 : ℝ) < ‖z‖ ^ 2 + 1 := by positivity
  have h3 : ((‖z‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have h4 : 1 - (planeChart z).1 2 = 2 / (‖z‖ ^ 2 + 1) := by
    rw [planeChart_apply_two]
    field_simp
    ring
  rw [planeOfSphere, h4, h, h1, div_eq_iff (ofReal_ne_zero.2 (by positivity))]
  push_cast at h3 ⊢
  field_simp
  linear_combination re_add_im z

theorem planeChart_planeOfSphere {y : Sphere2} (hy : y ≠ northPole) :
    planeChart (planeOfSphere y) = y := by
  have h1 := sum_sq_real y
  have h2 : 1 - y.1 2 ≠ 0 := sub_ne_zero.2 (apply_two_ne hy).symm
  have hre : (planeOfSphere y).re = y.1 0 / (1 - y.1 2) := by
    rw [planeOfSphere, div_ofReal_re]
    simp
  have him : (planeOfSphere y).im = -(y.1 1 / (1 - y.1 2)) := by
    rw [planeOfSphere, div_ofReal_im]
    simp [neg_div]
  have h3 : ‖planeOfSphere y‖ ^ 2 = (1 + y.1 2) / (1 - y.1 2) := by
    rw [← normSq_eq_norm_sq, normSq_apply, hre, him]
    field_simp
    linear_combination h1
  have h4 : ‖planeOfSphere y‖ ^ 2 + 1 = 2 / (1 - y.1 2) := by
    rw [h3]
    field_simp
    ring
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · change 2 * (planeOfSphere y).re / (‖planeOfSphere y‖ ^ 2 + 1) = y.1 0
    rw [h4, hre]
    field_simp
  · change -(2 * (planeOfSphere y).im / (‖planeOfSphere y‖ ^ 2 + 1)) = y.1 1
    rw [h4, him]
    field_simp
  · change (‖planeOfSphere y‖ ^ 2 - 1) / (‖planeOfSphere y‖ ^ 2 + 1) = y.1 2
    rw [h4, h3]
    field_simp
    ring

theorem continuous_planeChart : Continuous planeChart := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  have h (z : ℂ) : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  fin_cases i <;> simp <;> fun_prop (disch := exact h _)

theorem continuousOn_planeOfSphere : ContinuousOn planeOfSphere {northPole}ᶜ := by
  refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
    fun y hy ↦ ofReal_ne_zero.2 (sub_ne_zero.2 (apply_two_ne hy).symm)
  · have h0 := continuous_sphereEntry 0
    have h1 := continuous_sphereEntry 1
    fun_prop
  · have h2 := continuous_sphereEntry 2
    fun_prop

/-- The plane is open in the 2-sphere. -/
theorem isOpenEmbedding_planeChart : IsOpenEmbedding planeChart := by
  let e : OpenPartialHomeomorph ℂ Sphere2 :=
    { toFun := planeChart
      invFun := planeOfSphere
      source := Set.univ
      target := {northPole}ᶜ
      map_source' := fun z _ ↦ planeChart_ne z
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun z _ ↦ planeOfSphere_planeChart z
      right_inv' := fun _ hy ↦ planeChart_planeOfSphere hy
      open_source := isOpen_univ
      open_target := isOpen_compl_singleton
      continuousOn_toFun := continuous_planeChart.continuousOn
      continuousOn_invFun := continuousOn_planeOfSphere }
  exact e.isOpenEmbedding rfl

theorem norm_planeOfSphere_sq {y : Sphere2} (hy : y ≠ northPole) :
    ‖planeOfSphere y‖ ^ 2 + 1 = 2 / (1 - y.1 2) := by
  have h1 := planeChart_apply_two (planeOfSphere y)
  rw [planeChart_planeOfSphere hy] at h1
  have h2 : 1 - y.1 2 ≠ 0 := sub_ne_zero.2 (apply_two_ne hy).symm
  have h3 : ‖planeOfSphere y‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [eq_div_iff h2, h1]
  field_simp
  ring

theorem planeOfSphere_mul_inftyCoord {y : Sphere2} (hy : y ≠ northPole) (hy' : 1 + y.1 2 ≠ 0) :
    planeOfSphere y * inftyCoord y = 1 := by
  have h2 : 1 - y.1 2 ≠ 0 := sub_ne_zero.2 (apply_two_ne hy).symm
  have h1 : (y.1 0 : ℂ) ^ 2 + (y.1 1 : ℂ) ^ 2 + (y.1 2 : ℂ) ^ 2 = 1 := sum_sq_sphere y
  rw [planeOfSphere, inftyCoord, div_mul_div_comm, div_eq_one_iff_eq
    (mul_ne_zero (ofReal_ne_zero.2 h2) (ofReal_ne_zero.2 hy'))]
  push_cast
  linear_combination h1 - (y.1 1 : ℂ) ^ 2 * I_sq

/-! ### The family of the lines of a disk -/

/-- For `t = 0` this is the family of the lines `ℂ (z - c, max (0, δ - |z - c|))` of the disk with
centre `c` and radius `δ`. For `t = 1` it is the family of the lines `ℂ (z, 1)`. -/
def diskFun (c : ℂ) (δ t : ℝ) (y : Sphere2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if y = northPole then Matrix.single 0 0 1 else
    lineProj (planeOfSphere y - (1 - t : ℝ) * c)
      ((1 - t) * max 0 (δ - ‖planeOfSphere y - (1 - t : ℝ) * c‖) + t)

theorem diskFun_of_eq (c : ℂ) (δ t : ℝ) {y : Sphere2} (hy : y = northPole) :
    diskFun c δ t y = Matrix.single 0 0 1 := ite_eq_left hy

theorem diskFun_of_ne (c : ℂ) (δ : ℝ) {y : Sphere2} (hy : y ≠ northPole) : diskFun c δ 0 y =
    lineProj (planeOfSphere y - c) (max 0 (δ - ‖planeOfSphere y - c‖)) := by
  rw [diskFun, ite_eq_right hy]
  simp

theorem disk_ne_zero {δ t : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (b : ℂ) :
    ‖b‖ ^ 2 + ((1 - t) * max 0 (δ - ‖b‖) + t) ^ 2 ≠ 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · have h2 : 0 < (1 - t) * max 0 (δ - ‖(0 : ℂ)‖) + t := by
      rw [norm_zero, sub_zero, max_eq_right hδ.le]
      rcases h0.eq_or_lt with rfl | h0
      · simpa using hδ
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hδ.le) h0
    positivity
  · positivity

theorem diskFun_mul_self (c : ℂ) {δ t : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : Sphere2) :
    diskFun c δ t y * diskFun c δ t y = diskFun c δ t y := by
  rw [diskFun]
  split_ifs
  · rw [Matrix.single_mul_single_same, mul_one]
  · exact lineProj_mul_self (disk_ne_zero hδ h0 h1 _)

theorem inftyCoord_northPole : inftyCoord northPole = 0 := by
  have h0 : northPole.1 0 = 0 := rfl
  have h1 : northPole.1 1 = 0 := rfl
  rw [inftyCoord, h0, h1]
  simp

theorem continuousAt_inftyCoord : ContinuousAt inftyCoord northPole := by
  have h0 := (continuous_sphereEntry 0).continuousAt (x := northPole)
  have h1 := (continuous_sphereEntry 1).continuousAt (x := northPole)
  have h2 := (continuous_sphereEntry 2).continuousAt (x := northPole)
  refine ContinuousAt.div (by fun_prop) (by fun_prop) (ofReal_ne_zero.2 ?_)
  rw [northPole_apply_two]
  norm_num

/-- The family of the lines is continuous in the parameter and the point of the 2-sphere. -/
theorem continuous_diskFun (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : unitInterval × Sphere2 ↦ diskFun c δ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ ↦ ?_
  by_cases hy : y = northPole
  · subst hy
    let q (p : unitInterval × Sphere2) : ℂ := inftyCoord p.2
    let w (p : unitInterval × Sphere2) : ℂ := 1 - ((1 - p.1 : ℝ) * c) * q p
    have hq : ContinuousAt q (t, northPole) :=
      ContinuousAt.comp (g := inftyCoord) continuousAt_inftyCoord continuousAt_snd
    have hq0 : q (t, northPole) = 0 := inftyCoord_northPole
    have hw : ContinuousAt w (t, northPole) := by fun_prop
    have hw0 : w (t, northPole) = 1 := by simp only [w, hq0, mul_zero, sub_zero]
    have h1 : ContinuousAt (fun p ↦ slopeProj ((p.1 : ℝ) * (q p / w p))) (t, northPole) := by
      refine continuous_slopeProj.continuousAt.comp ?_
      refine ContinuousAt.mul (by fun_prop) (hq.div hw ?_)
      rw [hw0]
      exact one_ne_zero
    refine h1.congr ?_
    have e1 : ∀ᶠ p in 𝓝 (t, northPole), δ * ‖q p‖ < ‖w p‖ := by
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      rw [hq0, hw0, norm_zero, mul_zero, norm_one]
      exact one_pos
    have e2 : ∀ᶠ p in 𝓝 (t, northPole), (0 : ℝ) < 1 + p.2.1 2 := by
      have h2 : Continuous fun p : unitInterval × Sphere2 ↦ 1 + p.2.1 2 :=
        continuous_const.add ((continuous_sphereEntry 2).comp continuous_snd)
      refine h2.continuousAt.eventually_const_lt ?_
      change (0 : ℝ) < 1 + northPole.1 2
      rw [northPole_apply_two]
      norm_num
    filter_upwards [e1, e2] with p h2 h3
    rw [diskFun]
    split_ifs with h4
    · have h5 : q p = 0 := (congrArg inftyCoord h4).trans inftyCoord_northPole
      rw [h5, zero_div, mul_zero, slopeProj_zero]
    · have h5 : planeOfSphere p.2 * q p = 1 := planeOfSphere_mul_inftyCoord h4 h3.ne'
      have h6 : q p ≠ 0 := right_ne_zero_of_mul_eq_one h5
      have h7 : w p ≠ 0 := norm_ne_zero_iff.1 ((mul_nonneg hδ.le (norm_nonneg _)).trans_lt h2).ne'
      have h8 : planeOfSphere p.2 - (1 - p.1 : ℝ) * c = w p / q p := by
        rw [eq_div_iff h6, sub_mul, h5]
      have h9 : δ - ‖planeOfSphere p.2 - (1 - p.1 : ℝ) * c‖ ≤ 0 := by
        rw [h8, norm_div, sub_nonpos, le_div_iff₀ (norm_pos_iff.2 h6)]
        exact h2.le
      rw [max_eq_left h9, mul_zero, zero_add, h8, lineProj_eq_slopeProj (div_ne_zero h7 h6),
        div_div_eq_mul_div, mul_div_assoc]
  · have h1 : ContinuousAt (fun p : unitInterval × Sphere2 ↦ planeOfSphere p.2) (t, y) :=
      ContinuousAt.comp (g := planeOfSphere)
        (continuousOn_planeOfSphere.continuousAt (isOpen_compl_singleton.mem_nhds hy))
        continuousAt_snd
    let L (p : unitInterval × Sphere2) : ℂ × ℝ := (planeOfSphere p.2 - (1 - p.1 : ℝ) * c,
      (1 - p.1) * max 0 (δ - ‖planeOfSphere p.2 - (1 - p.1 : ℝ) * c‖) + p.1)
    have h2 : ContinuousAt L (t, y) := by
      refine ContinuousAt.prodMk (by fun_prop) ?_
      refine ContinuousAt.add (ContinuousAt.mul (by fun_prop) ?_) (by fun_prop)
      have h3 : ContinuousAt (fun p : unitInterval × Sphere2 ↦
        δ - ‖planeOfSphere p.2 - (1 - p.1 : ℝ) * c‖) (t, y) := by fun_prop
      exact continuousAt_const.sup h3
    have h3 : IsOpen {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have h4 : L (t, y) ∈ {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≠ 0} :=
      disk_ne_zero hδ t.2.1 t.2.2 _
    have h5 := (continuousOn_lineProj.continuousAt (h3.mem_nhds h4)).comp h2
    refine h5.congr ?_
    have h6 : ∀ᶠ p : unitInterval × Sphere2 in 𝓝 (t, y), p.2 ≠ northPole :=
      continuousAt_snd.eventually_ne hy
    filter_upwards [h6] with p hp
    exact (ite_eq_right hp).symm

/-- For `t = 1` the family is the family of the Hopf bundle. -/
theorem diskFun_one (c : ℂ) (δ : ℝ) (y : Sphere2) : diskFun c δ 1 y = hopfMatrix y := by
  rw [diskFun]
  split_ifs with hy
  · subst hy
    have h0 : northPole.1 0 = 0 := rfl
    have h1 : northPole.1 1 = 0 := rfl
    rw [single_zero_eq, hopfMatrix, northPole_apply_two, h0, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have h2 : 1 - y.1 2 ≠ 0 := sub_ne_zero.2 (apply_two_ne hy).symm
    have h3 : ((1 - y.1 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2
    have h1 : (y.1 0 : ℂ) ^ 2 + (y.1 1 : ℂ) ^ 2 + (y.1 2 : ℂ) ^ 2 = 1 := sum_sq_sphere y
    have h4 : ((‖planeOfSphere y‖ ^ 2 + 1 ^ 2 : ℝ) : ℂ)⁻¹ = ((1 - y.1 2 : ℝ) : ℂ) / 2 := by
      rw [one_pow, norm_planeOfSphere_sq hy, ← ofReal_inv, inv_div]
      push_cast
      ring
    rw [sub_self, ofReal_zero, zero_mul, sub_zero, zero_mul, zero_add, lineProj, h4, hopfMatrix,
      planeOfSphere]
    push_cast at h3 ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    linear_combination h1 - (y.1 1 : ℂ) ^ 2 * I_sq

/-! ### The class of the family -/

section Class

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

variable (G X) in
/-- The family of the projections on the lines of a disk, over `X × S²`. -/
def diskLine (c : ℂ) {δ : ℝ} (hδ : 0 < δ) (t : unitInterval) :
    IdemRep (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) (SphereProd G X) where
  toFun p := diskFun c δ t p.2
  continuous_toFun := (continuous_diskFun c hδ).comp (continuous_const.prodMk continuous_snd)
  mul_self p := diskFun_mul_self c hδ t.2.1 t.2.2 p.2
  equivariant _ _ := (Matrix.one_mul _).trans (Matrix.mul_one _).symm

/-- The family of the Hopf bundle. -/
def hopfIdem : IdemRep (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ) (TrivialGSpace Unit Sphere2) where
  toFun := hopfMatrix
  continuous_toFun := continuous_hopfMatrix
  mul_self := hopfMatrix_mul_self
  equivariant _ _ := (Matrix.one_mul _).trans (Matrix.mul_one _).symm

theorem toK_hopfIdem : hopfIdem.toK = (SplitK0.of hopfBundle : ComplexK Sphere2) := by
  let c : Module.Basis (Fin 2) ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) := Pi.basisFun ℂ (Fin 2)
  let b := Module.finBasis ℂ hopfBundle.ambient.V
  have hD (g : Unit) : basisRep hopfBundle.ambient b g = 1 :=
    (congrArg (homMatrix b b) (actionHom_one hopfBundle.ambient)).trans (homMatrix_id b)
  have h (y : Sphere2) : homMatrix c c (ofOp (hopfOp y)) = hopfMatrix y :=
    LinearMap.toMatrix_toLin c c (hopfMatrix y)
  refine toK_eq_of b ⟨fun y ↦ homMatrix c b (hopfPresentation.proj y),
    fun y ↦ homMatrix b c (hopfPresentation.incl y),
    continuous_homMatrix c b hopfPresentation.continuous_proj,
    continuous_homMatrix b c hopfPresentation.continuous_incl, fun g y ↦ ?_, fun g y ↦ ?_,
    fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hD, Matrix.one_mul]
    exact (Matrix.mul_one _).symm
  · rw [hD, Matrix.mul_one]
    exact Matrix.one_mul _
  · exact (homMatrix_comp c b c _ _).symm.trans
      ((congrArg (homMatrix c c) (hopfPresentation.proj_incl y)).trans (h y))
  · exact (homMatrix_comp b c b _ _).symm.trans
      (congrArg (homMatrix b b) (hopfPresentation.incl_proj y))

/-- **The class of the lines of a disk** is `1 + b`, for the Bott class `b`. -/
theorem toK_diskLine [CompactSpace X] (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (diskLine G X c hδ 0).toK = 1 + bottClass G X := by
  have h1 := toK_eq_of_homotopy (diskLine G X c hδ)
    ((continuous_diskFun c hδ).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      0 1
  have h2 : bottClass G X = (diskLine G X c hδ 1).toK - 1 := by
    rw [bottClass, bottK, map_sub, map_one, ← toK_hopfIdem, sphereK, resK_toK]
    refine congrArg (· - 1) (toK_congr (fun _ ↦ rfl) fun p ↦ ?_)
    exact (diskFun_one c δ p.2).symm
  rw [h1, h2, add_sub_cancel]

/-- The matrix `(0, 1; -1, 0)`. -/
def turn : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem turn_transpose : turnᵀ = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem turn_transpose_mul_turn : turnᵀ * turn = 1 := by
  rw [turn_transpose, turn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable (G X) in
/-- The family of the lines `ℂ (z̄ - c̄, max (0, δ - |z - c|))` of a disk. -/
def diskConjLine (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    IdemRep (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) (SphereProd G X) :=
  (diskLine G X c hδ 0).compl.incl turn turn_transpose_mul_turn
    (fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm)
    fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm

/-- **The class of the conjugate lines** is `1 - b`. -/
theorem toK_diskConjLine [CompactSpace X] (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (diskConjLine G X c hδ).toK = 1 - bottClass G X := by
  have h4 := toK_one_eq_add (diskLine G X c hδ 0)
  rw [diskConjLine, toK_incl, ← sub_eq_of_eq_add' h4, toK_diskLine, toK_one_two]
  abel

theorem turn_mul_lineProj {b : ℂ} {a : ℝ} (h : ‖b‖ ^ 2 + a ^ 2 ≠ 0) :
    turn * (1 - lineProj b a) * turnᵀ = lineProj (conj b) a := by
  have h1 : turn * turnᵀ = 1 := mul_eq_one_comm.1 turn_transpose_mul_turn
  rw [← lineProj_conj h, ← turn_transpose, ← turn]
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem turn_mul_single : turn * (1 - Matrix.single 0 0 1) * turnᵀ = Matrix.single 0 0 1 := by
  have h : 1 - Matrix.single 0 0 1 = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [single_zero_eq, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, turn_transpose, turn, single_zero_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Class

end TopComb
