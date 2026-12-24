module

public import TopComb.TransformationGroups.ConeModels
public import TopComb.Manifold.TopologicalSurface.SphereDisk

@[expose] public section

/-!
# Open cones on the sphere and on the disk

The open cone on a `2`-sphere is `ℝ³` and the open cone on a closed disk is a closed half-space.
These are the models of orbit spaces near an orbit whose stratum has codimension three
(Section IV.4 of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press,
1972).

* `OpenCone.sphereHomeomorph`: `[x, r] ↦ r x`, from the cone on `S²` to `ℝ³`.
* `OpenCone.diskHomeomorph`: `[z, r] ↦ (r √(1 - |z|²), r z)`, from the cone on the disk to the
  half-space.
* `isManifoldWithBoundaryOfDim_openCone_of_homeomorph_sphere`,
  `isManifoldWithBoundaryOfDim_openCone_of_homeomorph_disk`.
-/

noncomputable section

open Set Topology Function
open scoped NNReal

namespace TopComb

open Surface

/-- The map `C°(S²) → ℝ³`, `[x, r] ↦ r x`. -/
def OpenCone.sphereToSpace : OpenCone (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    EuclideanSpace ℝ (Fin 3) :=
  OpenCone.lift (fun x r => (r : ℝ) • (x : EuclideanSpace ℝ (Fin 3))) fun _ _ => by simp

theorem OpenCone.isHomeomorph_sphereToSpace : IsHomeomorph OpenCone.sphereToSpace := by
  have hn : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ≥0),
      ‖(r : ℝ) • (x : EuclideanSpace ℝ (Fin 3))‖ = r := fun x r => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_eq_abs, NNReal.abs_eq]
  refine OpenCone.isHomeomorph_of_radius (OpenCone.continuous_lift _ (by fun_prop)) ⟨?_, ?_⟩
    continuous_norm fun x => ?_
  · intro x y hxy
    induction x using OpenCone.ind with | h t r => ?_
    induction y using OpenCone.ind with | h u s => ?_
    change (r : ℝ) • (t : EuclideanSpace ℝ (Fin 3)) = (s : ℝ) • (u : EuclideanSpace ℝ (Fin 3))
      at hxy
    have hrs : r = s := NNReal.coe_injective (by rw [← hn t r, hxy, hn])
    subst hrs
    rcases eq_or_ne r 0 with rfl | hr
    · exact OpenCone.mk_zero_eq _ _
    rw [Subtype.ext (smul_right_injective _ (NNReal.coe_ne_zero.2 hr) hxy)]
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨OpenCone.mk ⟨EuclideanSpace.single 0 1, by simp⟩ 0, zero_smul _ _⟩
    · have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have h1 : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      exact ⟨OpenCone.mk ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 h1⟩ ‖y‖₊,
        smul_inv_smul₀ h0 y⟩
  · induction x using OpenCone.ind with | h t r => ?_
    exact hn t r

/-- **The open cone on a sphere is `ℝ³`.** -/
def OpenCone.sphereHomeomorph :
    OpenCone (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  OpenCone.isHomeomorph_sphereToSpace.homeomorph

/-- **The open cone on a `2`-sphere is a manifold** of dimension `3`. -/
theorem isManifoldWithBoundaryOfDim_openCone_of_homeomorph_sphere {B : Type*}
    [TopologicalSpace B] (e : B ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsManifoldWithBoundaryOfDim (OpenCone B) 2 :=
  (isManifoldWithBoundaryOfDim_congr ((OpenCone.congr e).trans OpenCone.sphereHomeomorph)).2
    isManifoldWithBoundaryOfDim_euclideanSpace

/-- The point `(r √(1 - |z|²), r z)` of the closed half-space. -/
def diskConePoint (z : Disk) (r : ℝ≥0) : EuclideanHalfSpace 3 :=
  ⟨WithLp.toLp 2 ![r * √(1 - ‖(z : ℂ)‖ ^ 2), r * (z : ℂ).re, r * (z : ℂ).im],
    mul_nonneg r.2 (Real.sqrt_nonneg _)⟩

theorem norm_diskConePoint (z : Disk) (r : ℝ≥0) : ‖(diskConePoint z r).1‖ = r := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  have h2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine (sq_eq_sq₀ (norm_nonneg _) (NNReal.coe_nonneg r)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change (r * √(1 - ‖(z : ℂ)‖ ^ 2)) ^ 2 + (r * (z : ℂ).re) ^ 2 + (r * (z : ℂ).im) ^ 2 =
    (r : ℝ) ^ 2
  rw [mul_pow, Real.sq_sqrt h1, h2]
  ring

/-- The map from the open cone on the disk to the closed half-space,
`[z, r] ↦ (r √(1 - |z|²), r z)`. -/
def OpenCone.diskToHalfSpace : OpenCone Disk → EuclideanHalfSpace 3 :=
  OpenCone.lift diskConePoint fun z z' => by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [diskConePoint]

theorem OpenCone.isHomeomorph_diskToHalfSpace : IsHomeomorph OpenCone.diskToHalfSpace := by
  have hc : Continuous fun p : Disk × ℝ≥0 => diskConePoint p.1 p.2 := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · change Continuous fun p : Disk × ℝ≥0 => (p.2 : ℝ) * √(1 - ‖(p.1 : ℂ)‖ ^ 2)
      fun_prop
    · change Continuous fun p : Disk × ℝ≥0 => (p.2 : ℝ) * (p.1 : ℂ).re
      fun_prop
    · change Continuous fun p : Disk × ℝ≥0 => (p.2 : ℝ) * (p.1 : ℂ).im
      fun_prop
  refine OpenCone.isHomeomorph_of_radius (OpenCone.continuous_lift _ hc) ⟨?_, ?_⟩
    (continuous_norm.comp continuous_subtype_val) fun x => ?_
  · intro x y hxy
    induction x using OpenCone.ind with | h t r => ?_
    induction y using OpenCone.ind with | h u s => ?_
    change diskConePoint t r = diskConePoint u s at hxy
    have hrs : r = s := NNReal.coe_injective
      (by rw [← norm_diskConePoint t r, hxy, norm_diskConePoint])
    subst hrs
    rcases eq_or_ne r 0 with rfl | hr
    · exact OpenCone.mk_zero_eq _ _
    have h1 : (r : ℝ) * (t : ℂ).re = r * (u : ℂ).re :=
      congrArg (fun y : EuclideanHalfSpace 3 => y.1 1) hxy
    have h2 : (r : ℝ) * (t : ℂ).im = r * (u : ℂ).im :=
      congrArg (fun y : EuclideanHalfSpace 3 => y.1 2) hxy
    rw [Subtype.ext (Complex.ext (mul_left_cancel₀ (NNReal.coe_ne_zero.2 hr) h1)
      (mul_left_cancel₀ (NNReal.coe_ne_zero.2 hr) h2))]
  · intro y
    have hn : ‖y.1‖ ^ 2 = y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne y.1 0 with hy | hy
    · refine ⟨OpenCone.mk ⟨0, by simp⟩ 0, Subtype.ext ?_⟩
      rw [hy]
      exact norm_eq_zero.1 (norm_diskConePoint _ _)
    · have h0 : 0 < ‖y.1‖ := norm_pos_iff.2 hy
      set c : ℂ := ⟨y.1 1 / ‖y.1‖, y.1 2 / ‖y.1‖⟩
      have hc2 : ‖c‖ ^ 2 = (y.1 1 ^ 2 + y.1 2 ^ 2) / ‖y.1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change y.1 1 / ‖y.1‖ * (y.1 1 / ‖y.1‖) + y.1 2 / ‖y.1‖ * (y.1 2 / ‖y.1‖) = _
        field_simp
      have h3 : 1 - ‖c‖ ^ 2 = (y.1 0 / ‖y.1‖) ^ 2 := by
        rw [hc2, div_pow]
        field_simp
        linarith
      have hc1 : ‖c‖ ≤ 1 := by
        have := sq_nonneg (y.1 0 / ‖y.1‖)
        nlinarith [norm_nonneg c]
      refine ⟨OpenCone.mk ⟨c, mem_closedBall_zero_iff.2 hc1⟩ ‖y.1‖₊, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · change ‖y.1‖ * √(1 - ‖c‖ ^ 2) = y.1 0
        rw [h3, Real.sqrt_sq (div_nonneg y.2 h0.le), mul_div_cancel₀ _ h0.ne']
      · exact mul_div_cancel₀ _ h0.ne'
      · exact mul_div_cancel₀ _ h0.ne'
  · induction x using OpenCone.ind with | h t r => ?_
    exact norm_diskConePoint t r

/-- **The open cone on a closed disk is a closed half-space.** -/
def OpenCone.diskHomeomorph : OpenCone Disk ≃ₜ EuclideanHalfSpace 3 :=
  OpenCone.isHomeomorph_diskToHalfSpace.homeomorph

/-- **The open cone on a closed disk is a manifold with boundary** of dimension `3`. -/
theorem isManifoldWithBoundaryOfDim_openCone_of_homeomorph_disk {B : Type*}
    [TopologicalSpace B] (e : B ≃ₜ Disk) : IsManifoldWithBoundaryOfDim (OpenCone B) 2 :=
  (isManifoldWithBoundaryOfDim_congr ((OpenCone.congr e).trans OpenCone.diskHomeomorph)).2
    isManifoldWithBoundaryOfDim_euclideanHalfSpace

end TopComb
