module

public import SymRestr.Products
public import SymRestr.Lib.BodyEncoding
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Moments of functions on the sphere

The image of the volume of the unit ball under `x ↦ x/|x|` is a finite measure on the unit sphere of
`ℝᵏ` that is invariant under all linear isometries.

* `SymRestr.sphereMeasure`: this measure (not normalized), with
  `SymRestr.map_sphereMap_sphereMeasure` for the invariance and `SymRestr.integral_sphereMeasure`;
* `SymRestr.moment a ψ`: the form `y ↦ ∫ ⟨y, v⟩ᵃ ψ(v) dv` of degree `a`, for a continuous function
  `ψ` on the sphere;
* `SymRestr.moment_comp`: moments commute with linear isometries;
* `SymRestr.continuous_moment`: moments depend continuously on `ψ`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory RealInnerProductSpace

namespace SymRestr

variable {j : ℕ}

/-- The sphere of `ℝ^{j+1}`. -/
abbrev USphere (k : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin k)) 1

/-- The first coordinate vector, as a point of the sphere. -/
def spherePole (j : ℕ) : USphere (j + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem inner_basePoint (x : EuclideanSpace ℝ (Fin (j + 1))) :
    ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), x⟫ = x 0 := by
  simp [spherePole, EuclideanSpace.inner_single_left]

open Classical in
/-- The direction `x / |x|` of a vector `x ≠ 0`. -/
def direction (x : EuclideanSpace ℝ (Fin (j + 1))) : USphere (j + 1) :=
  ⟨if x = 0 then spherePole j else ‖x‖⁻¹ • x, by
    split_ifs with h
    · exact (spherePole j).2
    · exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩

theorem coe_direction {x : EuclideanSpace ℝ (Fin (j + 1))} (hx : x ≠ 0) :
    (direction x : EuclideanSpace ℝ (Fin (j + 1))) = ‖x‖⁻¹ • x := ite_eq_right hx

theorem measurable_direction : Measurable (direction (j := j)) := by
  classical
  refine Measurable.subtype_mk (Measurable.ite (measurableSet_singleton 0) measurable_const ?_)
  exact measurable_norm.inv.smul measurable_id

/-- The image of the volume on the unit ball under `x ↦ x / |x|`: a finite measure on the unit
sphere that is invariant under linear isometries. -/
def sphereMeasure (j : ℕ) : Measure (USphere (j + 1)) :=
  (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)).map direction

instance : IsFiniteMeasure (sphereMeasure j) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (j + 1))) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  unfold sphereMeasure
  infer_instance

theorem integral_sphereMeasure {f : USphere (j + 1) → ℝ} (hf : Continuous f) :
    ∫ v, f v ∂sphereMeasure j =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (j + 1))) 1, f (direction x) :=
  integral_map measurable_direction.aemeasurable hf.aestronglyMeasurable

theorem integrable_sphere {f : USphere (j + 1) → ℝ} (hf : Continuous f) :
    Integrable f (sphereMeasure j) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integrableOn_ball {f : USphere (j + 1) → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f (direction x)) (ball (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) :=
  (integrable_map_measure hf.aestronglyMeasurable measurable_direction.aemeasurable).1
    (integrable_sphere hf)

theorem ae_ne_zero : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (j + 1)))), x ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton 0)

/-- The measure on the sphere is invariant under linear isometries. -/
theorem map_sphereMap_sphereMeasure
    (g : EuclideanSpace ℝ (Fin (j + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (j + 1))) :
    (sphereMeasure j).map (sphereMap g) = sphereMeasure j := by
  have h1 : MeasurePreserving g (volume.restrict (ball 0 1)) (volume.restrict (ball 0 1)) := by
    have h := g.measurePreserving.restrict_preimage (s := ball 0 1) measurableSet_ball
    rwa [g.preimage_ball, map_zero] at h
  rw [sphereMeasure, Measure.map_map (sphereMap g).continuous.measurable measurable_direction]
  conv_rhs => rw [← h1.map_eq]
  rw [Measure.map_map measurable_direction h1.measurable]
  refine Measure.map_congr (ae_restrict_of_ae ?_)
  filter_upwards [ae_ne_zero] with x hx
  refine Subtype.ext ?_
  have hx' : g x ≠ 0 := fun h => hx (g.injective (h.trans (map_zero g).symm))
  rw [Function.comp_apply, Function.comp_apply, coe_sphereMap, coe_direction hx, coe_direction hx',
    g.norm_map, map_smul]

theorem integral_comp_sphereMap {f : USphere (j + 1) → ℝ} (hf : Continuous f)
    (g : EuclideanSpace ℝ (Fin (j + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (j + 1))) :
    ∫ v, f (sphereMap g v) ∂sphereMeasure j = ∫ v, f v ∂sphereMeasure j := by
  conv_rhs => rw [← map_sphereMap_sphereMeasure g]
  exact (integral_map (sphereMap g).continuous.measurable.aemeasurable
    hf.aestronglyMeasurable).symm

/-- The linear isometries act transitively on the sphere. -/
theorem exists_sphereMap_eq (u v : USphere (j + 1)) :
    ∃ g : EuclideanSpace ℝ (Fin (j + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (j + 1)),
      sphereMap g u = v :=
  ⟨Submodule.reflection _, Subtype.ext (Submodule.reflection_sub
    ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm))⟩

/-! ### Moments -/

theorem continuous_moment_integrand {a : ℕ} (ψ : C(USphere (j + 1), ℝ)) :
    Continuous (Function.uncurry fun (w : Fin a → EuclideanSpace ℝ (Fin (j + 1)))
      (v : USphere (j + 1)) => (∏ i, ⟪w i, v⟫) * ψ v) := by
  refine (continuous_finsetProd _ fun i _ => ?_).mul (ψ.continuous.comp continuous_snd)
  exact ((continuous_apply i).comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)

/-- The multilinear form `(w₁, …, w_a) ↦ ∫ ⟨w₁, v⟩ ⋯ ⟨w_a, v⟩ ψ(v) dv`. -/
def momentMultilinear (a : ℕ) (ψ : C(USphere (j + 1), ℝ)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin a => EuclideanSpace ℝ (Fin (j + 1))) ℝ where
  toFun w := ∫ v, (∏ i, ⟪w i, v⟫) * ψ v ∂sphereMeasure j
  map_update_add' {h} w i x y := by
    have hi (w : Fin a → EuclideanSpace ℝ (Fin (j + 1))) :=
      integrable_sphere ((continuous_moment_integrand ψ).comp (.prodMk_right w))
    refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_))
      (integral_add (hi (Function.update w i x)) (hi (Function.update w i y)))
    have h1 := ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin a) ℝ).compContinuousLinearMap
      fun _ => (innerSL ℝ).flip (v : EuclideanSpace ℝ (Fin (j + 1)))).map_update_add w i x y
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply] at h1
    exact (congrArg (· * ψ v) h1).trans (add_mul _ _ _)
  map_update_smul' {h} w i c x := by
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have h1 := ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin a) ℝ).compContinuousLinearMap
      fun _ => (innerSL ℝ).flip (v : EuclideanSpace ℝ (Fin (j + 1)))).map_update_smul w i c x
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply, smul_eq_mul] at h1
    exact (congrArg (· * ψ v) h1).trans (mul_assoc _ _ _)
  cont := by
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure j)
      (continuous_moment_integrand (a := a) ψ) (isCompact_univ (X := USphere (j + 1)))
    simpa only [Measure.restrict_univ] using h

/-- The form `y ↦ ∫ ⟨y, v⟩ᵃ ψ(v) dv` of degree `a`. -/
def moment (a : ℕ) (ψ : C(USphere (j + 1), ℝ)) : Form (EuclideanSpace ℝ (Fin (j + 1))) a :=
  ⟨diagonal _ a (momentMultilinear a ψ), ⟨_, rfl⟩⟩

theorem moment_apply (a : ℕ) (ψ : C(USphere (j + 1), ℝ)) (y : EuclideanSpace ℝ (Fin (j + 1))) :
    moment a ψ y = ∫ v, ⟪y, v⟫ ^ a * ψ v ∂sphereMeasure j := by
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp

theorem continuous_moment_apply (a : ℕ) (ψ : C(USphere (j + 1), ℝ))
    (y : EuclideanSpace ℝ (Fin (j + 1))) :
    Continuous fun v : USphere (j + 1) => ⟪y, v⟫ ^ a * ψ v :=
  ((continuous_const.inner continuous_subtype_val).pow a).mul ψ.continuous

theorem moment_add (a : ℕ) (ψ φ : C(USphere (j + 1), ℝ)) :
    moment a (ψ + φ) = moment a ψ + moment a φ := Form.ext fun y => by
  rw [Form.add_apply, moment_apply, moment_apply, moment_apply, ← integral_add
    (integrable_sphere (continuous_moment_apply a ψ y))
    (integrable_sphere (continuous_moment_apply a φ y))]
  simp only [ContinuousMap.add_apply, mul_add]

theorem moment_smul (a : ℕ) (c : ℝ) (ψ : C(USphere (j + 1), ℝ)) :
    moment a (c • ψ) = c • moment a ψ := Form.ext fun y => by
  rw [Form.smul_apply, moment_apply, moment_apply, ← integral_const_mul]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm]

/-- Moments commute with linear isometries: the moment of `ψ ∘ g` is the moment of `ψ` composed
with `g`. -/
theorem moment_comp (a : ℕ) (ψ : C(USphere (j + 1), ℝ))
    (g : EuclideanSpace ℝ (Fin (j + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (j + 1)))
    (y : EuclideanSpace ℝ (Fin (j + 1))) :
    moment a (ψ.comp (sphereMap g)) y = moment a ψ (g y) := by
  rw [moment_apply, moment_apply, ← integral_comp_sphereMap (continuous_moment_apply a ψ (g y)) g]
  simp only [ContinuousMap.comp_apply, coe_sphereMap, g.inner_map_map]

/-- The moments depend continuously on the function. -/
theorem continuous_moment (a : ℕ) (y : EuclideanSpace ℝ (Fin (j + 1))) :
    Continuous fun ψ : C(USphere (j + 1), ℝ) => moment a ψ y := by
  let T : C(USphere (j + 1), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => moment a ψ y
      map_add' := fun ψ φ => by rw [moment_add, Form.add_apply]
      map_smul' := fun c ψ => by rw [moment_smul, Form.smul_apply]; rfl }
  refine (T.mkContinuous (‖y‖ ^ a * (sphereMeasure j).real univ) fun ψ => ?_).continuous
  change ‖moment a ψ y‖ ≤ _
  rw [moment_apply]
  refine (norm_integral_le_of_norm_le_const (C := ‖y‖ ^ a * ‖ψ‖) (.of_forall fun v => ?_)).trans
    (le_of_eq (by ring))
  rw [norm_mul, norm_pow]
  gcongr
  · refine (norm_inner_le_norm (𝕜 := ℝ) y (v : EuclideanSpace ℝ (Fin (j + 1)))).trans ?_
    rw [norm_eq_of_mem_sphere, mul_one]
  · exact ψ.norm_coe_le_norm v

end SymRestr
