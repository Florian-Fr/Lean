module

public import TopComb.Gaussian.Marginal
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The uniform measure on the unit sphere and the standard Gaussian

Let `W` be a finite-dimensional real inner product space with unit sphere `S(W)`. The surface
measure on `S(W)` is `(volume : Measure W).toSphere`.

* `TopComb.MassAssignments.integral_sphere_eq_smul_integral_stdGaussian`: the integral of a
  function over `S(W)` is the total surface measure times the expectation of its value at
  `x / ‖x‖`, where `x` is a standard Gaussian vector of `W`;
* `TopComb.MassAssignments.map_stdGaussian_of_idem`: an orthogonal projection of `V`
  onto a subspace `W` sends the standard Gaussian of `V` to that of `W`;
* `TopComb.MassAssignments.integral_sphere_comp_isometry`: the surface measure is invariant under
  linear isometries;
* `TopComb.MassAssignments.toSphere_setOf_inner_eq_zero`: great spheres are null sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Module
open scoped ENNReal RealInnerProductSpace

namespace TopComb.MassAssignments

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- **The Gaussian measure of a cone.** If `A` is a measurable subset of the unit sphere, then
`x / ‖x‖ ∈ A` holds with probability proportional to the surface measure of `A`. -/
theorem exists_stdGaussian_cone_eq (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] : ∃ c : ℝ≥0∞,
    ((stdGaussian W).comap (Subtype.val : ({0}ᶜ : Set W) → W)).map
      (fun x => (homeomorphUnitSphereProd W x).1) = c • (volume : Measure W).toSphere := by
  obtain ⟨ρ, hρ, hdens⟩ : ∃ ρ : ℝ → ℝ≥0∞, Measurable ρ ∧
      stdGaussian W = volume.withDensity fun x => ρ ‖x‖ :=
    ⟨fun r => ENNReal.ofReal ((2 * Real.pi) ^ (-(finrank ℝ W : ℝ) / 2) * Real.exp (-r ^ 2 / 2)),
      by fun_prop, TauCeti.Probability.stdGaussian_eq_withDensity_norm W⟩
  have hm0 : MeasurableSet ({0}ᶜ : Set W) := (measurableSet_singleton 0).compl
  have hf : Measurable fun x : ({0}ᶜ : Set W) => (homeomorphUnitSphereProd W x).1 :=
    measurable_fst.comp (homeomorphUnitSphereProd W).measurable
  refine ⟨∫⁻ r, ρ r ∂(Measure.volumeIoiPow (finrank ℝ W - 1)), Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hf hA, comap_subtype_coe_apply hm0, hdens,
    withDensity_apply _ (hm0.subtype_image (hf hA)), _root_.smul_apply, smul_eq_mul,
    ← lintegral_indicator (hm0.subtype_image (hf hA)),
    ← setLIntegral_eq_of_support_subset (s := ({0}ᶜ : Set W))
      (support_indicator_subset.trans (by rintro _ ⟨x, -, rfl⟩; exact x.2)),
    ← lintegral_subtype_comap hm0]
  have hpt : ∀ x : ({0}ᶜ : Set W),
      (Subtype.val '' ((fun x : ({0}ᶜ : Set W) => (homeomorphUnitSphereProd W x).1) ⁻¹' A)
        : Set W).indicator (fun x => ρ ‖x‖) x =
      (fun p : sphere (0 : W) 1 × Ioi (0 : ℝ) => A.indicator 1 p.1 * ρ p.2)
        (homeomorphUnitSphereProd W x) := by
    intro x
    by_cases h : (homeomorphUnitSphereProd W x).1 ∈ A
    · rw [indicator_of_mem (s := Subtype.val '' _) ⟨x, h, rfl⟩]
      simp [indicator_of_mem h]
    · rw [indicator_of_notMem (by rintro ⟨y, hy, hyx⟩; exact h (Subtype.ext hyx ▸ hy))]
      simp [indicator_of_notMem h]
  simp_rw [hpt]
  have key := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure W)
    ).lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun p : sphere (0 : W) 1 × Ioi (0 : ℝ) => A.indicator 1 p.1 * ρ p.2)
  rw [key, lintegral_prod_mul (f := A.indicator 1) (g := fun r : Ioi (0 : ℝ) => ρ r)
    ((measurable_one.indicator hA).aemeasurable) (hρ.comp measurable_subtype_coe).aemeasurable,
    lintegral_indicator_one hA, mul_comm]

open scoped Classical in
/-- The function on `W` that is equal to `f (x / ‖x‖)` for `x ≠ 0` and to `0` for `x = 0`. -/
def coneExtend (f : sphere (0 : W) 1 → ℝ) (x : W) : ℝ :=
  if h : x = 0 then 0 else f ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem coneExtend_of_ne_zero (f : sphere (0 : W) 1 → ℝ) {x : W} (h : x ≠ 0) :
    coneExtend f x = f (homeomorphUnitSphereProd W ⟨x, h⟩).1 := by
  rw [coneExtend, dite_eq_right h]
  exact congrArg f (Subtype.ext (by simp))

open scoped Classical in
theorem measurable_coneExtend {f : sphere (0 : W) 1 → ℝ} (hf : Measurable f) :
    Measurable (coneExtend f) := by
  have h : Measurable fun x : {x : W // x ∉ ({0} : Set W)} =>
      f (homeomorphUnitSphereProd W ⟨x, x.2⟩).1 :=
    hf.comp (measurable_fst.comp (homeomorphUnitSphereProd W).measurable)
  convert Measurable.dite (s := {(0 : W)}) (f := fun _ => (0 : ℝ)) measurable_const h
    (measurableSet_singleton (0 : W)) using 1
  funext x
  by_cases hx : x = 0
  · rw [dite_eq_left (mem_singleton_iff.2 hx)]
    exact dite_eq_left hx
  · rw [dite_eq_right (show x ∉ ({0} : Set W) from hx)]
    exact coneExtend_of_ne_zero f hx

/-- The origin is a null set of the standard Gaussian of a space of positive dimension. -/
theorem stdGaussian_singleton_zero [Nontrivial W] : stdGaussian W {0} = 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  refine measure_mono_null (fun x hx => ?_) (Gaussian.stdGaussian_setOf_inner_eq hu 0)
  rw [mem_singleton_iff.1 hx]
  exact inner_zero_right u

/-- **Integrals over the sphere as Gaussian expectations.** The integral of `f` over the unit sphere
of `W` is the surface area times the expectation of `f (x / ‖x‖)` for a standard Gaussian vector `x`
of `W`. -/
theorem integral_sphere_eq_smul_integral_stdGaussian {f : sphere (0 : W) 1 → ℝ}
    (hf : Measurable f) : ∫ z, f z ∂(volume : Measure W).toSphere =
      (volume : Measure W).toSphere.real univ * ∫ x, coneExtend f x ∂stdGaussian W := by
  rcases subsingleton_or_nontrivial W with h | h
  · rw [(Measure.toSphere_eq_zero_iff _).2 h]
    simp
  have hm0 : MeasurableSet ({0}ᶜ : Set W) := (measurableSet_singleton 0).compl
  have hq : Measurable fun x : ({0}ᶜ : Set W) => (homeomorphUnitSphereProd W x).1 :=
    measurable_fst.comp (homeomorphUnitSphereProd W).measurable
  obtain ⟨c, hc⟩ := exists_stdGaussian_cone_eq W
  -- The constant is determined by the total mass.
  have hone : c * (volume : Measure W).toSphere univ = 1 := by
    have h1 := congrArg (fun ν => ν univ) hc
    simp only [Measure.map_apply hq MeasurableSet.univ, preimage_univ,
      _root_.smul_apply, smul_eq_mul] at h1
    rw [← h1, comap_subtype_coe_apply hm0, image_univ, Subtype.range_coe,
      prob_compl_eq_one_iff (measurableSet_singleton _), stdGaussian_singleton_zero]
  have hint : ∫ x, coneExtend f x ∂stdGaussian W =
      c.toReal * ∫ z, f z ∂(volume : Measure W).toSphere := by
    rw [← smul_eq_mul, ← integral_smul_measure, ← hc,
      integral_map hq.aemeasurable hf.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := {0}ᶜ),
      ← integral_subtype_comap hm0]
    · exact integral_congr_ae (.of_forall fun x => coneExtend_of_ne_zero f x.2)
    · exact .of_forall fun x hx => by
        exact dite_eq_left (not_not.1 hx)
  rw [hint, ← mul_assoc, measureReal_def, ← ENNReal.toReal_mul, mul_comm _ c, hone,
    ENNReal.toReal_one, one_mul]

/-- **Projections of the standard Gaussian.** If `P : V → V` is an orthogonal projection onto the
subspace `W`, then `P` sends the standard Gaussian of `V` to the standard Gaussian of `W`. -/
theorem map_stdGaussian_of_idem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (P : V →L[ℝ] V) (U : Submodule ℝ V)
    (hP : ∀ x, P x ∈ U) (hU : ∀ x ∈ U, P x = x) (hsymm : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) :
    (stdGaussian V).map (P.codRestrict U hP) = stdGaussian U :=
  Gaussian.stdGaussian_map_of_inner_eq _ (fun t => (t : V)) (fun x t => by
    change ⟪P x, (t : V)⟫ = _
    rw [hsymm, hU _ t.2]) fun _ => rfl

/-- Great spheres are null sets of the surface measure. -/
theorem toSphere_setOf_inner_eq_zero {u : W} (hu : u ≠ 0) :
    (volume : Measure W).toSphere {z | ⟪(z : W), u⟫ = 0} = 0 := by
  have hm : MeasurableSet {z : sphere (0 : W) 1 | ⟪(z : W), u⟫ = 0} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hm]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := ((ℝ ∙ u)ᗮ : Submodule ℝ W)) ?_
    (Measure.addHaar_submodule _ _ fun h => ?_))
  · rintro _ ⟨t, -, _, ⟨z, hz, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    change ⟪t • (z : W), u⟫ = 0
    rw [real_inner_smul_left, show ⟪(z : W), u⟫ = 0 from hz, mul_zero]
  · have h1 : u ∈ (ℝ ∙ u)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero] at h1
    exact hu h1

/-- The map of the unit spheres given by a linear isometry. -/
def sphereMap {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : W ≃ₗᵢ[ℝ] W') :
    sphere (0 : W) 1 → sphere (0 : W') 1 := fun z =>
  ⟨e z, by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact mem_sphere_zero_iff_norm.1 z.2⟩

/-- **Invariance of the surface measure** under linear isometries. -/
theorem measurePreserving_sphereMap {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] [MeasurableSpace W'] [BorelSpace W'] (e : W ≃ₗᵢ[ℝ] W') :
    MeasurePreserving (sphereMap e) (volume : Measure W).toSphere
      (volume : Measure W').toSphere := by
  have hm : Measurable (sphereMap e) :=
    ((e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, Measure.toSphere_apply' _ (hm hA), Measure.toSphere_apply' _ hA,
    e.toLinearEquiv.finrank_eq]
  congr 1
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv := e.measurePreserving
  rw [← he.measure_preimage_equiv]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨t, ht, _, ⟨_, hz, rfl⟩, (e.map_smul t z).symm⟩
  · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, h⟩
    refine ⟨t, ht, e.symm z, ⟨⟨e.symm z, by
      rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
      exact mem_sphere_zero_iff_norm.1 z.2⟩, ?_, rfl⟩, ?_⟩
    · have h1 : sphereMap e ⟨e.symm z, by
          rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
          exact mem_sphere_zero_iff_norm.1 z.2⟩ = z := Subtype.ext (e.apply_symm_apply (z : W'))
      rw [mem_preimage, h1]
      exact hz
    · refine e.injective (Eq.trans ?_ h)
      change e (t • e.symm z) = t • (z : W')
      rw [e.map_smul, e.apply_symm_apply]

/-- The integral over the sphere is invariant under linear isometries. -/
theorem integral_sphere_comp_isometry {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] [MeasurableSpace W'] [BorelSpace W'] (e : W ≃ₗᵢ[ℝ] W')
    {f : sphere (0 : W') 1 → ℝ} (hf : Measurable f) :
    ∫ z, f (sphereMap e z) ∂(volume : Measure W).toSphere =
      ∫ z, f z ∂(volume : Measure W').toSphere := by
  rw [← (measurePreserving_sphereMap e).map_eq, integral_map
    (measurePreserving_sphereMap e).measurable.aemeasurable hf.aestronglyMeasurable]

end TopComb.MassAssignments
