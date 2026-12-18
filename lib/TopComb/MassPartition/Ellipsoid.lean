module

public import TopComb.MassPartition.TestMap
public import TopComb.MassPartition.GaussCriterion
public import TopComb.MassPartition.Density
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Equipartitions of uniform measures on ellipsoids

The uniform probability measure on the ellipsoid `c + Σ^{1/2} B^d`, `Σ` positive definite, has the
same two-hyperplane equipartitions as the Gaussian `N(c, Σ)`
(`isEquipartition_uniformEllipsoid_iff_gaussian`): both hyperplanes must contain `c`, and their
normals must satisfy `uᵀ Σ v = 0` (`isEquipartition_uniformEllipsoid_iff`). This is the variant with
compactly supported measures at the end of Section 4 of arXiv:2609.26723.

Both measures are images of a rotation-invariant measure (the uniform measure on the unit ball
`B^d`, the standard Gaussian) under `x ↦ c + Σ^{1/2} x`. For the ball:
* every bisecting hyperplane passes through the origin (`uniformBall_halfspace_eq_half_iff`): the
  open half-spaces `⟪u, x⟫ > a` lose mass strictly as `a` increases through `0`, and the half-space
  `⟪u, x⟫ > 0` has mass `1/2`;
* on cones the two measures agree (`uniformBall_cone_eq_stdGaussian`): in polar coordinates
  (`Measure.measurePreserving_homeomorphUnitSphereProd`) a measure with a radial density gives a
  cone the mass of its trace on the unit sphere times a constant (`lintegral_cone_radial`), and the
  constant is fixed by the total mass. The four regions of two hyperplanes through the origin are
  cones.

The uniform measure on the ellipsoid has center `c` (`integral_id_uniformEllipsoid`) and covariance
matrix `Σ/(d+2)` (`covarianceBilin_uniformEllipsoid`), as stated at the end of Section 4. For the
ball, the center is `0` by the symmetry `x ↦ -x`; the covariance form is invariant under the
reflections that exchange two unit vectors, hence a multiple of the inner product, and the multiple
is fixed by the trace `∫ ‖x‖² = d/(d+2)`, a radial integral (`integral_norm_sq_uniformBall`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace TopComb.MassPartition

variable {d : ℕ}

/-! ### Cones and radial densities -/

/-- A set closed under multiplication by positive scalars. -/
def IsPosCone (K : Set (E d)) : Prop := ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K

/-- **Integrals of radial functions over cones.** In polar coordinates, the integral of
`f(‖x‖)` over a cone `K ∌ 0` is the sphere measure of the trace of `K` times a radial integral. -/
theorem lintegral_cone_radial {K : Set (E d)} (hK : MeasurableSet K) (hc : IsPosCone K)
    (h0 : (0 : E d) ∉ K) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in K, f ‖x‖ = (volume : Measure (E d)).toSphere (Subtype.val ⁻¹' K) *
      ∫⁻ r, f r ∂(Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1)) := by
  have hK' : MeasurableSet (Subtype.val ⁻¹' K : Set (sphere (0 : E d) 1)) :=
    measurable_subtype_coe hK
  rw [← lintegral_indicator hK, ← setLIntegral_eq_of_support_subset (s := {(0 : E d)}ᶜ)
    ((support_indicator_subset).trans fun x hx h => h0 (by
      rw [mem_singleton_iff] at h; rwa [h] at hx)),
    ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  have hpt : ∀ x : ({0}ᶜ : Set (E d)), K.indicator (fun x => f ‖x‖) x =
      (fun p : sphere (0 : E d) 1 × Ioi (0 : ℝ) =>
        (Subtype.val ⁻¹' K).indicator 1 p.1 * f p.2) (homeomorphUnitSphereProd (E d) x) := by
    intro x
    have hn : 0 < ‖(x : E d)‖ := norm_pos_iff.mpr x.2
    have hiff : (x : E d) ∈ K ↔ ‖(x : E d)‖⁻¹ • (x : E d) ∈ K := by
      constructor
      · intro h; exact hc _ h _ (inv_pos.mpr hn)
      · intro h
        have := hc _ h _ hn
        rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this
    by_cases h : (x : E d) ∈ K
    · simp [indicator_of_mem h, hiff.mp h]
    · simp [indicator_of_notMem h, hiff.not.mp h]
  simp_rw [hpt]
  have key := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E d))
    ).lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun p : sphere (0 : E d) 1 × Ioi (0 : ℝ) => (Subtype.val ⁻¹' K).indicator 1 p.1 * f p.2)
  rw [key, lintegral_prod_mul (f := (Subtype.val ⁻¹' K).indicator 1)
    (g := fun r : Ioi (0 : ℝ) => f r)
    ((measurable_one.indicator hK').aemeasurable) (hf.comp measurable_subtype_coe).aemeasurable,
    lintegral_indicator_one hK']

/-- Two probability measures with radial densities agree on every measurable cone `K ∌ 0`. -/
theorem measure_cone_eq_of_radial {μ ν : Measure (E d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = volume.withDensity fun x => f ‖x‖) (hν : ν = volume.withDensity fun x => g ‖x‖)
    {K : Set (E d)} (hK : MeasurableSet K) (hc : IsPosCone K) (h0 : (0 : E d) ∉ K) :
    μ K = ν K := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : K = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h0 (by rwa [Subsingleton.elim x 0] at hx)
    simp [this]
  have : Nontrivial (E d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hC : MeasurableSet ({0}ᶜ : Set (E d)) := (measurableSet_singleton 0).compl
  have hCc : IsPosCone ({0}ᶜ : Set (E d)) := fun x hx t ht => by
    simpa [ht.ne'] using hx
  have hC0 : (0 : E d) ∉ ({0}ᶜ : Set (E d)) := by simp
  have huniv : (Subtype.val ⁻¹' ({0}ᶜ : Set (E d)) : Set (sphere (0 : E d) 1)) = univ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    exact ne_zero_of_mem_unit_sphere x
  have hone : ∀ (ρ : Measure (E d)) [IsProbabilityMeasure ρ] (h : ℝ → ℝ≥0∞),
      ρ = volume.withDensity (fun x => h ‖x‖) → ρ ({0}ᶜ : Set (E d)) = 1 := by
    intro ρ _ h hρ
    rw [prob_compl_eq_one_iff (measurableSet_singleton 0), hρ]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  have hμ1 := hone μ f hμ
  have hν1 := hone ν g hν
  rw [hμ, withDensity_apply _ hC, lintegral_cone_radial hC hCc hC0 hf, huniv] at hμ1
  rw [hν1.symm, hν, withDensity_apply _ hC, lintegral_cone_radial hC hCc hC0 hg, huniv] at hμ1
  have hI := (ENNReal.mul_right_inj (Measure.measure_univ_ne_zero.mpr
    (Measure.toSphere_ne_zero volume)) (measure_ne_top _ _)).mp hμ1
  rw [hμ, hν, withDensity_apply _ hK, withDensity_apply _ hK, lintegral_cone_radial hK hc h0 hf,
    lintegral_cone_radial hK hc h0 hg, hI]

/-! ### The uniform measure on the unit ball -/

/-- The uniform probability measure on the closed unit ball `B^d`. -/
def uniformBall (d : ℕ) : Measure (E d) := volume[|closedBall (0 : E d) 1]

theorem volume_closedBall_ne_zero : volume (closedBall (0 : E d) 1) ≠ 0 :=
  (measure_closedBall_pos volume 0 one_pos).ne'

theorem volume_closedBall_ne_top : volume (closedBall (0 : E d) 1) ≠ ∞ :=
  measure_closedBall_lt_top.ne

instance : IsProbabilityMeasure (uniformBall d) :=
  cond_isProbabilityMeasure_of_finite volume_closedBall_ne_zero volume_closedBall_ne_top

theorem uniformBall_absolutelyContinuous : uniformBall d ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [uniformBall, cond_apply' hs, measure_mono_null inter_subset_right h0, mul_zero]

/-- The uniform measure on the ball has the radial density `vol(B)⁻¹ · 1_{‖x‖ ≤ 1}`. -/
theorem uniformBall_eq_withDensity :
    uniformBall d = volume.withDensity fun x =>
      (volume (closedBall (0 : E d) 1))⁻¹ * (Iic (1 : ℝ)).indicator 1 ‖x‖ := by
  ext s hs
  have hmeas : Measurable fun x : E d => (Iic (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖x‖ :=
    (measurable_one.indicator measurableSet_Iic).comp measurable_norm
  rw [uniformBall, cond_apply' hs, withDensity_apply _ hs, lintegral_const_mul _ hmeas]
  congr 1
  have : (fun x : E d => (Iic (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖x‖) =
      (closedBall (0 : E d) 1).indicator 1 := by
    funext x
    by_cases hx : ‖x‖ ≤ 1
    · simp [indicator_of_mem (show ‖x‖ ∈ Iic (1 : ℝ) from hx),
        indicator_of_mem (show x ∈ closedBall (0 : E d) 1 by simpa using hx)]
    · simp [indicator_of_notMem (show ‖x‖ ∉ Iic (1 : ℝ) from hx),
        indicator_of_notMem (show x ∉ closedBall (0 : E d) 1 by simpa using hx)]
  rw [this, lintegral_indicator_one measurableSet_closedBall, Measure.restrict_apply
    measurableSet_closedBall, inter_comm]

/-- The standard Gaussian has the radial density `(2π)^{-d/2} e^{-‖x‖²/2}`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (E d) = volume.withDensity fun x =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2)) := by
  rw [← multivariateGaussian_zero_one,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  congr 1
  funext x
  simp

/-- **Cones.** The uniform measure on the ball and the standard Gaussian agree on every measurable
cone not containing the origin. -/
theorem uniformBall_cone_eq_stdGaussian {K : Set (E d)} (hK : MeasurableSet K)
    (hc : IsPosCone K) (h0 : (0 : E d) ∉ K) : uniformBall d K = stdGaussian (E d) K :=
  measure_cone_eq_of_radial (measurable_const.mul (measurable_one.indicator measurableSet_Iic))
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const 2))))
    uniformBall_eq_withDensity stdGaussian_eq_withDensity hK hc h0

/-- Affine hyperplanes with nonzero normal are null for the uniform measure on the ball. -/
theorem uniformBall_hyperplane_null {u : E d} (hu : u ≠ 0) (a : ℝ) :
    uniformBall d {x | inner ℝ u x = a} = 0 :=
  uniformBall_absolutelyContinuous (volume_setOf_inner_eq hu a)

theorem isPosCone_setOf_inner_pos (u : E d) : IsPosCone {x : E d | 0 < inner ℝ u x} :=
  fun x hx t ht => by
    simp only [mem_ofPred_eq, inner_smul_right] at hx ⊢
    positivity

/-- The half-space `⟪u, x⟫ > 0` has mass one half. -/
theorem measureReal_uniformBall_setOf_inner_pos {u : E d} (hu : u ≠ 0) :
    (uniformBall d).real {x | 0 < inner ℝ u x} = 1 / 2 := by
  rw [measureReal_def, uniformBall_cone_eq_stdGaussian
      (measurableSet_lt measurable_const (by fun_prop)) (isPosCone_setOf_inner_pos u)
      (by simp), ← measureReal_def,
    TopComb.Gaussian.measureReal_stdGaussian_setOf_inner_pos hu]

/-- A slab `a < ⟪u, x⟫ < a'` with `a ≤ 0 ≤ a'` meets the open unit ball. -/
theorem exists_mem_slab_ball {u : E d} (hu : u ≠ 0) {a a' : ℝ} (haa : a < a') (ha : a ≤ 0)
    (ha' : 0 ≤ a') : ∃ x ∈ ball (0 : E d) 1, a < inner ℝ u x ∧ inner ℝ u x < a' := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set ε := ‖u‖ / 2 with hε
  have hεpos : 0 < ε := by positivity
  set lo := max a (-ε)
  set hi := min a' ε
  have hlohi : lo < hi := by
    simp only [lo, hi, max_lt_iff, lt_min_iff]
    exact ⟨⟨haa, by linarith⟩, by linarith, by linarith⟩
  set τ := (lo + hi) / 2
  have hτ1 : lo < τ := by simp only [τ]; linarith
  have hτ2 : τ < hi := by simp only [τ]; linarith
  have hτabs : |τ| ≤ ε := by
    rw [abs_le]
    constructor
    · linarith [le_max_right a (-ε)]
    · linarith [min_le_right a' ε]
  refine ⟨(τ / ‖u‖ ^ 2) • u, ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity :
      (0 : ℝ) < ‖u‖ ^ 2), div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ hn.ne',
      div_lt_one hn]
    linarith
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
    exact lt_of_le_of_lt (le_max_left a (-ε)) hτ1
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
    exact lt_of_lt_of_le hτ2 (min_le_left a' ε)

/-- Moving the hyperplane `⟪u, x⟫ = a` from `a` to `a'` across the origin strictly decreases the
mass of the positive side. -/
theorem measureReal_uniformBall_halfspace_lt {u : E d} (hu : u ≠ 0) {a a' : ℝ} (haa : a < a')
    (ha : a ≤ 0) (ha' : 0 ≤ a') :
    (uniformBall d).real {x | a' < inner ℝ u x} < (uniformBall d).real {x | a < inner ℝ u x} := by
  have hm : ∀ c : ℝ, MeasurableSet {x : E d | c < inner ℝ u x} := fun c =>
    measurableSet_lt measurable_const (by fun_prop)
  let U := {x : E d | a < inner ℝ u x ∧ inner ℝ u x < a'} ∩ ball 0 1
  have hcu : Continuous fun x : E d => inner ℝ u x := by fun_prop
  have hUo : IsOpen U :=
    ((isOpen_lt continuous_const hcu).inter (isOpen_lt hcu continuous_const)).inter isOpen_ball
  obtain ⟨x, hxB, hx1, hx2⟩ := exists_mem_slab_ball hu haa ha ha'
  have hUne : U.Nonempty := ⟨x, ⟨hx1, hx2⟩, hxB⟩
  have hUpos : 0 < (uniformBall d).real U := by
    have hBU : closedBall (0 : E d) 1 ∩ U = U :=
      inter_eq_right.mpr fun y hy => ball_subset_closedBall hy.2
    have h1 : uniformBall d U ≠ 0 := by
      rw [uniformBall, cond_apply' hUo.measurableSet, hBU]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr volume_closedBall_ne_top)
        (hUo.measure_ne_zero volume hUne)
    exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hsub : {x : E d | a' < inner ℝ u x} ⊆ {x | a < inner ℝ u x} := fun y hy =>
    lt_trans haa hy
  have hUsub : U ⊆ {x : E d | a < inner ℝ u x} \ {x | a' < inner ℝ u x} := fun y hy =>
    ⟨hy.1.1, not_lt.mpr hy.1.2.le⟩
  have hdiff := measureReal_sdiff hsub (hm a') (μ := uniformBall d)
  have hmono := measureReal_mono hUsub (μ := uniformBall d)
  linarith

/-- **Bisecting hyperplanes of the ball.** A hyperplane `⟪u, x⟫ = a`, `u ≠ 0`, bisects the
uniform measure on the ball exactly when it passes through the origin. -/
theorem uniformBall_halfspace_eq_half_iff {u : E d} (hu : u ≠ 0) (a : ℝ) :
    (uniformBall d).real {x | a < inner ℝ u x} = 1 / 2 ↔ a = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have := measureReal_uniformBall_halfspace_lt hu ha ha.le le_rfl (d := d)
      rw [measureReal_uniformBall_setOf_inner_pos hu, h] at this
      exact absurd this (lt_irrefl _)
    · rfl
    · have := measureReal_uniformBall_halfspace_lt hu ha le_rfl ha.le (d := d)
      rw [measureReal_uniformBall_setOf_inner_pos hu, h] at this
      exact absurd this (lt_irrefl _)
  · rintro rfl
    exact measureReal_uniformBall_setOf_inner_pos hu

/-- On regions of two hyperplanes through the origin, the ball and the Gaussian agree. -/
theorem isEquipartition_uniformBall_iff_stdGaussian_zero (u v : E d) :
    IsEquipartition (uniformBall d) u 0 v 0 ↔ IsEquipartition (stdGaussian (E d)) u 0 v 0 := by
  unfold IsEquipartition
  refine forall_congr' fun s => forall_congr' fun t => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  rw [uniformBall_cone_eq_stdGaussian]
  · exact (measurableSet_lt measurable_const (by fun_prop :
      Measurable fun x : E d => (s : ℝ) * (inner ℝ u x - 0))).inter
      (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun x : E d => (t : ℝ) * (inner ℝ v x - 0)))
  · intro x hx c hc
    simp only [mem_ofPred_eq, sub_zero, inner_smul_right] at hx ⊢
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · simp

/-- **The ball and the Gaussian have the same equipartitions.** -/
theorem isEquipartition_uniformBall_iff {u v : E d} {a b : ℝ} :
    IsEquipartition (uniformBall d) u a v b ↔ IsEquipartition (stdGaussian (E d)) u a v b := by
  constructor
  · intro h
    have hu := h.normal_left_ne_zero
    have hv := h.normal_right_ne_zero
    have ha : a = 0 := (uniformBall_halfspace_eq_half_iff hu a).mp
      (h.halfspace_left (uniformBall_hyperplane_null hv b))
    have hb : b = 0 := (uniformBall_halfspace_eq_half_iff hv b).mp
      (h.halfspace_right (uniformBall_hyperplane_null hu a))
    subst ha hb
    exact (isEquipartition_uniformBall_iff_stdGaussian_zero u v).mp h
  · intro h
    obtain ⟨rfl, rfl, -⟩ := (isEquipartition_stdGaussian_iff h.normal_left_ne_zero
      h.normal_right_ne_zero).mp h
    exact (isEquipartition_uniformBall_iff_stdGaussian_zero u v).mpr h

/-! ### Ellipsoids -/

/-- The ellipsoid `c + Σ^{1/2} B^d`. -/
def ellipsoid (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) : Set (E d) :=
  (fun x => c + sqrtCovariance S x) '' closedBall 0 1

/-- The uniform probability measure on the ellipsoid `c + Σ^{1/2} B^d`. -/
def uniformEllipsoid (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) : Measure (E d) :=
  volume[|ellipsoid c S]

theorem isCompact_ellipsoid (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsCompact (ellipsoid c S) :=
  (isCompact_closedBall 0 1).image (by fun_prop)

/-- For positive definite `Σ` the square root `Σ^{1/2}` is invertible. -/
theorem sqrtCovariance_injective {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Function.Injective (sqrtCovariance S) := by
  intro x y h
  by_contra hxy
  exact sqrtCovariance_ne_zero hS (sub_ne_zero.mpr hxy) (by rw [map_sub, h, sub_self])

/-- Lebesgue measure scales by a positive finite factor under `x ↦ c + Σ^{1/2} x`. -/
theorem exists_volume_image_sqrtCovariance {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (c : E d) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ s : Set (E d),
      volume ((fun x => c + sqrtCovariance S x) '' s) = δ * volume s := by
  let A : E d →ₗ[ℝ] E d := (sqrtCovariance S : E d →L[ℝ] E d)
  have hA : LinearMap.det A ≠ 0 := by
    have hunit : IsUnit A := (LinearMap.isUnit_iff_ker_eq_bot A).mpr
      (LinearMap.ker_eq_bot.mpr (sqrtCovariance_injective hS))
    exact ((LinearMap.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  refine ⟨ENNReal.ofReal |LinearMap.det A|, by simpa using hA, ENNReal.ofReal_ne_top,
    fun s => ?_⟩
  rw [show (fun x => c + sqrtCovariance S x) '' s = (fun x => c + x) '' (A '' s) by
      rw [image_image]; rfl,
    image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]

/-- The uniform measure on an ellipsoid is the image of the uniform measure on the ball. -/
theorem uniformEllipsoid_eq_map {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (c : E d) :
    uniformEllipsoid c S = (uniformBall d).map fun x => c + sqrtCovariance S x := by
  obtain ⟨δ, hδ0, hδtop, hδ⟩ := exists_volume_image_sqrtCovariance hS c
  have hT : Measurable fun x : E d => c + sqrtCovariance S x := by fun_prop
  ext s hs
  rw [Measure.map_apply hT hs, uniformEllipsoid, uniformBall, cond_apply' hs,
    cond_apply' (hT hs), ellipsoid, ← image_inter_preimage, hδ, hδ,
    ENNReal.mul_inv (Or.inl hδ0) (Or.inl hδtop)]
  calc δ⁻¹ * (volume (closedBall (0 : E d) 1))⁻¹ *
        (δ * volume (closedBall 0 1 ∩ (fun x => c + sqrtCovariance S x) ⁻¹' s))
      = (δ⁻¹ * δ) * ((volume (closedBall (0 : E d) 1))⁻¹ *
        volume (closedBall 0 1 ∩ (fun x => c + sqrtCovariance S x) ⁻¹' s)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hδ0 hδtop, one_mul]

instance (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) : IsFiniteMeasure (uniformEllipsoid c S) := by
  unfold uniformEllipsoid; infer_instance

theorem isProbabilityMeasure_uniformEllipsoid {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (c : E d) : IsProbabilityMeasure (uniformEllipsoid c S) := by
  rw [uniformEllipsoid_eq_map hS c]
  infer_instance

theorem uniformEllipsoid_absolutelyContinuous (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) :
    uniformEllipsoid c S ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [uniformEllipsoid, cond_apply' hs, measure_mono_null inter_subset_right h0, mul_zero]

/-- The uniform measure on an ellipsoid is supported in it. -/
theorem uniformEllipsoid_compl (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) :
    uniformEllipsoid c S (ellipsoid c S)ᶜ = 0 := by
  rw [uniformEllipsoid, cond_apply' ((isCompact_ellipsoid c S).isClosed.measurableSet.compl),
    inter_compl_self, measure_empty, mul_zero]

/-- Pulling an equipartition back along `x ↦ c + Σ^{1/2} x` transforms the normals by `Σ^{1/2}`
and subtracts the values at `c` from the offsets. -/
theorem isEquipartition_map_sqrtCovariance_iff (μ : Measure (E d)) (c : E d)
    (S : Matrix (Fin d) (Fin d) ℝ) (u v : E d) (a b : ℝ) :
    IsEquipartition (μ.map fun x => c + sqrtCovariance S x) u a v b ↔
      IsEquipartition μ (sqrtCovariance S u) (a - inner ℝ u c)
        (sqrtCovariance S v) (b - inner ℝ v c) := by
  unfold IsEquipartition
  refine forall_congr' fun s => forall_congr' fun t => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  have hm : MeasurableSet {x : E d | 0 < (s : ℝ) * (inner ℝ u x - a) ∧
      0 < (t : ℝ) * (inner ℝ v x - b)} :=
    (measurableSet_lt measurable_const (by fun_prop :
      Measurable fun x : E d => (s : ℝ) * (inner ℝ u x - a))).inter
      (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun x : E d => (t : ℝ) * (inner ℝ v x - b)))
  rw [Measure.map_apply (by fun_prop) hm]
  have hset : (fun x : E d => c + sqrtCovariance S x) ⁻¹'
      {x | 0 < (s : ℝ) * (inner ℝ u x - a) ∧ 0 < (t : ℝ) * (inner ℝ v x - b)} =
      {x | 0 < (s : ℝ) * (inner ℝ (sqrtCovariance S u) x - (a - inner ℝ u c)) ∧
        0 < (t : ℝ) * (inner ℝ (sqrtCovariance S v) x - (b - inner ℝ v c))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, inner_add_right, inner_sqrtCovariance_left]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset]

/-- **Ellipsoids and Gaussians have the same equipartitions.** Two hyperplanes equipartition the
uniform measure on `c + Σ^{1/2} B^d` exactly when they equipartition `N(c, Σ)`. -/
theorem isEquipartition_uniformEllipsoid_iff_gaussian {c : E d}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {u v : E d} {a b : ℝ} :
    IsEquipartition (uniformEllipsoid c S) u a v b ↔
      IsEquipartition (multivariateGaussian c S) u a v b := by
  rw [uniformEllipsoid_eq_map hS, isEquipartition_map_sqrtCovariance_iff,
    isEquipartition_uniformBall_iff, isEquipartition_multivariateGaussian_iff_sqrt]

open Matrix in
/-- **The equipartition criterion for ellipsoids** (arXiv:2609.26723, end of Section 4): two
hyperplanes `⟪u, x⟫ = a` and `⟪v, x⟫ = b` equipartition the uniform measure on `c + Σ^{1/2} B^d`
exactly when both contain `c` and `uᵀ Σ v = 0`. -/
theorem isEquipartition_uniformEllipsoid_iff {c : E d} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {u v : E d} {a b : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsEquipartition (uniformEllipsoid c S) u a v b ↔
      a = inner ℝ u c ∧ b = inner ℝ v c ∧ u.ofLp ⬝ᵥ S *ᵥ v.ofLp = 0 := by
  rw [isEquipartition_uniformEllipsoid_iff_gaussian hS,
    isEquipartition_multivariateGaussian_iff hS hu hv]

/-- **Bisecting hyperplanes of an ellipsoid** (arXiv:2609.26723, end of Section 4): a hyperplane
`⟪u, x⟫ = a`, `u ≠ 0`, bisects the uniform measure on `c + Σ^{1/2} B^d` exactly when it contains
`c`. -/
theorem uniformEllipsoid_halfspace_eq_half_iff {c : E d} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {u : E d} (hu : u ≠ 0) (a : ℝ) :
    (uniformEllipsoid c S).real {x | a < inner ℝ u x} = 1 / 2 ↔ a = inner ℝ u c := by
  have hm : MeasurableSet {x : E d | a < inner ℝ u x} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [uniformEllipsoid_eq_map hS, measureReal_def, Measure.map_apply (by fun_prop) hm,
    ← measureReal_def]
  have hset : (fun x : E d => c + sqrtCovariance S x) ⁻¹' {x | a < inner ℝ u x} =
      {x | a - inner ℝ u c < inner ℝ (sqrtCovariance S u) x} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, inner_add_right, inner_sqrtCovariance_left]
    constructor <;> intro h <;> linarith
  rw [hset, uniformBall_halfspace_eq_half_iff (sqrtCovariance_ne_zero hS hu), sub_eq_zero]

/-- A family of ellipsoids has a common equipartition exactly when the Gaussians with the same
centers and covariances have one. -/
theorem commonEquipartition_uniformEllipsoid_iff {m : ℕ} {c : Fin m → E d}
    {S : Fin m → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef) :
    CommonEquipartition (fun i => uniformEllipsoid (c i) (S i)) ↔
      CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) := by
  unfold CommonEquipartition
  simp only [isEquipartition_uniformEllipsoid_iff_gaussian (hS _)]

/-! ### Center and covariance -/

section Moments

open scoped RealInnerProductSpace

/-- The uniform measure on the ball is invariant under linear isometries. -/
theorem uniformBall_map_linearIsometryEquiv (T : E d ≃ₗᵢ[ℝ] E d) :
    (uniformBall d).map T = uniformBall d := by
  have hT : MeasurePreserving T volume volume := T.measurePreserving
  have hB : T ⁻¹' closedBall (0 : E d) 1 = closedBall 0 1 := by
    ext x; simp
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs, uniformBall, cond_apply' hs,
    cond_apply' (T.continuous.measurable hs), ← hB, ← preimage_inter,
    hT.measure_preimage (measurableSet_closedBall.inter hs).nullMeasurableSet, hB]

/-- Integrals against the uniform measure on the ball are invariant under linear isometries. -/
theorem integral_comp_uniformBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E d ≃ₗᵢ[ℝ] E d) (f : E d → F) :
    ∫ z, f (T z) ∂uniformBall d = ∫ z, f z ∂uniformBall d := by
  conv_rhs => rw [← uniformBall_map_linearIsometryEquiv T]
  exact (integral_map_equiv T.toHomeomorph.toMeasurableEquiv f).symm

/-- The uniform measure on the ball is concentrated on the ball. -/
theorem ae_uniformBall_norm_le : ∀ᵐ z ∂uniformBall d, ‖z‖ ≤ 1 := by
  filter_upwards [ae_cond_mem (μ := volume) (measurableSet_closedBall (x := (0 : E d)) (ε := 1))]
    with z hz
  simpa using hz

/-- The uniform measure on the ball has moments of every order. -/
theorem memLp_id_uniformBall (p : ℝ≥0∞) : MemLp id p (uniformBall d) :=
  MemLp.of_bound aestronglyMeasurable_id 1 ae_uniformBall_norm_le

/-- The uniform measure on the ball has center `0`. -/
theorem integral_id_uniformBall : ∫ z, z ∂uniformBall d = 0 := by
  have h : ∫ z, -z ∂uniformBall d = ∫ z, z ∂uniformBall d :=
    integral_comp_uniformBall (LinearIsometryEquiv.neg ℝ) (fun z : E d => z)
  rw [integral_neg] at h
  have h2 : (2 : ℝ) • ∫ z, z ∂uniformBall d = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The radial integral `∫₀¹ r^{d-1} r² dr = 1/(d+2)`. -/
theorem integral_Ioi_pow_indicator_sq (d : ℕ) (hd : 0 < d) :
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (Iic (1 : ℝ)).indicator (fun r => r ^ 2) y =
      1 / ((d : ℝ) + 2) := by
  have h : EqOn (fun y : ℝ => y ^ (d - 1) • (Iic (1 : ℝ)).indicator (fun r => r ^ 2) y)
      ((Iic (1 : ℝ)).indicator fun y => y ^ (d + 1)) (Ioi 0) := by
    intro y _
    by_cases h1 : y ≤ 1
    · simp only [indicator_of_mem (show y ∈ Iic (1 : ℝ) from h1), smul_eq_mul, ← pow_add]
      congr 1; omega
    · simp [indicator_of_notMem (show y ∉ Iic (1 : ℝ) from h1)]
  rw [setIntegral_congr_fun measurableSet_Ioi h, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  push_cast
  ring

/-- The mean of `‖z‖²` for the uniform measure on the unit ball of `ℝ^d` is `d/(d+2)`. -/
theorem integral_norm_sq_uniformBall : ∫ z, ‖z‖ ^ 2 ∂uniformBall d = d / (d + 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim _ (0 : E 0)]
  have : Nontrivial (E d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hball : volume (closedBall (0 : E d) 1) = volume (ball (0 : E d) 1) :=
    Measure.addHaar_closedBall_eq_addHaar_ball _ _ _
  have hind : (closedBall (0 : E d) 1).indicator (fun z => ‖z‖ ^ 2) =
      fun z => (Iic (1 : ℝ)).indicator (fun r => r ^ 2) ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · rw [indicator_of_mem (by simpa using hz), indicator_of_mem (show ‖z‖ ∈ Iic (1 : ℝ) from hz)]
    · rw [indicator_of_notMem (by simpa using hz),
        indicator_of_notMem (show ‖z‖ ∉ Iic (1 : ℝ) from hz)]
  rw [uniformBall, ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator measurableSet_closedBall, hind, integral_fun_norm_addHaar,
    finrank_euclideanSpace_fin, integral_Ioi_pow_indicator_sq d hd]
  have hV : (volume (closedBall (0 : E d) 1)).toReal ≠ 0 :=
    (ENNReal.toReal_pos volume_closedBall_ne_zero volume_closedBall_ne_top).ne'
  rw [measureReal_def, ← hball, ENNReal.toReal_inv, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The covariance of the uniform measure on the unit ball of `ℝ^d` is `I/(d+2)`. -/
theorem covarianceBilin_uniformBall (x y : E d) :
    covarianceBilin (uniformBall d) x y = ⟪x, y⟫ / (d + 2) := by
  set B := covarianceBilin (uniformBall d)
  have hL := memLp_id_uniformBall (d := d) 2
  have hQ : ∀ u, B u u = ∫ z, ⟪u, z⟫ ^ 2 ∂uniformBall d := by
    intro u
    rw [covarianceBilin_apply hL]
    simp [integral_id_uniformBall, pow_two]
  have hinv : ∀ (T : E d ≃ₗᵢ[ℝ] E d) u, B (T u) (T u) = B u u := by
    intro T u
    rw [hQ, hQ, ← integral_comp_uniformBall T]
    simp_rw [T.inner_map_map]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim x 0]
  set e : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hunit : ∀ u : E d, ‖u‖ = 1 → B u u = B e e := by
    intro u hu
    have := hinv (Submodule.reflection (ℝ ∙ (u - e))ᗮ) u
    rw [Submodule.reflection_sub (hu.trans he.symm)] at this
    exact this.symm
  have hsq : ∀ u : E d, B u u = ‖u‖ ^ 2 * B e e := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have h1 : ‖(‖u‖⁻¹ • u)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rw [← hunit _ h1]
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have htr : ∑ i, B (b i) (b i) = d / (d + 2) := by
    simp_rw [hQ]
    rw [← integral_finsetSum _ fun i _ =>
      (hL.const_inner (b i)).integrable_sq (f := fun z => ⟪b i, z⟫),
      ← integral_norm_sq_uniformBall]
    congr 1
    funext z
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
    simp_rw [real_inner_comm (b _) z, pow_two]
  have hBe : B e e = 1 / (d + 2) := by
    have hb : ∀ i, B (b i) (b i) = B e e := fun i => hunit _ (b.orthonormal.1 i)
    simp_rw [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp at htr ⊢
    linarith
  have hp : B x y = (B (x + y) (x + y) - B (x - y) (x - y)) / 4 := by
    simp only [map_add, map_sub, add_apply, sub_apply]
    rw [covarianceBilin_comm y x]
    ring
  rw [hp, hsq (x + y), hsq (x - y), norm_add_sq_real, norm_sub_sq_real, hBe]
  ring

/-- **Center of an ellipsoid** (arXiv:2609.26723, end of Section 4): the uniform measure on
`c + Σ^{1/2} B^d` has center (mean) `c`. -/
theorem integral_id_uniformEllipsoid {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (c : E d) :
    ∫ x, x ∂uniformEllipsoid c S = c := by
  have hI : Integrable (fun x : E d => x) (uniformBall d) :=
    (memLp_id_uniformBall 1).integrable le_rfl
  rw [uniformEllipsoid_eq_map hS, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const _) ((sqrtCovariance S).integrable_comp hI), integral_const,
    ContinuousLinearMap.integral_comp_comm _ hI, integral_id_uniformBall]
  simp

open Matrix in
open scoped MatrixOrder in
/-- **Covariance of an ellipsoid** (arXiv:2609.26723, end of Section 4): the uniform measure on
`c + Σ^{1/2} B^d` has covariance matrix `Σ/(d+2)`. -/
theorem covarianceBilin_uniformEllipsoid {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (c : E d)
    (x y : E d) :
    covarianceBilin (uniformEllipsoid c S) x y = x.ofLp ⬝ᵥ S *ᵥ y.ofLp / (d + 2) := by
  have h : (fun x ↦ c + x) ∘ sqrtCovariance S = fun x ↦ c + sqrtCovariance S x := rfl
  have hadj : (sqrtCovariance S).adjoint = sqrtCovariance S := by
    unfold sqrtCovariance
    exact IsSelfAdjoint.adjoint_eq ((CFC.sqrt_nonneg S).isSelfAdjoint.map _)
  rw [uniformEllipsoid_eq_map hS, ← h, ← Measure.map_map (measurable_const_add c) (by fun_prop),
    covarianceBilin_map_const_add, covarianceBilin_map (memLp_id_uniformBall 2), hadj,
    covarianceBilin_uniformBall, inner_sqrtCovariance hS.posSemidef]

end Moments

end TopComb.MassPartition
