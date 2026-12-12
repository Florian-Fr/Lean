module

public import TopComb.Gaussian.Marginal
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The Gaussian quadrant formula

For unit vectors `u`, `v` of a finite-dimensional real inner product space `E`, the open quadrant
`{x | 0 < ⟪u, x⟫, 0 < ⟪v, x⟫}` has standard Gaussian probability
`1/4 + arcsin ⟪u, v⟫ / (2π) = (π - arccos ⟪u, v⟫) / (2π)`: W. F. Sheppard, "On the application of
the theory of error to cases of normal distribution and normal correlation", *Phil. Trans. R.
Soc. Lond. A* 192 (1899), 101–167.

* `stdGaussian_complex_arg_preimage`: the argument of a standard Gaussian on `ℂ` is uniform on
  `(-π, π)`.
* `measureReal_stdGaussian_quadrant`: Sheppard's quadrant formula, in the `arcsin` form.
* `measureReal_stdGaussian_quadrant_arccos`: the same with the angle `arccos ⟪u, v⟫`.
* `measureReal_stdGaussian_inner_mul_inner_neg`: the signs of `⟪u, x⟫` and `⟪v, x⟫` differ with
  probability `arccos ⟪u, v⟫ / π` (Goemans–Williamson).

The proof is the textbook argument. Let `c = ⟪u, v⟫` and `θ = arccos c`. If `|c| < 1`, then
`w = (v - c u) / sin θ` completes `u` to an orthonormal pair, and `x ↦ ⟪u, x⟫ + ⟪w, x⟫ i` maps the
standard Gaussian of `E` to that of `ℂ` (`stdGaussian_map_complex_of_orthonormal`). The quadrant
becomes the sector `θ - π/2 < arg z < π/2` of angle `π - θ`, whose probability is
`(π - θ) / (2π)` because the argument is uniform. If `c = 1` then `v = u` and the quadrant is a
half-space; if `c = -1` then `v = -u` and the quadrant is empty.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TopComb.Gaussian

/-- The radial weight of the density of the standard Gaussian on `ℂ`. -/
private def radial (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ ℂ : ℝ) / 2) * Real.exp (-r ^ 2 / 2))

@[fun_prop]
private theorem measurable_radial : Measurable radial := by
  unfold radial; fun_prop

/-- In polar coordinates the density of the standard Gaussian on `ℂ` depends only on the radius,
so the probability of an event `arg z ∈ s` factors as a radial integral times the length of
`s ∩ (-π, π)`. -/
private theorem stdGaussian_complex_arg_preimage_eq_mul {s : Set ℝ} (hs : MeasurableSet s) :
    stdGaussian ℂ (Complex.arg ⁻¹' s) =
      (∫⁻ r in Ioi 0, ENNReal.ofReal r * radial r) * volume (s ∩ Ioo (-Real.pi) Real.pi) := by
  have hmeas : MeasurableSet (Complex.arg ⁻¹' s) := Complex.measurable_arg hs
  have hdens : stdGaussian ℂ = volume.withDensity fun z => radial ‖z‖ :=
    TauCeti.Probability.stdGaussian_eq_withDensity_norm ℂ
  rw [hdens, withDensity_apply _ hmeas,
    ← lintegral_indicator hmeas, ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (Complex.arg ⁻¹' s).indicator (fun z => radial ‖z‖)
        (Complex.polarCoord.symm p) =
      (fun r => ENNReal.ofReal r * radial r) p.1 * s.indicator 1 p.2 := by
    intro p hp
    have h := Complex.polarCoord.right_inv (x := p) hp
    rw [Complex.polarCoord_apply] at h
    simp only [Prod.ext_iff] at h
    classical
    rw [smul_eq_mul, Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, h.1, h.2]
    split_ifs <;> simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r => ENNReal.ofReal r * radial r) (g := s.indicator 1)
      (by fun_prop) ((measurable_one.indicator hs).aemeasurable), lintegral_indicator_one hs,
    Measure.restrict_apply hs]

/-- The argument of a standard Gaussian on `ℂ` is uniform on `(-π, π)`: the event `arg z ∈ s` has
probability `|s ∩ (-π, π)| / (2π)`. This is the rotation invariance of the standard Gaussian in
the plane (R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, §1.5). -/
theorem stdGaussian_complex_arg_preimage {s : Set ℝ} (hs : MeasurableSet s) :
    stdGaussian ℂ (Complex.arg ⁻¹' s) =
      volume (s ∩ Set.Ioo (-Real.pi) Real.pi) / ENNReal.ofReal (2 * Real.pi) := by
  -- The radial integral is not computed: the total mass `1` determines it as `1 / (2π)`.
  have huniv := stdGaussian_complex_arg_preimage_eq_mul MeasurableSet.univ
  rw [preimage_univ, measure_univ, univ_inter, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
    at huniv
  rw [stdGaussian_complex_arg_preimage_eq_mul hs, ENNReal.div_eq_inv_mul]
  congr 1
  exact ENNReal.eq_inv_of_mul_eq_one_left huniv.symm

/-- For `|c| < 1` and `θ = arccos c`, a nonzero `z` satisfies `0 < re z` and
`0 < c re z + sin θ im z` exactly when its argument lies in `(θ - π/2, π/2)`. -/
private theorem sector_iff {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : z ≠ 0) :
    (0 < z.re ∧ 0 < c * z.re + Real.sin (Real.arccos c) * z.im) ↔
      z.arg ∈ Ioo (Real.arccos c - Real.pi / 2) (Real.pi / 2) := by
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  set θ := Real.arccos c with hθ
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hc2
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hc1
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlin : c * z.re + Real.sin θ * z.im = ‖z‖ * Real.cos (z.arg - θ) := by
    rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, Real.cos_sub, hθ,
      Real.cos_arccos hc1.le hc2.le]
    ring
  have hre : 0 < z.re ↔ |z.arg| < Real.pi / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff, or_iff_left hz]
  rw [hlin, mul_pos_iff_of_pos_left hr, hre, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra hle
    have : Real.cos (z.arg - θ) ≤ 0 := by
      rw [← Real.cos_neg]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith
    linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

/-- The origin is a null set of the standard Gaussian on `ℂ`. -/
private theorem stdGaussian_complex_singleton_zero : stdGaussian ℂ {0} = 0 := by
  refine measure_mono_null (t := Complex.arg ⁻¹' {0}) (by simp) ?_
  rw [stdGaussian_complex_arg_preimage (measurableSet_singleton 0),
    measure_mono_null inter_subset_left Real.volume_singleton, ENNReal.zero_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Open quadrants are measurable. -/
private theorem measurableSet_quadrant (u v : E) :
    MeasurableSet {x : E | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} :=
  (measurableSet_lt (g := fun x => inner ℝ u x) measurable_const (by fun_prop)).inter
    (measurableSet_lt (g := fun x => inner ℝ v x) measurable_const (by fun_prop))

/-- The quadrant formula in the nondegenerate case `|⟪u, v⟫| < 1`. -/
private theorem quadrant_of_abs_lt {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : |inner ℝ u v| < 1) :
    (stdGaussian E).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      (Real.pi - Real.arccos (inner ℝ u v)) / (2 * Real.pi) := by
  set c := inner ℝ u v with hcdef
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  set θ := Real.arccos c with hθ
  set s := Real.sin θ with hs
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hc2
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hc1
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    rw [hs, Real.sin_sq, hθ, Real.cos_arccos hc1.le hc2.le]
  -- `w` completes `u` to an orthonormal pair spanning `u` and `v`.
  set w := s⁻¹ • (v - c • u) with hw
  have hvw : v = c • u + s • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    abel
  have huw : inner ℝ u w = 0 := by
    rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, ← hcdef]
    ring
  have hnorm : ‖v - c • u‖ = s := by
    refine (sq_eq_sq₀ (norm_nonneg _) hs0.le).mp ?_
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ← hcdef, norm_smul, hu, hv,
      Real.norm_eq_abs, hs2]
    ring_nf
    rw [sq_abs]
    ring
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, hnorm, norm_inv, Real.norm_eq_abs, abs_of_pos hs0, inv_mul_cancel₀ hs0.ne']
  -- The quadrant is the preimage of a sector of `ℂ` under `x ↦ ⟪u, x⟫ + ⟪w, x⟫ i`.
  let A : Set ℂ := {z | 0 < z.re ∧ 0 < c * z.re + s * z.im}
  have hset : {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      (fun x => (inner ℝ u x : ℂ) + (inner ℝ w x : ℂ) * Complex.I) ⁻¹' A := by
    ext x
    have hvx : inner ℝ v x = c * inner ℝ u x + s * inner ℝ w x := by
      rw [hvw, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp [A, hvx]
  have hA : A = Complex.arg ⁻¹' Ioo (θ - Real.pi / 2) (Real.pi / 2) \ {0} := by
    ext z
    by_cases hz : z = 0
    · simp [A, hz]
    · simp only [A, mem_ofPred_eq, mem_sdiff, mem_preimage, mem_singleton_iff, hz,
        not_false_eq_true, and_true]
      exact sector_iff hc hz
  have hmeasA : MeasurableSet A :=
    (measurableSet_lt (g := fun z : ℂ => z.re) measurable_const (by fun_prop)).inter
      (measurableSet_lt (g := fun z : ℂ => c * z.re + s * z.im) measurable_const (by fun_prop))
  have hsub : Ioo (θ - Real.pi / 2) (Real.pi / 2) ⊆ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo (by linarith) (by linarith [Real.pi_pos])
  rw [hset, ← map_measureReal_apply (by fun_prop) hmeasA,
    stdGaussian_map_complex_of_orthonormal hu hw1 huw, measureReal_def, hA,
    measure_sdiff_null stdGaussian_complex_singleton_zero,
    stdGaussian_complex_arg_preimage measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- Sheppard's quadrant formula with the angle `arccos ⟪u, v⟫` between the unit vectors `u` and
`v`: the open quadrant `{0 < ⟪u, x⟫, 0 < ⟪v, x⟫}` has standard Gaussian probability
`(π - arccos ⟪u, v⟫) / (2π)` (W. F. Sheppard, *Phil. Trans. R. Soc. Lond. A* 192 (1899),
101–167). -/
theorem measureReal_stdGaussian_quadrant_arccos {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian E).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      (Real.pi - Real.arccos (inner ℝ u v)) / (2 * Real.pi) := by
  have hle : |inner ℝ u v| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  rcases hle.lt_or_eq with hlt | heq
  · exact quadrant_of_abs_lt hu hv hlt
  rcases (abs_eq zero_le_one).mp heq with h1 | h1
  · -- `v = u`: the quadrant is a half-space.
    obtain rfl := (inner_eq_one_iff_of_norm_eq_one hu hv).mp h1
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    simp only [and_self]
    rw [measureReal_stdGaussian_setOf_inner_pos hu0, h1, Real.arccos_one, sub_zero]
    field_simp [Real.pi_ne_zero]
  · -- `v = -u`: the quadrant is empty.
    have hneg : u = -v := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu (by rw [norm_neg, hv])).mp
      (by rw [inner_neg_right, h1, neg_neg])
    subst hneg
    have hempty : {x | 0 < inner ℝ (-v) x ∧ 0 < inner ℝ v x} = ∅ := by
      ext x
      simp only [inner_neg_left, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_lt, neg_pos]
      exact fun h => h.le
    rw [hempty, measureReal_empty, h1, Real.arccos_neg_one, sub_self, zero_div]

/-- **Sheppard's quadrant formula.** For unit vectors `u` and `v` of a finite-dimensional real
inner product space, the open quadrant `{0 < ⟪u, x⟫, 0 < ⟪v, x⟫}` has standard Gaussian
probability `1/4 + arcsin ⟪u, v⟫ / (2π)`: W. F. Sheppard, "On the application of the theory of
error to cases of normal distribution and normal correlation", *Phil. Trans. R. Soc. Lond. A*
192 (1899), 101–167. -/
theorem measureReal_stdGaussian_quadrant {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian E).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      1 / 4 + Real.arcsin (inner ℝ u v) / (2 * Real.pi) := by
  rw [measureReal_stdGaussian_quadrant_arccos hu hv, Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp [Real.pi_ne_zero]
  ring

/-- For unit vectors `u` and `v`, the signs of `⟪u, x⟫` and `⟪v, x⟫` differ (their product is
negative) with standard Gaussian probability `arccos ⟪u, v⟫ / π`: M. X. Goemans and
D. P. Williamson, "Improved approximation algorithms for maximum cut and satisfiability problems
using semidefinite programming", *J. ACM* 42 (1995), 1115–1145. The event is the disjoint union
of the quadrants of `(u, -v)` and `(-u, v)`. -/
theorem measureReal_stdGaussian_inner_mul_inner_neg {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian E).real {x | inner ℝ u x * inner ℝ v x < 0} =
      Real.arccos (inner ℝ u v) / Real.pi := by
  have hset : {x | inner ℝ u x * inner ℝ v x < 0} =
      {x | 0 < inner ℝ u x ∧ 0 < inner ℝ (-v) x} ∪
        {x | 0 < inner ℝ (-u) x ∧ 0 < inner ℝ v x} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, inner_neg_left, neg_pos, mul_neg_iff]
  have hdisj : Disjoint {x | 0 < inner ℝ u x ∧ 0 < inner ℝ (-v) x}
      {x | 0 < inner ℝ (-u) x ∧ 0 < inner ℝ v x} := by
    rw [Set.disjoint_left]
    rintro x ⟨h1, -⟩ ⟨h2, -⟩
    rw [inner_neg_left] at h2
    linarith
  rw [hset, measureReal_union hdisj (measurableSet_quadrant _ _),
    measureReal_stdGaussian_quadrant_arccos hu (by rwa [norm_neg]),
    measureReal_stdGaussian_quadrant_arccos (by rwa [norm_neg]) hv, inner_neg_right,
    inner_neg_left, Real.arccos_neg]
  field_simp [Real.pi_ne_zero]
  ring

end TopComb.Gaussian
