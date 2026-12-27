module

public import TopComb.MeasureConcentration.Sphere
public import TopComb.SphericalCodes.ConeVolume
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# The measure of spherical caps

Let `P` be the uniform probability measure on the unit sphere of a Euclidean space of dimension `n`,
and let `v` be a unit vector. The cap of the points `u` with `⟪v, u⟫ ≥ τ`, where `0 ≤ τ ≤ 1`, has
measure at most `√(1 - τ²) ^ (n - 1) / 2`. The proof compares the volume of the cone over the cap
with a half-ball, by a shear in the direction of `v` (`TopComb.Rips.cone_volume`).

* `TopComb.uniformSphereMeasure_le_abs_inner`, `TopComb.uniformSphereMeasure_le_inner`: the bounds
  for two opposite caps and for one cap.
* `TopComb.uniformSphereMeasure_compl_cthickening_hemisphere_le`: the points at distance more than
  `t` from a hemisphere have measure at most `max (1 - t² / 2) 0 ^ (n - 1) / 2`, and at most
  `2 exp (-n t² / 2)`.
* `TopComb.band_width`: if the band `|⟪v, u⟫| ≤ w` around the equator has measure `9 / 10`, then
  `7 / (10 √n) ≤ w ≤ 16 / (5 √n)`, for `n ≥ 2`; `TopComb.exists_band` shows that there is such a
  number `w`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Sections 14.1 and 14.2.
-/

@[expose] public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace TopComb

/-- The bound for two opposite open caps in coordinates. -/
private theorem uniformSphereMeasure_lt_abs_inner_aux {d : ℕ} (x : Rips.S d) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ < 1) :
    (uniformSphereMeasure (Rips.E d)).real {u | τ < |⟪x.val, (u : Rips.E d)⟫|} ≤
      √(1 - τ ^ 2) ^ d := by
  have hm : MeasurableSet {u : sphere (0 : Rips.E d) 1 | τ < |⟪x.val, (u : Rips.E d)⟫|} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hV : 0 < volume.real (ball (0 : Rips.E d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hs0 : 0 < 1 - τ ^ 2 := by nlinarith
  set s := √(1 - τ ^ 2) with hs
  have hs1 : 0 < s := Real.sqrt_pos.2 hs0
  have hsq : s ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt hs0.le
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' {u : sphere (0 : Rips.E d) 1 |
      τ < |⟪x.val, (u : Rips.E d)⟫|} : Set (Rips.E d)) ⊆
        Rips.chart x ⁻¹' Rips.doubleCone d (τ / s) := by
    rintro _ ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    have hu1 : ‖(u : Rips.E d)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have hu2 : τ < |⟪x.val, (u : Rips.E d)⟫| := hu
    have hnorm : ‖r • (u : Rips.E d)‖ = r := by
      rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr.1.le]
    have h2 := Rips.chart_sq x (r • (u : Rips.E d))
    have h3 := Rips.chart_axis x (r • (u : Rips.E d))
    rw [hnorm] at h2
    rw [inner_smul_right] at h3
    simp only [Rips.doubleCone, Rips.round, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨by rw [h2]; nlinarith [hr.1, hr.2], ?_⟩
    have h4 : r * τ < |(Rips.chart x (r • (u : Rips.E d))).2| := by
      rw [h3, abs_mul, abs_of_pos hr.1]
      exact mul_lt_mul_of_pos_left hu2 hr.1
    set p := ‖(Rips.chart x (r • (u : Rips.E d))).1‖
    set q := (Rips.chart x (r • (u : Rips.E d))).2
    have h5 : 0 ≤ p := norm_nonneg _
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs1]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h6 : (r * τ) ^ 2 < q ^ 2 := by
      rw [← sq_abs q]
      exact pow_lt_pow_left₀ h4 (mul_nonneg hr.1.le h0) two_ne_zero
    rw [mul_pow, mul_pow, hsq, sq_abs]
    nlinarith
  have h2 := Rips.cone_volume (d := d) (τ / s) (1 / s) (by positivity) (by positivity)
    (by rw [div_pow, div_pow, hsq]; field_simp; ring)
  have h3 : volume.real (Set.Ioo (0 : ℝ) 1 • ((↑) '' {u : sphere (0 : Rips.E d) 1 |
      τ < |⟪x.val, (u : Rips.E d)⟫|} : Set (Rips.E d))) ≤
        s ^ d * volume.real (ball (0 : Rips.E d) 1) := by
    have h4 := (measure_mono hsub).trans_eq
      ((Rips.chart_mp x).measure_preimage (Rips.measurable_cone _).nullMeasurableSet)
    rw [← (Rips.chart_mp x).measure_preimage Rips.measurable_round.nullMeasurableSet,
      Rips.chart_round, Measure.addHaar_closedBall _ _ zero_le_one] at h2
    have h5 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) (h4.trans h2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
    simpa [measureReal_def] using h5
  rw [← uniformSphereMeasure_real_mul_volume hm] at h3
  exact le_of_mul_le_mul_right h3 hV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform measure of a set and of its image under a linear isometry. -/
theorem uniformSphereMeasure_real_preimage {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : E ≃ₗᵢ[ℝ] F) {A : Set (sphere (0 : F) 1)} (hA : MeasurableSet A) :
    (uniformSphereMeasure E).real ((Subtype.map f fun x hx => by simpa using hx) ⁻¹' A) =
      (uniformSphereMeasure F).real A := by
  rw [← f.map_uniformSphereMeasure, map_measureReal_apply _ hA]
  exact Measurable.subtype_mk (f.continuous.measurable.comp measurable_subtype_coe)

/-- **Two opposite caps** (J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2). For a unit
vector `v` in an `n`-dimensional space, `n ≥ 1`, and `0 ≤ τ ≤ 1` the points `u` of the unit sphere
with `|⟪v, u⟫| ≥ τ` have measure at most `√(1 - τ²) ^ (n - 1)`. -/
theorem uniformSphereMeasure_le_abs_inner {v : E} (hv : ‖v‖ = 1) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) :
    (uniformSphereMeasure E).real {u | τ ≤ |⟪v, (u : E)⟫|} ≤ √(1 - τ ^ 2) ^ (finrank ℝ E - 1) := by
  have : Nontrivial E := ⟨v, 0, by rintro rfl; simp at hv⟩
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := ⟨finrank ℝ E - 1, by
    have := finrank_pos (R := ℝ) (M := E); omega⟩
  let f : E ≃ₗᵢ[ℝ] Rips.E d := ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr
  rw [hd, Nat.add_sub_cancel]
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  have key : ∀ σ ∈ Set.Ioo 0 τ,
      (uniformSphereMeasure E).real {u | τ ≤ |⟪v, (u : E)⟫|} ≤ √(1 - σ ^ 2) ^ d := by
    intro σ hσ
    let x : Rips.S d := ⟨f v, by simp [hv]⟩
    have hm : MeasurableSet {u : sphere (0 : Rips.E d) 1 | σ < |⟪x.val, (u : Rips.E d)⟫|} :=
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    refine (measureReal_mono fun u hu => ?_).trans
      ((uniformSphereMeasure_real_preimage f hm).trans_le
      (uniformSphereMeasure_lt_abs_inner_aux x hσ.1.le (hσ.2.trans_le h1)))
    have h2 : τ ≤ |⟪v, (u : E)⟫| := hu
    change σ < |⟪f v, f u⟫|
    rw [f.inner_map_map]
    exact hσ.2.trans_le h2
  have hlim : Filter.Tendsto (fun σ : ℝ => √(1 - σ ^ 2) ^ d) (nhdsWithin τ (Set.Iio τ))
      (nhds (√(1 - τ ^ 2) ^ d)) :=
    (Continuous.tendsto (by fun_prop) τ).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with σ hσ using key σ hσ

/-- A great subsphere has measure zero. -/
theorem uniformSphereMeasure_inner_eq_zero {v : E} (hv : v ≠ 0) :
    (uniformSphereMeasure E).real {u | ⟪v, (u : E)⟫ = 0} = 0 := by
  have hm : MeasurableSet {u : sphere (0 : E) 1 | ⟪v, (u : E)⟫ = 0} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hV : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h1 : volume ((ℝ ∙ v)ᗮ : Set E) = 0 := by
    refine Measure.addHaar_submodule _ _ fun h => hv ?_
    have h2 : v ∈ (ℝ ∙ v)ᗮ := h ▸ Submodule.mem_top
    exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2)
  have h3 : volume.real (Set.Ioo (0 : ℝ) 1 • ((↑) '' {u : sphere (0 : E) 1 |
      ⟪v, (u : E)⟫ = 0} : Set E)) = 0 := by
    rw [measureReal_def, measure_mono_null ?_ h1, ENNReal.toReal_zero]
    rintro _ ⟨r, -, _, ⟨u, hu, rfl⟩, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    have h4 : ⟪v, (u : E)⟫ = 0 := hu
    simp [inner_smul_right, h4]
  rw [← uniformSphereMeasure_real_mul_volume hm] at h3
  exact (mul_eq_zero.1 h3).resolve_right hV.ne'

/-- **The measure of a cap** (J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2). For a
unit vector `v` in an `n`-dimensional space, `n ≥ 1`, and `0 ≤ τ ≤ 1` the cap of the points `u` of
the unit sphere with `⟪v, u⟫ ≥ τ` has measure at most `√(1 - τ²) ^ (n - 1) / 2`. -/
theorem uniformSphereMeasure_le_inner {v : E} (hv : ‖v‖ = 1) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (uniformSphereMeasure E).real {u | τ ≤ ⟪v, (u : E)⟫} ≤
      √(1 - τ ^ 2) ^ (finrank ℝ E - 1) / 2 := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have : Nontrivial E := ⟨v, 0, hv0⟩
  set P := uniformSphereMeasure E
  have hmA : MeasurableSet {u : sphere (0 : E) 1 | τ ≤ ⟪v, (u : E)⟫} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hmB : MeasurableSet {u : sphere (0 : E) 1 | ⟪v, (u : E)⟫ ≤ -τ} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h2 : P.real {u | τ ≤ ⟪v, (u : E)⟫} = P.real {u | ⟪v, (u : E)⟫ ≤ -τ} := by
    rw [← uniformSphereMeasure_real_preimage (LinearIsometryEquiv.neg ℝ (E := E)) hmB]
    refine congrArg _ (Set.ext fun u => ?_)
    change τ ≤ ⟪v, (u : E)⟫ ↔ ⟪v, -(u : E)⟫ ≤ -τ
    rw [inner_neg_right, neg_le_neg_iff]
  have h3 := uniformSphereMeasure_le_abs_inner hv h0 h1
  have h4 : P.real ({u | τ ≤ ⟪v, (u : E)⟫} ∩ {u | ⟪v, (u : E)⟫ ≤ -τ}) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine (measureReal_mono fun u hu => ?_).trans_eq (uniformSphereMeasure_inner_eq_zero hv0)
    have h5 : τ ≤ ⟪v, (u : E)⟫ := hu.1
    have h6 : ⟪v, (u : E)⟫ ≤ -τ := hu.2
    exact le_antisymm (by linarith) (by linarith)
  have h5 := measureReal_union_add_inter (μ := P) (s := {u | τ ≤ ⟪v, (u : E)⟫}) hmB
  have h6 : {u : sphere (0 : E) 1 | τ ≤ ⟪v, (u : E)⟫} ∪ {u | ⟪v, (u : E)⟫ ≤ -τ} ⊆
      {u | τ ≤ |⟪v, (u : E)⟫|} := by
    rintro u (hu | hu)
    · exact le_trans (show τ ≤ ⟪v, (u : E)⟫ from hu) (le_abs_self _)
    · exact le_abs'.2 (.inl (show ⟪v, (u : E)⟫ ≤ -τ from hu))
  have h7 := measureReal_mono (μ := P) h6
  rw [h4, ← h2] at h5
  linarith

/-- **The points far from a hemisphere** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). Let `v` be a unit vector in a space of dimension `n ≥ 2`. The points of the unit
sphere at distance more than `t ≥ 0` from the hemisphere `⟪v, u⟫ ≤ 0` have measure at most
`max (1 - t² / 2) 0 ^ (n - 1) / 2`, and this is at most `2 exp (-n t² / 2)`. -/
theorem uniformSphereMeasure_compl_cthickening_hemisphere_le (hn : 2 ≤ finrank ℝ E) {v : E}
    (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real (cthickening t {u | ⟪v, (u : E)⟫ ≤ 0})ᶜ ≤
        max (1 - t ^ 2 / 2) 0 ^ (finrank ℝ E - 1) / 2 ∧
      max (1 - t ^ 2 / 2) 0 ^ (finrank ℝ E - 1) / 2 ≤
        2 * Real.exp (-t ^ 2 * finrank ℝ E / 2) := by
  have hn1 : finrank ℝ E - 1 ≠ 0 := by omega
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have key : ∀ u ∈ (cthickening t {u : sphere (0 : E) 1 | ⟪v, (u : E)⟫ ≤ 0})ᶜ,
      0 < 1 - t ^ 2 / 2 ∧ 1 - (1 - t ^ 2 / 2) ^ 2 ≤ ⟪v, (u : E)⟫ ^ 2 ∧ 0 < ⟪v, (u : E)⟫ := by
    intro u hu
    have hfar : ∀ p : sphere (0 : E) 1, ⟪v, (p : E)⟫ ≤ 0 → t < dist u p := fun p hp => by
      by_contra! h
      exact hu (mem_cthickening_of_dist_le u p t _ hp h)
    have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have hpos : 0 < ⟪v, (u : E)⟫ := by
      by_contra! h
      have := hfar u h
      rw [dist_self] at this
      linarith
    set s := ⟪v, (u : E)⟫ with hs
    -- a point `p` of the equator with `⟪u, p⟫ = √(1 - s²)`
    set w : E := (u : E) - s • v with hw
    have hvw : ⟪v, w⟫ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hvv]; simp [hs]
    have huw : ⟪(u : E), w⟫ = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_rhs => rw [hw, inner_sub_left, inner_smul_left, ← hw, hvw]
      simp
    have hw2 : ‖w‖ ^ 2 = 1 - s ^ 2 := by
      rw [← huw, hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1,
        real_inner_comm, ← hs]
      ring
    obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p : E, ‖p‖ = 1 ∧ ⟪v, p⟫ = 0 ∧ ⟪(u : E), p⟫ = ‖w‖ := by
      rcases eq_or_ne w 0 with h0 | h0
      · obtain ⟨q, hq, hq0⟩ : ∃ q ∈ (ℝ ∙ v)ᗮ, q ≠ 0 := by
          refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
          have h1 := (ℝ ∙ v).finrank_add_finrank_orthogonal
          rw [h, finrank_bot] at h1
          rw [finrank_span_singleton (by rintro rfl; simp at hv)] at h1
          omega
        have hvq : ⟪v, q⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hq
        refine ⟨(‖q‖⁻¹ : ℝ) • q, norm_smul_inv_norm (𝕜 := ℝ) hq0, by simp [inner_smul_right, hvq],
          ?_⟩
        have h3 : (u : E) = s • v := sub_eq_zero.1 (hw ▸ h0)
        rw [h3, h0, inner_smul_left, inner_smul_right, hvq]
        simp
      · refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm (𝕜 := ℝ) h0,
          by simp [inner_smul_right, hvw], ?_⟩
        rw [inner_smul_right, huw]
        field_simp [norm_ne_zero_iff.2 h0]
    have h1 := hfar ⟨p, mem_sphere_zero_iff_norm.2 hp1⟩ hp2.le
    rw [Subtype.dist_eq, dist_eq_norm] at h1
    have h2 : ‖(u : E) - p‖ ^ 2 = 2 - 2 * ‖w‖ := by
      rw [norm_sub_sq_real, hu1, hp1, hp3]
      ring
    have h3 := pow_lt_pow_left₀ h1 ht two_ne_zero
    change t ^ 2 < ‖(u : E) - p‖ ^ 2 at h3
    have h4 : ‖w‖ < 1 - t ^ 2 / 2 := by linarith
    refine ⟨(norm_nonneg w).trans_lt h4, ?_, hpos⟩
    have := pow_le_pow_left₀ (norm_nonneg w) h4.le 2
    linarith
  constructor
  · rcases le_or_gt (1 - t ^ 2 / 2) 0 with hc | hc
    · have h1 : (cthickening t {u : sphere (0 : E) 1 | ⟪v, (u : E)⟫ ≤ 0})ᶜ = ∅ :=
        Set.eq_empty_of_forall_notMem fun u hu => absurd (key u hu).1 (not_lt.2 hc)
      rw [h1, measureReal_empty]
      positivity
    · rw [max_eq_left hc.le]
      have hc1 : 1 - t ^ 2 / 2 ≤ 1 := by nlinarith
      have h1 : 0 ≤ 1 - (1 - t ^ 2 / 2) ^ 2 := by nlinarith
      have h2 := uniformSphereMeasure_le_inner hv (Real.sqrt_nonneg (1 - (1 - t ^ 2 / 2) ^ 2))
        (Real.sqrt_le_one.2 (by nlinarith))
      rw [Real.sq_sqrt h1, sub_sub_cancel, Real.sqrt_sq hc.le] at h2
      refine (measureReal_mono fun u hu => ?_).trans h2
      exact Real.sqrt_le_iff.2 ⟨(key u hu).2.2.le, (key u hu).2.1⟩
  · rcases le_or_gt (1 - t ^ 2 / 2) 0 with hc | hc
    · rw [max_eq_right hc, zero_pow hn1, zero_div]
      positivity
    · rw [max_eq_left hc.le]
      have h1 := pow_le_pow_left₀ hc.le (Real.one_sub_le_exp_neg (t ^ 2 / 2)) (finrank ℝ E - 1)
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega)] at h1
      have h2 : ((finrank ℝ E : ℝ) - (1 : ℕ)) * -(t ^ 2 / 2) =
          -t ^ 2 * finrank ℝ E / 2 + t ^ 2 / 2 := by push_cast; ring
      rw [h2, Real.exp_add] at h1
      have h3 : Real.exp (t ^ 2 / 2) ≤ 4 := by
        refine (Real.exp_le_exp.2 (show t ^ 2 / 2 ≤ 1 by linarith)).trans ?_
        linarith [Real.exp_one_lt_three]
      nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg (-t ^ 2 * finrank ℝ E / 2)),
        Real.exp_nonneg (-t ^ 2 * finrank ℝ E / 2)]

/-- The law of the square of a coordinate has no atoms. -/
private theorem law_sq_inner (hn : 2 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) :
    (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ ^ 2) =
      betaMeasure (1 / 2) (((finrank ℝ E : ℝ) - 1) / 2) := by
  rw [map_sq_inner_uniformSphereMeasure hn, hv]
  simp

/-- **Bands around the equator exist** (J. Matoušek, *Lectures on Discrete Geometry*, Section 14.1).
For a unit vector `v` in a space of dimension `n ≥ 2` and `0 < p < 1` there is a number `w` with
`0 < w < 1` such that the band `|⟪v, u⟫| ≤ w` has measure `p`. -/
theorem exists_band (hn : 2 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ w ∈ Set.Ioo (0 : ℝ) 1, (uniformSphereMeasure E).real {u | |⟪v, (u : E)⟫| ≤ w} = p := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have : Nontrivial E := ⟨v, 0, hv0⟩
  set P := uniformSphereMeasure E
  have hm : Measurable fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ ^ 2 := by fun_prop
  set L := P.map fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ ^ 2 with hL
  have : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : NullSingletonClass L := by
    rw [hL, law_sq_inner hn hv, betaMeasure_eq_withDensity_ofReal]
    infer_instance
  have hF : ∀ w : ℝ, 0 ≤ w → cdf L (w ^ 2) = P.real {u | |⟪v, (u : E)⟫| ≤ w} := fun w hw => by
    rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    refine congrArg _ (Set.ext fun u => ?_)
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    exact sq_le_sq.trans (by rw [abs_of_nonneg hw])
  have h0 : cdf L ((0 : ℝ) ^ 2) = 0 := by
    rw [hF 0 le_rfl]
    simpa using uniformSphereMeasure_inner_eq_zero (E := E) hv0
  have h1 : cdf L ((1 : ℝ) ^ 2) = 1 := by
    rw [hF 1 zero_le_one]
    have h2 : {u : sphere (0 : E) 1 | |⟪v, (u : E)⟫| ≤ 1} = Set.univ :=
      Set.eq_univ_of_forall fun u => by
        have h3 := abs_real_inner_le_norm v (u : E)
        rwa [hv, mem_sphere_zero_iff_norm.1 u.2, one_mul] at h3
    rw [h2, probReal_univ]
  have hc : Continuous fun w : ℝ => cdf L (w ^ 2) :=
    (L.continuous_cdf_of_noAtoms).comp (continuous_pow 2)
  obtain ⟨w, hw, hw2⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show p ∈ Set.Icc (cdf L ((0 : ℝ) ^ 2)) (cdf L ((1 : ℝ) ^ 2)) by
      rw [h0, h1]; exact Set.Ioo_subset_Icc_self hp)
  refine ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩, by rw [← hF w hw.1]; exact hw2⟩
  · rintro rfl
    exact hp.1.ne (h0.symm.trans hw2)
  · rintro rfl
    exact hp.2.ne (hw2.symm.trans h1)

/-- **The width of the band around the equator** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.1). Let `v` be a unit vector in a space of dimension `n ≥ 2`. If the band
`|⟪v, u⟫| ≤ w` around the equator contains `90` percent of the unit sphere, then `w` is of the order
`1 / √n`: it lies between `7 / (10 √n)` and `16 / (5 √n)`. -/
theorem band_width (hn : 2 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {w : ℝ} (hw : 0 ≤ w)
    (h : (uniformSphereMeasure E).real {u | |⟪v, (u : E)⟫| ≤ w} = 9 / 10) :
    7 / (10 * √(finrank ℝ E)) ≤ w ∧ w ≤ 16 / (5 * √(finrank ℝ E)) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have : Nontrivial E := ⟨v, 0, hv0⟩
  set P := uniformSphereMeasure E
  set n : ℝ := (finrank ℝ E : ℝ) with hndef
  have hn2 : (2 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hsn2 : √n ^ 2 = n := Real.sq_sqrt hn0.le
  set B : Set (sphere (0 : E) 1) := {u | |⟪v, (u : E)⟫| ≤ w} with hB
  have hmB : MeasurableSet B := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hBc : P.real Bᶜ = 1 / 10 := by
    rw [measureReal_compl hmB, h, probReal_univ]
    norm_num
  constructor
  · have hm : Measurable fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ ^ 2 := by fun_prop
    have hβ : 0 < (n - 1) / 2 := by linarith
    have hlaw := law_sq_inner hn hv
    have h2 : ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ^ 2 ∂P = 1 / n := by
      have h3 := integral_map (μ := P) hm.aemeasurable
        (measurable_id.pow_const 1).aestronglyMeasurable
      rw [hlaw] at h3
      have h4 := integral_pow_betaMeasure_eq_prod (α := 1 / 2) (by norm_num) hβ 1
      simp only [id] at h3
      rw [h4] at h3
      simp only [pow_one, Finset.prod_range_one, Nat.cast_zero, add_zero] at h3
      rw [← h3, show 1 / 2 + (n - 1) / 2 = n / 2 by ring]
      field_simp
    have h4 : ∫ u : sphere (0 : E) 1, (⟪v, (u : E)⟫ ^ 2) ^ 2 ∂P = 3 / (n * (n + 2)) := by
      have h3 := integral_map (μ := P) hm.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable
      rw [hlaw] at h3
      have h4 := integral_pow_betaMeasure_eq_prod (α := 1 / 2) (by norm_num) hβ 2
      simp only [id] at h3
      rw [h4] at h3
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
        add_zero, one_mul] at h3
      rw [← h3]
      have h5 : 1 / 2 + (n - 1) / 2 = n / 2 := by ring
      have h6 : 1 / 2 + (n - 1) / 2 + 1 = (n + 2) / 2 := by ring
      rw [h6, h5]
      field_simp
      norm_num
    have hpt : ∀ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ^ 2 ≤ B.indicator (fun _ => w ^ 2) u +
        n / 10 * (⟪v, (u : E)⟫ ^ 2) ^ 2 + Bᶜ.indicator (fun _ => 5 / (2 * n)) u := fun u => by
      by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem (by simpa using hu)]
        have h5 : ⟪v, (u : E)⟫ ^ 2 ≤ w ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_nonneg hw]; exact hu)
        have : 0 ≤ n / 10 * (⟪v, (u : E)⟫ ^ 2) ^ 2 := by positivity
        linarith
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem (by simpa using hu)]
        have h5 : 0 ≤ (n * ⟪v, (u : E)⟫ ^ 2 - 5) ^ 2 / (10 * n) := by positivity
        have h6 : (n * ⟪v, (u : E)⟫ ^ 2 - 5) ^ 2 / (10 * n) =
            n / 10 * (⟪v, (u : E)⟫ ^ 2) ^ 2 + 5 / (2 * n) - ⟪v, (u : E)⟫ ^ 2 := by
          field_simp
          ring
        linarith
    have hi1 : Integrable (fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ ^ 2) P :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hi2 : Integrable (fun u : sphere (0 : E) 1 => n / 10 * (⟪v, (u : E)⟫ ^ 2) ^ 2) P :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    have hi3 : Integrable (B.indicator fun _ => w ^ 2) P := (integrable_const _).indicator hmB
    have hi4 : Integrable (Bᶜ.indicator fun _ => 5 / (2 * n)) P :=
      (integrable_const _).indicator hmB.compl
    have h5 := integral_mono hi1 ((hi3.add hi2).add hi4) hpt
    simp only [Pi.add_apply] at h5
    rw [integral_add (by exact hi3.add hi2) hi4, integral_add hi3 hi2, integral_const_mul, h2, h4,
      integral_indicator_const _ hmB, integral_indicator_const _ hmB.compl, h, hBc, smul_eq_mul,
      smul_eq_mul] at h5
    have h6 : n / 10 * (3 / (n * (n + 2))) ≤ 3 / (10 * n) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hn0 hn0]
    have h7 : 1 / n * (1 / 2) ≤ w ^ 2 := by
      have h8 : 3 / (10 * n) + 1 / 10 * (5 / (2 * n)) = 11 / 20 * (1 / n) := by
        field_simp
        norm_num
      linarith
    refine abs_le_of_sq_le_sq' ?_ hw |>.2
    rw [div_pow, mul_pow, hsn2]
    refine le_trans ?_ h7
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hw1 : w ≤ 1 := by
      by_contra! hw1
      have h2 : B = Set.univ := Set.eq_univ_of_forall fun u => by
        have h3 := abs_real_inner_le_norm v (u : E)
        rw [hv, mem_sphere_zero_iff_norm.1 u.2, one_mul] at h3
        exact h3.trans hw1.le
      rw [h2, probReal_univ] at h
      norm_num at h
    have h2 : 1 / 10 ≤ √(1 - w ^ 2) ^ (finrank ℝ E - 1) := by
      rw [← hBc]
      refine (measureReal_mono fun u hu => ?_).trans (uniformSphereMeasure_le_abs_inner hv hw hw1)
      exact (not_le.1 (show ¬|⟪v, (u : E)⟫| ≤ w from hu)).le
    have hw2 : 0 ≤ 1 - w ^ 2 := by nlinarith
    have h3 : (1 / 100 : ℝ) ≤ Real.exp (-(w ^ 2 * (n - 1))) := by
      have h4 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hw2] at h4
      have h5 := pow_le_pow_left₀ hw2 (Real.one_sub_le_exp_neg (w ^ 2)) (finrank ℝ E - 1)
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega)] at h5
      refine (le_of_eq (by norm_num)).trans (h4.trans (h5.trans (le_of_eq (congrArg _ ?_))))
      push_cast
      ring
    have h4 : w ^ 2 * (n - 1) ≤ 5 := by
      by_contra! h4
      have h5 : Real.exp (-(w ^ 2 * (n - 1))) < Real.exp (-5) := Real.exp_lt_exp.2 (by linarith)
      have h6 : (100 : ℝ) ≤ Real.exp 5 := by
        have h7 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
        rw [← Real.exp_nat_mul] at h7
        norm_num at h7
        linarith
      rw [Real.exp_neg 5] at h5
      have h8 := inv_anti₀ (by norm_num) h6
      norm_num at h3 h8
      linarith
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, mul_pow, hsn2, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ n - 2)]

end TopComb
