module

public import TopComb.MetricAngles.Directions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination

/-!
# Angles between curves in Euclidean spaces

Let `γ` and `η` be curves in a real inner product space that start at the same point `p`. The
comparison angle of `γ s` and `η t` is the angle between the vectors `γ s - p` and `η t - p`
(`compAngleAt_eq_angle`).

* `hasAngle_of_hasDerivWithinAt`: if both curves have a right derivative at `0` that is not zero,
  the angle between them exists and is the angle between the derivatives.
* `exists_hasAngle_iff`: **in the plane the angle between two continuous curves exists if and only
  if both curves have a tangent direction**, that is, the unit vectors in the directions of
  `γ s - p` and `η t - p` converge. In dimension at least three this is not true: the unit vectors
  can move on a circular cone.
* `exists_hasAngle_iff_differentiableWithinAt`: if `‖γ s - p‖ / s` and `‖η t - p‖ / t` converge to
  `1`, the angle exists if and only if both curves have a right derivative at `0`.
* `hasDerivWithinAt_dist_of_inner`: the derivative of the distance from a point along a curve.
* `logarithmicSpiral`: a curve in the plane without a direction at its starting point.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Proposition 3.6.27,
Exercises 3.6.40 and 4.5.1.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces InnerProductGeometry
open scoped Topology

namespace TopComb.MetricAngles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {γ η : ℝ → V} {θ : ℝ}

/-- In an inner product space the comparison angle of two points different from the starting point
is the angle between the vectors to these points. -/
theorem compAngleAt_eq_angle (h0 : γ 0 = η 0) {q : ℝ × ℝ} (h₁ : γ q.1 ≠ γ 0) (h₂ : η q.2 ≠ η 0) :
    compAngleAt 0 γ η q = angle (γ q.1 - γ 0) (η q.2 - η 0) := by
  have ha : 0 < dist (γ 0) (γ q.1) := dist_pos.2 h₁.symm
  have hb : 0 < dist (η 0) (η q.2) := dist_pos.2 h₂.symm
  refine injOn_cos ⟨compAngleAt_nonneg _ _ _ _, compAngleAt_le_pi _ _ _ _⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ?_
  rw [compAngleAt, (isModelTriangle_curves h0 _ _).cos_compAngle_zero ha hb, cos_angle]
  have h : dist (γ q.1) (η q.2) ^ 2 = ‖γ q.1 - γ 0‖ ^ 2 - 2 * inner ℝ (γ q.1 - γ 0) (η q.2 - η 0) +
      ‖η q.2 - η 0‖ ^ 2 := by
    rw [← norm_sub_sq_real, dist_eq_norm, h0, sub_sub_sub_cancel_right]
  rw [h, dist_comm (γ 0), dist_comm (η 0), dist_eq_norm, dist_eq_norm]
  rw [dist_comm, dist_eq_norm] at ha hb
  field_simp
  ring

/-- The unit vector in the direction of `γ t - γ 0`. -/
noncomputable def unitDirection (γ : ℝ → V) (t : ℝ) : V := ‖γ t - γ 0‖⁻¹ • (γ t - γ 0)

theorem norm_unitDirection {t : ℝ} (h : γ t ≠ γ 0) : ‖unitDirection γ t‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 h)

theorem compAngleAt_eq_angle_unitDirection (h0 : γ 0 = η 0) {q : ℝ × ℝ} (h₁ : γ q.1 ≠ γ 0)
    (h₂ : η q.2 ≠ η 0) :
    compAngleAt 0 γ η q = angle (unitDirection γ q.1) (unitDirection η q.2) := by
  rw [compAngleAt_eq_angle h0 h₁ h₂, unitDirection, unitDirection,
    angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 h₁))),
    angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 h₂)))]

/-- If the unit vectors in the directions of two curves converge, the angle between the curves is
the angle between the limits. -/
theorem hasAngle_of_tendsto_unitDirection {u v : V} (h0 : γ 0 = η 0)
    (hγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ≠ γ 0) (hη : ∀ᶠ t in 𝓝[>] (0 : ℝ), η t ≠ η 0)
    (hu : Tendsto (unitDirection γ) (𝓝[>] 0) (𝓝 u)) (hv : Tendsto (unitDirection η) (𝓝[>] 0) (𝓝 v))
      :
    HasAngle γ η (angle u v) := by
  have h1 {ζ : ℝ → V} {w : V} (hζ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ζ t ≠ ζ 0)
      (hw : Tendsto (unitDirection ζ) (𝓝[>] 0) (𝓝 w)) : w ≠ 0 := by
    have : ‖w‖ = 1 := tendsto_nhds_unique hw.norm
      (tendsto_const_nhds.congr' (hζ.mono fun t ht => (norm_unitDirection ht).symm))
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  refine ((continuousAt_angle (x := (u, v)) (h1 hγ hu) (h1 hη hv)).tendsto.comp
    ((hu.comp tendsto_fst).prodMk_nhds (hv.comp tendsto_snd))).congr' ?_
  filter_upwards [prod_mem_prod hγ hη] with q hq
  exact (compAngleAt_eq_angle_unitDirection h0 hq.1 hq.2).symm

/-! ### Curves with one-sided derivatives -/

private theorem eventually_ne_of_hasDerivWithinAt {v : V} (hv : v ≠ 0)
    (h : HasDerivWithinAt γ v (Ici 0) 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ≠ γ 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 h)
  filter_upwards [h1.eventually_ne hv] with t ht h2
  exact ht (by rw [slope_def_module, h2, sub_self, smul_zero])

theorem tendsto_unitDirection_of_hasDerivWithinAt {v : V} (hv : v ≠ 0)
    (h : HasDerivWithinAt γ v (Ici 0) 0) :
    Tendsto (unitDirection γ) (𝓝[>] 0) (𝓝 (‖v‖⁻¹ • v)) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 h)
  refine ((h1.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  rw [slope_def_module, sub_zero, unitDirection, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
    smul_smul]
  congr 1
  field_simp

/-- **The angle between two curves with right derivatives** `v ≠ 0` and `w ≠ 0` at the common
starting point exists and is the angle between `v` and `w` (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 3.6.27 (1)). -/
theorem hasAngle_of_hasDerivWithinAt {v w : V} (h0 : γ 0 = η 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hγ : HasDerivWithinAt γ v (Ici 0) 0) (hη : HasDerivWithinAt η w (Ici 0) 0) :
    HasAngle γ η (angle v w) := by
  have := hasAngle_of_tendsto_unitDirection h0 (eventually_ne_of_hasDerivWithinAt hv hγ)
    (eventually_ne_of_hasDerivWithinAt hw hη) (tendsto_unitDirection_of_hasDerivWithinAt hv hγ)
    (tendsto_unitDirection_of_hasDerivWithinAt hw hη)
  rwa [angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 hv)),
    angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 hw))] at this

/-! ### Curves in the plane -/

section Complex

variable {α β : ℝ → ℂ}

private theorem re_mul_conj (z w : ℂ) : (z * starRingEnd ℂ w).re = inner ℝ w z := by
  rw [Complex.inner]

/-- The unit vectors of two plane curves differ by an almost constant rotation if the angle between
the curves exists. -/
private theorem exists_tendsto_mul_conj {ε : ℝ} (hε : 0 < ε) (h0 : α 0 = β 0)
    (hα : ContinuousOn α (Ioo 0 ε)) (hβ : ContinuousOn β (Ioo 0 ε))
    (hα' : ∀ t ∈ Ioo 0 ε, α t ≠ α 0) (hβ' : ∀ t ∈ Ioo 0 ε, β t ≠ β 0) (h : HasAngle α β θ) :
    ∃ z₀ : ℂ, Tendsto (fun q : ℝ × ℝ => unitDirection α q.1 * starRingEnd ℂ (unitDirection β q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 z₀) := by
  set z : ℝ × ℝ → ℂ := fun q => unitDirection α q.1 * starRingEnd ℂ (unitDirection β q.2)
  have hmem : Ioo 0 ε ×ˢ Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
    prod_mem_prod (Ioo_mem_nhdsGT hε) (Ioo_mem_nhdsGT hε)
  have hnorm : ∀ q ∈ Ioo 0 ε ×ˢ Ioo 0 ε, (z q).re ^ 2 + (z q).im ^ 2 = 1 := fun q hq => by
    have h1 : ‖z q‖ = 1 := by
      rw [norm_mul, RCLike.norm_conj, norm_unitDirection (hα' _ hq.1), norm_unitDirection (hβ' _
        hq.2),
        one_mul]
    have h2 := Complex.sq_norm (z q)
    rw [h1, Complex.normSq_apply] at h2
    linarith
  have hre : Tendsto (fun q => (z q).re) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (cos θ)) := by
    refine ((continuous_cos.tendsto θ).comp h).congr' ?_
    filter_upwards [hmem] with q hq
    rw [Function.comp_apply, compAngleAt_eq_angle_unitDirection h0 (hα' _ hq.1) (hβ' _ hq.2),
      re_mul_conj, cos_angle, norm_unitDirection (hα' _ hq.1), norm_unitDirection (hβ' _ hq.2),
      real_inner_comm]
    simp
  have him : Tendsto (fun q => |(z q).im|) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (sin θ)) := by
    have h1 : sin θ = √(1 - cos θ ^ 2) := by
      rw [← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h.mem_Icc.1 h.mem_Icc.2), ← sqrt_sq_eq_abs,
        sin_sq]
    rw [h1]
    refine ((continuous_sqrt.tendsto _).comp ((hre.pow 2).const_sub 1)).congr' ?_
    filter_upwards [hmem] with q hq
    rw [Function.comp_apply, ← hnorm q hq, add_sub_cancel_left, sqrt_sq_eq_abs]
  -- the imaginary part converges
  suffices H : ∃ y, Tendsto (fun q => (z q).im) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 y) by
    obtain ⟨y, hy⟩ := H
    refine ⟨cos θ + y * Complex.I, ?_⟩
    refine (((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp hy).mul_const Complex.I)).congr fun q => ?_
    exact Complex.re_add_im (z q)
  rcases (sin_nonneg_of_nonneg_of_le_pi h.mem_Icc.1 h.mem_Icc.2).eq_or_lt with hs | hs
  · exact ⟨0, squeeze_zero_norm' (.of_forall fun q => le_rfl) (hs ▸ him)⟩
  -- the imaginary part is not zero near the starting point, so it has a constant sign
  obtain ⟨δ, hδ, hpos⟩ := eventually_prod_nhdsGT.1 ((tendsto_order.1 him).1 0 hs)
  set r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hrmem : Ioo 0 r ×ˢ Ioo 0 r ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
    prod_mem_prod (Ioo_mem_nhdsGT hr) (Ioo_mem_nhdsGT hr)
  have hsub : Ioo 0 r ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_right _ _)
  have hne : ∀ q ∈ Ioo 0 r ×ˢ Ioo 0 r, (z q).im ≠ 0 := fun q hq => abs_pos.1
    (hpos q.1 ⟨hq.1.1, hq.1.2.trans_le (min_le_left _ _)⟩ q.2
      ⟨hq.2.1, hq.2.2.trans_le (min_le_left _ _)⟩)
  have hu {ζ : ℝ → ℂ} (hζ : ContinuousOn ζ (Ioo 0 ε)) (hζ' : ∀ t ∈ Ioo 0 ε, ζ t ≠ ζ 0) :
      ContinuousOn (unitDirection ζ) (Ioo 0 r) := by
    have h1 : ContinuousOn (fun t => ζ t - ζ 0) (Ioo 0 r) := (hζ.mono hsub).sub continuousOn_const
    exact (h1.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (sub_ne_zero.2 (hζ' t (hsub ht)))).smul h1
  have hcont : ContinuousOn (fun q => (z q).im) (Ioo 0 r ×ˢ Ioo 0 r) :=
    Complex.continuous_im.comp_continuousOn (((hu hα hα').comp continuousOn_fst
      fun q (hq : q ∈ Ioo 0 r ×ˢ Ioo 0 r) => hq.1).mul (Complex.continuous_conj.comp_continuousOn
        ((hu hβ hβ').comp continuousOn_snd fun q (hq : q ∈ Ioo 0 r ×ˢ Ioo 0 r) => hq.2)))
  have hconn : IsPreconnected (Ioo 0 r ×ˢ Ioo 0 r) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hq₀ : (r / 2, r / 2) ∈ Ioo 0 r ×ˢ Ioo 0 r := by
    constructor <;> constructor <;> simp only <;> linarith
  rcases (hne _ hq₀).lt_or_gt with hq | hq
  · refine ⟨-sin θ, him.neg.congr' ?_⟩
    filter_upwards [hrmem] with q hq'
    have : (z q).im < 0 := by
      by_contra! hge
      obtain ⟨q', hq'', h0⟩ := hconn.intermediate_value hq₀ hq' hcont ⟨hq.le, hge⟩
      exact hne q' hq'' h0
    rw [abs_of_neg this, neg_neg]
  · refine ⟨sin θ, him.congr' ?_⟩
    filter_upwards [hrmem] with q hq'
    have : 0 < (z q).im := by
      by_contra! hge
      obtain ⟨q', hq'', h0⟩ := hconn.intermediate_value hq' hq₀ hcont ⟨hge, hq.le⟩
      exact hne q' hq'' h0
    rw [abs_of_pos this]

private theorem exists_tendsto_unitDirection_complex {ε : ℝ} (hε : 0 < ε) (h0 : α 0 = β 0)
    (hα : ContinuousOn α (Ioo 0 ε)) (hβ : ContinuousOn β (Ioo 0 ε))
    (hα' : ∀ t ∈ Ioo 0 ε, α t ≠ α 0) (hβ' : ∀ t ∈ Ioo 0 ε, β t ≠ β 0) (h : HasAngle α β θ) :
    ∃ u, Tendsto (unitDirection α) (𝓝[>] 0) (𝓝 u) := by
  obtain ⟨z₀, hz⟩ := exists_tendsto_mul_conj hε h0 hα hβ hα' hβ' h
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ρ hρ => ?_⟩)
  obtain ⟨δ, hδ, hδ'⟩ := eventually_prod_nhdsGT.1 (Metric.tendsto_nhds.1 hz (ρ / 2) (half_pos hρ))
  set r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have key : ∀ s ∈ Ioo 0 r, dist (unitDirection α s) (z₀ * unitDirection β (r / 2)) < ρ / 2 := by
    intro s hs
    have h1 := hδ' s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩ (r / 2)
      ⟨half_pos hr, (half_lt_self hr).trans_le (min_le_left _ _)⟩
    have h2 : ‖unitDirection β (r / 2)‖ = 1 := norm_unitDirection
      (hβ' _ ⟨half_pos hr, (half_lt_self hr).trans_le (min_le_right _ _)⟩)
    have h3 : starRingEnd ℂ (unitDirection β (r / 2)) * unitDirection β (r / 2) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
    rw [dist_eq_norm] at h1 ⊢
    calc ‖unitDirection α s - z₀ * unitDirection β (r / 2)‖
        = ‖(unitDirection α s * starRingEnd ℂ (unitDirection β (r / 2)) - z₀) *
            unitDirection β (r / 2)‖ := by
          congr 1; linear_combination (-unitDirection α s) * h3
      _ < ρ / 2 := by rw [norm_mul, h2, mul_one]; exact h1
  refine ⟨unitDirection α '' Ioo 0 r, image_mem_map (Ioo_mem_nhdsGT hr), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  calc _ ≤ _ := dist_triangle_right _ _ (z₀ * unitDirection β (r / 2))
    _ < ρ / 2 + ρ / 2 := add_lt_add (key s hs) (key t ht)
    _ = ρ := add_halves ρ

end Complex

/-- If the angle between two continuous curves in the plane exists, the unit vectors in the
directions of the curves converge. -/
theorem exists_tendsto_unitDirection (hV : Module.finrank ℝ V = 2) {ε : ℝ} (hε : 0 < ε)
    (h0 : γ 0 = η 0) (hγ : ContinuousOn γ (Ioo 0 ε)) (hη : ContinuousOn η (Ioo 0 ε))
    (hγ' : ∀ t ∈ Ioo 0 ε, γ t ≠ γ 0) (hη' : ∀ t ∈ Ioo 0 ε, η t ≠ η 0) (h : HasAngle γ η θ) :
    ∃ u, Tendsto (unitDirection γ) (𝓝[>] 0) (𝓝 u) := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by rw [hV]; norm_num)
  let e : V ≃ₗᵢ[ℝ] ℂ := (stdOrthonormalBasis ℝ V).equiv Complex.orthonormalBasisOneI (finCongr hV)
  have he (ζ : ℝ → V) : unitDirection (e ∘ ζ) = e ∘ unitDirection ζ := by
    funext t
    simp only [unitDirection, Function.comp_apply, ← map_sub, e.norm_map, map_smul]
  obtain ⟨u, hu⟩ := exists_tendsto_unitDirection_complex hε (congrArg e h0)
    (e.continuous.comp_continuousOn hγ) (e.continuous.comp_continuousOn hη)
    (fun t ht => e.injective.ne (hγ' t ht)) (fun t ht => e.injective.ne (hη' t ht))
    ((hasAngle_isometry_iff e.isometry).2 h)
  refine ⟨e.symm u, ((e.symm.continuous.tendsto u).comp hu).congr fun t => ?_⟩
  rw [Function.comp_apply, he, Function.comp_apply, e.symm_apply_apply]

/-- **In the plane the angle between two continuous curves exists if and only if both curves have a
tangent direction** at the common starting point: the unit vectors in the directions of `γ s - γ 0`
and `η t - η 0` converge. The curves do not return to the starting point near `0`. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, a form of Proposition 3.6.27.) -/
theorem exists_hasAngle_iff (hV : Module.finrank ℝ V = 2) {ε : ℝ} (hε : 0 < ε) (h0 : γ 0 = η 0)
    (hγ : ContinuousOn γ (Ioo 0 ε)) (hη : ContinuousOn η (Ioo 0 ε))
    (hγ' : ∀ t ∈ Ioo 0 ε, γ t ≠ γ 0) (hη' : ∀ t ∈ Ioo 0 ε, η t ≠ η 0) :
    (∃ θ, HasAngle γ η θ) ↔ (∃ u, Tendsto (unitDirection γ) (𝓝[>] 0) (𝓝 u)) ∧
      ∃ v, Tendsto (unitDirection η) (𝓝[>] 0) (𝓝 v) :=
  ⟨fun ⟨_, h⟩ => ⟨exists_tendsto_unitDirection hV hε h0 hγ hη hγ' hη' h,
    exists_tendsto_unitDirection hV hε h0.symm hη hγ hη' hγ' h.symm⟩, fun ⟨⟨_, hu⟩, _, hv⟩ =>
    ⟨_, hasAngle_of_tendsto_unitDirection h0 (eventually_of_mem (Ioo_mem_nhdsGT hε) hγ')
      (eventually_of_mem (Ioo_mem_nhdsGT hε) hη') hu hv⟩⟩

/-- If `‖γ t - γ 0‖ / t` converges to `1`, the unit vectors in the direction of `γ` converge if and
only if `γ` has a right derivative at `0`. -/
theorem exists_tendsto_unitDirection_iff (hγ : Tendsto (fun t => ‖γ t - γ 0‖ / t) (𝓝[>] 0) (𝓝 1)) :
    (∃ u, Tendsto (unitDirection γ) (𝓝[>] 0) (𝓝 u)) ↔ DifferentiableWithinAt ℝ γ (Ici 0) 0 := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope γ 0 t = (‖γ t - γ 0‖ / t) • unitDirection γ t := by
    filter_upwards [hγ.eventually_ne one_ne_zero] with t ht
    have h1 : ‖γ t - γ 0‖ ≠ 0 := fun h => ht (by rw [h, zero_div])
    rw [slope_def_module, sub_zero, unitDirection, smul_smul]
    congr 1
    field_simp
  constructor
  · rintro ⟨u, hu⟩
    have h1 := (hγ.smul hu).congr' (hs.mono fun t ht => ht.symm)
    exact (hasDerivWithinAt_Ioi_iff_Ici.1 ((hasDerivWithinAt_iff_tendsto_slope'
      self_notMem_Ioi).2 h1)).differentiableWithinAt
  · intro h
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hasDerivWithinAt_Ioi_iff_Ici.2 h.hasDerivWithinAt)
    refine ⟨(1 : ℝ)⁻¹ • derivWithin γ (Ici 0) 0,
      ((hγ.inv₀ one_ne_zero).smul h1).congr' ?_⟩
    filter_upwards [hs, hγ.eventually_ne one_ne_zero] with t ht ht'
    rw [ht, smul_smul, inv_mul_cancel₀ ht', one_smul]

/-- **Angles and derivatives in the plane** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, a form of Proposition 3.6.27): let `γ` and `η` be continuous plane curves with a
common starting point such that `‖γ s - γ 0‖ / s` and `‖η t - η 0‖ / t` converge to `1`. The angle
between them exists if and only if both have a right derivative at `0`. -/
theorem exists_hasAngle_iff_differentiableWithinAt (hV : Module.finrank ℝ V = 2) {ε : ℝ}
    (hε : 0 < ε) (h0 : γ 0 = η 0) (hγ : ContinuousOn γ (Ioo 0 ε)) (hη : ContinuousOn η (Ioo 0 ε))
    (hγ' : Tendsto (fun t => ‖γ t - γ 0‖ / t) (𝓝[>] 0) (𝓝 1))
    (hη' : Tendsto (fun t => ‖η t - η 0‖ / t) (𝓝[>] 0) (𝓝 1)) :
    (∃ θ, HasAngle γ η θ) ↔ DifferentiableWithinAt ℝ γ (Ici 0) 0 ∧
      DifferentiableWithinAt ℝ η (Ici 0) 0 := by
  have key {ζ : ℝ → V} (hζ : Tendsto (fun t => ‖ζ t - ζ 0‖ / t) (𝓝[>] 0) (𝓝 1)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ζ t ≠ ζ 0 :=
    (hζ.eventually_ne one_ne_zero).mono fun t ht h => ht (by rw [h, sub_self, norm_zero, zero_div])
  obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((key hγ').and (key hη'))
  have hr : 0 < min ε δ := lt_min hε hδ
  have hsub₁ : Ioo 0 (min ε δ) ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
  have hsub₂ : Ioo 0 (min ε δ) ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (min_le_right _ _)
  rw [exists_hasAngle_iff hV hr h0 (hγ.mono hsub₁) (hη.mono hsub₁) (fun t ht => (h1 (hsub₂ ht)).1)
    (fun t ht => (h1 (hsub₂ ht)).2), exists_tendsto_unitDirection_iff hγ',
    exists_tendsto_unitDirection_iff hη']

/-! ### A curve without a direction -/

/-- The logarithmic spiral `t ↦ t * exp (i log t)`. -/
noncomputable def logarithmicSpiral (t : ℝ) : ℂ := t * Complex.exp (Real.log t * Complex.I)

theorem norm_logarithmicSpiral (t : ℝ) : ‖logarithmicSpiral t‖ = |t| := by
  rw [logarithmicSpiral, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem logarithmicSpiral_zero : logarithmicSpiral 0 = 0 := by simp [logarithmicSpiral]

theorem continuous_logarithmicSpiral : Continuous logarithmicSpiral := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, logarithmicSpiral_zero]
    refine squeeze_zero_norm (fun s => (norm_logarithmicSpiral s).le) ?_
    simpa using (continuous_abs (G := ℝ)).tendsto 0
  · exact Complex.continuous_ofReal.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_log ht)).mul continuousAt_const))

/-- **A curve without a direction** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 3.6.40 (i)): the logarithmic spiral does not form an angle with itself at `0`. -/
theorem not_hasAngle_logarithmicSpiral (θ : ℝ) :
    ¬ HasAngle logarithmicSpiral logarithmicSpiral θ := by
  intro h
  have h0 := h.self_eq_zero
  subst h0
  obtain ⟨δ, hδ, h1⟩ := eventually_prod_nhdsGT.1 ((tendsto_order.1 h).2 π pi_pos)
  have he : exp (-π) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith [pi_pos])
  have hd : 0 < δ / 2 := half_pos hδ
  have hd' : 0 < exp (-π) * (δ / 2) := mul_pos (exp_pos _) hd
  have h2 := h1 (δ / 2) ⟨hd, by linarith⟩ (exp (-π) * (δ / 2)) ⟨hd', by nlinarith⟩
  have hne {t : ℝ} (ht : 0 < t) : logarithmicSpiral t ≠ logarithmicSpiral 0 := by
    rw [logarithmicSpiral_zero, ← norm_pos_iff, norm_logarithmicSpiral]
    exact abs_pos.2 ht.ne'
  have h3 : logarithmicSpiral (exp (-π) * (δ / 2)) = (-exp (-π) : ℝ) • logarithmicSpiral (δ / 2) :=
    by
    rw [logarithmicSpiral, logarithmicSpiral, log_mul (exp_pos _).ne' hd.ne', log_exp,
      Complex.real_smul]
    push_cast
    rw [add_mul, Complex.exp_add, neg_mul, Complex.exp_neg (π * Complex.I), Complex.exp_pi_mul_I]
    ring
  rw [compAngleAt_eq_angle rfl (hne hd) (hne hd')] at h2
  simp only [logarithmicSpiral_zero, sub_zero, h3] at h2
  rw [angle_smul_right_of_neg _ _ (neg_neg_of_pos (exp_pos _)), angle_self_neg_of_ne_zero] at h2
  · exact lt_irrefl _ h2
  · rw [← logarithmicSpiral_zero]; exact hne hd

/-! ### The derivative of the distance from a point -/

/-- **The derivative of the distance from a point** along a differentiable curve in an inner product
space (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.5.1): if `γ`
has the derivative `v` at `t` and `γ t ≠ p`, the derivative of `d(γ t, p)` is `-‖v‖ cos α`, where
  `α`
is the angle between `v` and the vector from `γ t` to `p`. -/
theorem hasDerivWithinAt_dist_of_inner {p v : V} {S : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ v S t)
    (hp : γ t ≠ p) :
    HasDerivWithinAt (fun t => dist (γ t) p) (-(‖v‖ * cos (angle v (p - γ t)))) S t := by
  have h0 : 0 < ‖γ t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have h1 := (hγ.sub_const p).norm_sq.sqrt (by positivity)
  simp only [sqrt_sq (norm_nonneg _)] at h1
  simp only [dist_eq_norm]
  refine h1.congr_deriv ?_
  have h2 := cos_angle_mul_norm_mul_norm v (p - γ t)
  rw [← neg_sub (γ t) p, norm_neg, inner_neg_right, real_inner_comm] at h2
  rw [← neg_sub (γ t) p, div_eq_iff (by positivity)]
  linear_combination 2 * h2

end TopComb.MetricAngles
