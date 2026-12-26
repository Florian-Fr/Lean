module

public import TopComb.MetricCones.Spheres
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The model space of constant curvature in exponential coordinates

Let `V` be a real inner product space, thought of as the tangent space of the model space of
curvature `κ` at a point `o`. For vectors `u` and `v` let `modelDist κ u v` be the distance of
`exp_o u` and `exp_o v`, that is, the third side of the triangle in the plane of curvature `κ` with
the sides `‖u‖`, `‖v‖` and the angle between `u` and `v`. The model space is the `κ`-cone over the
unit sphere of `V` (`TopComb.MetricCones.KCone`), and `modelPoint κ v` is the point `exp_o v`.

With `q(v) = sn ‖v‖ / ‖v‖` (`radialFactor`) the law of cosines has the form
(`four_mul_hav_modelDist`)

`4 hav (modelDist κ u v) = 4 hav (‖u‖ - ‖v‖) + q(u) q(v) (‖u - v‖² - (‖u‖ - ‖v‖)²)`.

It follows that `modelDist κ` has the metric differential `modelSq κ x` at `x`: for `v`, `w` near
`x` the number `modelDist κ v w ^ 2` is `modelSq κ x (v - w)` up to an error that is small compared
with `‖v - w‖ ^ 2`. Here

`modelSq κ x z = (1 - q(x)²) (⟪x, z⟫ / ‖x‖)² + q(x)² ‖z‖²`

is the metric of the model space in geodesic polar coordinates.

## Main definitions

* `modelDist κ u v`, `modelPoint κ v`, `radialFactor κ v`, `modelSq κ x z`.
* `HasMetricDifferentialAt d Q x`: near `x` the square of `d v w` is `Q (v - w)` up to
  `o(‖v - w‖ ^ 2)`.

## Main results

* `dist_modelPoint`, `exists_modelPoint_eq`: the model space in exponential coordinates.
* `tendsto_of_tendsto_modelDist`: convergence for `modelDist κ` implies convergence in `V`.
* `hasMetricDifferentialAt_modelDist`: the metric differential of the model space.
* `HasMetricDifferentialAt.eventually_le`, `HasMetricDifferentialAt.le_of_eventually_le`: comparison
  of two distances and of their metric differentials.
-/

@[expose] public section

open Real Set Filter Topology Asymptotics InnerProductGeometry TauCeti TopComb.LengthSpaces
open TopComb.MetricCones TopComb.Discontinuity
open scoped RealInnerProductSpace

noncomputable section

namespace TopComb.RiemannianCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {κ : ℝ} {u v w x z : V}

/-! ### The model space in exponential coordinates -/

/-- The distance of `exp_o u` and `exp_o v` in the model space of curvature `κ`: the side opposite
the angle between `u` and `v` in the triangle with the sides `‖u‖` and `‖v‖` in the plane of
curvature `κ`. -/
def modelDist (κ : ℝ) (u v : V) : ℝ := sideDist κ ‖u‖ ‖v‖ (angle u v)

/-- The point `exp_o v` of the model space of curvature `κ`, that is, of the `κ`-cone over the unit
sphere of the tangent space `V` at `o`. -/
def modelPoint (κ : ℝ) (v : V) : KCone κ (AngSphere V) :=
  open Classical in if h : v = 0 then KCone.apex else KCone.mk κ ‖v‖ (AngSphere.normalize v h)

/-- The factor `sn ‖v‖ / ‖v‖` by which the exponential map of the model space stretches vectors
orthogonal to `v`; it is `1` for `v = 0`. -/
def radialFactor (κ : ℝ) (v : V) : ℝ := curvatureSine (κ * ‖v‖ ^ 2) 1

theorem modelDist_nonneg (κ : ℝ) (u v : V) : 0 ≤ modelDist κ u v := sideDist_nonneg _ _ _ _

theorem sqrt_mul_modelDist_le (κ : ℝ) (u v : V) : √κ * modelDist κ u v ≤ π :=
  sqrt_mul_sideDist_le _ _ _ _

theorem modelDist_comm (κ : ℝ) (u v : V) : modelDist κ u v = modelDist κ v u := by
  rw [modelDist, sideDist_comm, angle_comm, modelDist]

theorem modelDist_le_add (hu : √κ * ‖u‖ ≤ π) (hv : √κ * ‖v‖ ≤ π) :
    modelDist κ u v ≤ ‖u‖ + ‖v‖ :=
  sideDist_le_add (norm_nonneg u) hu (norm_nonneg v) hv _

theorem abs_norm_sub_norm_le_modelDist (hu : √κ * ‖u‖ ≤ π) (hv : √κ * ‖v‖ ≤ π) :
    |‖u‖ - ‖v‖| ≤ modelDist κ u v :=
  abs_sub_le_sideDist (norm_nonneg u) hu (norm_nonneg v) hv _

theorem modelDist_zero_left (hv : √κ * ‖v‖ ≤ π) : modelDist κ 0 v = ‖v‖ := by
  rw [modelDist, sideDist_of_mul_eq_zero (norm_nonneg _) (by simp [pi_pos.le]) (norm_nonneg _) hv
    (by simp), norm_zero, zero_sub, abs_neg, abs_norm]

theorem modelPoint_zero : modelPoint κ (0 : V) = KCone.apex := by simp [modelPoint]

theorem modelPoint_of_ne_zero (h : v ≠ 0) :
    modelPoint κ v = KCone.mk κ ‖v‖ (AngSphere.normalize v h) := by simp [modelPoint, h]

theorem radius_modelPoint (hv : √κ * ‖v‖ ≤ π) : KCone.radius (modelPoint κ v) = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | h
  · rw [modelPoint_zero, norm_zero, KCone.radius_eq_zero_iff]
  · rw [modelPoint_of_ne_zero h, KCone.radius_mk (norm_nonneg v) hv]

/-- `modelDist κ` is the distance of the model space. -/
theorem dist_modelPoint (hu : √κ * ‖u‖ ≤ π) (hv : √κ * ‖v‖ ≤ π) :
    dist (modelPoint κ u) (modelPoint κ v) = modelDist κ u v := by
  rcases eq_or_ne u 0 with rfl | h
  · rw [modelPoint_zero, modelDist_zero_left hv]; exact radius_modelPoint hv
  rcases eq_or_ne v 0 with rfl | h'
  · rw [modelPoint_zero, modelDist_comm, modelDist_zero_left hu, dist_comm]
    exact radius_modelPoint hu
  rw [modelPoint_of_ne_zero h, modelPoint_of_ne_zero h', KCone.dist_mk_mk (norm_nonneg u) hu
    (norm_nonneg v) hv, modelDist, angDist_angSphere, AngSphere.dist_eq_angle,
    AngSphere.coe_normalize, AngSphere.coe_normalize,
    angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 h)),
    angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 h'))]

/-- Every point of the model space is `exp_o v` for a vector `v` whose norm is the distance from
`o`. -/
theorem exists_modelPoint_eq [Nontrivial V] (p : KCone κ (AngSphere V)) :
    ∃ v : V, ‖v‖ = KCone.radius p ∧ modelPoint κ v = p := by
  obtain ⟨e, he⟩ := KCone.exists_eq_mk p
  have hr := KCone.radius_nonneg p
  have hn : ‖KCone.radius p • (e : V)‖ = KCone.radius p := by
    rw [norm_smul, AngSphere.coe_norm, mul_one, Real.norm_of_nonneg hr]
  refine ⟨KCone.radius p • (e : V), hn, ?_⟩
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul, modelPoint_zero]
    exact (KCone.radius_eq_zero_iff.1 h0.symm).symm
  have hne : KCone.radius p • (e : V) ≠ 0 := smul_ne_zero h0.ne' e.coe_ne_zero
  rw [modelPoint_of_ne_zero hne, hn]
  conv_rhs => rw [he]
  congr 1
  ext
  rw [AngSphere.coe_normalize, hn, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-! ### The law of cosines -/

omit [InnerProductSpace ℝ V] in
theorem norm_mul_radialFactor (κ : ℝ) (v : V) :
    ‖v‖ * radialFactor κ v = curvatureSine κ ‖v‖ := by
  rcases eq_or_ne ‖v‖ 0 with h | h
  · rw [h, zero_mul, curvatureSine_zero_right]
  have h1 := curvatureSine_div_sq_mul (κ * ‖v‖ ^ 2) ‖v‖ 1
  rw [mul_div_assoc, div_self (pow_ne_zero 2 h), mul_one, mul_one] at h1
  exact h1.symm

omit [InnerProductSpace ℝ V] in
theorem radialFactor_zero (κ : ℝ) : radialFactor κ (0 : V) = 1 := by simp [radialFactor]

omit [InnerProductSpace ℝ V] in
theorem radialFactor_pos (hv : √κ * ‖v‖ < π) : 0 < radialFactor κ v := by
  rcases eq_or_ne v 0 with rfl | h
  · rw [radialFactor_zero]; exact one_pos
  · have h1 := norm_mul_radialFactor κ v
    have h2 := sn_pos (norm_pos_iff.2 h) hv
    exact pos_of_mul_pos_right (h1 ▸ h2) (norm_nonneg v)

theorem continuous_curvatureSine_mul_sq (κ : ℝ) :
    Continuous fun r : ℝ ↦ curvatureSine (κ * r ^ 2) 1 := by
  rw [continuous_iff_continuousAt]
  intro r
  have h2 : ∀ s : ℝ, s ≠ 0 → curvatureSine (κ * s ^ 2) 1 = curvatureSine κ s / s := by
    intro s hs
    have h1 := curvatureSine_div_sq_mul (κ * s ^ 2) s 1
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hs), mul_one, mul_one] at h1
    rw [h1, mul_div_cancel_left₀ _ hs]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [continuousAt_iff_punctured_nhds]
    have h3 := tendsto_curvatureSine_div_zero κ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      curvatureSine_zero_left]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h2 s hs).symm
  · have h3 : ContinuousAt (fun s ↦ curvatureSine κ s / s) r :=
      (contDiff_curvatureSine κ).continuous.continuousAt.div continuousAt_id hr
    refine h3.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs using (h2 s hs).symm

omit [InnerProductSpace ℝ V] in
theorem continuous_radialFactor (κ : ℝ) : Continuous (radialFactor κ : V → ℝ) :=
  (continuous_curvatureSine_mul_sq κ).comp continuous_norm

/-- **The law of cosines in exponential coordinates.** -/
theorem four_mul_hav_modelDist (hu : √κ * ‖u‖ ≤ π) (hv : √κ * ‖v‖ ≤ π) :
    4 * hav κ (modelDist κ u v) = 4 * hav κ (‖u‖ - ‖v‖) +
      radialFactor κ u * radialFactor κ v * (‖u - v‖ ^ 2 - (‖u‖ - ‖v‖) ^ 2) := by
  have h1 : sin (angle u v / 2) ^ 2 = (1 - cos (angle u v)) / 2 := by
    have := Real.cos_two_mul_eq_one_sub (angle u v / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    linarith
  rw [modelDist, hav_sideDist (norm_nonneg u) hu (norm_nonneg v) hv, h1,
    ← norm_mul_radialFactor, ← norm_mul_radialFactor, norm_sub_sq_real]
  have h := cos_angle_mul_norm_mul_norm u v
  linear_combination 2 * radialFactor κ u * radialFactor κ v * (-h)

theorem modelDist_self (hv : √κ * ‖v‖ ≤ π) : modelDist κ v v = 0 := by
  rw [← dist_modelPoint hv hv, dist_self]

/-- Convergence in the model space implies convergence of the tangent vectors. -/
theorem tendsto_of_tendsto_modelDist {ι : Type*} {l : Filter ι} {f : ι → V}
    (hx : √κ * ‖x‖ < π) (hf : ∀ᶠ i in l, √κ * ‖f i‖ ≤ π)
    (h : Tendsto (fun i ↦ modelDist κ (f i) x) l (𝓝 0)) : Tendsto f l (𝓝 x) := by
  have h1 : Tendsto (fun i ↦ ‖f i‖ - ‖x‖) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hf] with i hi using abs_norm_sub_norm_le_modelDist hi hx.le
  have h2 : Tendsto (fun i ↦ ‖f i‖) l (𝓝 ‖x‖) := by simpa using h1.add_const ‖x‖
  have h3 : Tendsto (fun i ↦ radialFactor κ (f i) * radialFactor κ x) l
      (𝓝 (radialFactor κ x * radialFactor κ x)) :=
    (((continuous_curvatureSine_mul_sq κ).tendsto ‖x‖).comp h2).mul_const _
  have hq : radialFactor κ x * radialFactor κ x ≠ 0 :=
    mul_ne_zero (radialFactor_pos hx).ne' (radialFactor_pos hx).ne'
  have h4 : Tendsto (fun i ↦ (‖f i‖ - ‖x‖) ^ 2 + (4 * hav κ (modelDist κ (f i) x) -
      4 * hav κ (‖f i‖ - ‖x‖)) / (radialFactor κ (f i) * radialFactor κ x)) l (𝓝 0) := by
    have h5 : hav κ 0 = 0 := by simp [hav]
    have h6 := (((continuous_hav κ).tendsto 0).comp h).const_mul 4
    have h7 := (((continuous_hav κ).tendsto 0).comp h1).const_mul 4
    simpa [h5] using (h1.pow 2).add ((h6.sub h7).div h3 hq)
  have h5 : Tendsto (fun i ↦ ‖f i - x‖ ^ 2) l (𝓝 0) := by
    refine h4.congr' ?_
    filter_upwards [hf, h3.eventually_ne hq] with i hi hqi
    rw [four_mul_hav_modelDist hi hx.le, add_sub_cancel_left, mul_div_cancel_left₀ _ hqi]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h6 := h5.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h6

/-! ### Metric differentials -/

/-- **The metric differential.** The function `d` of two vectors has the metric differential `Q` at
`x` if `d v w ^ 2 = Q (v - w) + o(‖v - w‖ ^ 2)` for `v, w → x`. For the distance of a Riemannian
manifold in coordinates, `Q` is the square of the norm of tangent vectors at `x`. -/
def HasMetricDifferentialAt (d : V → V → ℝ) (Q : V → ℝ) (x : V) : Prop :=
  (fun p : V × V ↦ d p.1 p.2 ^ 2 - Q (p.1 - p.2)) =o[𝓝 (x, x)] fun p ↦ ‖p.1 - p.2‖ ^ 2

omit [InnerProductSpace ℝ V] in
/-- If the metric differentials of `d` and `d'` at `x` satisfy `Q ≤ Q'`, and `Q'` is not degenerate,
then `d ≤ (1 + ε) d'` near `x`. -/
theorem HasMetricDifferentialAt.eventually_le {d d' : V → V → ℝ} {Q Q' : V → ℝ}
    (h : HasMetricDifferentialAt d Q x) (h' : HasMetricDifferentialAt d' Q' x)
    (hd' : ∀ v w, 0 ≤ d' v w) (hQ : ∀ z, Q z ≤ Q' z) {c : ℝ} (hc : 0 < c)
    (hcQ : ∀ z, c * ‖z‖ ^ 2 ≤ Q' z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : V × V in 𝓝 (x, x), d p.1 p.2 ≤ (1 + ε) * d' p.1 p.2 := by
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, 2 * η ≤ c ∧ 4 * η ≤ ε * c :=
    ⟨min (c / 2) (ε * c / 4), by positivity, by linarith [min_le_left (c / 2) (ε * c / 4)],
      by linarith [min_le_right (c / 2) (ε * c / 4)]⟩
  filter_upwards [h.def hη, h'.def hη] with p h1 h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1 h2
  set n := ‖p.1 - p.2‖ ^ 2
  have hn : 0 ≤ n := by positivity
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  have h5 := hQ (p.1 - p.2)
  have h6 := hcQ (p.1 - p.2)
  have h0 := hd' p.1 p.2
  have h7 : c / 2 * n ≤ d' p.1 p.2 ^ 2 := by nlinarith
  have h8 : 2 * η * n ≤ ε * d' p.1 p.2 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h7 hε.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h9 : 0 ≤ (ε + ε ^ 2) * d' p.1 p.2 ^ 2 := by positivity
  nlinarith

/-- If `d ≤ d'` near `x`, then the metric differentials satisfy `Q ≤ Q'`. -/
theorem HasMetricDifferentialAt.le_of_eventually_le {d d' : V → V → ℝ} {Q Q' : V → ℝ}
    (h : HasMetricDifferentialAt d Q x) (h' : HasMetricDifferentialAt d' Q' x)
    (hd : ∀ v w, 0 ≤ d v w) (hQ : ∀ (t : ℝ) z, Q (t • z) = t ^ 2 * Q z)
    (hQ' : ∀ (t : ℝ) z, Q' (t • z) = t ^ 2 * Q' z)
    (hle : ∀ᶠ p : V × V in 𝓝 (x, x), d p.1 p.2 ≤ d' p.1 p.2) (z : V) : Q z ≤ Q' z := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ > 0, 2 * δ * ‖z‖ ^ 2 ≤ η := by
    refine ⟨η / (2 * (‖z‖ ^ 2 + 1)), by positivity, ?_⟩
    have : 2 * (η / (2 * (‖z‖ ^ 2 + 1))) * ‖z‖ ^ 2 = η * (‖z‖ ^ 2 / (‖z‖ ^ 2 + 1)) := by
      field_simp
    rw [this]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))
  have hc : Tendsto (fun t : ℝ ↦ (x + t • z, x)) (𝓝[>] 0) (𝓝 (x, x)) := by
    have h1 : Continuous fun t : ℝ ↦ (x + t • z, x) := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ :=
    ((hc.eventually ((h.def hδ).and (h'.def hδ) |>.and hle)).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  simp only [add_sub_cancel_left, hQ, hQ', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1 h2 h3
  rw [abs_of_nonneg (show 0 ≤ t ^ 2 * ‖z‖ ^ 2 by positivity)] at h1 h2
  have h4 := (abs_le.1 h1).1
  have h5 := (abs_le.1 h2).2
  have h6 := pow_le_pow_left₀ (hd _ _) h3 2
  have h7 : t ^ 2 * Q z ≤ t ^ 2 * (Q' z + 2 * δ * ‖z‖ ^ 2) := by nlinarith
  exact (le_of_mul_le_mul_left h7 (by positivity)).trans (by linarith)

/-! ### The metric differential of the model space -/

/-- The metric of the model space of curvature `κ` in geodesic polar coordinates, at `x` on the
tangent vector `z`. -/
def modelSq (κ : ℝ) (x z : V) : ℝ :=
  (1 - radialFactor κ x ^ 2) * (⟪x, z⟫ / ‖x‖) ^ 2 + radialFactor κ x ^ 2 * ‖z‖ ^ 2

theorem modelSq_smul (κ : ℝ) (x : V) (t : ℝ) (z : V) :
    modelSq κ x (t • z) = t ^ 2 * modelSq κ x z := by
  simp only [modelSq, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem modelSq_zero_left (κ : ℝ) (z : V) : modelSq κ 0 z = ‖z‖ ^ 2 := by
  simp [modelSq, radialFactor_zero]

theorem inner_div_norm_sq_le (x z : V) : (⟪x, z⟫ / ‖x‖) ^ 2 ≤ ‖z‖ ^ 2 := by
  rcases eq_or_ne ‖x‖ 0 with h | h
  · rw [h, div_zero, zero_pow two_ne_zero]; positivity
  rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by rw [mul_comm]; exact abs_real_inner_le_norm x z) 2

/-- The metric of the model space as the sum of the radial and the angular part. -/
theorem modelSq_eq (hx : x ≠ 0) (κ : ℝ) (z : V) : modelSq κ x z =
    ⟪z, x⟫ ^ 2 / ‖x‖ ^ 2 +
      curvatureSine (κ * ‖x‖ ^ 2) 1 ^ 2 * ‖z - (⟪z, x⟫ / ‖x‖ ^ 2) • x‖ ^ 2 := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ‖z - (⟪z, x⟫ / ‖x‖ ^ 2) • x‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, x⟫ ^ 2 / ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [h1, modelSq, radialFactor, real_inner_comm]
  ring

/-- The metric of the model space is not degenerate at distances less than `π / √κ`. -/
theorem exists_mul_norm_sq_le_modelSq (hx : √κ * ‖x‖ < π) :
    ∃ c > 0, ∀ z, c * ‖z‖ ^ 2 ≤ modelSq κ x z := by
  have hq := radialFactor_pos hx
  refine ⟨min 1 (radialFactor κ x ^ 2), lt_min one_pos (pow_pos hq 2), fun z ↦ ?_⟩
  have h1 := inner_div_norm_sq_le x z
  have h2 : 0 ≤ (⟪x, z⟫ / ‖x‖) ^ 2 := by positivity
  rw [modelSq]
  rcases le_total 1 (radialFactor κ x ^ 2) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

private theorem isLittleO_four_mul_hav (κ : ℝ) :
    (fun r : ℝ ↦ 4 * hav κ r - r ^ 2) =o[𝓝 0] fun r ↦ r ^ 2 := by
  have h1 : (fun r : ℝ ↦ (curvatureSine (κ * (r / 2) ^ 2) 1 ^ 2 - 1) * r ^ 2) =o[𝓝 0]
      fun r ↦ 1 * r ^ 2 := by
    refine IsLittleO.mul_isBigO ?_ (isBigO_refl _ _)
    rw [isLittleO_one_iff]
    have h2 : Continuous fun r : ℝ ↦ curvatureSine (κ * (r / 2) ^ 2) 1 ^ 2 - 1 :=
      (((continuous_curvatureSine_mul_sq κ).comp (continuous_id.div_const 2)).pow 2).sub
        continuous_const
    simpa using h2.tendsto 0
  refine (h1.congr_right fun r ↦ one_mul _).congr_left fun r ↦ ?_
  have h2 := norm_mul_radialFactor κ (|r / 2|)
  rw [radialFactor, Real.norm_eq_abs, abs_abs, sq_abs] at h2
  rw [show hav κ r = curvatureSine κ |r / 2| ^ 2 by
    rw [← hav_abs, hav, abs_div, abs_two], ← h2, mul_pow, sq_abs]
  ring

/-- **The metric differential of the model space** is its metric in geodesic polar coordinates. -/
theorem hasMetricDifferentialAt_modelDist (hx : √κ * ‖x‖ < π) :
    HasMetricDifferentialAt (modelDist κ) (modelSq κ x) x := by
  set l : Filter (V × V) := 𝓝 (x, x)
  set n : V × V → ℝ := fun p ↦ ‖p.1 - p.2‖ ^ 2
  set ρ : V × V → ℝ := fun p ↦ ‖p.1‖ - ‖p.2‖
  set q : V × V → ℝ := fun p ↦ radialFactor κ p.1 * radialFactor κ p.2
  have hball : ∀ᶠ p : V × V in l, √κ * ‖p.1‖ ≤ π ∧ √κ * ‖p.2‖ ≤ π := by
    have h1 : ContinuousAt (fun p : V × V ↦ √κ * ‖p.1‖) (x, x) := by fun_prop
    have h2 : ContinuousAt (fun p : V × V ↦ √κ * ‖p.2‖) (x, x) := by fun_prop
    filter_upwards [h1.eventually_lt_const hx, h2.eventually_lt_const hx] with p a b
      using ⟨a.le, b.le⟩
  have hρn : (fun p ↦ ρ p ^ 2) =O[l] n := by
    refine isBigO_of_le _ fun p ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have hρ0 : Tendsto ρ l (𝓝 0) := by
    have h1 : Continuous ρ := by fun_prop
    simpa [ρ] using h1.tendsto (x, x)
  have hq : Tendsto (fun p ↦ q p - radialFactor κ x ^ 2) l (𝓝 0) := by
    have h1 : Continuous fun p : V × V ↦ q p - radialFactor κ x ^ 2 :=
      (((continuous_radialFactor κ).comp continuous_fst).mul
        ((continuous_radialFactor κ).comp continuous_snd)).sub continuous_const
    have h2 := h1.tendsto (x, x)
    rwa [show q (x, x) - radialFactor κ x ^ 2 = 0 by simp only [q]; ring] at h2
  -- the four parts of the error
  have e1 : (fun p ↦ 4 * hav κ (ρ p) - ρ p ^ 2) =o[l] n :=
    ((isLittleO_four_mul_hav κ).comp_tendsto hρ0).trans_isBigO hρn
  have e2 : (fun p ↦ (q p - radialFactor κ x ^ 2) * n p) =o[l] n := by
    simpa using ((isLittleO_one_iff ℝ).2 hq).mul_isBigO (isBigO_refl n l)
  have e3 : (fun p ↦ (q p - radialFactor κ x ^ 2) * ρ p ^ 2) =o[l] n := by
    simpa using ((isLittleO_one_iff ℝ).2 hq).mul_isBigO hρn
  have e4 : (fun p ↦ (1 - radialFactor κ x ^ 2) * (ρ p ^ 2 - (⟪x, p.1 - p.2⟫ / ‖x‖) ^ 2)) =o[l]
      n := by
    rcases eq_or_ne x 0 with h0 | h0
    · simp only [h0, radialFactor_zero, one_pow, sub_self, zero_mul]
      exact isLittleO_zero _ _
    refine IsLittleO.const_mul_left ?_ _
    have h1 : (fun p : V × V ↦ ρ p - ⟪x, p.1 - p.2⟫ / ‖x‖) =o[l] fun p ↦ p.1 - p.2 := by
      have h2 := (hasStrictFDerivAt_norm_sq x).sqrt (by simpa using h0)
      have h3 := h2.isLittleO
      simp only [Real.sqrt_sq (norm_nonneg _)] at h3
      refine h3.congr_left fun p ↦ ?_
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      simp [ρ]
      field_simp
    have h2 : (fun p : V × V ↦ ρ p + ⟪x, p.1 - p.2⟫ / ‖x‖) =O[l] fun p ↦ p.1 - p.2 := by
      refine IsBigO.add (isBigO_of_le _ fun p ↦ abs_norm_sub_norm_le _ _) ?_
      refine isBigO_of_le _ fun p ↦ ?_
      exact abs_le_of_sq_le_sq (inner_div_norm_sq_le x _) (norm_nonneg _) |> fun h ↦ h
    have h3 : (fun p : V × V ↦ (ρ p - ⟪x, p.1 - p.2⟫ / ‖x‖) * (ρ p + ⟪x, p.1 - p.2⟫ / ‖x‖)) =o[l]
        fun p ↦ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ := h1.norm_right.mul_isBigO h2.norm_right
    refine (h3.trans_isBigO ?_).congr_left fun p ↦ by ring
    exact isBigO_of_le _ fun p ↦ by simp [n, sq]
  have h1 : (fun p : V × V ↦ 4 * hav κ (modelDist κ p.1 p.2) - modelSq κ x (p.1 - p.2)) =o[l]
      n := by
    refine (((e1.add e2).sub e3).add e4).congr' ?_ EventuallyEq.rfl
    filter_upwards [hball] with p hp
    rw [four_mul_hav_modelDist hp.1 hp.2, modelSq]
    simp only [q, ρ, n]
    ring
  have h2 : (fun p : V × V ↦ modelSq κ x (p.1 - p.2)) =O[l] n := by
    refine IsBigO.of_bound (|1 - radialFactor κ x ^ 2| + radialFactor κ x ^ 2)
      (Eventually.of_forall fun p ↦ ?_)
    rw [modelSq, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ n p by positivity)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (⟪x, p.1 - p.2⟫ / ‖x‖)),
      abs_of_nonneg (show 0 ≤ radialFactor κ x ^ 2 * ‖p.1 - p.2‖ ^ 2 by positivity), add_mul]
    gcongr
    exact inner_div_norm_sq_le x _
  have h3 : (fun p : V × V ↦ 4 * hav κ (modelDist κ p.1 p.2)) =O[l] n := by
    simpa using h1.isBigO.add h2
  have h4 : Tendsto (fun p : V × V ↦ modelDist κ p.1 p.2) l (𝓝 0) := by
    have h5 : Tendsto (fun p : V × V ↦ 4 * hav κ (modelDist κ p.1 p.2)) l (𝓝 0) := by
      refine h3.trans_tendsto ?_
      have h6 : Continuous n := by fun_prop
      simpa [n] using h6.tendsto (x, x)
    have h6 : Tendsto (fun p : V × V ↦ hav κ (modelDist κ p.1 p.2)) l (𝓝 0) := by
      simpa using h5.const_mul (1 / 4 : ℝ)
    have h7 := ((continuous_havInv κ).tendsto 0).comp h6
    have h8 : havInv κ 0 = 0 := by
      have := havInv_hav (κ := κ) le_rfl (by simp [pi_pos.le])
      simpa [hav] using this
    rw [h8] at h7
    exact h7.congr fun p ↦ havInv_hav (modelDist_nonneg _ _ _) (sqrt_mul_modelDist_le _ _ _)
  have h5 : (fun p : V × V ↦ modelDist κ p.1 p.2 ^ 2 - 4 * hav κ (modelDist κ p.1 p.2)) =o[l]
      n := by
    have h6 : (fun r : ℝ ↦ r ^ 2 - 4 * hav κ r) =o[𝓝 0] fun r ↦ 4 * hav κ r :=
      (show (fun r ↦ 4 * hav κ r) ~[𝓝 0] fun r ↦ r ^ 2 from isLittleO_four_mul_hav κ).symm.isLittleO
    exact (h6.comp_tendsto h4).trans_isBigO h3
  exact (h5.add h1).congr_left fun p ↦ by ring

end TopComb.RiemannianCurvature
