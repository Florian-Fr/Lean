module

public import TopComb.AlexandrovVolume.Overview
public import TopComb.Globalization.Diameter

/-!
# Chapter 10, Section 6: dimension and volume

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 369–372: 10.6.1–10.6.6.

Spaces of curvature at least `κ` are length spaces with the comparison near every point, the notion
`TopComb.LengthSpaces.CurvatureGE κ X`; no convention on one-dimensional spaces is needed for the
statements on dimensions. Alexandrov spaces are the spaces with `IsAlexandrov κ X`. For complete
locally compact length spaces this means curvature at least `κ` together with the convention on
p. 351, see `MetricGeometry.definition_alexandrov_space_local`.

The `n`-dimensional Hausdorff measure `μ_n` is `μHE[n]`, normalized such that the unit cube of `ℝⁿ`
has measure `1`. Its values are in `[0, ∞]`. The number `modelVolume κ n r` is the volume of a ball
of radius `r` in the `n`-dimensional space form of curvature `κ`, see `space_form_volume`.
-/

@[expose] public section

open Real Set Metric MeasureTheory Measure TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.AlexandrovVolume TopComb.Globalization TopComb.Discontinuity TopComb.MetricConvergence
open TopComb (HyperbolicSpace)
open scoped ENNReal

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-! ### Dimensional homogeneity -/

variable (κ) in
/-- **Theorem 10.6.1** (dimensional homogeneity, p. 369): in a complete locally compact length space
of curvature at least `κ` every nonempty open set has the Hausdorff dimension of the space. -/
theorem theorem_10_6_1 [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE κ X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    dimH U = dimH (univ : Set X) :=
  dimH_eq_of_curvatureGE κ hU hne

private theorem isHomothetyToward_of_forall {p : X} {l : ℝ} {f : X → X}
    (hf : ∀ x, dist p (f x) = l * dist p x ∧ dist p (f x) + dist (f x) x = dist p x) :
    IsHomothetyToward p l f :=
  ⟨fun x => (hf x).1, fun x => by linarith [(hf x).1, (hf x).2]⟩

/-- **Lemma 10.6.2** (1) (p. 370): in a complete locally compact length space of curvature at least
`0`, let `f x` be a point between `p` and `x` with distance `l * dist p x` from `p`, for `0 < l <
1`. Then `dist (f x) (f y) ≥ l * dist x y` for all `x` and `y`. -/
theorem lemma_10_6_2_one [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE 0 X] {p : X} {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) {f : X → X}
    (hf : ∀ x, dist p (f x) = l * dist p x ∧ dist p (f x) + dist (f x) x = dist p x) (x y : X) :
    l * dist x y ≤ dist (f x) (f y) := by
  have := isAlexandrov_of_curvatureGE_of_locallyCompact (κ := 0) (X := X)
    fun h => h.1.false
  exact (isHomothetyToward_of_forall hf).mul_dist_le_zero (Ioo_subset_Icc_self hl) x y

/-- **Lemma 10.6.2** (2) (p. 370): in a complete locally compact length space of curvature at least
`κ < 0` the map `f` of the first part satisfies `dist (f x) (f y) ≥ c * dist x y` on the ball of
radius `R` about `p`, with the positive number `c = sinh (√(-κ) l R) / sinh (√(-κ) R)`. -/
theorem lemma_10_6_2_two [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE κ X] (hκ : κ < 0) {p : X} {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) {f : X → X}
    (hf : ∀ x, dist p (f x) = l * dist p x ∧ dist p (f x) + dist (f x) x = dist p x) {R : ℝ}
    (hR : 0 < R) : 0 < sinh (√(-κ) * (l * R)) / sinh (√(-κ) * R) ∧
      ∀ x ∈ ball p R, ∀ y ∈ ball p R,
        sinh (√(-κ) * (l * R)) / sinh (√(-κ) * R) * dist x y ≤ dist (f x) (f y) := by
  have := isAlexandrov_of_curvatureGE_of_locallyCompact (κ := κ) (X := X)
    fun h => h.1.not_ge hκ.le
  have hk := sqrt_pos.2 (neg_pos.2 hκ)
  refine ⟨div_pos (sinh_pos_iff.2 (mul_pos hk (mul_pos hl.1 hR))) (sinh_pos_iff.2 (mul_pos hk hR)),
    fun x hx y hy => ?_⟩
  have h := (isHomothetyToward_of_forall hf).mul_dist_le hκ.le (Ioo_subset_Icc_self hl) hR
    (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  rwa [curvatureSine_of_neg hκ, curvatureSine_of_neg hκ, div_div_div_cancel_right₀ hk.ne'] at h

/-- **Lemma 10.6.2** (p. 370): the maps of the lemma, the homotheties centred at `p`, exist. -/
theorem lemma_10_6_2_exists [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X] (p : X)
    {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) : ∃ f : X → X,
      ∀ x, dist p (f x) = l * dist p x ∧ dist p (f x) + dist (f x) x = dist p x := by
  have : ProperSpace X := properSpace_of_completeSpace
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  obtain ⟨f, hf⟩ := exists_isHomothetyToward p (Ioo_subset_Icc_self hl)
  exact ⟨f, fun x => ⟨hf.dist_center x, hf.dist_add x⟩⟩

/-- **Exercise 10.6.3** (p. 371): in a connected metric space of curvature bounded below, which need
not be complete, all nonempty open sets with compact closure have the same Hausdorff dimension. The
bound may depend on the point. -/
theorem exercise_10_6_3 [PreconnectedSpace X] (h : ∀ x : X, ∃ κ, ∃ U ∈ nhds x, IsCBBOn κ U)
    {U V : Set X} (hU : IsOpen U) (hneU : U.Nonempty) (hcU : IsCompact (closure U))
    (hV : IsOpen V) (hneV : V.Nonempty) (hcV : IsCompact (closure V)) : dimH U = dimH V :=
  dimH_eq_of_isCompact_closure h hU hneU hcU hV hneV hcV

variable (κ) in
/-- **Remark 10.6.4** (p. 371): Theorem 10.6.1 without local compactness, for complete spaces of
curvature at least `κ` in which any two points are joined by a shortest path. -/
theorem remark_10_6_4 [CompleteSpace X] [IsGeodesicSpace X] [CurvatureGE κ X] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : dimH U = dimH (univ : Set X) := by
  have : CurvatureGE (min κ 0) X := CurvatureGE.anti_curvature (min_le_left κ 0)
  exact (isAlexandrov_of_curvatureGE_of_nonpos (min_le_right κ 0)).dimH_eq (min κ 0) hU hne

variable (κ) in
/-- **Corollary 10.6.5** (p. 371): any two nonempty open sets of a complete locally compact length
space of curvature at least `κ` have the same Hausdorff dimension, that of the space. -/
theorem corollary_10_6_5 [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE κ X] {U V : Set X} (hU : IsOpen U) (hneU : U.Nonempty) (hV : IsOpen V)
    (hneV : V.Nonempty) : dimH U = dimH (univ : Set X) ∧ dimH U = dimH V :=
  ⟨theorem_10_6_1 κ hU hneU, (theorem_10_6_1 κ hU hneU).trans (theorem_10_6_1 κ hV hneV).symm⟩

/-! ### The inequality of Gromov and Bishop -/

section SpaceForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} {r : ℝ}

/-- **The volumes of balls in space forms** (Notation, p. 371): the number `modelVolume κ n r` is
the volume of every ball of radius `r` in the `n`-dimensional Euclidean space `E` for `κ = 0`, in
the `n`-dimensional sphere of radius `c` for `κ = 1 / c²`, and in the `n`-dimensional hyperbolic
space with the metric multiplied by `c` for `κ = -1 / c²`. The sphere is the unit sphere of the
space `ℝ × E` with the angular metric multiplied by `c`; for `n = 1` it is the circle of length
`2πc`. -/
theorem space_form_volume (hE : Module.finrank ℝ E = n) (hn : n ≠ 0) (hr : 0 ≤ r) {c : ℝ}
    [NeZero c] (hc : 0 < c)
    [MeasurableSpace (ScaledSpace c (AngSphere (WithLp 2 (ℝ × E))))]
    [BorelSpace (ScaledSpace c (AngSphere (WithLp 2 (ℝ × E))))]
    [MeasurableSpace (ScaledSpace c (HyperbolicSpace E))]
    [BorelSpace (ScaledSpace c (HyperbolicSpace E))] :
    (∀ z : E, volume (ball z r) = modelVolume 0 n r) ∧
    (∀ z : ScaledSpace c (AngSphere (WithLp 2 (ℝ × E))),
      μHE[n] (ball z r) = modelVolume (1 / c ^ 2) n r) ∧
    ∀ z : ScaledSpace c (HyperbolicSpace E), μHE[n] (ball z r) = modelVolume (-1 / c ^ 2) n r := by
  refine ⟨fun z => ?_, fun z => measure_ball_sphere hc hE hn z hr,
    fun z => measure_ball_hyperbolicSpace hc hE hn z hr⟩
  rw [← measure_ball_eq_modelVolume_of_isometryEquiv hE hn
    (TopComb.MetricCones.KCone.euclideanEquiv E) z hr, ← hE,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- **The volumes of balls in space forms** as integrals: for `√κ * r ≤ π` the volume is
`n ω_n ∫ sn_κ(t) ^ (n - 1)` with the volume `ω_n` of the unit ball of `ℝⁿ`. The function `sn_κ(t)`
is `sin (√κ t) / √κ`, `t`, or `sinh (√(-κ) t) / √(-κ)`. The volume is positive and finite for `r >
0`, so the quotients in Theorem 10.6.6 are defined. -/
theorem space_form_volume_eq (hn : n ≠ 0) (hr : 0 < r) (hr' : √κ * r ≤ π) :
    modelVolume κ n r = ENNReal.ofReal ((n * ∫ t in (0 : ℝ)..r, curvatureSine κ t ^ (n - 1)) *
      (√π ^ n / Gamma (n / 2 + 1))) ∧ modelVolume κ n r ≠ 0 ∧ modelVolume κ n r ≠ ∞ :=
  ⟨modelVolume_eq_integral hn hr.le hr', modelVolume_ne_zero κ hn hr, modelVolume_ne_top κ hn hr.le⟩

end SpaceForms

section GromovBishop

variable [MeasurableSpace X] [BorelSpace X] {n : ℕ} {r R : ℝ}

variable (κ) in
/-- **Theorem 10.6.6** (the inequality of Gromov and Bishop, p. 371): let `X` be a complete locally
compact length space of curvature at least `κ`, with the convention on p. 351 that `X` is none of
the exceptional one-dimensional spaces. For every `n ≥ 1` and every point `p` the quotient of the
`n`-dimensional Hausdorff measure of the ball of radius `r` about `p` and of the volume of a ball of
radius `r` in the space form does not increase with `r`. -/
theorem theorem_10_6_6 [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X]
    [CurvatureGE κ X] (hX : ¬ IsExceptional κ X) (hn : 1 ≤ n) (p : X) :
    AntitoneOn (fun r => μHE[n] (ball p r) / modelVolume κ n r) (Ioi 0) ∧
      ∀ r R : ℝ, 0 < r → r ≤ R →
        μHE[n] (ball p R) / modelVolume κ n R ≤ μHE[n] (ball p r) / modelVolume κ n r := by
  have h := (isAlexandrov_of_curvatureGE_of_locallyCompact hX).antitoneOn_measure_ball_div_model
    κ (Nat.one_le_iff_ne_zero.1 hn) p
  exact ⟨h, fun r R hr hrR => h hr (hr.trans_le hrR) hrR⟩

variable (κ) in
/-- **Theorem 10.6.6** (p. 371) without local compactness, and without quotients for a closed ball
of radius `R` and an open ball of radius `r ≤ R`. The measures may be `0` or `∞`. -/
theorem theorem_10_6_6_closedBall [h : IsAlexandrov κ X] (hn : 1 ≤ n) (p : X) (hr : 0 < r)
    (hrR : r ≤ R) :
    μHE[n] (closedBall p R) * modelVolume κ n r ≤ μHE[n] (ball p r) * modelVolume κ n R :=
  h.measure_closedBall_mul_modelVolume_le κ (Nat.one_le_iff_ne_zero.1 hn) p hr hrR

/-- **The case `κ = 0`** (p. 372): the ball of radius `R` has at most `(R / r) ^ n` times the
measure of the ball of radius `r`. -/
theorem theorem_10_6_6_zero [h : IsAlexandrov 0 X] (hn : 1 ≤ n) (p : X) (hr : 0 < r)
    (hrR : r ≤ R) : μHE[n] (ball p R) ≤ ENNReal.ofReal ((R / r) ^ n) * μHE[n] (ball p r) :=
  (measure_mono ball_subset_closedBall).trans
    (h.measure_closedBall_le_div_pow 0 le_rfl (Nat.one_le_iff_ne_zero.1 hn) p hr hrR)

variable (κ) in
/-- **The constant that is not optimal** (p. 372): the method for `κ = 0` gives an inequality with a
number that depends only on `κ`, `n`, `r` and `R`. For `κ < 0` it is the power with the exponent `n`
of `sinh (√(-κ) R) / sinh (√(-κ) r)`. -/
theorem measure_closedBall_le_sinh [h : IsAlexandrov κ X] (hκ : κ < 0) (n : ℕ) (p : X) (hr : 0 < r)
    (hrR : r ≤ R) : μHE[n] (closedBall p R) ≤
      ENNReal.ofReal ((sinh (√(-κ) * R) / sinh (√(-κ) * r)) ^ n) * μHE[n] (closedBall p r) := by
  have h1 := h.measure_closedBall_le hκ.le n p hr hrR
  rwa [curvatureSine_of_neg hκ, curvatureSine_of_neg hκ,
    div_div_div_cancel_right₀ (sqrt_pos.2 (neg_pos.2 hκ)).ne'] at h1

end GromovBishop

end MetricGeometry
