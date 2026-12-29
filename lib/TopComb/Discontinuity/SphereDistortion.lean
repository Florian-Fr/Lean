module

public import Mathlib.Analysis.Complex.Angle
public import TopComb.Convex.MeetingHulls
public import TopComb.Discontinuity.DubinsSchwarz
public import TopComb.MetricConvergence.ScaledSpace
public import TopComb.MetricCurves.SphereMetric

@[expose] public section

/-!
# The distortion of functions from spheres to Euclidean spaces

Every function `f` from the round sphere `Sⁿ_r` of radius `r` to `ℝⁿ`, continuous or not, changes
some distances by at least `π r / (1 + √(1 - 2/(n + 2)))` for even `n` and
`π r / (1 + √(1 - 2(n + 2)/((n + 1)(n + 3))))` for odd `n`. The source is J. Dibble, *Distortion
from spheres into Euclidean spaces*, arXiv:2504.02276.

## Definitions

* `RoundSphere n r`: the unit sphere of `ℝⁿ⁺¹` with the distance `r * angle x y`. For `r > 0` this
  is the geodesic metric of the sphere of radius `r`: `intrinsicEDist_sphere_radius` shows that the
  infimum of the lengths of the curves between two points of that sphere is `r * angle x y`.
* The distortion of a function is `Metric.mapEDistortion`, the supremum of the numbers
  `|d(f x, f y) - d(x, y)|` with values in `[0, ∞]`.

## Main results

* `ofReal_le_mapEDistortion_sphere`: the lower bound for functions `Sⁿ_r → ℝⁿ`.
* `ofReal_le_mapEDistortion_roundSphere`: the bound of dimension `m` for functions from `Sⁿ_r` to a
  Euclidean space of dimension at most `m ≤ n`.
* `ofReal_pi_mul_div_two_lt_mapEDistortion`: the distortion of a function `Sⁿ_r → ℝᵐ`, `m ≤ n`, is
  larger than `π r / 2`.
* `exists_lt_abs_norm_sub_sub_mul_angle_sphere`, `exists_pi_mul_div_two_lt_abs`: the same bounds for
  functions on the sphere `{x ∈ ℝⁿ⁺¹ | ‖x‖ = r}`, in terms of pairs of points.
* `ofReal_le_mapEDistortion_circle`, `exists_mapEDistortion_circle_eq`: for `n = 1` the bound is
  `2 π r / 3`, and it is attained.
* `ofReal_pi_mul_le_mapEDistortion_of_continuous`, `exists_continuous_mapEDistortion_eq`: the least
  distortion of a continuous map `Sⁿ_r → ℝⁿ` is `π r`.

A continuous map with values in the convex hulls of the values of `f` on small balls identifies two
antipodal points `x`, `-x`. So the convex hulls of the values of `f` near `x` and near `-x` meet.
The diameters of these two sets of values are at most the distortion, up to a small number, and the
bound for the vertices of two simplices that meet (`TopComb.Convex.meetingRatio`) applies.
-/

noncomputable section

open Set Metric Module InnerProductGeometry TopComb.Examples TopComb.MetricConvergence
open TopComb.Convex TauCeti
open scoped Real ENNReal NNReal

namespace TopComb.Discontinuity

/-- The **round sphere** `Sⁿ_r`: the unit sphere of `ℝⁿ⁺¹` with the distance `|r| * angle x y`. For
`r > 0` it is the sphere of radius `r` with its geodesic metric. -/
abbrev RoundSphere (n : ℕ) (r : ℝ) : Type :=
  ScaledSpace r (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))

/-- A map with Lipschitz constant `C ≠ 0` multiplies inner distances by at most `C`. -/
theorem intrinsicEDist_map_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {C : ℝ≥0}
    (hC : C ≠ 0) {f : X → Y} (hf : LipschitzWith C f) (x y : X) :
    intrinsicEDist (f x) (f y) ≤ C * intrinsicEDist x y := by
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl (by simpa using hC)) (.inl ENNReal.coe_ne_top),
    le_intrinsicEDist_iff]
  intro γ
  rw [ENNReal.div_le_iff_le_mul (.inl (by simpa using hC)) (.inl ENNReal.coe_ne_top),
    mul_comm]
  exact ((γ.map hf.continuous).intrinsicEDist_le_eVariationOn).trans
    (hf.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ _))

/-- **The geodesic metric of the sphere of radius `r`**: for `n ≥ 1` the infimum of the lengths of
the curves in `{x ∈ ℝⁿ⁺¹ | ‖x‖ = r}` between `x` and `y` is `r ∠(x, y)`. -/
theorem intrinsicEDist_sphere_radius {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r) :
    intrinsicEDist x y = ENNReal.ofReal (r * angle (x : EuclideanSpace ℝ (Fin (n + 1))) y) := by
  let c : ℝ≥0 := ⟨r, hr.le⟩
  have hc : c ≠ 0 := fun h => hr.ne' (congrArg NNReal.toReal h)
  -- The homothety between the unit sphere and the sphere of radius `r`, in both directions.
  let S (s : ℝ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) s
  let φ (u : S 1) : S r := ⟨r • u.1, by simp [S, norm_smul, abs_of_pos hr]⟩
  let ψ (v : S r) : S 1 := ⟨r⁻¹ • v.1, by simp [S, norm_smul, abs_of_pos hr, hr.ne']⟩
  have hφ : LipschitzWith c φ := .of_dist_le_mul fun u v => by
    simp only [φ, Subtype.dist_eq, dist_smul₀, Real.norm_of_nonneg hr.le]
    exact le_rfl
  have hψ : LipschitzWith c⁻¹ ψ := .of_dist_le_mul fun u v => by
    simp only [ψ, Subtype.dist_eq, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact le_rfl
  have hφψ (v : S r) : φ (ψ v) = v := Subtype.ext (smul_inv_smul₀ hr.ne' v.1)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  have key : intrinsicEDist (ψ x) (ψ y) =
      ENNReal.ofReal (angle (x : EuclideanSpace ℝ (Fin (n + 1))) y) := by
    rw [MetricCurves.intrinsicEDist_sphere hrank, angle_smul_left_of_pos _ _ (inv_pos.2 hr),
      angle_smul_right_of_pos _ _ (inv_pos.2 hr)]
  have hcr : (c : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr.le).symm
  rw [ENNReal.ofReal_mul hr.le, ← key, ← hcr]
  refine le_antisymm ?_ ?_
  · have h := intrinsicEDist_map_le hc hφ (ψ x) (ψ y)
    rwa [hφψ, hφψ] at h
  · have h := mul_le_mul_right (intrinsicEDist_map_le (inv_ne_zero hc) hψ x y) (c : ℝ≥0∞)
    rwa [← mul_assoc, ENNReal.coe_inv hc, ENNReal.mul_inv_cancel (by simpa using hc)
      ENNReal.coe_ne_top, one_mul] at h

variable {n : ℕ} {r : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If a function on the sphere `Sⁿ` changes the distances, multiplied by `r`, by at most `D`, then
`π r ≤ D (1 + c)` for the constant `c` of the dimension of the target. -/
theorem pi_mul_le_of_abs_dist_sub_le [FiniteDimensional ℝ F] {m : ℕ} (hF : finrank ℝ F ≤ m)
    (hmn : m ≤ n) (hr : 0 ≤ r) {f : AngSphere (EuclideanSpace ℝ (Fin (n + 1))) → F} {D : ℝ}
    (hf : ∀ x y, |dist (f x) (f y) - r * dist x y| ≤ D) : π * r ≤ D * (1 + meetingRatio m) := by
  have hc := meetingRatio_nonneg m
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- The radius of the balls.
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε * r * (1 + meetingRatio m) ≤ δ := by
    refine ⟨δ / (2 * r * (1 + meetingRatio m) + 1), by positivity, ?_⟩
    rw [show 2 * (δ / (2 * r * (1 + meetingRatio m) + 1)) * r * (1 + meetingRatio m) =
      δ * (2 * r * (1 + meetingRatio m)) / (2 * r * (1 + meetingRatio m) + 1) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h, hh⟩ := exists_continuous_mem_convexHull_ball f hε
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq_finrank (hF.trans hmn)
    (f := fun x : Sphere n => h (AngSphere.ofSphere x))
    (h.continuous.comp AngSphere.homeomorph.symm.continuous)
  have hdiam (z : AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
      ∀ a ∈ f '' ball z ε, ∀ b ∈ f '' ball z ε, dist a b ≤ D + 2 * ε * r := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    have h1 := (abs_le.1 (hf y y')).2
    have h2 : dist y y' ≤ 2 * ε := by
      linarith [dist_triangle_right y y' z, mem_ball.1 hy, mem_ball.1 hy']
    nlinarith [mul_le_mul_of_nonneg_left h2 hr]
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, hyz⟩ := exists_dist_le_of_convexHull_inter hF
    (hdiam (AngSphere.ofSphere x)) (hdiam (AngSphere.ofSphere (-x)))
    ⟨h (AngSphere.ofSphere x), hh _, by simpa only [← hx] using hh (AngSphere.ofSphere (-x))⟩
  have h1 := (abs_le.1 (hf y z)).1
  have h2 : π ≤ dist y z + 2 * ε := by
    have h3 := AngSphere.dist_self_neg (AngSphere.ofSphere x)
    have h4 := dist_triangle4 (AngSphere.ofSphere x) y z (-AngSphere.ofSphere x)
    rw [mem_ball'] at hy
    rw [mem_ball, AngSphere.ofSphere_neg] at hz
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hr]

/-- **The distortion of functions from a sphere to a space of dimension at most `m`.** For `m ≤ n`
and every function `f` from the round sphere `Sⁿ_r` to a Euclidean space of dimension at most `m`,
the distortion of `f` is at least `π r / (1 + c)`, where `c = meetingRatio m`. This is Theorem 1.1
of arXiv:2504.02276 for `m = n`; for `m < n` the bound is larger than the one of dimension `n`
(`TopComb.Convex.meetingRatio_strictMono`). -/
theorem ofReal_le_mapEDistortion_roundSphere [FiniteDimensional ℝ F] {m : ℕ}
    (hF : finrank ℝ F ≤ m) (hmn : m ≤ n) (hr : 0 < r) (f : RoundSphere n r → F) :
    ENNReal.ofReal (π * r / (1 + meetingRatio m)) ≤ mapEDistortion f := by
  by_cases htop : mapEDistortion f = ⊤
  · rw [htop]
    exact le_top
  have h1 := (mapEDistortion_le_ofReal_iff (f := f) ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal htop).ge
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [div_le_iff₀ (by linarith [meetingRatio_nonneg m])]
  refine pi_mul_le_of_abs_dist_sub_le hF hmn hr.le (f := fun x => f (toScaled r x)) fun x y => ?_
  have h2 := h1 (toScaled r x) (toScaled r y)
  rwa [dist_toScaled, abs_of_pos hr] at h2

/-- **The distortion of functions from the sphere `Sⁿ_r` to `ℝⁿ`** (Theorem 1.1 of
arXiv:2504.02276). Every function `f : Sⁿ_r → ℝⁿ`, continuous or not, has distortion at least
`π r / (1 + √(1 - 2/(n + 2)))` if `n` is even and at least
`π r / (1 + √(1 - 2(n + 2)/((n + 1)(n + 3))))` if `n` is odd. -/
theorem ofReal_le_mapEDistortion_sphere (hr : 0 < r)
    (f : RoundSphere n r → EuclideanSpace ℝ (Fin n)) :
    (Even n → ENNReal.ofReal (π * r / (1 + √(1 - 2 / ((n : ℝ) + 2)))) ≤ mapEDistortion f) ∧
      (Odd n → ENNReal.ofReal
        (π * r / (1 + √(1 - 2 * ((n : ℝ) + 2) / (((n : ℝ) + 1) * (n + 3))))) ≤
          mapEDistortion f) := by
  have h := ofReal_le_mapEDistortion_roundSphere finrank_euclideanSpace_fin.le le_rfl hr f
  exact ⟨fun hn => meetingRatio_of_even hn ▸ h, fun hn => meetingRatio_of_odd hn ▸ h⟩

theorem pi_mul_div_two_lt (hr : 0 < r) (m : ℕ) : π * r / 2 < π * r / (1 + meetingRatio m) :=
  div_lt_div_of_pos_left (by positivity) (by linarith [meetingRatio_nonneg m])
    (by linarith [meetingRatio_lt_one m])

/-- **A bound for all dimensions** (Corollary 1.2 of arXiv:2504.02276): for `m ≤ n` every function
`f : Sⁿ_r → ℝᵐ` has distortion larger than `π r / 2`. -/
theorem ofReal_pi_mul_div_two_lt_mapEDistortion {m : ℕ} (hmn : m ≤ n) (hr : 0 < r)
    (f : RoundSphere n r → EuclideanSpace ℝ (Fin m)) :
    ENNReal.ofReal (π * r / 2) < mapEDistortion f :=
  ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity)
    (by linarith [meetingRatio_nonneg m]))).2 (pi_mul_div_two_lt hr m)).trans_le
    (ofReal_le_mapEDistortion_roundSphere finrank_euclideanSpace_fin.le hmn hr f)

/-! ### Functions on the sphere of radius `r` in `ℝⁿ⁺¹` -/

/-- The bound for functions `f` on the sphere `{x ∈ ℝⁿ⁺¹ | ‖x‖ = r}` with values in a Euclidean
space of dimension at most `m ≤ n`: for every `δ < π r / (1 + meetingRatio m)` there are points `x`
and `y` with `δ < |‖f x - f y‖ - r ∠(x, y)|`. -/
theorem exists_lt_abs_norm_sub_sub_mul_angle [FiniteDimensional ℝ F] {m : ℕ}
    (hF : finrank ℝ F ≤ m) (hmn : m ≤ n) (hr : 0 < r)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r → F) {δ : ℝ}
    (hδ : δ < π * r / (1 + meetingRatio m)) :
    ∃ x y, δ < |‖f x - f y‖ - r * angle (x : EuclideanSpace ℝ (Fin (n + 1))) y| := by
  by_contra! h
  refine hδ.not_ge ((div_le_iff₀ (by linarith [meetingRatio_nonneg m])).2 ?_)
  refine pi_mul_le_of_abs_dist_sub_le hF hmn hr.le (f := fun x =>
    f ⟨r • x, by simp [norm_smul, abs_of_pos hr]⟩) fun x y => ?_
  have h1 := h ⟨r • x, by simp [norm_smul, abs_of_pos hr]⟩
    ⟨r • y, by simp [norm_smul, abs_of_pos hr]⟩
  rwa [angle_smul_left_of_pos _ _ hr, angle_smul_right_of_pos _ _ hr, ← dist_eq_norm] at h1

/-- **Theorem 1.1** of arXiv:2504.02276 for functions `f` from the sphere `{x ∈ ℝⁿ⁺¹ | ‖x‖ = r}` to
`ℝⁿ`: for every number `δ` smaller than `π r / (1 + √(1 - 2/(n + 2)))` if `n` is even, and smaller
than `π r / (1 + √(1 - 2(n + 2)/((n + 1)(n + 3))))` if `n` is odd, there are points `x` and `y`
whose geodesic distance `r ∠(x, y)` differs from `‖f x - f y‖` by more than `δ`. -/
theorem exists_lt_abs_norm_sub_sub_mul_angle_sphere (hr : 0 < r)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r → EuclideanSpace ℝ (Fin n)) :
    (Even n → ∀ δ < π * r / (1 + √(1 - 2 / ((n : ℝ) + 2))),
      ∃ x y, δ < |‖f x - f y‖ - r * angle (x : EuclideanSpace ℝ (Fin (n + 1))) y|) ∧
    (Odd n → ∀ δ < π * r / (1 + √(1 - 2 * ((n : ℝ) + 2) / (((n : ℝ) + 1) * (n + 3)))),
      ∃ x y, δ < |‖f x - f y‖ - r * angle (x : EuclideanSpace ℝ (Fin (n + 1))) y|) :=
  ⟨fun hn _ hδ => exists_lt_abs_norm_sub_sub_mul_angle finrank_euclideanSpace_fin.le le_rfl hr f
      (by rwa [meetingRatio_of_even hn]),
    fun hn _ hδ => exists_lt_abs_norm_sub_sub_mul_angle finrank_euclideanSpace_fin.le le_rfl hr f
      (by rwa [meetingRatio_of_odd hn])⟩

/-- For `m ≤ n` and every function `f` from the sphere `{x ∈ ℝⁿ⁺¹ | ‖x‖ = r}` to `ℝᵐ` there are
points `x` and `y` whose geodesic distance `r ∠(x, y)` differs from `‖f x - f y‖` by more than
`π r / 2` (a form of Corollary 1.2 of arXiv:2504.02276). -/
theorem exists_pi_mul_div_two_lt_abs {m : ℕ} (hmn : m ≤ n) (hr : 0 < r)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) r → EuclideanSpace ℝ (Fin m)) :
    ∃ x y, π * r / 2 < |‖f x - f y‖ - r * angle (x : EuclideanSpace ℝ (Fin (n + 1))) y| :=
  exists_lt_abs_norm_sub_sub_mul_angle finrank_euclideanSpace_fin.le hmn hr f
    (pi_mul_div_two_lt hr m)

/-! ### The circle -/

/-- **The distortion of functions from a circle to the line** (Theorem 2.2 of arXiv:2504.02276, by
J. Dibble and E. Kupin): every function `f : S¹_r → ℝ` has distortion at least `2 π r / 3`. -/
theorem ofReal_le_mapEDistortion_circle (hr : 0 < r) (f : RoundSphere 1 r → ℝ) :
    ENNReal.ofReal (2 * π * r / 3) ≤ mapEDistortion f := by
  have h := ofReal_le_mapEDistortion_roundSphere (finrank_self ℝ).le le_rfl hr f
  have h1 : meetingRatio 1 = 1 / 2 := by
    rw [meetingRatio_of_odd odd_one, show (1 - 2 * (((1 : ℕ) : ℝ) + 2) /
      ((((1 : ℕ) : ℝ) + 1) * ((1 : ℕ) + 3))) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rwa [h1, show π * r / (1 + 1 / 2) = 2 * π * r / 3 by ring] at h

/-- For `a, b ∈ [0, 2π)` the numbers `|a - b| / 3` and the angle of the points with arguments `a`
and `b` differ by at most `2π/3`. -/
theorem abs_abs_sub_div_three_sub_angle_le {a b : ℝ} (ha : a ∈ Ico 0 (2 * π))
    (hb : b ∈ Ico 0 (2 * π)) : |(|a / 3 - b / 3|) -
      angle (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))| ≤ 2 * π / 3 := by
  rw [Complex.angle_exp_exp]
  have h1 := toIocMod_mem_Ioc Real.two_pi_pos (-π) (a - b)
  have h2 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (a - b)
  set θ := toIocMod Real.two_pi_pos (-π) (a - b)
  set k := toIocDiv Real.two_pi_pos (-π) (a - b)
  rw [zsmul_eq_mul] at h2
  have hπ := Real.pi_pos
  have hk1 : (-2 : ℝ) < k := by
    by_contra! h
    nlinarith [h1.1, h1.2, ha.1, ha.2, hb.1, hb.2]
  have hk2 : (k : ℝ) < 2 := by
    by_contra! h
    nlinarith [h1.1, h1.2, ha.1, ha.2, hb.1, hb.2]
  have hk1' : -2 < k := by exact_mod_cast hk1
  have hk2' : k < 2 := by exact_mod_cast hk2
  have h3 : a / 3 - b / 3 = (θ + k * (2 * π)) / 3 := by rw [h2]; ring
  obtain ⟨h4, h5⟩ := h1
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rw [h3]
  obtain hk | hk | hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  all_goals
    rw [hk] at h2 ⊢
    push_cast at h2 ⊢
    rcases abs_cases θ with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] <;>
    refine abs_le.2 ⟨?_, ?_⟩ <;>
    · first
      | (rw [neg_le_sub_iff_le_add]; exact (by linarith : _ ≤ _).trans
          (add_le_add_left (le_abs_self _) _))
      | (rw [neg_le_sub_iff_le_add]; exact (by linarith : _ ≤ _).trans
          (add_le_add_left (neg_le_abs _) _))
      | (rw [sub_le_iff_le_add]; exact abs_le.2 ⟨by linarith, by linarith⟩)

/-- **The bound `2 π r / 3` for the circle is attained** (Example 2.3 of arXiv:2504.02276): the
function `S¹_r → ℝ` with the value `r θ / 3` at the point with argument `θ ∈ [0, 2π)` has distortion
`2 π r / 3`. -/
theorem exists_mapEDistortion_circle_eq (hr : 0 < r) : ∃ f : RoundSphere 1 r → ℝ,
    (∀ x : AngSphere (EuclideanSpace ℝ (Fin 2)), ∀ θ ∈ Ico 0 (2 * π),
      (x : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos θ, Real.sin θ] →
        f (toScaled r x) = r * θ / 3) ∧
      mapEDistortion f = ENNReal.ofReal (2 * π * r / 3) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he (θ : ℝ) : e (Complex.exp (θ * Complex.I)) = !₂[Real.cos θ, Real.sin θ] := by
    refine (congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply _)).trans ?_
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hex (x : AngSphere (EuclideanSpace ℝ (Fin 2))) : ∃ θ ∈ Ico 0 (2 * π),
      (x : EuclideanSpace ℝ (Fin 2)) = e (Complex.exp (θ * Complex.I)) := by
    have h1 : Complex.exp ((e.symm x).arg * Complex.I) = e.symm x := by
      have := Complex.norm_mul_exp_arg_mul_I (e.symm x)
      rwa [e.symm.norm_map, AngSphere.coe_norm, Complex.ofReal_one, one_mul] at this
    have h2 := Complex.neg_pi_lt_arg (e.symm x)
    have h3 := Complex.arg_le_pi (e.symm x)
    rcases le_or_gt 0 (e.symm x).arg with h | h
    · exact ⟨_, ⟨h, by linarith⟩, by rw [h1, e.apply_symm_apply]⟩
    · refine ⟨(e.symm x).arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1]
      simp
  choose θ hθ hx using hex
  refine ⟨fun x => r * θ ((toScaled r).symm x) / 3, fun x t ht hxt => ?_,
    le_antisymm ?_ (ofReal_le_mapEDistortion_circle hr _)⟩
  · have h1 := (hx x).symm.trans (hxt.trans (he t).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e.injective h1)
    have h2 : θ x = t + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have hπ := Real.pi_pos
    obtain ⟨h3, h4⟩ := hθ x
    have h5 : -1 < k := by
      by_contra! h
      have : (k : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith [ht.2]
    have h6 : k < 1 := by
      by_contra! h
      have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [ht.1]
    rw [show k = 0 by omega, Int.cast_zero, zero_mul, add_zero] at h2
    simp only [Equiv.symm_apply_apply, h2]
  · refine (mapEDistortion_le_ofReal_iff (by positivity)).2 fun x y => ?_
    have h1 := abs_abs_sub_div_three_sub_angle_le (hθ ((toScaled r).symm x))
      (hθ ((toScaled r).symm y))
    rw [dist_scaledSpace, AngSphere.dist_eq_angle, hx, hx ((toScaled r).symm y),
      show ∀ u v, angle (e u) (e v) = angle u v from e.toLinearIsometry.angle_map,
      abs_of_pos hr, Real.dist_eq, mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul,
      abs_of_pos hr, ← mul_sub, abs_mul, abs_of_pos hr]
    calc _ ≤ r * (2 * π / 3) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = _ := by ring

/-! ### Continuous maps -/

/-- Every continuous map `Sⁿ_r → ℝⁿ` has distortion at least `π r` (Section 1 of
arXiv:2504.02276). -/
theorem ofReal_pi_mul_le_mapEDistortion_of_continuous [FiniteDimensional ℝ F]
    (hF : finrank ℝ F ≤ n) (hr : 0 < r) {f : RoundSphere n r → F} (hf : Continuous f) :
    ENNReal.ofReal (π * r) ≤ mapEDistortion f := by
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq_finrank hF
    (f := fun x : Sphere n => f (toScaled r (AngSphere.ofSphere x)))
    (hf.comp ((continuous_toScaled r).comp AngSphere.homeomorph.symm.continuous))
  refine le_trans ?_ (edist_dist_le_mapEDistortion f (toScaled r (AngSphere.ofSphere x))
    (toScaled r (AngSphere.ofSphere (-x))))
  rw [← hx, dist_self, dist_toScaled, AngSphere.ofSphere_neg, AngSphere.dist_self_neg, edist_dist,
    dist_zero_right, abs_of_pos hr, Real.norm_of_nonneg (by positivity), mul_comm]

/-- The projection of `Sⁿ_r` to a coordinate hyperplane is a continuous map to `ℝⁿ` with distortion
`π r`, the least possible value (Section 1 of arXiv:2504.02276). -/
theorem exists_continuous_mapEDistortion_eq (n : ℕ) (hr : 0 < r) :
    ∃ f : RoundSphere n r → EuclideanSpace ℝ (Fin n), Continuous f ∧
      mapEDistortion f = ENNReal.ofReal (π * r) := by
  let g (x : AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => r * (x : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ i.castSucc).comp AngSphere.continuous_coe))
  have hgd (x y) : dist (g x) (g y) ≤ r * dist x y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (AngSphere.chord_le_angle x.toSphere y.toSphere) hr.le)
    rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg), mul_pow, Subtype.dist_eq,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, mul_add,
      Finset.mul_sum]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => le_of_eq ?_) (by positivity)
    simp only [g, Real.dist_eq, sq_abs, AngSphere.coe_toSphere]
    ring
  have hf : Continuous fun x : RoundSphere n r => g ((toScaled r).symm x) :=
    hg.comp (scaledHomeomorph hr.ne').symm.continuous
  refine ⟨_, hf, le_antisymm ?_ (ofReal_pi_mul_le_mapEDistortion_of_continuous
    finrank_euclideanSpace_fin.le hr hf)⟩
  refine (mapEDistortion_le_ofReal_iff (by positivity)).2 fun x y => ?_
  have h1 := hgd ((toScaled r).symm x) ((toScaled r).symm y)
  have h2 := mul_le_mul_of_nonneg_left
    (AngSphere.dist_le_pi ((toScaled r).symm x) ((toScaled r).symm y)) hr.le
  rw [dist_scaledSpace, abs_of_pos hr, abs_le]
  constructor <;> linarith [dist_nonneg (x := g ((toScaled r).symm x))
    (y := g ((toScaled r).symm y))]

end TopComb.Discontinuity
