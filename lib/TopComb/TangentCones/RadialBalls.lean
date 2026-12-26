module

public import TopComb.TangentCones.SpacesOfDirections
public import TopComb.NormalBalls.Extension
public import TopComb.PointedConvergence.Cones
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Gromov-Hausdorff tangent cone

A **radial ball** (`IsRadialBall κ p R`) is a compact ball of curvature at most `κ` about `p` in
which every point `x ≠ p` is on a shortest path of length `R` from `p`. Such balls exist about every
point of a geodesically complete, locally compact space with curvature bounded above
(`exists_isRadialBall`). For a point `p` with a radial ball:

* `IsRadialBall.compactSpace_spaceOfDirections`: **the space of directions at `p` is compact**, and
  every direction is the direction of a shortest path (`IsRadialBall.exists_direction_eq`).
* `IsRadialBall.exists_logMap_eq`: the logarithmic map sends the ball about `p` onto the ball about
  the apex of the tangent cone.
* `IsRadialBall.exists_abs_dist_logMap_sub_le`: near `p` the logarithmic map changes the distance of
  `x` and `y` by at most `ε * (dist x p + dist y p)`.
* `IsRadialBall.isTangentCone`: **the tangent cone, the Euclidean cone over the space of directions,
  is the limit of the spaces `λX` with base point `p` as `λ → ∞`.**

Conversely, in a locally compact space the space of directions is compact if the tangent cone is
this limit (`compactSpace_spaceOfDirections_of_isTangentCone`).

For the estimate the comparison angles at `p` for pairs of points at a small distance `s` from `p`
are regarded as functions on the sphere of radius `R`. By the monotonicity of angles and Dini's
theorem they converge uniformly to the angles as `s → 0`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.1.8.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.NormalBalls TopComb.PointedConvergence
open scoped Topology

namespace TopComb.TangentCones

variable {X : Type*} [MetricSpace X] {κ R : ℝ} {p x y : X}

/-- A **radial ball**: a compact ball about `p` of curvature at most `κ`, with `0 ≤ κ` and radius
`R < π / (2 √κ)`, in which every point other than `p` is on a shortest path of length `R` from `p`.
-/
structure IsRadialBall (κ : ℝ) (p : X) (R : ℝ) : Prop where
  nonneg : 0 ≤ κ
  pos : 0 < R
  lt : √κ * R < π / 2
  isCATOn : IsCATOn κ (closedBall p R)
  isCompact : IsCompact (closedBall p R)
  exists_isShortestOn : ∀ x ∈ ball p R, x ≠ p → ∃ σ : ℝ → X, IsShortestOn σ (Icc 0 R) ∧ σ 0 = p ∧
    σ (dist p x) = x

/-- **Geodesically complete, locally compact spaces with curvature bounded above** have a radial
ball about every point. -/
theorem exists_isRadialBall [IsGeodesicallyComplete X] [LocallyCompactSpace X]
    [CurvatureBoundedAbove X] (p : X) : ∃ κ R, IsRadialBall κ p R := by
  obtain ⟨κ, r, hr, -⟩ := CurvatureBoundedAbove.exists_isNormalBall p univ_mem
  obtain ⟨r', hr', hK⟩ := exists_isCompact_closedBall p
  have h2 : Tendsto (fun ρ => √(max κ 0) * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul (√(max κ 0))).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 (min r r') := Ioo_mem_nhdsGT (lt_min hr.pos hr')
  obtain ⟨R, h4, h5⟩ := ((h2.eventually_lt_const (half_pos pi_pos)).and h3).exists
  have h6 : R < r := h5.2.trans_le (min_le_left _ _)
  refine ⟨max κ 0, R, le_max_right _ _, h5.1, h4, (hr.isCATOn.mono
    (closedBall_subset_ball h6)).mono_curvature (le_max_left _ _), hK.of_isClosed_subset
    isClosed_closedBall (closedBall_subset_closedBall (h5.2.le.trans (min_le_right _ _))),
    fun x hx hxp => ?_⟩
  obtain ⟨σ, h7, h8, h9⟩ := hr.exists_isShortestOn_through (ball_subset_ball h6.le hx) hxp
  exact ⟨σ, h7.mono (Icc_subset_Icc_right h6.le), h8, h9⟩

/-! ### Rays of length `R` -/

section Rays

variable {γ η : ShortestFrom p} {s t : ℝ}

private theorem dist_source (hγ : IsShortestOn γ.toFun (Icc 0 R)) (hs : s ∈ Icc 0 R) :
    dist p (γ.toFun s) = s := by
  have h := hγ.dist_zero hs
  rwa [γ.source] at h

private theorem perimeter_lt (hR : √κ * R < π / 2) (hγ : IsShortestOn γ.toFun (Icc 0 R))
    (hη : IsShortestOn η.toFun (Icc 0 R)) (hs : s ∈ Icc 0 R) (ht : t ∈ Icc 0 R) :
    √κ * (dist p (γ.toFun s) + dist (γ.toFun s) (η.toFun t) + dist (η.toFun t) p) < 2 * π := by
  have h1 := dist_triangle_left (γ.toFun s) (η.toFun t) p
  rw [dist_comm (η.toFun t) p]
  rw [dist_source hγ hs, dist_source hη ht] at h1 ⊢
  refine (mul_le_mul_of_nonneg_left (by linarith [hs.2, ht.2] : _ ≤ 4 * R)
    (sqrt_nonneg _)).trans_lt ?_
  linarith

private theorem isModelTriangle_ray (hR : √κ * R < π / 2) (hγ : IsShortestOn γ.toFun (Icc 0 R))
    (hη : IsShortestOn η.toFun (Icc 0 R)) (hs : s ∈ Icc 0 R) (ht : t ∈ Icc 0 R) :
    IsModelTriangle κ s t (dist (γ.toFun s) (η.toFun t)) := by
  have h := isModelTriangle_dist (κ := κ) (x := p) (y := η.toFun t) (z := γ.toFun s) (by
    have := perimeter_lt hR hγ hη hs ht
    rw [dist_comm (η.toFun t) (γ.toFun s)]
    linarith [dist_comm p (γ.toFun s), dist_comm p (η.toFun t),
      congrArg (√κ * ·) (dist_comm p (γ.toFun s)), congrArg (√κ * ·) (dist_comm p (η.toFun t))])
  rwa [dist_source hη ht, dist_comm (γ.toFun s) p, dist_source hγ hs] at h

variable (h : IsCATOn κ (closedBall p R)) (hR : √κ * R < π / 2)
  (hγ : IsShortestOn γ.toFun (Icc 0 R)) (hη : IsShortestOn η.toFun (Icc 0 R))
include h hR hγ hη

/-- The comparison angle grows with the distance from `p`. -/
private theorem compAngle_mono {s' t' : ℝ} (hs : 0 < s) (hs' : s ≤ s') (hsR : s' ≤ R)
    (ht : 0 < t) (ht' : t ≤ t') (htR : t' ≤ R) :
    compAngle κ s t (dist (γ.toFun s) (η.toFun t)) ≤
      compAngle κ s' t' (dist (γ.toFun s') (η.toFun t')) := by
  have m1 : s ∈ Icc 0 R := ⟨hs.le, hs'.trans hsR⟩
  have m2 : s' ∈ Icc 0 R := ⟨hs.le.trans hs', hsR⟩
  have m3 : t ∈ Icc 0 R := ⟨ht.le, ht'.trans htR⟩
  have m4 : t' ∈ Icc 0 R := ⟨ht.le.trans ht', htR⟩
  have hp0 : p ∈ closedBall p R := mem_closedBall_self (m1.1.trans m1.2)
  have h1 := hγ.dist_add_dist_zero m1 m2 hs'
  have h2 := hη.dist_add_dist_zero m3 m4 ht'
  rw [γ.source] at h1
  rw [η.source] at h2
  have h3 := h.compAngle_le_compAngle hp0 (mapsTo_closedBall hγ le_rfl m2)
    (mapsTo_closedBall hη le_rfl m4) (mapsTo_closedBall hγ le_rfl m1) h1 h2
    (perimeter_lt hR hγ hη m2 m4) (by rwa [dist_source hγ m1]) (by rwa [dist_source hη m3])
  rwa [dist_source hγ m1, dist_source hη m3, dist_source hγ m2, dist_source hη m4] at h3

/-- The angle is at most the comparison angle. -/
private theorem dist_direction_le (hs : 0 < s) (hsR : s ≤ R) (ht : 0 < t) (htR : t ≤ R) :
    dist (direction γ) (direction η) ≤ compAngle κ s t (dist (γ.toFun s) (η.toFun t)) := by
  have hγ' := hγ.mono (Icc_subset_Icc_right hsR)
  have hη' := hη.mono (Icc_subset_Icc_right htR)
  have hp := perimeter_lt hR hγ hη ⟨hs.le, hsR⟩ ⟨ht.le, htR⟩
  rw [dist_comm _ p, dist_source hγ ⟨hs.le, hsR⟩, dist_source hη ⟨ht.le, htR⟩] at hp
  obtain ⟨θ, h1, h2⟩ := h.exists_hasAngle hs ht hγ' hη' (γ.source.trans η.source.symm)
    (mapsTo_closedBall hγ' hsR) (mapsTo_closedBall hη' htR) hp
  rwa [dist_direction, h1.upperAngle_eq]

/-- **The contraction of a ball towards its centre is Lipschitz:** the points at the distance `s` on
two shortest paths of length `R` are at most `(s / R) * (R / curvatureSine κ R) ^ 2` times as far
from each other as the end points. -/
private theorem sq_mul_dist_le (hκ : 0 ≤ κ) (hR0 : 0 < R) (hs : 0 < s) (hsR : s ≤ R) :
    (curvatureSine κ R / R) ^ 2 * dist (γ.toFun s) (η.toFun s) ≤
      s / R * dist (γ.toFun R) (η.toFun R) := by
  have hπ : √κ * R < π := hR.trans (half_lt_self pi_pos)
  have hq := sn_div_pos hR0 hπ
  have m1 : s ∈ Icc 0 R := ⟨hs.le, hsR⟩
  have m2 : R ∈ Icc 0 R := ⟨hR0.le, le_rfl⟩
  have h1 := compAngle_mono h hR hγ hη hs hsR le_rfl hs hsR le_rfl
  have h2 := sideDist_compAngle (isModelTriangle_ray hR hγ hη m1 m1) hs hs
  have h3 := sideDist_compAngle (isModelTriangle_ray hR hγ hη m2 m2) hR0 hR0
  set θ := compAngle κ R R (dist (γ.toFun R) (η.toFun R))
  have hsπ : √κ * s ≤ π := (mul_le_mul_of_nonneg_left hsR (sqrt_nonneg _)).trans hπ.le
  have h4 := sideDist_le_sideDist (κ := κ) hs.le hsπ hs.le hsπ (compAngle_nonneg _ _ _ _) h1
    (compAngle_le_pi _ _ _ _)
  rw [h2] at h4
  have h5 := mul_sideDist_le hκ hR0 hπ m1 m1 θ
  have h6 := sideDist_zero_mul_le hκ hR0 hπ m2 m2 θ
  rw [h3] at h6
  have h7 : sideDist 0 s s θ = s / R * sideDist 0 R R θ := by
    rw [← sideDist_zero_mul (by positivity), div_mul_cancel₀ _ hR0.ne']
  set q := curvatureSine κ R / R
  calc q ^ 2 * dist (γ.toFun s) (η.toFun s) ≤ q ^ 2 * sideDist κ s s θ :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = q * (q * sideDist κ s s θ) := by ring
    _ ≤ q * (s / R * sideDist 0 R R θ) := by rw [← h7]; exact mul_le_mul_of_nonneg_left h5 hq.le
    _ = s / R * (q * sideDist 0 R R θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

end Rays

/-! ### Directions of points on the sphere -/

namespace IsRadialBall

variable (h : IsRadialBall κ p R)
include h

/-- Points of the ball on shortest paths of length `R`. -/
theorem exists_apply_eq (hx : x ∈ closedBall p R) (hxp : x ≠ p) :
    ∃ γ : ShortestFrom p, IsShortestOn γ.toFun (Icc 0 R) ∧ γ.toFun (dist p x) = x := by
  rcases (mem_closedBall.1 hx).lt_or_eq with h1 | h1
  · obtain ⟨σ, h2, h3, h4⟩ := h.exists_isShortestOn x (mem_ball.2 h1) hxp
    exact ⟨⟨σ, h3, R, h.pos, h2⟩, h2, h4⟩
  · obtain ⟨γ, hγ⟩ := exists_isShortestTo_of_isCATOn h.isCATOn h.pos h.lt hx hxp
    have h2 := hγ.isShortestOn
    rw [dist_comm, h1] at h2
    exact ⟨γ, h2, hγ.target⟩

private theorem exists_sphere (x : sphere p R) :
    ∃ γ : ShortestFrom p, IsShortestOn γ.toFun (Icc 0 R) ∧ γ.toFun R = x := by
  have h1 : dist p (x : X) = R := mem_sphere'.1 x.2
  obtain ⟨γ, h2, h3⟩ := h.exists_apply_eq (sphere_subset_closedBall x.2)
    (dist_pos.1 (by rw [dist_comm, h1]; exact h.pos))
  exact ⟨γ, h2, by rwa [h1] at h3⟩

/-- A shortest path of length `R` from `p` with the given end point on the sphere. -/
private noncomputable def ray (x : sphere p R) : ShortestFrom p := (h.exists_sphere x).choose

private theorem isShortestOn_ray (x : sphere p R) : IsShortestOn (h.ray x).toFun (Icc 0 R) :=
  (h.exists_sphere x).choose_spec.1

private theorem ray_apply (x : sphere p R) : (h.ray x).toFun R = x :=
  (h.exists_sphere x).choose_spec.2

private theorem continuous_direction_ray : Continuous fun x => direction (h.ray x) := by
  have hπ : √κ * R < π := h.lt.trans (half_lt_self pi_pos)
  have h0 : √(0 : ℝ) * R < π := by simp [pi_pos]
  rw [(isUniformInducing_mk (X := SpaceOfDirections p) (κ := 0) h.pos h0).isInducing.continuous_iff]
  have hq := sn_div_pos h.pos hπ
  refine LipschitzWith.continuous (K := ⟨_, (inv_pos.2 hq).le⟩) (LipschitzWith.of_dist_le_mul
    fun x y => ?_)
  have h1 := h.isCATOn.mul_dist_mk_direction_le h.nonneg h.pos h.lt ⟨h.pos.le, le_rfl⟩
    ⟨h.pos.le, le_rfl⟩ (h.isShortestOn_ray x) (h.isShortestOn_ray y)
  rw [h.ray_apply, h.ray_apply] at h1
  change _ ≤ (curvatureSine κ R / R)⁻¹ * dist (x : X) y
  rwa [inv_mul_eq_div, le_div_iff₀ hq, mul_comm]

private theorem continuous_ray {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    Continuous fun x => (h.ray x).toFun s := by
  have hq := pow_pos (sn_div_pos h.pos (h.lt.trans (half_lt_self pi_pos))) 2
  refine LipschitzWith.continuous (K := ⟨_, (div_pos (div_pos hs h.pos) hq).le⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have h1 := sq_mul_dist_le h.isCATOn h.lt (h.isShortestOn_ray x) (h.isShortestOn_ray y) h.nonneg
    h.pos hs hsR
  rw [h.ray_apply, h.ray_apply] at h1
  change _ ≤ s / R / (curvatureSine κ R / R) ^ 2 * dist (x : X) y
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  linarith

/-- Every shortest path from `p` has the direction of a shortest path of length `R`. -/
private theorem exists_direction_ray (γ : ShortestFrom p) :
    ∃ x, direction (h.ray x) = direction γ := by
  obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
  have hb : 0 < min a R := lt_min ha h.pos
  have hγ' := hγ.mono (Icc_subset_Icc_right (min_le_left a R))
  have h1 := isShortestTo_apply hb hγ'
  have h2 : dist p (γ.toFun (min a R)) = min a R := dist_source hγ' ⟨hb.le, le_rfl⟩
  have h3 : γ.toFun (min a R) ∈ closedBall p R := by
    rw [mem_closedBall', h2]; exact min_le_right _ _
  obtain ⟨η, h4, h5⟩ := h.exists_apply_eq h3 (dist_pos.1 (by rw [dist_comm, h2]; exact hb))
  have h6 : η.toFun R ∈ sphere p R := by
    rw [mem_sphere', dist_source h4 ⟨h.pos.le, le_rfl⟩]
  refine ⟨⟨_, h6⟩, ?_⟩
  have h7 : IsShortestTo (h.ray ⟨_, h6⟩) (η.toFun R) := by
    have := isShortestTo_apply h.pos (h.isShortestOn_ray ⟨_, h6⟩)
    rwa [h.ray_apply] at this
  rw [direction_eq_of_isCATOn h.isCATOn h.nonneg h.pos h.lt (sphere_subset_closedBall h6) h7
    (isShortestTo_apply h.pos h4)]
  exact direction_eq_of_isCATOn h.isCATOn h.nonneg h.pos h.lt h3
    ⟨h1.pos, h4.mono (Icc_subset_Icc_right (mem_closedBall'.1 h3)), h5⟩ h1

private theorem compactSpace_sphere : CompactSpace (sphere p R) :=
  isCompact_iff_compactSpace.1 (h.isCompact.of_isClosed_subset isClosed_sphere
    sphere_subset_closedBall)

private theorem surjective_direction_ray : Function.Surjective fun x => direction (h.ray x) := by
  have := h.compactSpace_sphere
  have h1 : IsClosed (range fun x => direction (h.ray x)) :=
    (isCompact_range h.continuous_direction_ray).isClosed
  refine range_eq_univ.1 (h1.closure_eq.symm.trans (Dense.closure_eq
    (denseRange_direction.mono ?_)))
  rintro _ ⟨γ, rfl⟩
  exact h.exists_direction_ray γ

/-- **The space of directions at the centre of a radial ball is compact.** -/
theorem compactSpace_spaceOfDirections : CompactSpace (SpaceOfDirections p) := by
  have := h.compactSpace_sphere
  exact ⟨by rw [← h.surjective_direction_ray.range_eq]; exact
    isCompact_range h.continuous_direction_ray⟩

/-- **Every direction at the centre of a radial ball is the direction of a shortest path**, which
can be chosen of length `R`. -/
theorem exists_direction_eq (ξ : SpaceOfDirections p) :
    ∃ γ : ShortestFrom p, IsShortestOn γ.toFun (Icc 0 R) ∧ direction γ = ξ :=
  let ⟨x, hx⟩ := h.surjective_direction_ray ξ
  ⟨h.ray x, h.isShortestOn_ray x, hx⟩

/-- **The logarithmic map sends the ball onto the ball about the apex.** -/
theorem exists_logMap_eq {w : TangentCone p} (hw : radius w ≤ R) :
    ∃ x, dist p x = radius w ∧ logMap p x = w := by
  rcases w.eq_apex_or_eq_coapex_or_exists with rfl | h1 | ⟨r, ξ, hr, -, rfl⟩
  · exact ⟨p, by simp, logMap_self p⟩
  · have : w = apex := by rw [h1, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
    exact ⟨p, by simp [this], by rw [logMap_self, this]⟩
  · rw [radius_mk hr.le (sqrt_zero_mul_le _)] at hw ⊢
    obtain ⟨γ, hγ, rfl⟩ := h.exists_direction_eq ξ
    exact ⟨γ.toFun r, dist_source hγ ⟨hr.le, hw⟩, h.isCATOn.logMap_apply h.nonneg h.pos h.lt
      ⟨hr.le, hw⟩ (hγ.mono (Icc_subset_Icc_right hw))⟩

theorem surjOn_logMap {r : ℝ} (hr : r ≤ R) :
    SurjOn (logMap p) (closedBall p r) (closedBall apex r) := fun w hw => by
  rw [mem_closedBall, dist_apex_right] at hw
  obtain ⟨x, h1, h2⟩ := h.exists_logMap_eq (hw.trans hr)
  exact ⟨x, by rw [mem_closedBall', h1]; exact hw, h2⟩

/-! ### Uniform convergence of the comparison angles -/

/-- Comparison angles at a small distance from `p` are uniformly close to angles. -/
private theorem exists_compAngle_le {ε : ℝ} (hε : 0 < ε) : ∃ δ ∈ Ioc 0 R,
    ∀ γ η : ShortestFrom p, IsShortestOn γ.toFun (Icc 0 R) → IsShortestOn η.toFun (Icc 0 R) →
      ∀ s ∈ Ioc 0 δ, ∀ t ∈ Ioc 0 δ, compAngle κ s t (dist (γ.toFun s) (η.toFun t)) ≤
        dist (direction γ) (direction η) + ε := by
  have := h.compactSpace_sphere
  have hπ : √κ * R < π := h.lt.trans (half_lt_self pi_pos)
  let u : ℕ → ℝ := fun n => R / (n + 1)
  have hu0 (n : ℕ) : 0 < u n := div_pos h.pos (by positivity)
  have huR (n : ℕ) : u n ≤ R := div_le_self h.pos.le (by linarith [n.cast_nonneg (α := ℝ)])
  have huA : Antitone u := fun m n hmn => div_le_div_of_nonneg_left h.pos.le (by positivity)
    (by gcongr)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  let F : ℕ → sphere p R × sphere p R → ℝ := fun n q =>
    compAngle κ (u n) (u n) (dist ((h.ray q.1).toFun (u n)) ((h.ray q.2).toFun (u n)))
  have hF : TendstoUniformly F (fun q => dist (direction (h.ray q.1)) (direction (h.ray q.2)))
      atTop := by
    refine Antitone.tendstoUniformly_of_forall_tendsto (fun n => ?_) (fun m n hmn q => ?_) ?_
      fun q => ?_
    · have hs : curvatureSine κ (u n) ≠ 0 := (sn_pos (hu0 n)
        ((mul_le_mul_of_nonneg_left (huR n) (sqrt_nonneg _)).trans_lt hπ)).ne'
      refine continuous_iff_continuousAt.2 fun q => tendsto_compAngle tendsto_const_nhds
        tendsto_const_nhds ?_ hs hs
      exact (((h.continuous_ray (hu0 n) (huR n)).comp continuous_fst).dist
        ((h.continuous_ray (hu0 n) (huR n)).comp continuous_snd)).tendsto q
    · exact compAngle_mono h.isCATOn h.lt (h.isShortestOn_ray _) (h.isShortestOn_ray _) (hu0 n)
        (huA hmn) (huR m) (hu0 n) (huA hmn) (huR m)
    · exact (h.continuous_direction_ray.comp continuous_fst).dist
        (h.continuous_direction_ray.comp continuous_snd)
    · have h1 := (tendsto_compAngleAt_iff κ h.pos h.pos (h.isShortestOn_ray q.1)
        (h.isShortestOn_ray q.2) ((h.ray q.1).source.trans (h.ray q.2).source.symm)).2
        (h.isCATOn.hasAngle_dist_direction h.pos h.lt (h.ray q.1) (h.ray q.2))
      have h2 : Tendsto u atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hu0⟩
      refine (h1.comp (h2.prodMk h2)).congr fun n => ?_
      have m1 : u n ∈ Icc 0 R := ⟨(hu0 n).le, huR n⟩
      change compAngle κ (dist ((h.ray q.1).toFun 0) _) (dist ((h.ray q.2).toFun 0) _) _ = _
      rw [(h.isShortestOn_ray q.1).dist_zero m1, (h.isShortestOn_ray q.2).dist_zero m1]
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hF ε hε).exists
  refine ⟨u n, ⟨hu0 n, huR n⟩, fun γ η hγ hη s hs t ht => ?_⟩
  -- replace the paths by the chosen ones
  have key (γ : ShortestFrom p) (hγ : IsShortestOn γ.toFun (Icc 0 R)) :
      ∃ x, (h.ray x).toFun (u n) = γ.toFun (u n) ∧ direction (h.ray x) = direction γ := by
    have h1 : γ.toFun R ∈ sphere p R := by
      rw [mem_sphere', dist_source hγ ⟨h.pos.le, le_rfl⟩]
    refine ⟨⟨_, h1⟩, ?_, ?_⟩
    · have h2 := sq_mul_dist_le h.isCATOn h.lt (h.isShortestOn_ray ⟨_, h1⟩) hγ h.nonneg h.pos
        (hu0 n) (huR n)
      rw [h.ray_apply, dist_self, mul_zero] at h2
      exact dist_le_zero.1 (nonpos_of_mul_nonpos_right h2 (pow_pos (sn_div_pos h.pos hπ) 2))
    · refine direction_eq_of_isCATOn h.isCATOn h.nonneg h.pos h.lt (sphere_subset_closedBall h1) ?_
        (isShortestTo_apply h.pos hγ)
      have := isShortestTo_apply h.pos (h.isShortestOn_ray ⟨_, h1⟩)
      rwa [h.ray_apply] at this
  obtain ⟨x, hx, hx'⟩ := key γ hγ
  obtain ⟨y, hy, hy'⟩ := key η hη
  have h1 := compAngle_mono h.isCATOn h.lt hγ hη hs.1 hs.2 (huR n) ht.1 ht.2 (huR n)
  have h2 := hn (x, y)
  rw [Real.dist_eq, abs_sub_comm] at h2
  have h3 := (abs_lt.1 h2).2
  change compAngle κ (u n) (u n) (dist ((h.ray x).toFun (u n)) ((h.ray y).toFun (u n))) -
    dist (direction (h.ray x)) (direction (h.ray y)) < ε at h3
  rw [hx, hy, hx', hy'] at h3
  linarith

/-- **The logarithmic map is nearly isometric near the centre of a radial ball.** -/
theorem exists_abs_dist_logMap_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 R, ∀ x ∈ closedBall p ρ, ∀ y ∈ closedBall p ρ,
      |dist (logMap p x) (logMap p y) - dist x y| ≤ ε * (dist x p + dist y p) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_compAngle_le (ε := ε / 3) (by positivity)
  have h2 : Tendsto (fun ρ => (curvatureSine κ ρ / ρ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_sn_div κ).inv₀ one_ne_zero
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ.1
  obtain ⟨ρ, hρ, hq2, hqε⟩ := (h3.and ((h2.eventually_lt_const one_lt_two).and
    (h2.eventually_lt_const (lt_add_of_pos_right 1 (by positivity : 0 < ε / 3))))).exists
  have hρR : ρ ≤ R := hρ.2.le.trans hδ.2
  have hρπ : √κ * ρ < π / 2 := (mul_le_mul_of_nonneg_left hρR (sqrt_nonneg _)).trans_lt h.lt
  have hπ : √κ * ρ < π := hρπ.trans (half_lt_self pi_pos)
  have hC := h.isCATOn.mono (closedBall_subset_closedBall hρR)
  have hq := sn_div_pos hρ.1 hπ
  have hq1 := sn_div_le_one h.nonneg hρ.1 hπ
  refine ⟨ρ, ⟨hρ.1, hρR⟩, fun x hx y hy => ?_⟩
  have hz {z : X} (hz : z ∈ closedBall p ρ) : radius (logMap p z) = dist p z := by
    rcases eq_or_ne z p with rfl | hzp
    · simp
    · exact radius_logMap (exists_isShortestTo_of_isCATOn hC hρ.1 hρπ hz hzp)
  rcases eq_or_ne x p with hxp | hxp
  · rw [hxp, logMap_self, dist_apex_left, hz hy, sub_self, abs_zero]
    positivity
  rcases eq_or_ne y p with hyp | hyp
  · rw [hyp, logMap_self, dist_apex_right, hz hx, dist_comm, sub_self, abs_zero]
    positivity
  obtain ⟨γ, hγ, hγx⟩ := h.exists_apply_eq (closedBall_subset_closedBall hρR hx) hxp
  obtain ⟨η, hη, hηy⟩ := h.exists_apply_eq (closedBall_subset_closedBall hρR hy) hyp
  have hs0 : 0 < dist p x := dist_pos.2 hxp.symm
  have ht0 : 0 < dist p y := dist_pos.2 hyp.symm
  have hsρ := mem_closedBall'.1 hx
  have htρ := mem_closedBall'.1 hy
  have hsR := hsρ.trans hρR
  have htR := htρ.trans hρR
  have e1 := hC.logMap_apply h.nonneg hρ.1 hρπ ⟨hs0.le, hsρ⟩ (hγ.mono (Icc_subset_Icc_right hsR))
  have e2 := hC.logMap_apply h.nonneg hρ.1 hρπ ⟨ht0.le, htρ⟩ (hη.mono (Icc_subset_Icc_right htR))
  rw [hγx] at e1
  rw [hηy] at e2
  have low := hC.mul_dist_logMap_le h.nonneg hρ.1 hρπ hx hy
  -- the upper estimate for the distance of `x` and `y`
  have hθ := h1 γ η hγ hη _ ⟨hs0, hsρ.trans hρ.2.le⟩ _ ⟨ht0, htρ.trans hρ.2.le⟩
  have hθ' := dist_direction_le h.isCATOn h.lt hγ hη hs0 hsR ht0 htR
  have h4 := sideDist_compAngle (isModelTriangle_ray h.lt hγ hη ⟨hs0.le, hsR⟩ ⟨ht0.le, htR⟩) hs0 ht0
  rw [hγx, hηy] at hθ hθ' h4
  set θ := compAngle κ (dist p x) (dist p y) (dist x y)
  have h5 := mul_sideDist_le h.nonneg hρ.1 hπ ⟨hs0.le, hsρ⟩ ⟨ht0.le, htρ⟩ θ
  rw [h4] at h5
  have h6 := sideDist_le_add_mul_sub hs0.le ht0.le ⟨dist_nonneg, dist_spaceOfDirections_le
    (direction γ) (direction η)⟩ ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩ hθ'
  have h7 : dist (logMap p x) (logMap p y) =
      sideDist 0 (dist p x) (dist p y) (dist (direction γ) (direction η)) := by
    rw [e1, e2, dist_mk_direction hs0.le ht0.le, dist_direction]
  rw [← h7] at h6
  have h8 : dist p y * (θ - dist (direction γ) (direction η)) ≤ dist p y * (ε / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have h9 := dist_triangle_left x y p
  have h10 := dist_triangle_left (logMap p x) (logMap p y) apex
  rw [dist_apex_left, dist_apex_left, hz hx, hz hy] at h10
  rw [dist_comm x p, dist_comm y p]
  set q := curvatureSine κ ρ / ρ
  have hq' : q⁻¹ * q = 1 := inv_mul_cancel₀ hq.ne'
  have hi := inv_pos.2 hq
  have hi1 : 1 ≤ q⁻¹ := (one_le_inv₀ hq).2 hq1
  have h11 : dist x y ≤ q⁻¹ * (dist (logMap p x) (logMap p y) + dist p y * (ε / 3)) := by
    have := mul_le_mul_of_nonneg_left (h5.trans (h6.trans (add_le_add_right h8 _))) hi.le
    rwa [← mul_assoc, hq', one_mul] at this
  have h12 : dist (logMap p x) (logMap p y) ≤ q⁻¹ * dist x y := by
    have := mul_le_mul_of_nonneg_left low hi.le
    rwa [← mul_assoc, hq', one_mul] at this
  have h13 : (q⁻¹ - 1) * dist x y ≤ ε / 3 * (dist p x + dist p y) :=
    mul_le_mul (by linarith) h9 dist_nonneg (by positivity)
  have h14 : (q⁻¹ - 1) * dist (logMap p x) (logMap p y) ≤ ε / 3 * (dist p x + dist p y) :=
    mul_le_mul (by linarith) h10 dist_nonneg (by positivity)
  have h15 : q⁻¹ * (dist p y * (ε / 3)) ≤ 2 * (dist p y * (ε / 3)) :=
    mul_le_mul_of_nonneg_right hq2.le (by positivity)
  have h16 := mul_pos hs0 hε
  have h17 := mul_pos ht0 hε
  rw [abs_le]
  constructor <;> nlinarith

/-- **The Gromov-Hausdorff tangent cone at the centre of a radial ball exists and is the Euclidean
cone over the space of directions.** -/
theorem isTangentCone : IsTangentCone p (apex : TangentCone p) := by
  refine isScaleInvariant_apex.isTangentCone.of_almost_isometry fun ε hε => ?_
  obtain ⟨ρ, hρ, h1⟩ := h.exists_abs_dist_logMap_sub_le hε
  refine ⟨logMap p, ρ, hρ.1, logMap_self p, h1, fun w hw => ?_⟩
  rw [mem_closedBall, dist_apex_right] at hw
  obtain ⟨x, h2, h3⟩ := h.exists_logMap_eq (hw.trans hρ.2)
  refine ⟨x, ?_, h3⟩
  rw [dist_comm, h2, dist_apex_right]
  exact le_mul_of_one_le_left (radius_nonneg w) (by linarith)

end IsRadialBall

/-! ### Geodesically complete spaces -/

section Complete

variable [IsGeodesicallyComplete X] [LocallyCompactSpace X] [CurvatureBoundedAbove X] (p)

/-- **Spaces of directions of geodesically complete spaces are compact** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Proposition 9.1.46): this holds at every point of a
geodesically complete, locally compact space with curvature bounded above. -/
theorem compactSpace_spaceOfDirections : CompactSpace (SpaceOfDirections p) :=
  let ⟨_, _, h⟩ := exists_isRadialBall p
  h.compactSpace_spaceOfDirections

/-- In a geodesically complete, locally compact space with curvature bounded above every direction
is the direction of a shortest path. -/
theorem surjective_direction :
    Function.Surjective (direction : ShortestFrom p → SpaceOfDirections p) := fun ξ =>
  let ⟨_, _, h⟩ := exists_isRadialBall p
  let ⟨γ, _, hγ⟩ := h.exists_direction_eq ξ
  ⟨γ, hγ⟩

/-- **The Gromov-Hausdorff tangent cone is the cone over the space of directions** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.1.48): at every point `p` of a
geodesically complete, locally compact space `X` with curvature bounded above the spaces `λX` with
the base point `p` converge to the tangent cone at `p` as `λ → ∞`. -/
theorem isTangentCone_apex : IsTangentCone p (apex : TangentCone p) :=
  let ⟨_, _, h⟩ := exists_isRadialBall p
  h.isTangentCone

end Complete

/-- **An obstruction:** if in a locally compact space the cone over the space of directions at `p`
is the Gromov-Hausdorff tangent cone, the space of directions is compact. -/
theorem compactSpace_spaceOfDirections_of_isTangentCone [LocallyCompactSpace X]
    (h : IsTangentCone p (apex : TangentCone p)) : CompactSpace (SpaceOfDirections p) := by
  obtain ⟨r, hr, hK⟩ := exists_isCompact_closedBall p
  have : CompactSpace (closedBall p r) := isCompact_iff_compactSpace.1 hK
  have h1 := (isTangentCone_subtype_iff (mem_closedBall_self hr.le)
    (closedBall_mem_nhds p hr)).2 h
  exact properSpace_iff.1 h1.properSpace

end TopComb.TangentCones
