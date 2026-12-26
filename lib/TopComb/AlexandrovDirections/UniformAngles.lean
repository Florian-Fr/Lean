module

public import TopComb.TangentCones.LogMap
public import TopComb.PointedConvergence.Cones
public import TopComb.MetricCones.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for shortest paths from a point, curvature bounded below

Let `p` be a point with a ball about `p` of curvature at least `κ`. The distance of the points at
the distances `a` and `b` from `p` on two shortest paths is compared with the distance of the
corresponding points of the tangent cone, the Euclidean cone over the space of directions. For two
given paths the difference is at most `ε * (a + b)` for small `a` and `b`, because the paths form an
angle. **If the space of directions is totally bounded, then this estimate is uniform in the
paths**, also for paths that end soon after they start: the direction of a path is near the
direction of one of finitely many longer paths, and by the comparison for curvature bounded below
points on paths with nearby directions are near to each other.

## Main results

* `eventually_abs_dist_sub_dist_mk_le`: two paths that form an angle.
* `exists_abs_dist_sub_dist_mk_le`: the uniform estimate.
* `exists_abs_dist_logMap_sub_le`: the logarithmic map changes the distance of `x` and `y` by at
  most `ε * (dist x p + dist y p)` near `p`.
* `isTangentCone_of_totallyBounded`: **the tangent cone is the pointed limit of the spaces `λX` for
  `λ → ∞`.**

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 10.9.1.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.TangentCones TopComb.PointedConvergence
open TopComb.MetricConvergence
open scoped Topology

namespace TopComb.AlexandrovDirections

/-- If near `p` there are maps to `Y` that send `p` to `q`, change distances by at most a small
multiple of the distances from `p`, and have a nearly dense image near `q` in the same sense, then
every tangent cone of `Y` at `q` is a tangent cone of `X` at `p`. -/
theorem _root_.TopComb.PointedConvergence.IsTangentCone.of_almost_isometry_of_exists_dist_le
    {X Y C : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace C] {p : X}
    {q : Y} {o : C} (h : IsTangentCone q o) (hf : ∀ ε > 0, ∃ f : X → Y, ∃ ρ > 0, f p = q ∧
      (∀ x ∈ closedBall p ρ, ∀ x' ∈ closedBall p ρ,
        |dist (f x) (f x') - dist x x'| ≤ ε * (dist x p + dist x' p)) ∧
      ∀ y ∈ closedBall q ρ, ∃ x, dist x p ≤ dist y q ∧ dist (f x) y ≤ ε * dist y q) :
    IsTangentCone p o := by
  refine TendstoPointed.of_approx h fun r ε hε => ?_
  have hr : 0 < 2 * (|r| + 1) := by positivity
  obtain ⟨f, ρ, hρ, h0, h1, h2⟩ := hf (ε / (2 * (|r| + 1))) (by positivity)
  filter_upwards [eventually_ge_atTop ((|r| + 1) / ρ), eventually_gt_atTop 0] with c hc hc0
  rw [div_le_iff₀ hρ] at hc
  -- a bound for the error
  have herr {t : ℝ} (ht : c * t ≤ 2 * (|r| + 1)) : c * (ε / (2 * (|r| + 1)) * t) ≤ ε :=
    calc c * (ε / (2 * (|r| + 1)) * t) = ε / (2 * (|r| + 1)) * (c * t) := by ring
      _ ≤ ε / (2 * (|r| + 1)) * (2 * (|r| + 1)) := by gcongr
      _ = ε := by field_simp
  have hρ' {t : ℝ} (ht : c * t ≤ |r|) : t ≤ ρ :=
    le_of_mul_le_mul_left (by linarith) hc0
  refine ⟨mapScaled c f, by rw [mapScaled_toScaled, h0],
    (toScaled c).surjective.forall.2 fun x hx => (toScaled c).surjective.forall.2 fun x' hx' => ?_, (toScaled c).surjective.forall.2
    fun y hy => ?_⟩
  · rw [toScaled_mem_closedBall_iff, abs_of_pos hc0] at hx hx'
    rw [mapScaled_toScaled, mapScaled_toScaled, dist_toScaled, dist_toScaled, ← mul_sub, abs_mul,
      abs_abs, abs_of_pos hc0]
    exact (mul_le_mul_of_nonneg_left (h1 x (hρ' (hx.trans (le_abs_self r))) x'
      (hρ' (hx'.trans (le_abs_self r)))) hc0.le).trans
        (herr (by rw [mul_add]; linarith [le_abs_self r]))
  · rw [toScaled_mem_closedBall_iff, abs_of_pos hc0] at hy
    have hy' : c * dist y q ≤ r := by linarith
    obtain ⟨x, h3, h4⟩ := h2 y (hρ' (hy'.trans (le_abs_self r)))
    refine ⟨toScaled c x, ?_, ?_⟩
    · rw [toScaled_mem_closedBall_iff, abs_of_pos hc0]
      exact (mul_le_mul_of_nonneg_left h3 hc0.le).trans hy'
    · rw [mapScaled_toScaled, dist_toScaled, abs_of_pos hc0]
      exact (mul_le_mul_of_nonneg_left h4 hc0.le).trans
        (herr (by linarith [le_abs_self r, abs_nonneg r]))

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {p x y : X} {κ a b ε θ θ' : ℝ} {γ η : ShortestFrom p}

/-- The distance of the starting point to a point on a shortest path. -/
theorem dist_source (hγ : IsShortestOn γ.toFun (Icc 0 a)) (ha : 0 ≤ a) :
    dist p (γ.toFun a) = a := by
  have h := hγ.dist_zero ⟨ha, le_rfl⟩
  rwa [γ.source] at h

/-- The third side of a Euclidean triangle depends on the angle with Lipschitz constant `b`. -/
theorem abs_sideDist_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : θ ∈ Icc 0 π) (hθ' : θ' ∈ Icc 0 π) :
    |sideDist 0 a b θ - sideDist 0 a b θ'| ≤ b * |θ - θ'| := by
  wlog h : θ' ≤ θ generalizing θ θ'
  · rw [abs_sub_comm, abs_sub_comm θ]
    exact this hθ' hθ (le_of_not_ge h)
  have h1 := sideDist_le_add_mul_sub ha hb hθ' hθ h
  have h2 := sideDist_le_sideDist (κ := 0) ha (sqrt_zero_mul_le _) hb (sqrt_zero_mul_le _) hθ'.1 h
    hθ.2
  rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 h)]
  linarith

/-- Two points of the tangent cone at the same distance `a` from the apex have a distance of at most
`a` times the distance of their directions. -/
theorem dist_mk_mk_le_mul (ha : 0 ≤ a) (ξ ζ : SpaceOfDirections p) :
    dist (mk 0 a ξ : TangentCone p) (mk 0 a ζ) ≤ a * dist ξ ζ := by
  have h0 := sqrt_zero_mul_le a
  have h1 := sideDist_le_add_mul_sub ha ha ⟨le_rfl, pi_pos.le⟩
    ⟨dist_nonneg, dist_spaceOfDirections_le ξ ζ⟩ dist_nonneg
  rw [sideDist_of_mul_eq_zero (θ := 0) ha h0 ha h0 (by simp), sub_self, abs_zero, zero_add,
    sub_zero] at h1
  rwa [dist_mk_mk ha h0 ha h0, angDist_eq_dist (dist_spaceOfDirections_le _ _)]

/-- The distances of points on the directions of two pairs differ at most by the distances of the
directions, weighted with the distances from the apex. -/
theorem abs_dist_mk_sub_dist_mk_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ξ ξ' ζ ζ' : SpaceOfDirections p) :
    |dist (mk 0 a ξ : TangentCone p) (mk 0 b ζ) - dist (mk 0 a ξ' : TangentCone p) (mk 0 b ζ')| ≤
      a * dist ξ ξ' + b * dist ζ ζ' :=
  (dist_dist_dist_le _ _ _ _).trans
    (add_le_add (dist_mk_mk_le_mul ha _ _) (dist_mk_mk_le_mul hb _ _))

/-- Restrictions of a path from `p` to small intervals are shortest paths. -/
theorem eventually_isShortestOn (γ : ShortestFrom p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsShortestOn γ.toFun (Icc 0 r) := by
  obtain ⟨A, hA, h⟩ := γ.exists_isShortestOn
  filter_upwards [Ioo_mem_nhdsGT hA] with r hr
  exact h.mono (Icc_subset_Icc_right hr.2.le)

private theorem isModelTriangle_zero (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : IsShortestOn γ.toFun (Icc 0 a)) (hη : IsShortestOn η.toFun (Icc 0 b)) :
    IsModelTriangle 0 a b (dist (γ.toFun a) (η.toFun b)) := by
  have h1 := dist_source hγ ha
  have h2 := dist_source hη hb
  refine .of_nonpos le_rfl ?_ ?_ ?_
  · linarith [dist_triangle_right p (γ.toFun a) (η.toFun b)]
  · linarith [dist_triangle p (γ.toFun a) (η.toFun b)]
  · linarith [dist_triangle_left (γ.toFun a) (η.toFun b) p]

/-- **Two shortest paths that form an angle.** The distance of the points at the distances `a` and
`b` from `p` differs from the distance of the corresponding points of the tangent cone at most by
`ε * (a + b)`, if `a` and `b` are small. -/
theorem eventually_abs_dist_sub_dist_mk_le
    (h : HasAngle γ.toFun η.toFun (dist (direction γ) (direction η))) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r,
      |dist (γ.toFun a) (η.toFun b) -
        dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η))| ≤ ε * (a + b) := by
  obtain ⟨δ, hδ, hδ'⟩ := eventually_prod_nhdsGT.1 (Metric.tendsto_nhds.1 h ε hε)
  filter_upwards [eventually_isShortestOn γ, eventually_isShortestOn η, Ioo_mem_nhdsGT hδ]
    with r hγ hη hr a ha b hb
  have h0 (t : ℝ) := sqrt_zero_mul_le t
  have hγ' := hγ.mono (Icc_subset_Icc_right ha.2)
  have hη' := hη.mono (Icc_subset_Icc_right hb.2)
  have e1 := dist_source hγ' ha.1
  have e2 := dist_source hη' hb.1
  rcases ha.1.eq_or_lt with rfl | ha0
  · rw [KCone.mk_zero, dist_apex_left, radius_mk hb.1 (h0 _), γ.source, e2, sub_self, abs_zero]
    exact mul_nonneg hε.le (by linarith [hb.1])
  rcases hb.1.eq_or_lt with rfl | hb0
  · rw [KCone.mk_zero, dist_apex_right, radius_mk ha.1 (h0 _), η.source, dist_comm, e1, sub_self,
      abs_zero]
    exact mul_nonneg hε.le (by linarith)
  have h1 := hδ' a ⟨ha0, ha.2.trans_lt hr.2⟩ b ⟨hb0, hb.2.trans_lt hr.2⟩
  rw [compAngleAt, γ.source, η.source, e1, e2, Real.dist_eq] at h1
  have h2 := sideDist_compAngle (isModelTriangle_zero ha.1 hb.1 hγ' hη') ha0 hb0
  have h3 := abs_sideDist_sub_le (a := a) (b := b) ha.1 hb.1
    ⟨compAngle_nonneg 0 a b (dist (γ.toFun a) (η.toFun b)), compAngle_le_pi _ _ _ _⟩
    ⟨dist_nonneg, dist_spaceOfDirections_le (direction γ) (direction η)⟩
  rw [h2] at h3
  rw [dist_mk_mk ha.1 (h0 _) hb.1 (h0 _), angDist_eq_dist (dist_spaceOfDirections_le _ _)]
  refine h3.trans ((mul_le_mul_of_nonneg_left h1.le hb.1).trans ?_)
  nlinarith [mul_nonneg hε.le ha.1]

/-- If the curvature of a ball about `p` is bounded below, two shortest paths from `p` form an
angle. It is the distance of their directions. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.hasAngle_dist_direction {R : ℝ}
    (h : IsCBBOn κ (closedBall p R)) (hκ : κ ≤ 0) (hR : 0 < R) (γ η : ShortestFrom p) :
    HasAngle γ.toFun η.toFun (dist (direction γ) (direction η)) := by
  obtain ⟨r, hγ, hη, hr⟩ := ((eventually_isShortestOn γ).and ((eventually_isShortestOn η).and
    (Ioo_mem_nhdsGT hR))).exists
  obtain ⟨θ, h1, -⟩ := h.exists_hasAngle hr.1 hr.1 hγ hη (γ.source.trans η.source.symm)
    (mapsTo_closedBall hγ hr.2.le) (mapsTo_closedBall hη hr.2.le)
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity)
  rwa [dist_direction, h1.upperAngle_eq]

/-! ### The uniform estimate -/

section Uniform

variable {R : ℝ} (h : IsCBBOn κ (closedBall p R)) (hκ : κ ≤ 0) (hR : 0 < R)
  (hT : TotallyBounded (univ : Set (ShortestFrom p)))
include h hκ hR hT

/-- **Finitely many long paths represent all directions**: for small `ρ` there is a finite set of
paths that are shortest up to `ρ`, such that every shortest path from `p` has nearly the direction
of one of them, and the distances of their points are nearly those in the tangent cone. -/
private theorem exists_finite (hε : 0 < ε) : ∃ F : Set (ShortestFrom p), F.Finite ∧
    (∀ γ, ∃ η ∈ F, dist (direction γ) (direction η) < ε) ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ γ ∈ F,
      IsShortestOn γ.toFun (Icc 0 ρ) ∧ ∀ η ∈ F, ∀ a ∈ Icc 0 ρ, ∀ b ∈ Icc 0 ρ,
        |dist (γ.toFun a) (η.toFun b) -
          dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η))| ≤ ε * (a + b) := by
  obtain ⟨F, hF, hF'⟩ := totallyBounded_iff.1 hT ε hε
  refine ⟨F, hF, fun γ => ?_, (eventually_all_finite hF).2 fun γ _ =>
    (eventually_isShortestOn γ).and ((eventually_all_finite hF).2 fun η _ =>
      eventually_abs_dist_sub_dist_mk_le (h.hasAngle_dist_direction hκ hR γ η) hε)⟩
  obtain ⟨η, h1, h2⟩ := mem_iUnion₂.1 (hF' (mem_univ γ))
  exact ⟨η, h1, by rwa [dist_direction]⟩

/-- **The uniform estimate.** Let the curvature of a ball about `p` be bounded below, and let the
space of shortest paths from `p` with the angle as distance be totally bounded. For `ε > 0` there is
`ρ > 0` such that for all shortest paths from `p` of lengths `a, b ≤ ρ` the distance of the end
points differs from the distance in the tangent cone at most by `ε * (a + b)`. -/
theorem exists_abs_dist_sub_dist_mk_le (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 R, ∀ a ∈ Icc 0 ρ, ∀ b ∈ Icc 0 ρ, ∀ γ η : ShortestFrom p,
      IsShortestOn γ.toFun (Icc 0 a) → IsShortestOn η.toFun (Icc 0 b) →
      |dist (γ.toFun a) (η.toFun b) -
        dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η))| ≤ ε * (a + b) := by
  obtain ⟨F, -, h1, h2⟩ := exists_finite h hκ hR hT (ε := ε / 4) (by positivity)
  obtain ⟨ρ, h2, h3, h4⟩ := (h2.and (((tendsto_sn_div κ).eventually_lt_const one_lt_two).and
    (Ioo_mem_nhdsGT hR))).exists
  refine ⟨ρ, ⟨h4.1, h4.2.le⟩, fun a ha b hb γ η hγ hη => ?_⟩
  have hC := h.mono (closedBall_subset_closedBall h4.2.le)
  -- points on paths with nearby directions
  have key {t : ℝ} (ht : t ∈ Icc 0 ρ) {σ τ : ShortestFrom p} (hσ : IsShortestOn σ.toFun (Icc 0 t))
      (hτ : τ ∈ F) (hd : dist (direction σ) (direction τ) < ε / 4) :
      dist (σ.toFun t) (τ.toFun t) ≤ 2 * (t * (ε / 4)) := by
    refine (hC.dist_le_mul_dist_mk_direction hκ h4.1 ht ht hσ
      ((h2 τ hτ).1.mono (Icc_subset_Icc_right ht.2))).trans ?_
    refine mul_le_mul h3.le ((dist_mk_mk_le_mul ht.1 _ _).trans
      (mul_le_mul_of_nonneg_left hd.le ht.1)) dist_nonneg zero_le_two
  obtain ⟨γ', m1, d1⟩ := h1 γ
  obtain ⟨η', m2, d2⟩ := h1 η
  have e1 := key ha hγ m1 d1
  have e2 := key hb hη m2 d2
  have e3 := (dist_dist_dist_le (γ.toFun a) (η.toFun b) (γ'.toFun a) (η'.toFun b)).trans
    (add_le_add e1 e2)
  have e4 := (h2 γ' m1).2 η' m2 a ha b hb
  have e5 := abs_dist_mk_sub_dist_mk_le ha.1 hb.1 (direction γ') (direction γ) (direction η')
    (direction η)
  rw [dist_comm (direction γ'), dist_comm (direction η')] at e5
  have e6 := e5.trans (add_le_add (mul_le_mul_of_nonneg_left d1.le ha.1)
    (mul_le_mul_of_nonneg_left d2.le hb.1))
  rw [Real.dist_eq] at e3
  rw [abs_le] at *
  constructor <;> linarith [e3.1, e3.2, e4.1, e4.2, e6.1, e6.2]

end Uniform

end Pseudo

section Metric

variable {X : Type*} [MetricSpace X] {p x y : X} {κ ε R : ℝ}

/-- A point of a ball with curvature bounded below is joined to the centre by a shortest path. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.exists_isShortestTo (h : IsCBBOn κ (closedBall p R))
    (hκ : κ ≤ 0) (hR : 0 ≤ R) (hx : x ∈ closedBall p R) (hxp : x ≠ p) :
    ∃ γ : ShortestFrom p, IsShortestTo γ x := by
  obtain ⟨σ, hσ⟩ := h.exists_isGeodesicSegment (mem_closedBall_self hR) hx
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos)
  exact TangentCones.exists_isShortestTo hσ hxp

theorem _root_.TopComb.LengthSpaces.IsCBBOn.radius_logMap (h : IsCBBOn κ (closedBall p R))
    (hκ : κ ≤ 0) (hR : 0 ≤ R) (hx : x ∈ closedBall p R) : radius (logMap p x) = dist p x := by
  rcases eq_or_ne x p with rfl | hxp
  · simp
  · exact TangentCones.radius_logMap (h.exists_isShortestTo hκ hR hx hxp)

section Uniform

variable (h : IsCBBOn κ (closedBall p R)) (hκ : κ ≤ 0) (hR : 0 < R)
  (hT : TotallyBounded (univ : Set (ShortestFrom p)))
include h hκ hR hT

/-- **The logarithmic map is nearly isometric near `p`**: if the curvature of a ball about `p` is
bounded below and the space of directions is totally bounded, then `logMap p` changes the distance
of `x` and `y` at most by `ε * (dist x p + dist y p)` near `p` (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Remark 10.9.4). -/
theorem exists_abs_dist_logMap_sub_le (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 R, ∀ x ∈ closedBall p ρ, ∀ y ∈ closedBall p ρ,
      |dist (logMap p x) (logMap p y) - dist x y| ≤ ε * (dist x p + dist y p) := by
  obtain ⟨ρ, hρ, H⟩ := exists_abs_dist_sub_dist_mk_le h hκ hR hT hε
  have hC := h.mono (closedBall_subset_closedBall hρ.2)
  refine ⟨ρ, hρ, fun x hx y hy => ?_⟩
  rcases eq_or_ne x p with rfl | hxp
  · rw [logMap_self, dist_apex_left, hC.radius_logMap hκ hρ.1.le hy, sub_self, abs_zero]
    positivity
  rcases eq_or_ne y p with rfl | hyp
  · rw [logMap_self, dist_apex_right, hC.radius_logMap hκ hρ.1.le hx, dist_comm, sub_self, abs_zero]
    positivity
  obtain ⟨γ, hγ, e1⟩ := exists_logMap_eq (hC.exists_isShortestTo hκ hρ.1.le hx hxp)
  obtain ⟨η, hη, e2⟩ := exists_logMap_eq (hC.exists_isShortestTo hκ hρ.1.le hy hyp)
  have := H _ ⟨dist_nonneg, mem_closedBall'.1 hx⟩ _ ⟨dist_nonneg, mem_closedBall'.1 hy⟩ γ η
    hγ.isShortestOn hη.isShortestOn
  rwa [hγ.target, hη.target, abs_sub_comm, ← e1, ← e2, dist_comm p x, dist_comm p y] at this

/-- **The image of the logarithmic map is nearly dense near the apex.** -/
theorem exists_dist_logMap_le (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 R, ∀ w : TangentCone p, radius w ≤ ρ →
      ∃ x, dist x p = radius w ∧ dist (logMap p x) w ≤ ε * radius w := by
  obtain ⟨F, -, h1, h2⟩ := exists_finite h hκ hR hT (ε := ε / 3) (by positivity)
  obtain ⟨ρ₁, hρ₁, H⟩ := exists_abs_dist_sub_dist_mk_le h hκ hR hT (ε := ε / 6) (by positivity)
  obtain ⟨ρ, h2, h4⟩ := (h2.and (Ioo_mem_nhdsGT hρ₁.1)).exists
  have hρR := h4.2.le.trans hρ₁.2
  refine ⟨ρ, ⟨h4.1, hρR⟩, fun w hw => ?_⟩
  have h0 (t : ℝ) := sqrt_zero_mul_le t
  rcases w.eq_apex_or_eq_coapex_or_exists with rfl | h3 | ⟨r, ξ, hr, -, rfl⟩
  · exact ⟨p, by simp, by simp⟩
  · have : w = apex := by rw [h3, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
    exact ⟨p, by simp [this], by simp [this]⟩
  rw [radius_mk hr.le (h0 _)] at hw ⊢
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ShortestFrom p, dist ξ (direction γ₀) < ε / 3 := by
    obtain ⟨_, ⟨γ₀, rfl⟩, h5⟩ := Metric.mem_closure_iff.1 (denseRange_direction ξ) (ε / 3)
      (by positivity)
    exact ⟨γ₀, h5⟩
  obtain ⟨γ, hγ, hd⟩ := h1 γ₀
  have hs := (h2 γ hγ).1.mono (Icc_subset_Icc_right hw)
  have e1 := dist_source hs hr.le
  have hx : γ.toFun r ∈ closedBall p R := by rw [mem_closedBall', e1]; exact hw.trans hρR
  refine ⟨γ.toFun r, by rw [dist_comm, e1], ?_⟩
  have hne : γ.toFun r ≠ p := by
    rw [← dist_pos, dist_comm, e1]; exact hr
  obtain ⟨η, hη, e2⟩ := exists_logMap_eq (h.exists_isShortestTo hκ hR.le hx hne)
  have hη1 := hη.isShortestOn
  have hη2 := hη.target
  rw [e1] at e2 hη1 hη2
  have hr1 : r ∈ Icc 0 ρ₁ := ⟨hr.le, hw.trans h4.2.le⟩
  have e3 := H r hr1 r hr1 η γ hη1 hs
  rw [hη2, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at e3
  have e4 := dist_mk_mk_le_mul hr.le (direction γ) ξ
  have e5 : dist (direction γ) ξ ≤ 2 * (ε / 3) := by
    have := dist_triangle_left (direction γ) ξ (direction γ₀)
    rw [dist_comm (direction γ₀) ξ] at this
    linarith
  rw [e2]
  calc _ ≤ _ := dist_triangle _ (mk 0 r (direction γ) : TangentCone p) _
    _ ≤ ε / 6 * (r + r) + r * (2 * (ε / 3)) :=
      add_le_add e3 (e4.trans (mul_le_mul_of_nonneg_left e5 hr.le))
    _ = ε * r := by ring

/-- **The tangent cone is a limit of rescaled spaces**: if the curvature of a ball about `p` is
bounded below and the space of directions is totally bounded, then the pointed spaces `(λX, p)`
converge for `λ → ∞` to the tangent cone, the Euclidean cone over the space of directions (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.9.3). -/
theorem isTangentCone_of_totallyBounded : IsTangentCone p (apex : TangentCone p) := by
  refine isScaleInvariant_apex.isTangentCone.of_almost_isometry_of_exists_dist_le fun ε hε => ?_
  obtain ⟨ρ₁, h1, H1⟩ := exists_abs_dist_logMap_sub_le h hκ hR hT hε
  obtain ⟨ρ₂, h2, H2⟩ := exists_dist_logMap_le h hκ hR hT hε
  refine ⟨logMap p, min ρ₁ ρ₂, lt_min h1.1 h2.1, logMap_self p, fun x hx y hy => ?_, fun w hw => ?_⟩
  · exact H1 x (closedBall_subset_closedBall (min_le_left _ _) hx) y
      (closedBall_subset_closedBall (min_le_left _ _) hy)
  · rw [mem_closedBall, dist_apex_right] at hw
    obtain ⟨x, h3, h4⟩ := H2 w (hw.trans (min_le_right _ _))
    exact ⟨x, by rw [h3, dist_apex_right], by rwa [dist_apex_right]⟩

end Uniform

end Metric

end TopComb.AlexandrovDirections
