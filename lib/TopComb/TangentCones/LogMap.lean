module

public import TopComb.TangentCones.ModelSides
public import TopComb.MetricAngles.Directions
public import TopComb.NormalBalls.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The tangent cone and the logarithmic map

The **tangent cone** `TangentCone p` of a metric space at a point `p` is the Euclidean cone over the
space of directions `SpaceOfDirections p`. The **logarithmic map** `logMap p` sends a point `x` that
is joined to `p` by a shortest path to the point of the cone on the direction of this path at the
distance `dist p x` from the apex.

* `IsCATOn.hasAngle_dist_direction`: shortest paths from `p` form angles, for curvature bounded
  above near `p`.
* `IsCATOn.logMap_eq`: for curvature bounded above the direction does not depend on the shortest
  path, for `x` near `p`.
* `IsCATOn.mul_dist_logMap_le`, `IsCATOn.dist_logMap_le_of_nonpos`,
  `CurvatureBoundedAbove.exists_lipschitzOnWith_logMap`: for curvature bounded above `logMap p` is
  Lipschitz near `p` with a constant that tends to `1`; it does not increase distances if the
  curvature is at most `0`.
* `IsCBBOn.dist_le_mul_dist_logMap`, `CurvatureGE.exists_lipschitzOnWith_expMap`: for curvature
  bounded below the inverse `expMap p U` of `logMap p` is Lipschitz near the apex, with a constant
  that tends to `1`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.1.8.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.NormalBalls
open scoped Topology NNReal

namespace TopComb.TangentCones

section Definitions

variable {X : Type*} [PseudoMetricSpace X] {p x y : X}

/-- The **tangent cone** at `p`: the Euclidean cone over the space of directions at `p` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 9.1.8). -/
abbrev TangentCone (p : X) : Type _ := KCone 0 (SpaceOfDirections p)

/-- The shortest path `γ` from `p` leads to the point `x ≠ p`. -/
structure IsShortestTo (γ : ShortestFrom p) (x : X) : Prop where
  pos : 0 < dist p x
  isShortestOn : IsShortestOn γ.toFun (Icc 0 (dist p x))
  target : γ.toFun (dist p x) = x

open scoped Classical in
/-- The **logarithmic map** at `p`: a point `x ≠ p` that is joined to `p` by a shortest path goes to
the point of the tangent cone on the direction of such a path, at the distance `dist p x` from the
apex. All other points go to the apex. If there are several shortest paths, one is chosen. -/
noncomputable def logMap (p x : X) : TangentCone p :=
  if h : ∃ γ : ShortestFrom p, IsShortestTo γ x then mk 0 (dist p x) (direction h.choose) else apex

/-- The **exponential map** at `p` on the image of `U` under `logMap p`: a point of `U` with the
given image. -/
noncomputable def expMap (p : X) (U : Set X) (w : TangentCone p) : X :=
  haveI : Nonempty X := ⟨p⟩
  Function.invFunOn (logMap p) U w

theorem sqrt_zero_mul_le (t : ℝ) : √(0 : ℝ) * t ≤ π := by simp [pi_pos.le]

theorem logMap_of_dist_eq_zero (h : dist p x = 0) : logMap p x = apex := by
  rw [logMap, dite_eq_right fun h' : ∃ γ : ShortestFrom p, IsShortestTo γ x =>
    absurd h h'.choose_spec.pos.ne']

@[simp] theorem logMap_self (p : X) : logMap p p = apex := logMap_of_dist_eq_zero (dist_self p)

theorem exists_logMap_eq (h : ∃ γ : ShortestFrom p, IsShortestTo γ x) :
    ∃ γ : ShortestFrom p, IsShortestTo γ x ∧ logMap p x = mk 0 (dist p x) (direction γ) :=
  ⟨h.choose, h.choose_spec, dite_eq_left h⟩

theorem radius_logMap (h : ∃ γ : ShortestFrom p, IsShortestTo γ x) :
    radius (logMap p x) = dist p x := by
  obtain ⟨γ, -, hγ⟩ := exists_logMap_eq h
  rw [hγ, radius_mk dist_nonneg (sqrt_zero_mul_le _)]

/-- The end of a shortest path from `p`. -/
theorem isShortestTo_apply {γ : ShortestFrom p} {a : ℝ} (ha : 0 < a)
    (hγ : IsShortestOn γ.toFun (Icc 0 a)) : IsShortestTo γ (γ.toFun a) := by
  have h := hγ.dist_zero ⟨ha.le, le_rfl⟩
  rw [γ.source] at h
  exact ⟨by rwa [h], by rwa [h], by rw [h]⟩

/-- The distance in the tangent cone of two points on directions of shortest paths. -/
theorem dist_mk_direction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (γ η : ShortestFrom p) :
    dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η)) =
      sideDist 0 a b (upperAngle γ.toFun η.toFun) := by
  rw [dist_mk_mk ha (sqrt_zero_mul_le _) hb (sqrt_zero_mul_le _),
    angDist_eq_dist (dist_spaceOfDirections_le _ _), dist_direction]

theorem mapsTo_closedBall {γ : ShortestFrom p} {a ρ : ℝ} (hγ : IsShortestOn γ.toFun (Icc 0 a))
    (ha : a ≤ ρ) : MapsTo γ.toFun (Icc 0 a) (closedBall p ρ) := fun t ht => by
  have h := hγ.dist_zero ht
  rw [γ.source] at h
  rw [mem_closedBall', h]
  exact ht.2.trans ha

end Definitions

section Estimates

variable {X : Type*} [PseudoMetricSpace X] {p x y : X} {κ ρ a b : ℝ} {γ η : ShortestFrom p}

private theorem dist_mk_direction_zero (hb : 0 ≤ b) (hη : IsShortestOn η.toFun (Icc 0 b)) :
    dist (mk 0 0 (direction γ) : TangentCone p) (mk 0 b (direction η)) =
      dist (γ.toFun 0) (η.toFun b) := by
  have h := hη.dist_zero ⟨hb, le_rfl⟩
  rw [η.source] at h
  rw [KCone.mk_zero, dist_apex_left, radius_mk hb (sqrt_zero_mul_le _), γ.source, h]

private theorem isModelTriangle (ha : a ∈ Ioc 0 ρ) (hb : b ∈ Ioc 0 ρ) (hρ : √κ * ρ < π / 2)
    (hγ : IsShortestOn γ.toFun (Icc 0 a)) (hη : IsShortestOn η.toFun (Icc 0 b)) :
    √κ * (a + dist (γ.toFun a) (η.toFun b) + b) < 2 * π ∧
      IsModelTriangle κ a b (dist (γ.toFun a) (η.toFun b)) := by
  have h1 := hγ.dist_zero ⟨ha.1.le, le_rfl⟩
  have h2 := hη.dist_zero ⟨hb.1.le, le_rfl⟩
  rw [γ.source] at h1
  rw [η.source] at h2
  have h3 : dist (γ.toFun a) (η.toFun b) ≤ a + b := by
    have := dist_triangle_left (γ.toFun a) (η.toFun b) p
    rwa [h1, h2] at this
  have h4 : √κ * (a + dist (γ.toFun a) (η.toFun b) + b) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ 4 * ρ) (sqrt_nonneg _)).trans_lt (by linarith)
    linarith [ha.2, hb.2]
  refine ⟨h4, ?_⟩
  have h5 := isModelTriangle_dist (κ := κ) (x := p) (y := η.toFun b) (z := γ.toFun a) (by
    rw [h2, dist_comm (γ.toFun a) p, h1, dist_comm (η.toFun b)]
    linarith)
  rwa [h2, dist_comm (γ.toFun a) p, h1] at h5

/-- If the curvature of a ball about `p` is bounded above, two shortest paths from `p` form an
angle. It is the distance of their directions. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.hasAngle_dist_direction
    (h : IsCATOn κ (closedBall p ρ)) (hρ : 0 < ρ) (hρ' : √κ * ρ < π / 2) (γ η : ShortestFrom p) :
    HasAngle γ.toFun η.toFun (dist (direction γ) (direction η)) := by
  obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
  obtain ⟨b, hb, hη⟩ := η.exists_isShortestOn
  have hγ' := hγ.mono (Icc_subset_Icc_right (min_le_left a ρ))
  have hη' := hη.mono (Icc_subset_Icc_right (min_le_left b ρ))
  have ha' : 0 < min a ρ := lt_min ha hρ
  have hb' : 0 < min b ρ := lt_min hb hρ
  obtain ⟨θ, hθ, -⟩ := h.exists_hasAngle ha' hb' hγ' hη' (γ.source.trans η.source.symm)
    (mapsTo_closedBall hγ' (min_le_right _ _)) (mapsTo_closedBall hη' (min_le_right _ _))
    (isModelTriangle ⟨ha', min_le_right _ _⟩ ⟨hb', min_le_right _ _⟩ hρ' hγ' hη').1
  rwa [dist_direction, hθ.upperAngle_eq]

/-- **Upper curvature bound `κ ≥ 0`:** two points on shortest paths from `p` are at least
`curvatureSine κ ρ / ρ` times as far from each other as the corresponding points of the tangent
cone. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.mul_dist_mk_direction_le
    (h : IsCATOn κ (closedBall p ρ)) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ' : √κ * ρ < π / 2)
    (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ)
    (hγ : IsShortestOn γ.toFun (Icc 0 a)) (hη : IsShortestOn η.toFun (Icc 0 b)) :
    curvatureSine κ ρ / ρ * dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η)) ≤
      dist (γ.toFun a) (η.toFun b) := by
  have hπ : √κ * ρ < π := hρ'.trans (half_lt_self pi_pos)
  have hq := sn_div_le_one hκ hρ hπ
  rcases ha.1.eq_or_lt with rfl | ha0
  · rw [dist_mk_direction_zero hb.1 hη]
    exact mul_le_of_le_one_left dist_nonneg hq
  rcases hb.1.eq_or_lt with rfl | hb0
  · rw [dist_comm, dist_mk_direction_zero ha.1 hγ, dist_comm]
    exact mul_le_of_le_one_left dist_nonneg hq
  obtain ⟨h1, h2⟩ := isModelTriangle ⟨ha0, ha.2⟩ ⟨hb0, hb.2⟩ hρ' hγ hη
  obtain ⟨θ, hθ, hθ'⟩ := h.exists_hasAngle ha0 hb0 hγ hη (γ.source.trans η.source.symm)
    (mapsTo_closedBall hγ ha.2) (mapsTo_closedBall hη hb.2) h1
  rw [dist_mk_direction ha.1 hb.1, hθ.upperAngle_eq]
  have h3 := sideDist_le_sideDist (κ := 0) ha.1 (sqrt_zero_mul_le _) hb.1 (sqrt_zero_mul_le _)
    hθ.mem_Icc.1 hθ' (compAngle_le_pi _ _ _ _)
  refine (mul_le_mul_of_nonneg_left h3 (sn_div_pos hρ hπ).le).trans ?_
  refine (sideDist_zero_mul_le hκ hρ hπ ha hb _).trans_eq ?_
  exact sideDist_compAngle h2 ha0 hb0

/-- **Lower curvature bound `κ ≤ 0`:** two points on shortest paths from `p` are at most
`curvatureSine κ ρ / ρ` times as far from each other as the corresponding points of the tangent
cone. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.dist_le_mul_dist_mk_direction
    (h : IsCBBOn κ (closedBall p ρ)) (hκ : κ ≤ 0) (hρ : 0 < ρ)
    (ha : a ∈ Icc 0 ρ) (hb : b ∈ Icc 0 ρ)
    (hγ : IsShortestOn γ.toFun (Icc 0 a)) (hη : IsShortestOn η.toFun (Icc 0 b)) :
    dist (γ.toFun a) (η.toFun b) ≤
      curvatureSine κ ρ / ρ *
        dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η)) := by
  have hκ0 : √κ = 0 := sqrt_eq_zero_of_nonpos hκ
  have hq : 1 ≤ curvatureSine κ ρ / ρ := (one_le_div hρ).2 (self_le_sn_of_nonpos hκ hρ.le)
  rcases ha.1.eq_or_lt with rfl | ha0
  · rw [dist_mk_direction_zero hb.1 hη]
    exact le_mul_of_one_le_left dist_nonneg hq
  rcases hb.1.eq_or_lt with rfl | hb0
  · rw [dist_comm (mk 0 a _), dist_mk_direction_zero ha.1 hγ, dist_comm]
    exact le_mul_of_one_le_left dist_nonneg hq
  obtain ⟨h1, h2⟩ := isModelTriangle ⟨ha0, ha.2⟩ ⟨hb0, hb.2⟩
    (by simp [hκ0, pi_pos] : √κ * ρ < π / 2) hγ hη
  have hθ := h.compAngle_le_upperAngle ha0 hb0 hγ hη (γ.source.trans η.source.symm)
    (mapsTo_closedBall hγ ha.2) (mapsTo_closedBall hη hb.2) h1
  rw [dist_mk_direction ha.1 hb.1]
  have h3 := sideDist_le_sideDist (κ := κ) ha.1 (by simp [hκ0, pi_pos.le]) hb.1
    (by simp [hκ0, pi_pos.le]) (compAngle_nonneg _ _ _ _) hθ (upperAngle_le_pi _ _)
  rw [sideDist_compAngle h2 ha0 hb0] at h3
  exact h3.trans (sideDist_le_mul_of_nonpos hκ hρ ha hb _)

end Estimates

section LogMap

variable {X : Type*} [MetricSpace X] {p x y : X} {κ ρ : ℝ}

/-- Points that are joined to `p` by a geodesic segment are joined to `p` by a shortest path of the
kind that is used for the space of directions. -/
theorem exists_isShortestTo {σ : ℝ → X} (hσ : IsGeodesicSegment σ p x) (hx : x ≠ p) :
    ∃ γ : ShortestFrom p, IsShortestTo γ x := by
  obtain ⟨τ, h1, h2, h3, -⟩ := exists_isShortestOn hσ
  have h0 : 0 < dist p x := dist_pos.2 hx.symm
  exact ⟨⟨τ, h2, _, h0, h1⟩, h0, h1, h3⟩

theorem radius_logMap_of_isGeodesicSegment {σ : ℝ → X} (hσ : IsGeodesicSegment σ p x) :
    radius (logMap p x) = dist p x := by
  rcases eq_or_ne x p with rfl | hx
  · rw [logMap_self, radius_apex, dist_self]
  · exact radius_logMap (exists_isShortestTo hσ hx)

/-- If the direction of a shortest path from `p` to `x` is unique, `logMap p x` is given by any
shortest path. -/
theorem logMap_eq_of_forall {γ : ShortestFrom p} (hγ : IsShortestTo γ x)
    (h : ∀ η : ShortestFrom p, IsShortestTo η x → direction η = direction γ) :
    logMap p x = mk 0 (dist p x) (direction γ) := by
  obtain ⟨η, hη, h1⟩ := exists_logMap_eq ⟨γ, hγ⟩
  rw [h1, h η hη]

section Above

variable (h : IsCATOn κ (closedBall p ρ)) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ' : √κ * ρ < π / 2)
include h hρ hρ'

theorem exists_isShortestTo_of_isCATOn (hx : x ∈ closedBall p ρ) (hxp : x ≠ p) :
    ∃ γ : ShortestFrom p, IsShortestTo γ x := by
  obtain ⟨σ, hσ⟩ := h.exists_isGeodesicSegment (mem_closedBall_self hρ.le) hx
    (((mul_le_mul_of_nonneg_left (mem_closedBall'.1 hx) (sqrt_nonneg _)).trans_lt hρ').trans
      (half_lt_self pi_pos))
  exact exists_isShortestTo hσ hxp

include hκ

/-- For curvature bounded above shortest paths from `p` to the same point have the same direction.
-/
theorem direction_eq_of_isCATOn (hx : x ∈ closedBall p ρ) {γ η : ShortestFrom p}
    (hγ : IsShortestTo γ x) (hη : IsShortestTo η x) : direction γ = direction η := by
  have hx' := mem_closedBall'.1 hx
  have h1 := h.mul_dist_mk_direction_le hκ hρ hρ' ⟨dist_nonneg, hx'⟩ ⟨dist_nonneg, hx'⟩
    hγ.isShortestOn hη.isShortestOn
  rw [hγ.target, hη.target, dist_self] at h1
  have h2 := nonpos_of_mul_nonpos_right h1 (sn_div_pos hρ (hρ'.trans (half_lt_self pi_pos)))
  have h3 := dist_le_zero.1 h2
  rcases ((mk_eq_mk_iff dist_nonneg (sqrt_zero_mul_le _) dist_nonneg (sqrt_zero_mul_le _)).1
    h3).2 with h4 | h4 | h4
  · exact absurd h4 hγ.pos.ne'
  · simp [pi_pos.ne] at h4
  · exact edist_eq_zero.1 h4

/-- **The logarithmic map does not depend on choices** near `p`, for curvature bounded above. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.logMap_eq (hx : x ∈ closedBall p ρ)
    {γ : ShortestFrom p} (hγ : IsShortestTo γ x) :
    logMap p x = mk 0 (dist p x) (direction γ) :=
  logMap_eq_of_forall hγ fun _ hη => direction_eq_of_isCATOn h hκ hρ hρ' hx hη hγ

theorem _root_.TopComb.LengthSpaces.IsCATOn.logMap_apply {γ : ShortestFrom p} {a : ℝ}
    (ha : a ∈ Icc 0 ρ) (hγ : IsShortestOn γ.toFun (Icc 0 a)) :
    logMap p (γ.toFun a) = mk 0 a (direction γ) := by
  have h1 := hγ.dist_zero ⟨ha.1, le_rfl⟩
  rw [γ.source] at h1
  rcases ha.1.eq_or_lt with rfl | h0
  · rw [γ.source, logMap_self, KCone.mk_zero]
  · rw [h.logMap_eq hκ hρ hρ' (by rw [mem_closedBall', h1]; exact ha.2) (isShortestTo_apply h0 hγ),
      h1]

/-- **The logarithmic map is Lipschitz** on the ball of radius `ρ` with the constant
`ρ / curvatureSine κ ρ`, for curvature at most `κ`, `0 ≤ κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.mul_dist_logMap_le (hx : x ∈ closedBall p ρ)
    (hy : y ∈ closedBall p ρ) :
    curvatureSine κ ρ / ρ * dist (logMap p x) (logMap p y) ≤ dist x y := by
  have hq := sn_div_le_one hκ hρ (hρ'.trans (half_lt_self pi_pos))
  have key {z : X} (hz : z ∈ closedBall p ρ) (hzp : z ≠ p) : dist (logMap p p) (logMap p z) =
      dist p z := by
    rw [logMap_self, dist_apex_left, radius_logMap (exists_isShortestTo_of_isCATOn h hρ hρ' hz hzp)]
  rcases eq_or_ne x p with hxp | hxp <;> rcases eq_or_ne y p with hyp | hyp
  · simp [hxp, hyp]
  · rw [hxp, key hy hyp]
    exact mul_le_of_le_one_left dist_nonneg hq
  · rw [hyp, dist_comm, key hx hxp, dist_comm]
    exact mul_le_of_le_one_left dist_nonneg hq
  obtain ⟨γ, hγ, h1⟩ := exists_logMap_eq (exists_isShortestTo_of_isCATOn h hρ hρ' hx hxp)
  obtain ⟨η, hη, h2⟩ := exists_logMap_eq (exists_isShortestTo_of_isCATOn h hρ hρ' hy hyp)
  have h3 := h.mul_dist_mk_direction_le hκ hρ hρ' ⟨dist_nonneg, mem_closedBall'.1 hx⟩
    ⟨dist_nonneg, mem_closedBall'.1 hy⟩ hγ.isShortestOn hη.isShortestOn
  rwa [hγ.target, hη.target, ← h1, ← h2] at h3

theorem _root_.TopComb.LengthSpaces.IsCATOn.lipschitzOnWith_logMap :
    LipschitzOnWith (ρ / curvatureSine κ ρ).toNNReal (logMap p) (closedBall p ρ) := by
  have hq := sn_div_pos hρ (hρ'.trans (half_lt_self pi_pos))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hs : 0 < curvatureSine κ ρ := by
    have := mul_pos hq hρ
    rwa [div_mul_cancel₀ _ hρ.ne'] at this
  rw [coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hs]
  have := h.mul_dist_logMap_le hκ hρ hρ' hx hy
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ] at this
  linarith

end Above

/-- **The logarithmic map does not increase distances** on a ball with curvature at most `0`. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.dist_logMap_le_of_nonpos
    (h : IsCATOn κ (closedBall p ρ)) (hκ : κ ≤ 0) (hx : x ∈ closedBall p ρ)
    (hy : y ∈ closedBall p ρ) : dist (logMap p x) (logMap p y) ≤ dist x y := by
  rcases (dist_nonneg.trans hx).eq_or_lt with rfl | hρ
  · rw [closedBall_zero, mem_singleton_iff] at hx hy
    rw [hx, hy, dist_self, dist_self]
  have := (h.mono_curvature hκ).mul_dist_logMap_le le_rfl hρ (by simp [pi_pos]) hx hy
  rwa [curvatureSine_zero_left, div_self hρ.ne', one_mul] at this

/-- **The logarithmic map is Lipschitz near `p` with a constant that is arbitrarily close to `1`**,
if the curvature is bounded above (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Section 9.1.8). -/
theorem _root_.TopComb.NormalBalls.CurvatureBoundedAbove.exists_lipschitzOnWith_logMap
    [CurvatureBoundedAbove X] (p : X) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r > 0, LipschitzOnWith (1 + ε) (logMap p) (closedBall p r) := by
  obtain ⟨κ, r, hr, -⟩ := CurvatureBoundedAbove.exists_isNormalBall p univ_mem
  have h1 : Tendsto (fun ρ => (curvatureSine (max κ 0) ρ / ρ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_sn_div (max κ 0)).inv₀ one_ne_zero
  have h2 : Tendsto (fun ρ => √(max κ 0) * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul (√(max κ 0))).tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 r := Ioo_mem_nhdsGT hr.pos
  obtain ⟨ρ, h3, h4, h5, h6⟩ := ((h1.eventually_lt_const (by simpa using hε :
    (1 : ℝ) < 1 + ε)).and ((h2.eventually_lt_const (half_pos pi_pos)).and
      (h0.and self_mem_nhdsWithin))).exists
  have hc : IsCATOn (max κ 0) (closedBall p ρ) :=
    (hr.isCATOn.mono (closedBall_subset_ball h5.2)).mono_curvature (le_max_left _ _)
  refine ⟨ρ, h6, (hc.lipschitzOnWith_logMap (le_max_right _ _) h6 h4).weaken ?_⟩
  rw [toNNReal_le_iff_le_coe, ← inv_div]
  exact h3.le

theorem _root_.TopComb.LengthSpaces.IsCBBOn.dist_le_mul_dist_logMap
    (h : IsCBBOn κ (closedBall p ρ)) (hκ : κ ≤ 0) (hρ : 0 < ρ) (hx : x ∈ closedBall p ρ)
    (hy : y ∈ closedBall p ρ) :
    dist x y ≤ curvatureSine κ ρ / ρ * dist (logMap p x) (logMap p y) := by
  have hq : 1 ≤ curvatureSine κ ρ / ρ := (one_le_div hρ).2 (self_le_sn_of_nonpos hκ hρ.le)
  have he {z : X} (hz : z ∈ closedBall p ρ) (hzp : z ≠ p) :
      ∃ γ : ShortestFrom p, IsShortestTo γ z := by
    obtain ⟨σ, hσ⟩ := h.exists_isGeodesicSegment (mem_closedBall_self hρ.le) hz
      (by simp [sqrt_eq_zero_of_nonpos hκ, pi_pos])
    exact exists_isShortestTo hσ hzp
  have key {z : X} (hz : z ∈ closedBall p ρ) (hzp : z ≠ p) : dist (logMap p p) (logMap p z) =
      dist p z := by
    rw [logMap_self, dist_apex_left, radius_logMap (he hz hzp)]
  rcases eq_or_ne x p with hxp | hxp <;> rcases eq_or_ne y p with hyp | hyp
  · simp [hxp, hyp]
  · rw [hxp, key hy hyp]
    exact le_mul_of_one_le_left dist_nonneg hq
  · rw [hyp, dist_comm (logMap p x), key hx hxp, dist_comm]
    exact le_mul_of_one_le_left dist_nonneg hq
  obtain ⟨γ, hγ, h1⟩ := exists_logMap_eq (he hx hxp)
  obtain ⟨η, hη, h2⟩ := exists_logMap_eq (he hy hyp)
  have h3 := h.dist_le_mul_dist_mk_direction hκ hρ ⟨dist_nonneg, mem_closedBall'.1 hx⟩
    ⟨dist_nonneg, mem_closedBall'.1 hy⟩ hγ.isShortestOn hη.isShortestOn
  rwa [hγ.target, hη.target, ← h1, ← h2] at h3

/-- **The exponential map is Lipschitz near the apex with a constant that is arbitrarily close to
`1`**, if the curvature is bounded below: `logMap p` is injective on a ball about `p`, and its
inverse is Lipschitz (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark
9.1.43). -/
theorem _root_.TopComb.LengthSpaces.CurvatureGE.exists_lipschitzOnWith_expMap (κ : ℝ)
    [CurvatureGE κ X] (p : X) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r > 0, InjOn (logMap p) (closedBall p r) ∧
      LeftInvOn (expMap p (closedBall p r)) (logMap p) (closedBall p r) ∧
      LipschitzOnWith (1 + ε) (expMap p (closedBall p r)) (logMap p '' closedBall p r) := by
  have : CurvatureGE (min κ 0) X := CurvatureGE.anti_curvature (κ := κ) (min_le_left _ _)
  obtain ⟨r, hr, hr'⟩ := CurvatureGE.exists_ball (κ := min κ 0) p
  have h0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨ρ, h3, h5, h6⟩ := (((tendsto_sn_div (min κ 0)).eventually_lt_const (by simpa using hε :
    (1 : ℝ) < 1 + ε)).and (h0.and self_mem_nhdsWithin)).exists
  have key {x y : X} (hx : x ∈ closedBall p ρ) (hy : y ∈ closedBall p ρ) :
      dist x y ≤ (1 + ε) * dist (logMap p x) (logMap p y) :=
    ((hr'.mono (closedBall_subset_ball h5.2)).dist_le_mul_dist_logMap (min_le_right _ _) h6 hx
      hy).trans (mul_le_mul_of_nonneg_right h3.le dist_nonneg)
  have hi : InjOn (logMap p) (closedBall p ρ) := fun x hx y hy hxy => by
    have := key hx hy
    rw [hxy, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  have hl : LeftInvOn (expMap p (closedBall p ρ)) (logMap p) (closedBall p ρ) := by
    have : Nonempty X := ⟨p⟩
    exact hi.leftInvOn_invFunOn
  refine ⟨ρ, h6, hi, hl, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hl hx, hl hy]
  simpa using key hx hy

end LogMap

end TopComb.TangentCones
