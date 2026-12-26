module

public import TopComb.HadamardSpaces.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geodesics from a point that stop at their end

For two points `p, x` of a geodesic space let `stoppedGeodesic p x : ℝ≥0 → X` be a shortest path
from `p` to `x` with unit speed that stays at `x` after the time `d(p, x)`. In a CAT(0) space it is
unique. This parametrization makes it possible to compare the points of the space with the rays that
start at `p`.

* `dist_stoppedGeodesic_sq_le`: a point `w` with `d(p, w) ≤ t` and `d(w, x) ≤ d(p, x) - t + ε` is at
  distance at most `√(2 t ε + ε²)` from the point of the geodesic at the time `t`.
* `eq_stoppedGeodesic`: the case `ε = 0`, uniqueness.
* `dist_sub_dist_stoppedGeodesic_le`: for points `w` near `p`, the difference `d(x, w) - d(x, p)`
  changes little if `x` is replaced by a point of the geodesic from `p` to `x` far from `p`.
* `lipschitzWith_stoppedGeodesic`: in a Hadamard space `stoppedGeodesic p x t` depends on `x` in a
  `1`-Lipschitz way, since it is the nearest point of the closed ball with centre `p` and radius
  `t`.

These are the estimates behind the cone topology, compare Lemma II.8.3 and Section II.8 of
M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces
open scoped NNReal

namespace TopComb.IdealBoundary

section Geodesic

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X]

/-- A shortest path from `p` to `x` with unit speed that stays at `x` after the time `d(p, x)`. -/
noncomputable def stoppedGeodesic (p x : X) (t : ℝ≥0) : X :=
  (IsGeodesicSpace.exists_isGeodesicSegment p x).choose (min (t : ℝ) (dist p x) / dist p x)

theorem dist_stoppedGeodesic (p x : X) (s t : ℝ≥0) :
    dist (stoppedGeodesic p x s) (stoppedGeodesic p x t) =
      |min (s : ℝ) (dist p x) - min (t : ℝ) (dist p x)| := by
  have h := (IsGeodesicSpace.exists_isGeodesicSegment p x).choose_spec
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h0 | h0
  · simp [stoppedGeodesic, ← h0]
  · have hi (s : ℝ≥0) : min (s : ℝ) (dist p x) / dist p x ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (min_le_right _ _) h0.le⟩
    rw [stoppedGeodesic, stoppedGeodesic, h.dist_eq _ (hi s) _ (hi t), ← sub_div, abs_div,
      abs_of_pos h0, div_mul_cancel₀ _ h0.ne']

@[simp]
theorem stoppedGeodesic_zero (p x : X) : stoppedGeodesic p x 0 = p := by
  have h := (IsGeodesicSpace.exists_isGeodesicSegment p x).choose_spec
  rw [stoppedGeodesic, NNReal.coe_zero, min_eq_left dist_nonneg, zero_div, h.source]

theorem dist_left_stoppedGeodesic (p x : X) (t : ℝ≥0) :
    dist p (stoppedGeodesic p x t) = min (t : ℝ) (dist p x) := by
  conv_lhs => rw [← stoppedGeodesic_zero p x]
  rw [stoppedGeodesic_zero, show dist p _ = dist (stoppedGeodesic p x 0) _ by
    rw [stoppedGeodesic_zero], dist_stoppedGeodesic, NNReal.coe_zero, min_eq_left dist_nonneg,
    zero_sub, abs_neg, abs_of_nonneg (by positivity)]

/-- After the time `d(p, x)` the curve is at `x`. -/
theorem stoppedGeodesic_of_le {p x : X} {t : ℝ≥0} (h : dist p x ≤ t) :
    stoppedGeodesic p x t = x := by
  have h1 := (IsGeodesicSpace.exists_isGeodesicSegment p x).choose_spec
  rw [stoppedGeodesic, min_eq_right h]
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, h1.source]
    exact dist_eq_zero.1 h0.symm
  · rw [div_self h0.ne', h1.target]

theorem dist_stoppedGeodesic_right (p x : X) (t : ℝ≥0) :
    dist (stoppedGeodesic p x t) x = dist p x - min (t : ℝ) (dist p x) := by
  have h : stoppedGeodesic p x (nndist p x) = x := stoppedGeodesic_of_le le_rfl
  have h1 := dist_stoppedGeodesic p x t (nndist p x)
  rw [h, coe_nndist, min_self, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (min_le_right _ _))] at h1
  exact h1

@[simp]
theorem stoppedGeodesic_self (p : X) (t : ℝ≥0) : stoppedGeodesic p p t = p :=
  stoppedGeodesic_of_le (by simp)

theorem lipschitzWith_stoppedGeodesic_time (p x : X) : LipschitzWith 1 (stoppedGeodesic p x) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [dist_stoppedGeodesic, NNReal.coe_one, one_mul, NNReal.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

end Geodesic

/-! ### CAT(0) spaces -/

section CATZero

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

/-- The CAT(0) inequality at a point of the geodesic from `p` to `x`. -/
theorem mul_dist_stoppedGeodesic_sq_le (p x w : X) {t : ℝ≥0} (ht : t ≤ dist p x) :
    dist p x * dist w (stoppedGeodesic p x t) ^ 2 ≤
      (dist p x - t) * dist w p ^ 2 + t * dist w x ^ 2 - t * (dist p x - t) * dist p x := by
  have h := (IsGeodesicSpace.exists_isGeodesicSegment p x).choose_spec
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h0 | h0
  · have h1 : (t : ℝ) = 0 := le_antisymm (ht.trans_eq h0.symm) t.coe_nonneg
    simp [← h0, h1]
  · have h2 := h.dist_sq_le w (t := t / dist p x) ⟨by positivity, div_le_one_of_le₀ ht h0.le⟩
    rw [stoppedGeodesic, min_eq_left ht]
    refine (mul_le_mul_of_nonneg_left h2 h0.le).trans_eq ?_
    field_simp

/-- **A point that is almost between `p` and `x` is near the geodesic from `p` to `x`.** -/
theorem dist_stoppedGeodesic_sq_le {p x w : X} {t : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) (h1 : dist p w ≤ t)
    (h2 : dist x w ≤ dist x p - t + ε) :
    dist w (stoppedGeodesic p x t) ^ 2 ≤ 2 * t * ε + ε ^ 2 := by
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  rw [dist_comm x p] at h2
  rcases le_total (t : ℝ) (dist p x) with ht | ht
  · have h3 := mul_dist_stoppedGeodesic_sq_le p x w ht
    rw [dist_comm w p, dist_comm w x] at h3
    rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with h0 | h0
    · have h4 : (t : ℝ) = 0 := le_antisymm (ht.trans_eq h0.symm) ht0
      have h5 : p = w := dist_le_zero.1 (h1.trans_eq h4)
      have h6 : t = 0 := NNReal.coe_eq_zero.1 h4
      rw [h6, stoppedGeodesic_zero, h5, dist_self, zero_pow two_ne_zero]
      positivity
    · have h4 : dist p w ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      have h5 : dist x w ^ 2 ≤ (dist p x - t + ε) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 ht)
      have h7 := mul_le_mul_of_nonneg_left h5 ht0
      refine le_of_mul_le_mul_left (h3.trans ?_) h0
      nlinarith [mul_nonneg (mul_nonneg ht0 ht0) hε,
        mul_nonneg (sub_nonneg.2 ht) (sq_nonneg ε)]
  · rw [stoppedGeodesic_of_le ht, dist_comm w x]
    have h3 : dist x w ≤ ε := by linarith
    have h4 : dist x w ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg h3 2
    have h5 : 0 ≤ 2 * t * ε := by positivity
    linarith

/-- **Uniqueness of the geodesic from `p` to `x`.** -/
theorem eq_stoppedGeodesic {p x w : X} {t : ℝ≥0} (h1 : dist p w ≤ t)
    (h2 : dist x w ≤ dist x p - t) : w = stoppedGeodesic p x t := by
  have h3 := dist_stoppedGeodesic_sq_le le_rfl h1 (h2.trans_eq (add_zero _).symm)
  rw [mul_zero, zero_pow two_ne_zero, add_zero] at h3
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

/-- The geodesic to a point of the geodesic from `p` to `x` is a piece of it. -/
theorem stoppedGeodesic_stoppedGeodesic (p x : X) (s t : ℝ≥0) :
    stoppedGeodesic p (stoppedGeodesic p x t) s = stoppedGeodesic p x (min s t) := by
  rcases le_total (min (t : ℝ) (dist p x)) s with h | h
  · rw [stoppedGeodesic_of_le (by rwa [dist_left_stoppedGeodesic])]
    refine dist_eq_zero.1 ?_
    rw [dist_stoppedGeodesic, abs_eq_zero, sub_eq_zero, NNReal.coe_min]
    rcases le_total (t : ℝ) s with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]
      rcases le_total (t : ℝ) (dist p x) with h2 | h2
      · rw [min_eq_left h2] at h ⊢
        rw [h1.antisymm h, min_eq_left h2]
      · rw [min_eq_right h2] at h ⊢
        rw [min_eq_right h]
  · have hst : s ≤ t := by exact_mod_cast h.trans (min_le_left _ _)
    have hsx : (s : ℝ) ≤ dist p x := h.trans (min_le_right _ _)
    rw [min_eq_left hst]
    refine (eq_stoppedGeodesic ?_ ?_).symm
    · rw [dist_left_stoppedGeodesic]
      exact min_le_left _ _
    · rw [dist_stoppedGeodesic, dist_comm _ p, dist_left_stoppedGeodesic, min_eq_left hsx,
        abs_of_nonneg (sub_nonneg.2 h)]

/-- **The difference `d(x, w) - d(x, p)` is almost determined by the beginning of the geodesic from
`p` to `x`.** -/
theorem dist_sub_dist_stoppedGeodesic_le {p x w : X} {t : ℝ≥0} {D : ℝ} (ht : 0 < t)
    (hw : dist p w ≤ D) (hD : 2 * D ≤ t) :
    |(dist x w - dist x p) -
      (dist (stoppedGeodesic p x t) w - dist (stoppedGeodesic p x t) p)| ≤ D ^ 2 / t := by
  have ht0 : (0 : ℝ) < t := ht
  have hD0 : 0 ≤ D := dist_nonneg.trans hw
  have hK : 0 ≤ D ^ 2 / t := by positivity
  rw [dist_comm _ p, dist_comm (stoppedGeodesic p x t) p, dist_left_stoppedGeodesic]
  rcases le_total (t : ℝ) (dist p x) with htx | htx
  · rw [min_eq_left htx]
    set u := stoppedGeodesic p x t with hu
    have h1 : dist u x = dist p x - t := by rw [hu, dist_stoppedGeodesic_right, min_eq_left htx]
    have h2 : dist x w ≤ dist u x + dist u w := dist_triangle_left x w u
    have h3 := mul_dist_stoppedGeodesic_sq_le p x w htx
    rw [← hu, dist_comm w p, dist_comm w x, dist_comm w u] at h3
    set L := dist p x
    set a := dist x w - L with ha
    have hL : 0 < L := ht0.trans_le htx
    have ha1 : -D ≤ a := by
      have := dist_triangle_right p x w
      linarith
    have h4 : dist x w = L + a := by rw [ha]; ring
    have h5 : dist p w ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hw 2
    have h6 : dist u w ^ 2 ≤ (t + a) ^ 2 + D ^ 2 := by
      refine le_of_mul_le_mul_left (h3.trans ?_) hL
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 htx),
        mul_nonneg (sub_nonneg.2 htx) (sq_nonneg a), mul_nonneg ht0.le (sq_nonneg D)]
    have h7 : dist u w ≤ t + a + D ^ 2 / t := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      have h8 : D ^ 2 / t * t = D ^ 2 := div_mul_cancel₀ _ ht0.ne'
      nlinarith [mul_nonneg hK (show 0 ≤ 2 * (t + a) - t by linarith), sq_nonneg (D ^ 2 / t)]
    rw [abs_le]
    constructor <;> linarith
  · rw [stoppedGeodesic_of_le htx, min_eq_right htx, sub_self, abs_zero]
    exact hK

variable [CompleteSpace X]

/-- The point of the geodesic from `p` to `x` at the time `t` is the nearest point to `x` in the
closed ball with centre `p` and radius `t`. -/
theorem stoppedGeodesic_eq_nearestPoint (p x : X) (t : ℝ≥0) :
    stoppedGeodesic p x t = nearestPoint {y | dist p y ≤ t} x := by
  have hC : IsGeodConvex {y | dist p y ≤ t} := (isGeodConvexFun_dist p).isGeodConvex_le t
  have hc : IsComplete {y | dist p y ≤ t} :=
    (isClosed_le (by fun_prop) continuous_const).isComplete
  have hm : stoppedGeodesic p x t ∈ {y | dist p y ≤ t} :=
    (dist_left_stoppedGeodesic p x t).trans_le (min_le_left _ _)
  rcases le_total (t : ℝ) (dist p x) with ht | ht
  · refine (eq_stoppedGeodesic (nearestPoint_mem hC hc ⟨_, hm⟩ x) ?_).symm
    refine ((nearestPoint_spec hC hc ⟨_, hm⟩ x).2 hm).trans_eq ?_
    rw [dist_comm x, dist_stoppedGeodesic_right, min_eq_left ht, dist_comm p]
  · rw [stoppedGeodesic_of_le ht, nearestPoint_of_mem hC hc ht]

/-- **The geodesics from `p` depend on their end point in a `1`-Lipschitz way**, uniformly in the
time. -/
theorem lipschitzWith_stoppedGeodesic (p : X) (t : ℝ≥0) :
    LipschitzWith 1 fun x => stoppedGeodesic p x t := by
  have hC : IsGeodConvex {y | dist p y ≤ t} := (isGeodConvexFun_dist p).isGeodConvex_le t
  have hc : IsComplete {y | dist p y ≤ t} :=
    (isClosed_le (by fun_prop) continuous_const).isComplete
  simp only [stoppedGeodesic_eq_nearestPoint]
  exact lipschitzWith_nearestPoint hC hc ⟨p, by simp⟩

end CATZero

end TopComb.IdealBoundary
