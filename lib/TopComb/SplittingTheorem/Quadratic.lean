module

public import TauCeti.Topology.MetricSpace.CBBZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Distances from a line in a space of nonnegative curvature

Let `X` be a geodesic space of nonnegative curvature in the sense of Alexandrov
(`TauCeti.IsCBBZeroSpace`), and let `γ : ℝ → X` be a line, that is, an isometric embedding of `ℝ`.
Then the distances from a point `p` to the points of `γ` are those of a point and a line in the
Euclidean plane:

`d(p, γ t)² = (t - b)² + h²` for all `t` (`dist_line_sq`).

Here `b = footParam γ p` is the parameter of the unique nearest point of the line
(`eq_footParam_of_forall_le`) and `h = d(p, γ b)`. The function `footParam γ` does not increase
distances (`lipschitzWith_footParam`), and `-footParam γ` is the Busemann function of `γ`
(`tendsto_dist_line_sub`).

The proof uses that `d(p, γ t)² - t²` is concave in `t` and that `d(p, γ t) + d(p, γ (-t)) ≥ 2 |t|`.

This is Lemma 10.5.4 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), where
it is stated with angles.
-/

@[expose] public section

open Set TauCeti Filter
open scoped Topology

namespace TopComb.SplittingTheorem

/-- A concave function `f` on `ℝ` with `f t + f (-t) ≥ 0` for all `t` is affine. -/
theorem eq_affine_of_concave {f : ℝ → ℝ}
    (hf : ∀ a b u, 0 ≤ u → u ≤ 1 → (1 - u) * f a + u * f b ≤ f ((1 - u) * a + u * b))
    (h : ∀ t, 0 ≤ f t + f (-t)) (t : ℝ) : f t = f 0 + t * (f 1 - f 0) := by
  -- The even concave function `f t + f (-t)` is bounded below and therefore constant.
  have hsum (t : ℝ) : f (-t) = 2 * f 0 - f t := by
    have h1 := hf t (-t) (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 - 1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring] at h1
    refine le_antisymm (by linarith) ?_
    by_contra! hlt
    have hpos : 0 < 2 * f 0 - f t - f (-t) := by linarith
    have h0 : 0 ≤ f 0 := by linarith [h 0, neg_zero (G := ℝ) ▸ h 0]
    set v := 1 + 2 * f 0 / (2 * f 0 - f t - f (-t)) with hv
    have hv1 : 1 ≤ v := by rw [hv]; linarith [div_nonneg (by linarith : 0 ≤ 2 * f 0) hpos.le]
    have hv0 : 0 < v := by linarith
    have hu : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
    have h2 := hf 0 (v * t) v⁻¹ (inv_nonneg.2 hv0.le) hu
    have h3 := hf 0 (v * -t) v⁻¹ (inv_nonneg.2 hv0.le) hu
    rw [mul_zero, zero_add, inv_mul_cancel_left₀ hv0.ne'] at h2 h3
    have h4 := h (v * t)
    rw [← mul_neg] at h4
    have h5 : (1 - v⁻¹) * (2 * f 0) ≤ f t + f (-t) := by
      nlinarith [mul_nonneg (inv_nonneg.2 hv0.le) h4]
    have h6 : v * (2 * f 0 - f t - f (-t)) ≤ 2 * f 0 := by
      have := mul_le_mul_of_nonneg_left h5 hv0.le
      rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hv0.ne'] at this
      linarith
    rw [hv, add_mul, div_mul_cancel₀ _ hpos.ne'] at h6
    linarith
  -- It is enough to consider `t ≥ 0`.
  wlog ht : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    rw [hsum] at this
    linarith
  refine le_antisymm ?_ ?_
  · rcases le_total 1 t with h1 | h1
    · have ht0 : 0 < t := by linarith
      have h2 := hf 0 t t⁻¹ (inv_nonneg.2 ht) (inv_le_one_of_one_le₀ h1)
      rw [mul_zero, zero_add, inv_mul_cancel₀ ht0.ne'] at h2
      have := mul_le_mul_of_nonneg_left h2 ht
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_inv_cancel₀ ht0.ne'] at this
      linarith
    · have h2 := hf 0 (-1) t ht h1
      rw [show (1 - t) * 0 + t * -1 = -t by ring, hsum, hsum] at h2
      linarith
  · have ht1 : (0 : ℝ) < 1 + t := by linarith
    have h2 := hf (-t) 1 (t / (1 + t)) (by positivity) ((div_le_one ht1).2 (by linarith))
    rw [show (1 - t / (1 + t)) * -t + t / (1 + t) * 1 = 0 by field_simp; ring, hsum] at h2
    have := mul_le_mul_of_nonneg_left h2 ht1.le
    rw [show (1 + t) * ((1 - t / (1 + t)) * (2 * f 0 - f t) + t / (1 + t) * f 1) =
      2 * f 0 - f t + t * f 1 by field_simp; ring] at this
    linarith

/-- An affine function that is bounded below is constant: if `c + t * m ≥ 0` for all `t`, then
`m = 0`. -/
theorem eq_zero_of_forall_affine_nonneg {c m : ℝ} (h : ∀ t, 0 ≤ c + t * m) : m = 0 := by
  by_contra hm
  have := h (-(c + 1) / m)
  rw [div_mul_cancel₀ _ hm] at this
  linarith

section Line

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}

/-- The part of a line between two parameters is a geodesic segment. -/
theorem isGeodesicSegment_of_isometry (hγ : Isometry γ) (a b : ℝ) :
    IsGeodesicSegment (fun u => γ ((1 - u) * a + u * b)) (γ a) (γ b) where
  source := by simp
  target := by simp
  dist_eq s _ t _ := by
    rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq, ← abs_mul, ← abs_neg]
    congr 1
    ring

/-- The reversed line. -/
theorem isometry_reverse (hγ : Isometry γ) : Isometry fun t => γ (-t) :=
  hγ.comp (IsometryEquiv.neg ℝ).isometry

/-- The parameter of the point of the line `γ` that is nearest to `p`, for a line in a space of
nonnegative curvature. The nearest point is unique (`eq_footParam_of_forall_le`). -/
noncomputable def footParam (γ : ℝ → X) (p : X) : ℝ :=
  (1 + dist p (γ 0) ^ 2 - dist p (γ 1) ^ 2) / 2

theorem continuous_footParam (γ : ℝ → X) : Continuous (footParam γ) := by
  unfold footParam
  fun_prop

/-- If the squared distances from `p` to the points of `γ` are given by a monic quadratic
polynomial, then its vertex is `footParam γ p`. -/
theorem footParam_eq {p : X} {b c : ℝ} (h : ∀ t, dist p (γ t) ^ 2 = (t - b) ^ 2 + c) :
    footParam γ p = b := by
  rw [footParam, h, h]
  ring

@[simp]
theorem footParam_apply (hγ : Isometry γ) (s : ℝ) : footParam γ (γ s) = s :=
  footParam_eq (c := 0) fun t => by
    rw [hγ.dist_eq, Real.dist_eq, sq_abs]
    ring

variable [IsCBBZeroSpace X]

/-- **Distances from a line in a space of nonnegative curvature** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Lemma 10.5.4). For a line `γ` and a point `p` with
`b = footParam γ p`, the distances from `p` to the points of the line are
`d(p, γ t)² = (t - b)² + d(p, γ b)²`, as in the Euclidean plane. -/
theorem dist_line_sq (hγ : Isometry γ) (p : X) (t : ℝ) :
    dist p (γ t) ^ 2 = (t - footParam γ p) ^ 2 + dist p (γ (footParam γ p)) ^ 2 := by
  have key := eq_affine_of_concave (f := fun t => dist p (γ t) ^ 2 - t ^ 2) (fun a b u hu hu' => by
    have h := (isGeodesicSegment_of_isometry hγ a b).le_dist_sq p ⟨hu, hu'⟩
    rw [hγ.dist_eq, Real.dist_eq, sq_abs] at h
    linear_combination h) fun t => by
    have h1 := dist_triangle_left (γ t) (γ (-t)) p
    rw [hγ.dist_eq, Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_mul, abs_two] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, sq_abs] at h2
    nlinarith [sq_nonneg (dist p (γ t) - dist p (γ (-t)))]
  have e (t : ℝ) : dist p (γ t) ^ 2 =
      (t - footParam γ p) ^ 2 + (dist p (γ 0) ^ 2 - footParam γ p ^ 2) := by
    have := key t
    rw [footParam]
    linear_combination this
  rw [e t, e (footParam γ p)]
  ring

/-- The point `γ (footParam γ p)` is the only nearest point to `p` on the line `γ` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.5.5). -/
theorem eq_footParam_of_forall_le (hγ : Isometry γ) {p : X} {s : ℝ}
    (hs : ∀ t, dist p (γ s) ≤ dist p (γ t)) : s = footParam γ p := by
  have h := pow_le_pow_left₀ dist_nonneg (hs (footParam γ p)) 2
  rw [dist_line_sq hγ p s] at h
  have := sq_nonneg (s - footParam γ p)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

theorem dist_footParam_le (hγ : Isometry γ) (p : X) (t : ℝ) :
    dist p (γ (footParam γ p)) ≤ dist p (γ t) :=
  (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
    rw [dist_line_sq hγ p t]
    linarith [sq_nonneg (t - footParam γ p)])

theorem abs_sub_footParam_le (hγ : Isometry γ) (p : X) (t : ℝ) :
    |t - footParam γ p| ≤ dist p (γ t) :=
  abs_le_of_sq_le_sq (by
    rw [dist_line_sq hγ p t]
    linarith [sq_nonneg (dist p (γ (footParam γ p)))]) dist_nonneg

/-- For large parameters the distance from `p` to `γ t` is almost `t - footParam γ p`. -/
theorem exists_dist_line_le (hγ : Isometry γ) (p : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t, T ≤ t → footParam γ p ≤ t ∧ dist p (γ t) ≤ t - footParam γ p + ε := by
  set h := dist p (γ (footParam γ p))
  refine ⟨footParam γ p + h ^ 2 / (2 * ε), fun t ht => ?_⟩
  have h0 : 0 ≤ h ^ 2 / (2 * ε) := by positivity
  refine ⟨by linarith, abs_le_of_sq_le_sq' ?_ (by linarith) |>.2⟩
  have h1 : h ^ 2 ≤ (t - footParam γ p) * (2 * ε) := (div_le_iff₀ (by positivity)).1 (by linarith)
  rw [dist_line_sq hγ p t]
  nlinarith

/-- The function `-footParam γ` is the Busemann function of the ray `γ|[0, ∞)`, the limit of
`d(p, γ t) - t` for `t → ∞`. -/
theorem tendsto_dist_line_sub (hγ : Isometry γ) (p : X) :
    Tendsto (fun t => dist p (γ t) - t) atTop (𝓝 (-footParam γ p)) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun t => ha.trans_le ?_, fun a ha => ?_⟩
  · linarith [(le_abs_self _).trans (abs_sub_footParam_le hγ p t)]
  · obtain ⟨T, hT⟩ := exists_dist_line_le hγ p (half_pos (sub_pos.2 ha))
    filter_upwards [eventually_ge_atTop T] with t ht
    linarith [(hT t ht).2]

/-- The parameter of the nearest point on a line does not increase distances. -/
theorem footParam_sub_le (hγ : Isometry γ) (p q : X) :
    footParam γ p - footParam γ q ≤ dist p q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT⟩ := exists_dist_line_le hγ p hε
  have h1 := (hT T le_rfl).2
  have h2 := (le_abs_self _).trans (abs_sub_footParam_le hγ q T)
  linarith [dist_triangle_left q (γ T) p]

theorem lipschitzWith_footParam (hγ : Isometry γ) : LipschitzWith 1 (footParam γ) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    refine abs_sub_le_iff.2 ⟨footParam_sub_le hγ p q, ?_⟩
    rw [dist_comm]
    exact footParam_sub_le hγ q p

/-- The function of the reversed line. -/
theorem footParam_reverse (hγ : Isometry γ) (p : X) :
    footParam (fun t => γ (-t)) p = -footParam γ p :=
  footParam_eq (c := dist p (γ (footParam γ p)) ^ 2) fun t => by
    rw [dist_line_sq hγ p (-t)]
    ring

/-- **Triangles with a side on a line are flat**: if `σ` is a geodesic segment from `p` to the point
`γ a` of the line `γ`, then the distances from the points of `σ` to all points of the line are those
of a Euclidean triangle (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Corollary 10.5.5). -/
theorem dist_sq_eq_of_isGeodesicSegment (hγ : Isometry γ) {p : X} {a : ℝ} {σ : ℝ → X}
    (hσ : IsGeodesicSegment σ p (γ a)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    dist (σ u) (γ t) ^ 2 =
      (1 - u) * dist p (γ t) ^ 2 + u * (t - a) ^ 2 - u * (1 - u) * dist p (γ a) ^ 2 := by
  -- Both sides are monic quadratic polynomials in `t`, the left side is not smaller, and they agree
  -- for `t = a`.
  have h1 (t : ℝ) := hσ.le_dist_sq (γ t) hu
  have h2 := hσ.dist_apply_target hu
  simp only [dist_comm (γ _) (σ u), dist_comm (γ _) p, hγ.dist_eq, Real.dist_eq, sq_abs] at h1
  have h3 := dist_line_sq hγ (σ u) a
  rw [h2] at h3
  have h4 := dist_line_sq hγ p a
  set b := footParam γ p
  set b' := footParam γ (σ u)
  have h5 : 2 * ((1 - u) * b + u * a - b') = 0 := by
    refine eq_zero_of_forall_affine_nonneg (c := 0) fun t => ?_
    have := h1 (t + a)
    rw [dist_line_sq hγ (σ u) (t + a), dist_line_sq hγ p (t + a)] at this
    linear_combination this - h3 + (1 - u) * h4
  rw [dist_line_sq hγ (σ u) t, dist_line_sq hγ p t]
  change (t - b') ^ 2 + _ = (1 - u) * ((t - b) ^ 2 + _) + _ - _
  linear_combination -h3 + (1 - u) * h4 + (t - a) * h5

end Line

end TopComb.SplittingTheorem
