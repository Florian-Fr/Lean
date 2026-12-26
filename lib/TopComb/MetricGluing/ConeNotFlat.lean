module

public import TopComb.MetricGluing.ConeAndCylinder
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Cones are not flat

No neighbourhood of the apex of the cone `x² + y² = c z²`, `z ≥ 0`, with `c > 0`, is isometric to an
open subset of a Euclidean space, for the intrinsic metric of the cone (`not_isFlat_cone`).

The points at distance `r` from the apex form a circle whose length is less than `2 π r`. In a
Euclidean space two opposite points of a sphere of radius `r` cannot be joined in the sphere by a
chain of points with small steps whose total length is less than `π r` by a fixed amount
(`angle_le_nsmul_arccos`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, after
  Definition 3.3.4.
-/

@[expose] public section

open Set Filter TauCeti InnerProductGeometry
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

/-- If the points `p 0, …, p n` lie on the sphere of radius `r` about `0` and consecutive points
have distance at most `s`, then the angle between `p 0` and `p n` is at most `n` times the angle
that belongs to a chord of length `s`. -/
theorem angle_le_nsmul_arccos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r s : ℝ}
    (hr : 0 < r) {p : ℕ → E} {n : ℕ} (hp : ∀ k ≤ n, ‖p k‖ = r)
    (hs : ∀ k < n, dist (p k) (p (k + 1)) ≤ s) :
    angle (p 0) (p n) ≤ n * Real.arccos (1 - s ^ 2 / (2 * r ^ 2)) := by
  induction n with
  | zero =>
    have h0 : p 0 ≠ 0 := norm_pos_iff.1 ((hp 0 le_rfl).symm ▸ hr)
    rw [angle_self h0]
    simp
  | succ n ih =>
    refine (angle_le_angle_add_angle _ (p n) _).trans ?_
    push_cast
    rw [add_mul, one_mul]
    refine add_le_add (ih (fun k hk => hp k (hk.trans n.le_succ))
      fun k hk => hs k (hk.trans n.lt_succ_self)) (Real.arccos_le_arccos ?_)
    have h1 := hs n n.lt_succ_self
    have h2 : dist (p n) (p (n + 1)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    rw [dist_eq_norm, norm_sub_sq_real, hp n n.le_succ, hp (n + 1) le_rfl] at h2
    rw [hp n n.le_succ, hp (n + 1) le_rfl, sub_le_iff_le_add, ← sub_le_iff_le_add',
      le_div_iff₀ (by positivity)]
    field_simp
    linarith

variable {c : ℝ}

/-- The point of the cone at height `h` in the direction `θ`. -/
private noncomputable def conePoint (hc : 0 < c) (h : ℝ≥0) (θ : ℝ) : cone c :=
  ⟨point3 ((√c * h : ℝ) * Complex.exp (θ * Complex.I)) h, by
    constructor
    · rw [point3_fst, point3_snd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt hc.le]
    · exact h.2⟩

private theorem exists_conePoint_eq (hc : 0 < c) (p : cone c) :
    ∃ (h : ℝ≥0) (θ : ℝ), |θ| ≤ Real.pi ∧ conePoint hc h θ = p := by
  refine ⟨⟨p.1.snd, p.2.2⟩, p.1.fst.arg, Complex.abs_arg_le_pi _, Subtype.ext ?_⟩
  have h1 : ‖p.1.fst‖ = √c * p.1.snd := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) p.2.2)).1 ?_
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact p.2.1
  change point3 ((√c * p.1.snd : ℝ) * Complex.exp (p.1.fst.arg * Complex.I)) p.1.snd = p.1
  rw [← h1, Complex.norm_mul_exp_arg_mul_I]
  rfl

private theorem dist_conePoint (hc : 0 < c) (h h' : ℝ≥0) (θ : ℝ) :
    dist (conePoint hc h θ) (conePoint hc h' θ) = √(1 + c) * |(h : ℝ) - h'| := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [Subtype.dist_eq, dist_space3_sq]
  simp only [conePoint, point3_fst, point3_snd]
  rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, ← mul_sub, norm_mul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity)]
  ring

/-- The distance from the apex. -/
private theorem intrinsicEDist_apex (hc : 0 < c) (h : ℝ≥0) (θ θ' : ℝ) :
    intrinsicEDist (conePoint hc 0 θ') (conePoint hc h θ) = ENNReal.ofReal (√(1 + c) * h) := by
  have h0 : conePoint hc 0 θ' = conePoint hc 0 θ := Subtype.ext (by simp [conePoint])
  have h1 : dist (conePoint hc 0 θ) (conePoint hc h θ) = √(1 + c) * h := by
    rw [dist_conePoint, NNReal.coe_zero, zero_sub, abs_neg, NNReal.abs_eq]
  rw [h0]
  refine le_antisymm ?_ ?_
  · -- The map `t ↦ conePoint |t| θ` is Lipschitz.
    have hL : LipschitzWith ((√(1 + c)).toNNReal)
        fun t : ℝ => conePoint hc ‖t‖₊ θ := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_conePoint, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le s t) (Real.sqrt_nonneg _)
    have h2 := lipschitzWith_toIntrinsicSpace_comp
      (Real.toNNReal_pos.2 (by positivity)).ne' hL 0 h
    rw [Function.comp_apply, Function.comp_apply, edist_toIntrinsicSpace, nnNorm_zero,
      NNReal.nnNorm_eq] at h2
    refine h2.trans_eq ?_
    rw [edist_dist, dist_zero_left, NNReal.norm_eq, ENNReal.ofReal_mul (by positivity)]
    rfl
  · rw [← h1, ← edist_dist]
    exact edist_le_intrinsicEDist _ _

/-- An upper bound for the distance of two points at the same height. -/
private theorem intrinsicEDist_conePoint_le (hc : 0 < c) {h : ℝ≥0} (hh : h ≠ 0) (θ θ' : ℝ) :
    intrinsicEDist (conePoint hc h θ) (conePoint hc h θ') ≤
      ENNReal.ofReal (√c * h * |θ - θ'|) := by
  have hL : LipschitzWith ((√c).toNNReal * h) (conePoint hc h) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [Subtype.dist_eq, dist_space3_sq]
    simp only [conePoint, point3_fst, point3_snd, sub_self]
    rw [zero_pow two_ne_zero, add_zero, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), NNReal.coe_mul,
      Real.coe_toNNReal _ (Real.sqrt_nonneg c)]
    gcongr
    have h1 : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
        Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      push_cast
      ring_nf
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h2 := lipschitzWith_toIntrinsicSpace_comp (mul_ne_zero
    (Real.toNNReal_pos.2 (Real.sqrt_pos.2 hc)).ne' hh) hL θ θ'
  rw [Function.comp_apply, Function.comp_apply, edist_toIntrinsicSpace] at h2
  refine h2.trans_eq ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg c)]

/-- For large `n` a chord that is shorter than the arc by a fixed factor has an angle less than
`π / n`. -/
private theorem exists_nat_mul_arccos_lt {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) :
    ∃ n : ℕ, 0 < n ∧ n * Real.arccos (1 - a * (Real.pi / n) ^ 2 / 2) < Real.pi := by
  have h1 : Tendsto (fun n : ℕ => Real.pi / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hpos : 0 < min 1 (1 - a) := lt_min one_pos (sub_pos.2 ha)
  obtain ⟨n, hn, hn0⟩ := ((h1.eventually_lt_const hpos).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hn0, ?_⟩
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  set x := Real.pi / n
  have hx0 : 0 < x := div_pos Real.pi_pos hn0'
  obtain ⟨hx1, hxa⟩ := lt_min_iff.1 hn
  have hxpi : x ≤ Real.pi := hx1.le.trans (by linarith [Real.pi_gt_three])
  have hcos : Real.cos x < 1 - a * x ^ 2 / 2 := by
    have h2 := (abs_le.1 (Real.cos_bound ((abs_of_pos hx0).trans_le hx1.le))).2
    rw [abs_of_pos hx0] at h2
    have h3 : x ^ 4 ≤ x ^ 2 * x := by nlinarith [pow_pos hx0 2, pow_pos hx0 3]
    nlinarith [pow_pos hx0 2]
  have h2 : Real.arccos (1 - a * x ^ 2 / 2) < x := by
    rw [← Real.arccos_cos hx0.le hxpi]
    refine Real.arccos_lt_arccos (Real.neg_one_le_cos x) (by rwa [Real.arccos_cos hx0.le hxpi]) ?_
    rw [sub_le_self_iff]
    positivity
  calc n * Real.arccos (1 - a * x ^ 2 / 2) < n * x := by gcongr
    _ = Real.pi := mul_div_cancel₀ _ hn0'.ne'

/-- **Cones are not flat.** For `c > 0` the cone `x² + y² = c z²`, `z ≥ 0`, with the intrinsic
metric is not locally isometric to a Euclidean space (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, after Definition 3.3.4, for `c = 1`). -/
theorem not_isFlat_cone (hc : 0 < c) : ¬IsFlat (IntrinsicSpace (cone c)) := by
  rintro ⟨m, hflat⟩
  let o := toIntrinsicSpace (conePoint hc 0 0)
  obtain ⟨U, hU, V, hV, ⟨i⟩⟩ := hflat o
  have ho : o ∈ U := mem_of_mem_nhds hU
  let o' : EuclideanSpace ℝ (Fin m) := (i ⟨o, ho⟩).1
  -- A radius `r` such that all balls of radius `2 r` that are needed lie in `U` and `V`.
  obtain ⟨ε₁, hε₁, hU'⟩ := EMetric.mem_nhds_iff.1 hU
  obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 hV o' (i ⟨o, ho⟩).2
  obtain ⟨h, hh, hh1, hh2⟩ : ∃ h : ℝ≥0, 0 < h ∧ ENNReal.ofReal (√(1 + c) * h) < ε₁ ∧
      √(1 + c) * h < ε₂ := by
    have h1 : Tendsto (fun h : ℝ≥0 => √(1 + c) * h) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun h : ℝ≥0 => √(1 + c) * h := by fun_prop
      have h3 := h2.tendsto 0
      rw [NNReal.coe_zero, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 := (ENNReal.tendsto_ofReal h1).eventually_lt_const (by simpa using hε₁)
    obtain ⟨h, ⟨h5, h6⟩, h7⟩ := ((h4.and (h1.eventually_lt_const hε₂)).and
      self_mem_nhdsWithin).exists
    exact ⟨h, h7, h5, h6⟩
  set r := √(1 + c) * h
  have hr : 0 < r := by positivity
  have hmem (θ : ℝ) : toIntrinsicSpace (conePoint hc h θ) ∈ U := by
    refine hU' ?_
    rw [Metric.mem_eball, edist_comm, edist_toIntrinsicSpace, intrinsicEDist_apex]
    exact hh1
  -- The images of the points at height `h`, seen from the image of the apex.
  let P (θ : ℝ) : EuclideanSpace ℝ (Fin m) := (i ⟨_, hmem θ⟩).1 - o'
  have hPnorm (θ : ℝ) : ‖P θ‖ = r := by
    have h1 : edist o' (i ⟨_, hmem θ⟩).1 = ENNReal.ofReal r := by
      rw [← intrinsicEDist_apex hc h θ 0, ← edist_toIntrinsicSpace]
      exact i.edist_eq ⟨o, ho⟩ ⟨_, hmem θ⟩
    rw [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hr.le] at h1
    rw [← h1, dist_comm, dist_eq_norm]
  have hPdist (θ θ' : ℝ) : dist (P θ) (P θ') ≤ √c * h * |θ - θ'| := by
    have h1 : edist (P θ) (P θ') ≤ ENNReal.ofReal (√c * h * |θ - θ'|) := by
      refine le_trans (le_of_eq ?_) (intrinsicEDist_conePoint_le hc hh.ne' θ θ')
      rw [edist_sub_right, ← edist_toIntrinsicSpace]
      exact i.edist_eq ⟨_, hmem θ⟩ ⟨_, hmem θ'⟩
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  -- The point opposite to the image of the point in the direction `0`.
  obtain ⟨θ, hθ, hopp⟩ : ∃ θ : ℝ, |θ| ≤ Real.pi ∧ P θ = -P 0 := by
    have hq : o' - P 0 ∈ V := hV' (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hPnorm]
      exact hh2)
    obtain ⟨⟨q, hqU⟩, hq'⟩ := i.surjective ⟨_, hq⟩
    obtain ⟨p, rfl⟩ := toIntrinsicSpace.surjective q
    obtain ⟨h', θ, hθ, rfl⟩ := exists_conePoint_eq hc p
    have h1 : ENNReal.ofReal (√(1 + c) * h') = ENNReal.ofReal r := by
      rw [← intrinsicEDist_apex hc h' θ 0, ← edist_toIntrinsicSpace,
        ← hPnorm 0, ← dist_zero_left (P 0), ← edist_dist]
      have h2 := i.edist_eq ⟨o, ho⟩ ⟨_, hqU⟩
      rw [hq'] at h2
      refine h2.symm.trans ?_
      change edist o' (o' - P 0) = _
      rw [edist_dist, edist_dist, dist_eq_norm, sub_sub_cancel, dist_zero_left]
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) hr.le] at h1
    have h3 : h' = h := NNReal.coe_injective (mul_left_cancel₀ (by positivity) h1)
    subst h3
    refine ⟨θ, hθ, ?_⟩
    change (i ⟨_, hmem θ⟩).1 - o' = _
    rw [hq', sub_sub_cancel_left]
  -- A chain of points on the sphere from `P 0` to `P θ`.
  obtain ⟨n, hn, hlt⟩ := exists_nat_mul_arccos_lt (a := c / (1 + c)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := angle_le_nsmul_arccos (p := fun k : ℕ => P (k * (θ / n))) (n := n)
    (s := √c * h * (Real.pi / n)) hr (fun k _ => hPnorm _) fun k _ => by
      refine (hPdist _ _).trans ?_
      gcongr
      rw [← sub_mul, Nat.cast_succ, sub_add_cancel_left, neg_one_mul, abs_neg, abs_div,
        Nat.abs_cast]
      gcongr
  have h2 : (√c * h * (Real.pi / n)) ^ 2 / (2 * r ^ 2) = c / (1 + c) * (Real.pi / n) ^ 2 / 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity)]
    have : (h : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hh.ne'
    field_simp
  have h3 : P 0 ≠ 0 := norm_pos_iff.1 ((hPnorm 0).symm ▸ hr)
  rw [h2] at h1
  simp only [Nat.cast_zero, zero_mul, mul_div_cancel₀ θ hn'.ne', hopp] at h1
  rw [angle_self_neg_of_ne_zero h3] at h1
  exact h1.not_gt hlt

end TopComb.MetricGluing
