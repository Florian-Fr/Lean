module

public import TopComb.MetricGluing.ConeAndCylinder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quotients of the plane by finite groups of rotations

For `k ≥ 2` the quotient of the plane by the group of the `k` rotations about the origin by the
multiples of the angle `2 π / k` is isometric to the cone `x² + y² = z² / (k² - 1)`, `z ≥ 0`, with
the intrinsic metric (`rotationConeIsometryEquiv`). The plane is `ℂ`, and the rotations are the
multiplications by the `k`-th roots of unity.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 3.3.9.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

variable {k : ℕ}

/-- The unit complex number with the same argument as `z`, and `0` for `z = 0`. -/
private def unitOf (z : ℂ) : ℂ := z / ‖z‖

private theorem norm_mul_unitOf (z : ℂ) : (‖z‖ : ℂ) * unitOf z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact mul_div_cancel₀ z (by simpa using hz)

private theorem norm_unitOf {z : ℂ} (hz : z ≠ 0) : ‖unitOf z‖ = 1 := by
  rw [unitOf, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

private theorem unitOf_mul {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : ‖u‖ = 1) : unitOf (a * u) = u := by
  rw [unitOf, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
  exact mul_div_cancel_left₀ u (by exact_mod_cast ha.ne')

/-- The distance in polar coordinates. -/
private theorem norm_polar_sub_sq (a b : ℝ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(a : ℂ) * u - b * v‖ ^ 2 = (a - b) ^ 2 + a * b * ‖u - v‖ ^ 2 := by
  have h1 : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have h2 : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (a ^ 2 - a * b) * h1 + (b ^ 2 - a * b) * h2

private theorem norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ n * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : u ^ (n + 1) - v ^ (n + 1) = (u ^ n - v ^ n) * u + v ^ n * (u - v) := by ring
    calc ‖u ^ (n + 1) - v ^ (n + 1)‖ ≤ ‖(u ^ n - v ^ n) * u‖ + ‖v ^ n * (u - v)‖ := by
          rw [h]; exact norm_add_le _ _
      _ = ‖u ^ n - v ^ n‖ + ‖u - v‖ := by
          rw [norm_mul, norm_mul, hu, mul_one, norm_pow, hv, one_pow, one_mul]
      _ ≤ (n + 1 : ℕ) * ‖u - v‖ := by push_cast; linarith

/-- The slope `√(1 - 1 / k²)` of the cone that belongs to `k` rotations. -/
private def slope (k : ℕ) : ℝ := √(1 - 1 / (k : ℝ) ^ 2)

private theorem one_lt_sq (hk : 2 ≤ k) : (1 : ℝ) < (k : ℝ) ^ 2 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

private theorem slope_sq (hk : 2 ≤ k) : slope k ^ 2 = 1 - 1 / (k : ℝ) ^ 2 := by
  refine Real.sq_sqrt (sub_nonneg.2 ?_)
  exact (div_le_one (by linarith [one_lt_sq hk])).2 (one_lt_sq hk).le

private theorem slope_pos (hk : 2 ≤ k) : 0 < slope k :=
  Real.sqrt_pos.2 (sub_pos.2 ((div_lt_one (by linarith [one_lt_sq hk])).2 (one_lt_sq hk)))

/-- The point of the cone with the coordinates of `z` in the plane: its distance from the apex is
`‖z‖`, and its angle is `k` times the angle of `z`. -/
def rotationConeMap (hk : 2 ≤ k) (z : ℂ) : cone (1 / ((k : ℝ) ^ 2 - 1)) :=
  ⟨point3 ((‖z‖ / k : ℝ) * (z / ‖z‖) ^ k) (√(1 - 1 / (k : ℝ) ^ 2) * ‖z‖), by
    have h1 := one_lt_sq hk
    have h0 : (k : ℝ) ≠ 0 := by positivity
    refine ⟨?_, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z)⟩
    rw [point3_fst, point3_snd, mul_pow _ ‖z‖, ← slope, slope_sq hk]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [norm_mul, norm_pow, ← unitOf, norm_unitOf hz, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have h2 : (k : ℝ) ^ 2 - 1 ≠ 0 := (sub_pos.2 h1).ne'
      field_simp⟩

private theorem rotationConeMap_fst (hk : 2 ≤ k) (z : ℂ) :
    (rotationConeMap hk z).1.fst = (‖z‖ / k : ℝ) * unitOf z ^ k := rfl

private theorem rotationConeMap_snd (hk : 2 ≤ k) (z : ℂ) :
    (rotationConeMap hk z).1.snd = slope k * ‖z‖ := rfl

private theorem dist_rotationConeMap_sq (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (rotationConeMap hk (a * u)) (rotationConeMap hk (b * v)) ^ 2 =
      (a - b) ^ 2 + a * b * (‖u ^ k - v ^ k‖ / k) ^ 2 := by
  have h0 : (k : ℝ) ≠ 0 := by positivity
  have hn {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : ‖u‖ = 1) : ‖(a : ℂ) * u‖ = a := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [Subtype.dist_eq, dist_space3_sq, rotationConeMap_fst, rotationConeMap_fst,
    rotationConeMap_snd, rotationConeMap_snd, unitOf_mul ha hu, unitOf_mul hb hv, hn ha hu,
    hn hb hv, norm_polar_sub_sq _ _ (by rw [norm_pow, hu, one_pow])
      (by rw [norm_pow, hv, one_pow]), ← mul_sub, mul_pow, slope_sq hk]
  field_simp
  ring

private theorem dist_rotationConeMap_zero (hk : 2 ≤ k) (z : ℂ) :
    dist (rotationConeMap hk 0) (rotationConeMap hk z) = ‖z‖ := by
  refine (sq_eq_sq₀ dist_nonneg (norm_nonneg z)).1 ?_
  have h0 : (k : ℝ) ≠ 0 := by positivity
  rw [Subtype.dist_eq, dist_space3_sq, rotationConeMap_fst, rotationConeMap_fst,
    rotationConeMap_snd, rotationConeMap_snd, norm_zero, zero_div, Complex.ofReal_zero, zero_mul,
    zero_sub, norm_neg, mul_zero, zero_sub, neg_sq, mul_pow, slope_sq hk, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [norm_unitOf hz, one_pow, mul_one]
    field_simp
    ring

theorem lipschitzWith_rotationConeMap (hk : 2 ≤ k) : LipschitzWith 1 (rotationConeMap hk) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [dist_rotationConeMap_zero, dist_zero_left]
  rcases eq_or_ne w 0 with rfl | hw
  · rw [dist_comm, dist_rotationConeMap_zero, dist_zero_right]
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  have h0 : (0 : ℝ) < k := by positivity
  rw [← norm_mul_unitOf z, ← norm_mul_unitOf w, dist_rotationConeMap_sq hk (norm_pos_iff.2 hz)
    (norm_pos_iff.2 hw) (norm_unitOf hz) (norm_unitOf hw), Complex.dist_eq,
    norm_polar_sub_sq _ _ (norm_unitOf hz) (norm_unitOf hw)]
  gcongr
  rw [div_le_iff₀ h0, mul_comm _ (k : ℝ)]
  exact norm_pow_sub_pow_le (norm_unitOf hz) (norm_unitOf hw) k

theorem surjective_rotationConeMap (hk : 2 ≤ k) : Function.Surjective (rotationConeMap hk) := by
  intro q
  have h0 : (0 : ℝ) < k := by positivity
  have hs := slope_pos hk
  have hq : ‖q.1.fst‖ = q.1.snd / slope k / k := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by have := q.2.2; positivity)).1 ?_
    have h1 := one_lt_sq hk
    have h2 : (k : ℝ) ^ 2 - 1 ≠ 0 := (sub_pos.2 h1).ne'
    rw [q.2.1, div_pow, div_pow, slope_sq hk]
    field_simp
  rcases q.2.2.eq_or_lt with h | h
  · refine ⟨0, Subtype.ext ?_⟩
    change point3 _ _ = point3 q.1.fst q.1.snd
    rw [← h, zero_div, zero_div, norm_eq_zero] at hq
    rw [hq, ← h]
    simp
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (unitOf q.1.fst) (n := k) (by positivity)
    have hq0 : q.1.fst ≠ 0 := by
      rw [← norm_pos_iff, hq]
      positivity
    have hu1 : ‖u‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by positivity : k ≠ 0)).1 ?_
      rw [← norm_pow, hu, norm_unitOf hq0]
    have ha : 0 < q.1.snd / slope k := by positivity
    refine ⟨(q.1.snd / slope k : ℝ) * u, Subtype.ext ?_⟩
    have hn : ‖((q.1.snd / slope k : ℝ) : ℂ) * u‖ = q.1.snd / slope k := by
      rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
    change point3 _ (slope k * _) = point3 q.1.fst q.1.snd
    rw [← unitOf, unitOf_mul ha hu1, hu, hn, ← hq, norm_mul_unitOf, mul_div_cancel₀ _ hs.ne']

theorem rotationConeMap_eq_iff (hk : 2 ≤ k) {z w : ℂ} :
    rotationConeMap hk z = rotationConeMap hk w ↔ ∃ ζ : ℂ, ζ ^ k = 1 ∧ z = ζ * w := by
  have hk0 : k ≠ 0 := by positivity
  constructor
  · intro h
    have hn : ‖z‖ = ‖w‖ := by
      rw [← dist_rotationConeMap_zero hk z, h, dist_rotationConeMap_zero]
    rcases eq_or_ne w 0 with rfl | hw
    · rw [norm_zero, norm_eq_zero] at hn
      exact ⟨1, one_pow k, by simp [hn]⟩
    · have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
      have h1 : (‖w‖ / k : ℝ) * unitOf z ^ k = (‖w‖ / k : ℝ) * unitOf w ^ k := by
        have h2 := congrArg (fun p : cone (1 / ((k : ℝ) ^ 2 - 1)) => p.1.fst) h
        simp only [rotationConeMap_fst, hn] at h2
        exact h2
      have h3 : ((‖w‖ / k : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < k := by positivity
        exact_mod_cast (by positivity : (0 : ℝ) < ‖w‖ / k).ne'
      have h4 := mul_left_cancel₀ h3 h1
      refine ⟨z / w, ?_, (div_mul_cancel₀ z hw).symm⟩
      have h5 : z ^ k = w ^ k := by
        rw [← norm_mul_unitOf z, ← norm_mul_unitOf w, mul_pow, mul_pow, hn, h4]
      rw [div_pow, h5, div_self (pow_ne_zero k hw)]
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ1 : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hk0).1 (by rw [← norm_pow, hζ, norm_one])
    refine Subtype.ext ?_
    change point3 _ _ = point3 _ _
    rw [norm_mul, hζ1, one_mul, mul_div_assoc, mul_pow, hζ, one_mul]

/-- Near each of its values the map to the cone is almost isometric. -/
theorem eventually_exists_rotationConeMap_eq (hk : 2 ≤ k) (z : ℂ) (C : ℝ≥0) (hC : 1 < C) :
    ∀ᶠ q in 𝓝 (rotationConeMap hk z), ∃ w, rotationConeMap hk w = q ∧
      edist z w ≤ C * edist (rotationConeMap hk z) q := by
  suffices H : ∀ᶠ q in 𝓝 (rotationConeMap hk z), ∃ w, rotationConeMap hk w = q ∧
      dist z w ≤ C * dist (rotationConeMap hk z) q by
    refine H.mono fun q ⟨w, hw, h⟩ => ⟨w, hw, ?_⟩
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using h
  have hC' : (1 : ℝ) < C := by exact_mod_cast hC
  have hk0 : (0 : ℝ) < k := by positivity
  rcases eq_or_ne z 0 with rfl | hz
  · refine .of_forall fun q => ?_
    obtain ⟨w, rfl⟩ := surjective_rotationConeMap hk q
    refine ⟨w, rfl, ?_⟩
    rw [dist_rotationConeMap_zero, dist_zero_left]
    exact le_mul_of_one_le_left (norm_nonneg w) hC'.le
  -- The logarithm is almost isometric near `1`.
  have hlog : ∀ᶠ u : ℂ in 𝓝 1, ‖Complex.log u‖ ≤ C * ‖u - 1‖ := by
    have h := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).isLittleO.def (sub_pos.2 hC')
    filter_upwards [h] with u hu
    rw [Complex.log_one, sub_zero, inv_one, smul_eq_mul, mul_one] at hu
    calc ‖Complex.log u‖ = ‖(Complex.log u - (u - 1)) + (u - 1)‖ := by rw [sub_add_cancel]
      _ ≤ (C - 1) * ‖u - 1‖ + ‖u - 1‖ := (norm_add_le _ _).trans (by gcongr)
      _ = C * ‖u - 1‖ := by ring
  set u := unitOf z
  have hu : ‖u‖ = 1 := norm_unitOf hz
  have huk : u ^ k ≠ 0 := pow_ne_zero k (norm_pos_iff.1 (by rw [hu]; exact one_pos))
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hfst : (rotationConeMap hk z).1.fst ≠ 0 := by
    rw [rotationConeMap_fst]
    exact mul_ne_zero (by exact_mod_cast (div_pos hr hk0).ne') huk
  have hunit : unitOf (rotationConeMap hk z).1.fst = u ^ k := by
    rw [rotationConeMap_fst]
    exact unitOf_mul (div_pos hr hk0) (by rw [norm_pow, hu, one_pow])
  have hcf : Continuous fun q : cone (1 / ((k : ℝ) ^ 2 - 1)) => q.1.fst := by fun_prop
  have hcont : Tendsto (fun q : cone (1 / ((k : ℝ) ^ 2 - 1)) => unitOf q.1.fst / u ^ k)
      (𝓝 (rotationConeMap hk z)) (𝓝 1) := by
    have h : ContinuousAt (fun q : cone (1 / ((k : ℝ) ^ 2 - 1)) => unitOf q.1.fst / u ^ k)
        (rotationConeMap hk z) := by
      unfold unitOf
      exact (hcf.continuousAt.div (Complex.continuous_ofReal.comp hcf.norm).continuousAt
        (by simpa using hfst)).div_const _
    have h1 := h.tendsto
    rwa [hunit, div_self huk] at h1
  filter_upwards [hcont.eventually hlog, hcf.continuousAt.eventually_ne hfst] with q hq hq0
  -- The point `q` is the image of a point `w`; turn `w` by a root of unity to a point near `z`.
  obtain ⟨w, rfl⟩ := surjective_rotationConeMap hk q
  have hw : w ≠ 0 := by
    rintro rfl
    refine hq0 ?_
    rw [rotationConeMap_fst, norm_zero, zero_div, Complex.ofReal_zero, zero_mul]
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hwu := norm_unitOf hw
  have hunit' : unitOf (rotationConeMap hk w).1.fst = unitOf w ^ k := by
    rw [rotationConeMap_fst]
    exact unitOf_mul (div_pos hs hk0) (by rw [norm_pow, hwu, one_pow])
  rw [hunit'] at hq
  set s : ℂ := unitOf w ^ k / u ^ k
  have hs1 : ‖s‖ = 1 := by rw [norm_div, norm_pow, norm_pow, hu, hwu, one_pow, div_one]
  have hexp : Complex.exp (s.arg * Complex.I) = s := by
    have h := Complex.norm_mul_exp_arg_mul_I s
    rwa [hs1, Complex.ofReal_one, one_mul] at h
  have hlogs : ‖Complex.log s‖ = |s.arg| := by
    rw [Complex.log, hs1, Real.log_one, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  let t : ℂ := Complex.exp (Complex.I * (s.arg / k : ℝ))
  have ht : ‖t‖ = 1 := by
    change ‖Complex.exp _‖ = 1
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have htk : t ^ k = s := by
    change Complex.exp _ ^ k = s
    rw [← Complex.exp_nat_mul, ← hexp]
    congr 1
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    rw [hexp]
    field_simp
  have hut : ‖u * t‖ = 1 := by rw [norm_mul, hu, ht, one_mul]
  have hutk : (u * t) ^ k = unitOf w ^ k := by rw [mul_pow, htk, mul_div_cancel₀ _ huk]
  refine ⟨‖w‖ * (u * t), ?_, ?_⟩
  · refine (rotationConeMap_eq_iff hk).2 ⟨u * t / unitOf w, ?_, ?_⟩
    · have : unitOf w ^ k ≠ 0 := pow_ne_zero k (norm_pos_iff.1 (by rw [hwu]; exact one_pos))
      rw [div_pow, hutk, div_self this]
    · have h1 : unitOf w ≠ 0 := norm_pos_iff.1 (by rw [hwu]; exact one_pos)
      calc (‖w‖ : ℂ) * (u * t) = u * t / unitOf w * (‖w‖ * unitOf w) := by field_simp
        _ = u * t / unitOf w * w := by rw [norm_mul_unitOf]
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have hz' : (‖z‖ : ℂ) * u = z := norm_mul_unitOf z
    have hw' : (‖w‖ : ℂ) * unitOf w = w := norm_mul_unitOf w
    have h1 : dist z (‖w‖ * (u * t)) ^ 2 =
        (‖z‖ - ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ‖t - 1‖ ^ 2 := by
      have h3 := norm_polar_sub_sq ‖z‖ ‖w‖ hu hut
      have h4 : ‖u - u * t‖ = ‖t - 1‖ := by
        rw [show u - u * t = -(u * (t - 1)) by ring, norm_neg, norm_mul, hu, one_mul]
      rwa [hz', ← Complex.dist_eq, h4] at h3
    have h2 : dist (rotationConeMap hk z) (rotationConeMap hk w) ^ 2 =
        (‖z‖ - ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * (‖s - 1‖ / k) ^ 2 := by
      have h3 := dist_rotationConeMap_sq hk hr hs hu hwu
      rw [hz', hw'] at h3
      have h4 : ‖u ^ k - unitOf w ^ k‖ = ‖s - 1‖ := by
        have h5 : unitOf w ^ k - u ^ k = u ^ k * (s - 1) := by
          rw [mul_sub, mul_div_cancel₀ _ huk, mul_one]
        rw [norm_sub_rev, h5, norm_mul, norm_pow, hu, one_pow, one_mul]
      rw [h3, h4]
    have h3 : ‖t - 1‖ ≤ C * (‖s - 1‖ / k) := by
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ← mul_div_assoc]
      gcongr
      exact hlogs.symm.trans_le hq
    rw [h1, mul_pow, h2, mul_add]
    refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hC'.le)) ?_
    rw [mul_left_comm, ← mul_pow]
    gcongr

/-- **The quotient of the plane by a finite group of rotations is a cone** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Example 3.3.9). For `k ≥ 2` glue each point `w` of
`ℂ` with the points `ζ w` for the `k`-th roots of unity `ζ`. The result is isometric to the cone
`x² + y² = z² / (k² - 1)`, `z ≥ 0`, with the intrinsic metric. -/
def rotationConeIsometryEquiv (hk : 2 ≤ k) :
    MetricQuotient (fun z w : ℂ => ∃ ζ : ℂ, ζ ^ k = 1 ∧ z = ζ * w) ≃ᵢ
      IntrinsicSpace (cone (1 / ((k : ℝ) ^ 2 - 1))) :=
  quotientIsometryEquivIntrinsicSpace (lipschitzWith_rotationConeMap hk)
    (surjective_rotationConeMap hk) (eventually_exists_rotationConeMap_eq hk)
    (fun _ _ => (rotationConeMap_eq_iff hk).2)
    fun _ _ h => gluingEDist_eq_zero_of_rel ((rotationConeMap_eq_iff hk).1 h)

end TopComb.MetricGluing
