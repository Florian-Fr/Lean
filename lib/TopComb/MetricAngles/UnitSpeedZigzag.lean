module

public import TopComb.MetricAngles.EuclideanCurves
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Data.Int.Log

/-!
# A path with unit speed that has a direction but no derivative

The path `t ↦ zigzag t • v` moves back and forth on the ray of the unit vector `v`, with unit speed.
On the interval from `4ⁿ` to `4ⁿ⁺¹` the function `zigzag` increases with slope `1` from `4ⁿ / 2` to
`11 / 4 * 4ⁿ` and then decreases with slope `-1` to `2 * 4ⁿ`. The path stays on one ray, and hence
  the
angle between the path and itself exists. The quotient `zigzag t / t` has no limit for `t → 0`.

* `hasUnitSpeedOn_zigzag`: the path is parametrized by arc length on `[0, 1]`.
* `hasAngle_zigzag`, `not_differentiableWithinAt_zigzag`: **the angle with itself exists and is
  zero, and the path is not differentiable at `0`**.

This is a counterexample to the converse of `hasAngle_of_hasDerivWithinAt` for paths parametrized by
arc length, see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Proposition
3.6.27 (2). The criterion that holds in the plane is `exists_hasAngle_iff`.
-/

@[expose] public section

open Real Set Filter TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

/-- A function on the half-line with slopes `1` and `-1` and with `zigzag (4 t) = 4 zigzag t`. -/
noncomputable def zigzag (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else min (t - 4 ^ Int.log 4 t / 2) (6 * 4 ^ Int.log 4 t - t)

theorem zigzag_eq {n : ℤ} {t : ℝ} (ht : t ∈ Icc ((4 : ℝ) ^ n) (4 ^ (n + 1))) :
    zigzag t = min (t - 4 ^ n / 2) (6 * 4 ^ n - t) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h0 : 0 < t := h4.trans_le ht.1
  rw [zigzag, ite_eq_right h0.not_ge]
  rcases ht.2.eq_or_lt with h | h
  · have h1 : Int.log 4 t = n + 1 := by
      rw [h]; exact mod_cast Int.log_zpow (R := ℝ) (b := 4) (by norm_num) (n + 1)
    rw [h1, h, zpow_add_one₀ (by norm_num), min_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · have h1 : Int.log 4 t = n := by
      refine le_antisymm (Int.lt_add_one_iff.1 ?_) ?_
      · exact (Int.lt_zpow_iff_log_lt (b := 4) (by norm_num) h0).1 (mod_cast h)
      · exact (Int.zpow_le_iff_le_log (b := 4) (by norm_num) h0).1 (mod_cast ht.1)
    rw [h1]

private theorem hasUnitSpeedOn_of_edist {f : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = edist x y) : HasUnitSpeedOn f s := by
  refine hasConstantSpeedOnWith_iff_ordered.2 fun x hx y hy hxy => ?_
  have h1 : eVariationOn f (s ∩ Icc x y) ≤ eVariationOn id (s ∩ Icc x y) := by
    refine iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_
    exact (h _ (p.2.2.2 _).1 _ (p.2.2.2 _).1).le
  rw [NNReal.coe_one, one_mul]
  refine le_antisymm (h1.trans ?_) ?_
  · exact ((monotone_id.monotoneOn s).eVariationOn_eq hx hy).le
  · have h2 := eVariationOn.edist_le f (s := s ∩ Icc x y) ⟨hy, hxy, le_rfl⟩ ⟨hx, le_rfl, hxy⟩
    rwa [h y hy x hx, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)] at h2

private theorem hasUnitSpeedOn_step (n : ℤ) :
    HasUnitSpeedOn zigzag (Icc ((4 : ℝ) ^ n) (4 ^ (n + 1))) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h5 : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by rw [zpow_add_one₀ (by norm_num)]; ring
  refine HasUnitSpeedOn.Icc_Icc (y := 13 / 4 * 4 ^ n) (hasUnitSpeedOn_of_edist ?_)
    (hasUnitSpeedOn_of_edist ?_)
  · intro x hx y hy
    rw [zigzag_eq ⟨hx.1, by linarith [hx.2]⟩, zigzag_eq ⟨hy.1, by linarith [hy.2]⟩,
      min_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hy.2]), edist_sub_right]
  · intro x hx y hy
    rw [zigzag_eq ⟨by linarith [hx.1], hx.2⟩, zigzag_eq ⟨by linarith [hy.1], hy.2⟩,
      min_eq_right (by linarith [hx.1]), min_eq_right (by linarith [hy.1]), edist_sub_left]

private theorem hasUnitSpeedOn_Icc (n : ℕ) : HasUnitSpeedOn zigzag (Icc ((4 : ℝ) ^ (-n : ℤ)) 1) :=
    by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Icc_self]
    exact hasConstantSpeedOnWith_of_subsingleton _ subsingleton_singleton _
  | succ n ih =>
    have h := hasUnitSpeedOn_step (-(n + 1 : ℕ) : ℤ)
    rw [show (-(n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring] at h
    exact h.Icc_Icc ih

private theorem zigzag_bounds {t : ℝ} (ht : 0 < t) : 0 ≤ zigzag t ∧ zigzag t ≤ t := by
  have h1 := Int.zpow_log_le_self (R := ℝ) (b := 4) (by norm_num) ht
  have h2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 4) (by norm_num) t
  push_cast at h1 h2
  have h3 : (0 : ℝ) < 4 ^ Int.log 4 t := by positivity
  rw [zigzag_eq ⟨h1, h2.le⟩]
  rw [zpow_add_one₀ (by norm_num)] at h2
  exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩

private theorem exists_pow_le {x : ℝ} (hx : 0 < x) : ∃ n : ℕ, (4 : ℝ) ^ (-n : ℤ) ≤ x := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (show (1 / 4 : ℝ) < 1 by norm_num)
  exact ⟨n, by rw [zpow_neg, zpow_natCast]; simpa using hn.le⟩

private theorem variation_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    eVariationOn zigzag (Icc x y) = ENNReal.ofReal (y - x) := by
  obtain ⟨n, hn⟩ := exists_pow_le hx
  have h := hasUnitSpeedOn_Icc n (x := x) ⟨hn, hxy.trans hy⟩ (y := y) ⟨hn.trans hxy, hy⟩
  rwa [NNReal.coe_one, one_mul, inter_eq_right.2 (Icc_subset_Icc hn hy)] at h

private theorem lipschitzOnWith_zigzag : LipschitzOnWith 1 zigzag (Icc 0 1) := by
  have key {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      edist (zigzag x) (zigzag y) ≤ edist x y := by
    rcases hx.eq_or_lt with rfl | hx
    · rcases hxy.eq_or_lt with rfl | hy0
      · simp
      have h := zigzag_bounds hy0
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, show zigzag 0 = 0 by simp [zigzag]]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg h.1, abs_of_nonneg hy0.le]
      exact h.2
    · refine (eVariationOn.edist_le zigzag (s := Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩).trans ?_
      rw [variation_of_pos hx hxy hy, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hxy)]
  intro x hx y hy
  rw [ENNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · exact key hx.1 h hy.2
  · rw [edist_comm, edist_comm x]; exact key hy.1 h hx.2

private theorem hasUnitSpeedOn_real : HasUnitSpeedOn zigzag (Icc 0 1) := by
  refine hasConstantSpeedOnWith_iff_ordered.2 fun x hx y hy hxy => ?_
  rw [NNReal.coe_one, one_mul, inter_eq_right.2 (Icc_subset_Icc hx.1 hy.2)]
  rcases hx.1.eq_or_lt with rfl | hx0
  · refine le_antisymm ?_ ?_
    · refine (lipschitzOnWith_zigzag.comp_eVariationOn_le (g := id) (s := Icc 0 y)
        fun t ht => ⟨ht.1, ht.2.trans hy.2⟩).trans ?_
      rw [ENNReal.coe_one, one_mul]
      have h := (monotone_id.monotoneOn (Icc 0 y)).eVariationOn_eq ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
      rw [inter_self] at h
      exact h.le
    · rcases hxy.eq_or_lt with rfl | hy0
      · simp
      have h1 : Tendsto (fun e : ℝ => ENNReal.ofReal (y - e)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (y - 0)))
        :=
        (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousWithinAt
      refine le_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT hy0] with e he
      rw [← variation_of_pos he.1 he.2.le hy.2]
      exact eVariationOn.mono _ (Icc_subset_Icc_left he.1.le)
  · exact variation_of_pos hx0 hxy hy.2

variable {V : Type*} [NormedAddCommGroup V] {v : V}

/-- **The path `t ↦ zigzag t • v` is parametrized by arc length** if `v` is a unit vector. -/
theorem hasUnitSpeedOn_zigzag [NormedSpace ℝ V] (hv : ‖v‖ = 1) :
    HasUnitSpeedOn (fun t => zigzag t • v) (Icc 0 1) := by
  intro x hx y hy
  rw [← hasUnitSpeedOn_real hx hy]
  have h (a b : ℝ) : edist (a • v) (b • v) = edist a b := by
    rw [edist_dist, edist_dist, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.dist_eq,
      Real.norm_eq_abs]
  simp only [eVariationOn, h]

/-- A path on the ray of a unit vector forms the angle zero with itself. -/
theorem hasAngle_zigzag [InnerProductSpace ℝ V] (hv : ‖v‖ = 1) :
    HasAngle (fun t => zigzag t • v) (fun t => zigzag t • v) 0 := by
  have h0 : zigzag 0 = 0 := by simp [zigzag]
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < zigzag t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := Int.zpow_log_le_self (R := ℝ) (b := 4) (by norm_num) ht
    have h2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 4) (by norm_num) t
    push_cast at h1 h2
    have h3 : (0 : ℝ) < 4 ^ Int.log 4 t := by positivity
    rw [zigzag_eq ⟨h1, h2.le⟩]
    rw [zpow_add_one₀ (by norm_num)] at h2
    exact lt_min (by linarith) (by linarith)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), zigzag t • v ≠ zigzag 0 • v := by
    filter_upwards [h1] with t ht
    rw [h0, zero_smul]
    exact smul_ne_zero ht.ne' hv0
  have h3 : Tendsto (unitDirection fun t => zigzag t • v) (𝓝[>] 0) (𝓝 v) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with t ht
    rw [unitDirection, h0, zero_smul, sub_zero, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_of_pos ht, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  simpa [InnerProductGeometry.angle_self hv0] using hasAngle_of_tendsto_unitDirection rfl h2 h2 h3
    h3

/-- **The path `t ↦ zigzag t • v` has no right derivative at `0`.** -/
theorem not_differentiableWithinAt_zigzag [NormedSpace ℝ V] (hv : ‖v‖ = 1) :
    ¬ DifferentiableWithinAt ℝ (fun t => zigzag t • v) (Ici 0) 0 := by
  rintro ⟨L, hL⟩
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    (hL.hasDerivWithinAt.mono Ioi_subset_Ici_self)
  have key {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
      (h : ∀ n : ℕ, zigzag (c * 4 ^ (-n : ℤ)) = d * 4 ^ (-n : ℤ)) : ‖L 1‖ = d / c := by
    have h2 : Tendsto (fun n : ℕ => c * (4 : ℝ) ^ (-n : ℤ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => mul_pos hc (by positivity)⟩
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).const_mul c
      simpa [zpow_neg] using this
    refine tendsto_nhds_unique ((h1.comp h2).norm) (tendsto_const_nhds.congr fun n => ?_)
    have h4 : (0 : ℝ) < 4 ^ (-n : ℤ) := by positivity
    have h0 : zigzag 0 = 0 := by simp [zigzag]
    rw [Function.comp_apply, slope_def_module, h, h0, zero_smul, sub_zero, sub_zero, norm_smul,
      norm_smul, hv, mul_one, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hc h4), abs_of_nonneg (mul_nonneg hd h4.le)]
    field_simp
  have h2 : ‖L 1‖ = 1 / 2 / 1 := key one_pos (by norm_num) fun n => by
    have h4 : (0 : ℝ) < 4 ^ (-n : ℤ) := by positivity
    have h5 : (4 : ℝ) ^ ((-n : ℤ) + 1) = 4 * 4 ^ (-n : ℤ) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    rw [one_mul, zigzag_eq (n := -n) ⟨le_rfl, by linarith⟩, min_eq_left (by linarith)]
    ring
  have h3 : ‖L 1‖ = 11 / 4 / (13 / 4) := key (by norm_num) (by norm_num) fun n => by
    have h4 : (0 : ℝ) < 4 ^ (-n : ℤ) := by positivity
    have h5 : (4 : ℝ) ^ ((-n : ℤ) + 1) = 4 * 4 ^ (-n : ℤ) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    rw [zigzag_eq (n := -n) ⟨by linarith, by linarith⟩, min_eq_left (by linarith)]
    ring
  norm_num [h2] at h3

end TopComb.MetricAngles
