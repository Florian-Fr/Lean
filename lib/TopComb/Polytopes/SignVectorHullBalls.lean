module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.Polytopes.SignVectorHull
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The largest ball in the convex hull of the normalized sign vectors

Let `C_m` be the convex hull of the unit vectors in the directions of the nonzero vectors with
coordinates in `{-1, 0, 1}`, and let `s_m` be the largest radius of a ball contained in `C_m`. Then
`s_m = (∑_{k = 1}^m (√k + √(k - 1))⁻²)^(-1/2)`. The largest ball is unique, and its centre is the
origin. As a consequence `log m / 4 < s_m⁻² < log m / 4 + 5 / 4`, so that `s_m` is asymptotically
equal to `2 / √(log m)`.

The number `s_m` is the reciprocal of the norm of the normal vector `u = (√(i + 1) - √i)` of a
facet. A ball in `C_m` lies in the slabs `|⟪g u, x⟫| ≤ 1` for the symmetries `g` of the cube, which
bounds its radius and determines its centre. Conversely, a vector of norm at most `1 / ‖u‖` is, up
to a symmetry of the cube, a nonnegative combination of the vertices of this facet with sum of the
coefficients at most `1`.

## Main definitions

* `TopComb.signVectorHullRadius m`: the largest radius `s_m` of a ball contained in `C_m`.

## Main results

* `TopComb.isGreatest_radius_signVectorHull`, `TopComb.signVectorHullRadius_eq`: the value of `s_m`.
* `TopComb.closedBall_signVectorHullRadius_subset`, `TopComb.center_eq_zero_of_closedBall_subset`:
  the ball of radius `s_m` about the origin is the only ball of this radius in `C_m`.
* `TopComb.log_div_four_lt_signVectorHullRadius`,
  `TopComb.signVectorHullRadius_lt_log_div_four_add`: the bounds for `s_m⁻²`.
* `TopComb.isEquivalent_signVectorHullRadius`: `s_m ~ 2 / √(log m)`.

## References

* I. Bárány, N. Simányi, *A Note on the Size of the Largest Ball Inside a Convex Polytope*,
  arXiv:math/0505301
-/

@[expose] public section

open Filter Metric
open scoped RealInnerProductSpace Asymptotics

namespace TopComb

variable {m : ℕ}

/-- The largest radius `s_m` of a closed ball, with any centre, that is contained in the convex hull
of the normalized sign vectors. -/
noncomputable def signVectorHullRadius (m : ℕ) : ℝ :=
  sSup {r | ∃ c, closedBall c r ⊆ signVectorHull m}

/-! ### The norm of the normal vector -/

private theorem sum_eq_sum_range (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, 1 / (√(k : ℝ) + √((k : ℝ) - 1)) ^ 2 =
      ∑ i ∈ Finset.range m, 1 / (√((i : ℝ) + 1) + √i) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    push_cast
    rw [add_sub_cancel_right]

/-- The square of the norm of the normal vector `(√(i + 1) - √i)`. -/
theorem norm_prefixNormal_sq (m : ℕ) :
    ‖prefixNormal m‖ ^ 2 = ∑ k ∈ Finset.Icc 1 m, 1 / (√(k : ℝ) + √((k : ℝ) - 1)) ^ 2 := by
  rw [sum_eq_sum_range, EuclideanSpace.norm_sq_eq,
    ← Fin.sum_univ_eq_sum_range fun i => 1 / (√((i : ℝ) + 1) + √i) ^ 2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (i : ℕ))
  have h3 : 0 < √((i : ℝ) + 1) + √(i : ℝ) := by positivity
  rw [Real.norm_eq_abs, sq_abs, ← one_div_pow]
  congr 1
  change √((i : ℝ) + 1) - √(i : ℝ) = _
  rw [eq_div_iff h3.ne']
  linear_combination h1 - h2

theorem norm_prefixNormal_pos (hm : 0 < m) : 0 < ‖prefixNormal m‖ := by
  refine norm_pos_iff.2 fun h => ?_
  simpa [h] using inner_prefixNormal_prefixVector (⟨0, hm⟩ : Fin m)

private theorem inv_norm_prefixNormal (m : ℕ) : ‖prefixNormal m‖⁻¹ =
    (∑ k ∈ Finset.Icc 1 m, 1 / (√(k : ℝ) + √((k : ℝ) - 1)) ^ 2) ^ (-(1 / 2) : ℝ) := by
  rw [← norm_prefixNormal_sq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)]

/-! ### The largest ball -/

/-- The ball of radius `1 / ‖u‖` about the origin is contained in `C_m`. -/
private theorem closedBall_inv_norm_subset (hm : 0 < m) :
    closedBall 0 ‖prefixNormal m‖⁻¹ ⊆ signVectorHull m := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  obtain ⟨g, hg, w, hw, hw0, rfl⟩ := exists_cubeSymmetry_antitone x
  rw [LinearIsometryEquiv.norm_map] at hx
  refine map_mem_signVectorHull hg ?_
  obtain ⟨c, hc, h1, h2⟩ := exists_nonneg_combination_prefixVector hw hw0
  have h3 : ∑ k, c k ≤ 1 := by
    rw [h2]
    calc ⟪prefixNormal m, w⟫ ≤ ‖prefixNormal m‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖prefixNormal m‖ * ‖prefixNormal m‖⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (norm_prefixNormal_pos hm).ne'
  have h4 : (1 - ∑ k, c k) • (0 : EuclideanSpace ℝ (Fin m)) + ∑ k, c k • prefixVector k ∈
      signVectorHull m := by
    have h5 := (convex_convexHull ℝ (normalizedSignVectors m)).sum_mem
      (t := Finset.univ) (w := fun o : Option (Fin m) => o.elim (1 - ∑ k, c k) c)
      (z := fun o => o.elim 0 prefixVector) ?_ ?_ ?_
    · rw [Fintype.sum_option] at h5
      exact h5
    · rintro (_ | k) -
      · exact sub_nonneg.2 h3
      · exact hc k
    · rw [Fintype.sum_option]
      exact sub_add_cancel _ _
    · rintro (_ | k) -
      · exact zero_mem_signVectorHull hm
      · exact subset_convexHull ℝ _ (prefixVector_mem k)
  rwa [smul_zero, zero_add, h1] at h4

private theorem inner_add_mul_norm_le (hm : 0 < m) {c : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hr : 0 ≤ r) (h : closedBall c r ⊆ signVectorHull m)
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    ⟪g (prefixNormal m), c⟫ + r * ‖prefixNormal m‖ ≤ 1 := by
  have hpos := norm_prefixNormal_pos hm
  have h1 : c + (r * ‖prefixNormal m‖⁻¹) • g (prefixNormal m) ∈ closedBall c r := by
    rw [mem_closedBall, dist_self_add_left, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have h2 := inner_map_prefixNormal_le_one hg (h h1)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map] at h2
  have h3 : r * ‖prefixNormal m‖⁻¹ * ‖prefixNormal m‖ ^ 2 = r * ‖prefixNormal m‖ := by
    field_simp
  rwa [h3] at h2

private theorem inner_neg_add_mul_norm_le (hm : 0 < m) {c : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hr : 0 ≤ r) (h : closedBall c r ⊆ signVectorHull m)
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    -⟪g (prefixNormal m), c⟫ + r * ‖prefixNormal m‖ ≤ 1 := by
  rw [← inner_neg_right]
  refine inner_add_mul_norm_le hm hr (fun x hx => ?_) hg
  rw [← neg_neg x]
  refine neg_mem_signVectorHull (h ?_)
  rwa [mem_closedBall, ← dist_neg_neg, neg_neg]

private theorem isGreatest_inv_norm (hm : 0 < m) :
    IsGreatest {r | ∃ c, closedBall c r ⊆ signVectorHull m} ‖prefixNormal m‖⁻¹ := by
  refine ⟨⟨0, closedBall_inv_norm_subset hm⟩, fun r ⟨c, hc⟩ => ?_⟩
  have hpos := norm_prefixNormal_pos hm
  rcases le_total r 0 with hr | hr
  · exact hr.trans (inv_pos.2 hpos).le
  · have h1 := inner_add_mul_norm_le hm hr hc (cubeSymmetries m).one_mem
    have h2 := inner_neg_add_mul_norm_le hm hr hc (cubeSymmetries m).one_mem
    rw [← one_div, le_div_iff₀ hpos]
    linarith

private theorem signVectorHullRadius_eq_inv_norm (hm : 0 < m) :
    signVectorHullRadius m = ‖prefixNormal m‖⁻¹ :=
  (isGreatest_inv_norm hm).csSup_eq

/-- **The largest ball in the convex hull of the normalized sign vectors** has the radius
`(∑_{k = 1}^m (√k + √(k - 1))⁻²)^(-1/2)`, where all centres are admitted (Theorem of
arXiv:math/0505301). -/
theorem isGreatest_radius_signVectorHull (hm : 0 < m) :
    IsGreatest {r : ℝ | ∃ c, closedBall c r ⊆ signVectorHull m}
      ((∑ k ∈ Finset.Icc 1 m, 1 / (√(k : ℝ) + √((k : ℝ) - 1)) ^ 2) ^ (-(1 / 2) : ℝ)) :=
  inv_norm_prefixNormal m ▸ isGreatest_inv_norm hm

/-- The value of the largest radius `s_m` (Theorem of arXiv:math/0505301). -/
theorem signVectorHullRadius_eq (hm : 0 < m) : signVectorHullRadius m =
    (∑ k ∈ Finset.Icc 1 m, 1 / (√(k : ℝ) + √((k : ℝ) - 1)) ^ 2) ^ (-(1 / 2) : ℝ) :=
  (isGreatest_radius_signVectorHull hm).csSup_eq

theorem signVectorHullRadius_pos (hm : 0 < m) : 0 < signVectorHullRadius m := by
  rw [signVectorHullRadius_eq_inv_norm hm]
  exact inv_pos.2 (norm_prefixNormal_pos hm)

/-- The ball of the largest radius `s_m` about the origin is contained in `C_m`. -/
theorem closedBall_signVectorHullRadius_subset (hm : 0 < m) :
    closedBall 0 (signVectorHullRadius m) ⊆ signVectorHull m := by
  rw [signVectorHullRadius_eq_inv_norm hm]
  exact closedBall_inv_norm_subset hm

/-- A largest ball in `C_m` is centred at the origin (introduction of arXiv:math/0505301). -/
theorem center_eq_zero_of_closedBall_subset (hm : 0 < m) {c : EuclideanSpace ℝ (Fin m)}
    (h : closedBall c (signVectorHullRadius m) ⊆ signVectorHull m) : c = 0 := by
  have hr := signVectorHullRadius_pos hm
  have h1 {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)}
      (hg : g ∈ cubeSymmetries m) : ⟪g (prefixNormal m), c⟫ = 0 := by
    have h2 := inner_add_mul_norm_le hm hr.le h hg
    have h3 := inner_neg_add_mul_norm_le hm hr.le h hg
    rw [signVectorHullRadius_eq_inv_norm hm,
      inv_mul_cancel₀ (norm_prefixNormal_pos hm).ne'] at h2 h3
    linarith
  obtain ⟨g, hg, w, hw, hw0, rfl⟩ := exists_cubeSymmetry_antitone c
  have h2 := h1 hg
  rw [LinearIsometryEquiv.inner_map_map] at h2
  obtain ⟨a, ha, h3, h4⟩ := exists_nonneg_combination_prefixVector hw hw0
  rw [h2] at h4
  have h5 : w = 0 := by
    rw [← h3]
    exact Finset.sum_eq_zero fun k hk => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun k _ => ha k).1 h4 k hk, zero_smul]
  rw [h5, map_zero]

/-! ### Bounds -/

private theorem harmonic_div_four_le (m : ℕ) :
    (harmonic m : ℝ) / 4 ≤ ∑ i ∈ Finset.range m, 1 / (√((i : ℝ) + 1) + √i) ^ 2 := by
  rw [harmonic]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
  have h2 : √(i : ℝ) ≤ √((i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h3 : (√((i : ℝ) + 1) + √i) ^ 2 ≤ ((i : ℝ) + 1) * 4 := by
    nlinarith [Real.sqrt_nonneg (i : ℝ)]
  rw [inv_eq_one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) h3

private theorem sum_le_one_add_harmonic (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), 1 / (√((i : ℝ) + 1) + √i) ^ 2 ≤ 1 + (harmonic m : ℝ) / 4 := by
  rw [Finset.sum_range_succ', harmonic]
  push_cast
  rw [Finset.sum_div, add_comm]
  refine add_le_add (by simp) (Finset.sum_le_sum fun i _ => ?_)
  have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
  have h2 : √((i : ℝ) + 1) ≤ √((i : ℝ) + 1 + 1) := Real.sqrt_le_sqrt (by linarith)
  have h3 : ((i : ℝ) + 1) * 4 ≤ (√((i : ℝ) + 1 + 1) + √((i : ℝ) + 1)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg ((i : ℝ) + 1)]
  rw [inv_eq_one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) h3

private theorem radius_zpow (hm : 0 < m) : signVectorHullRadius m ^ (-2 : ℤ) =
    ∑ i ∈ Finset.range m, 1 / (√((i : ℝ) + 1) + √i) ^ 2 := by
  rw [signVectorHullRadius_eq_inv_norm hm, ← sum_eq_sum_range, ← norm_prefixNormal_sq, inv_zpow',
    neg_neg]
  norm_cast

/-- The lower bound `log m / 4 < s_m⁻²` (introduction of arXiv:math/0505301). -/
theorem log_div_four_lt_signVectorHullRadius (hm : 0 < m) :
    1 / 4 * Real.log m < signVectorHullRadius m ^ (-2 : ℤ) := by
  rw [radius_zpow hm]
  have h1 := harmonic_div_four_le m
  have h2 := log_add_one_le_harmonic m
  have h3 : Real.log m < Real.log (m + 1 : ℕ) :=
    Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast Nat.lt_succ_self m)
  linarith

/-- The upper bound `s_m⁻² < log m / 4 + 5 / 4` (introduction of arXiv:math/0505301). -/
theorem signVectorHullRadius_lt_log_div_four_add (hm : 0 < m) :
    signVectorHullRadius m ^ (-2 : ℤ) < 1 / 4 * Real.log m + 5 / 4 := by
  rw [radius_zpow hm]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := sum_le_one_add_harmonic n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h2 := harmonic_le_one_add_log n
    have h3 : Real.log n < Real.log (n + 1 : ℕ) :=
      Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast Nat.lt_succ_self n)
    linarith

/-! ### Asymptotics -/

/-- **The largest radius is asymptotically equal to `2 / √(log m)`** (corollary in the introduction
of arXiv:math/0505301). -/
theorem isEquivalent_signVectorHullRadius :
    signVectorHullRadius ~[atTop] fun m : ℕ => 2 / √(Real.log m) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => signVectorHullRadius m ^ (-2 : ℤ) / (Real.log m / 4)) atTop
      (nhds 1) := by
    have h2 : Tendsto (fun m : ℕ => 1 + 5 / Real.log m) atTop (nhds 1) := by
      simpa using (hlog.const_div_atTop 5).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with m hm hl
    · rw [le_div_iff₀ (by positivity)]
      linarith [log_div_four_lt_signVectorHullRadius hm]
    · rw [div_le_iff₀ (by positivity)]
      have h3 : (1 + 5 / Real.log m) * (Real.log m / 4) = 1 / 4 * Real.log m + 5 / 4 := by
        field_simp
      rw [h3]
      exact (signVectorHullRadius_lt_log_div_four_add hm).le
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h2 := (h1.sqrt).inv₀ (by simp)
  rw [Real.sqrt_one, inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with m hm hl
  have hs := signVectorHullRadius_pos hm
  have h3 : signVectorHullRadius m ^ (-2 : ℤ) / (Real.log m / 4) =
      ((signVectorHullRadius m)⁻¹ * (2 / √(Real.log m))) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hl.le, zpow_neg, inv_pow]
    norm_cast
    field_simp
    norm_num
  rw [h3, Real.sqrt_sq (by positivity), Pi.div_apply, mul_inv, inv_inv, ← div_eq_mul_inv]

end TopComb
