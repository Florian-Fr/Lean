module

public import TopComb.SphericalCodes.KabatianskyLevenshtein
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Upper bounds for the density of sphere packings

A packing of unit balls in `ℝ ^ n` is given by a set `C` of centres with mutual distances at least
`2`. If every spherical code in `S ^ (n - 1)` with minimum angle `δ`, `π / 3 ≤ δ ≤ π`, has at most
`M` points, the density of a packing is at most `M sin (δ / 2) ^ n`. With the bound of Kabatiansky
and Levenshtein for spherical codes the density is at most `2 ^ (- 0.599 n)` for large `n`.

## Main results

* `IsUnitPacking`, `packingDensity`: packings of unit balls and their upper density.
* `angle_ge_of_dist_ge_two`: two points of a packing at distance at most `1 / sin (δ / 2)` from a
  point are seen from it at an angle at least `δ`.
* `packingDensity_le`: the bound by spherical codes, by an average over balls.
* `packingDensity_le_rate`: the asymptotic bound with the rate function of the spherical codes.
* `packingDensity_le_two_rpow`: the bound `2 ^ (- 0.599 n)`.

## References

* G. A. Kabatiansky, V. I. Levenshtein, *On bounds for packings on a sphere and in space*, Problems
  of Information Transmission 14 (1978), 1–17.
* H. Cohn, Y. Zhao, *Sphere packing bounds via spherical codes*, arXiv:1212.5966.
-/

noncomputable section

open Real Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology

namespace TopComb.Rips

variable {n : ℕ}

/-- A packing of unit balls in `ℝ ^ n`, by its centres: different points of the set have distance at
least `2`. -/
def IsUnitPacking (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  C.Pairwise fun x y => 2 ≤ dist x y

/-- The upper density of the union of the unit balls with centres in `C`: the limit superior of the
part of the ball of radius `r` around the origin that they cover. -/
def packingDensity (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  limsup (fun r : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ ⋃ c ∈ C, ball c 1) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r)) atTop

/-- The elementary inequality for `angle_ge_of_dist_ge_two`. -/
theorem sub_sq_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) (hap : p * a ^ 2 ≤ 4)
    (hbp : p * b ^ 2 ≤ 4) : (a - b) ^ 2 + p * (a * b) ≤ 4 := by
  have hp' : 0 ≤ p - 1 := sub_nonneg.2 hp
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg ha (sub_nonneg.2 h), mul_nonneg hp' (mul_nonneg hb (sub_nonneg.2 h))]
  · nlinarith [mul_nonneg hb (sub_nonneg.2 h), mul_nonneg hp' (mul_nonneg ha (sub_nonneg.2 h))]

/-- Two vectors of length at most `1 / sin (δ / 2)` and distance at least `2` have an angle at least
`δ`, for `π / 3 ≤ δ ≤ π`. -/
theorem angle_ge_of_dist_ge_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {δ : ℝ}
    (hδ0 : π / 3 ≤ δ) (hδ1 : δ ≤ π) {u v : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ‖u‖ * sin (δ / 2) ≤ 1) (hv : ‖v‖ * sin (δ / 2) ≤ 1) (huv : 2 ≤ ‖u - v‖) :
    δ ≤ InnerProductGeometry.angle u v := by
  have hpi := pi_pos
  have hs : 1 / 2 ≤ sin (δ / 2) := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set s := sin (δ / 2) with hsdef
  have h1 : (‖u‖ - ‖v‖) ^ 2 + 4 * s ^ 2 * (‖u‖ * ‖v‖) ≤ 4 := by
    refine sub_sq_add_le hu'.le hv'.le (by nlinarith) ?_ ?_
    · have := pow_le_one₀ (n := 2) (by positivity) hu
      nlinarith
    · have := pow_le_one₀ (n := 2) (by positivity) hv
      nlinarith
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have h3 : cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = ⟪u, v⟫ :=
    InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
  have h4 : cos δ = 1 - 2 * s ^ 2 := by
    have h5 := cos_sq (δ / 2)
    have h6 := sin_sq_add_cos_sq (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at h5
    rw [hsdef]
    linarith
  have h5 : cos (InnerProductGeometry.angle u v) ≤ cos δ := by
    have h6 : 0 < ‖u‖ * ‖v‖ := mul_pos hu' hv'
    refine le_of_mul_le_mul_right ?_ h6
    rw [h3, h4]
    nlinarith
  exact (strictAntiOn_cos.le_iff_ge ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩ ⟨by linarith, hδ1⟩).1 h5

variable {d : ℕ}

/-- The points of a packing in a ball of radius `1 / sin (δ / 2)` whose centre is not one of them
give a spherical code with minimum angle `δ`. -/
theorem card_near_le {δ M : ℝ} (hδ0 : π / 3 ≤ δ) (hδ1 : δ ≤ π)
    (hM : ∀ T : Finset (S d), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ θ x y) → (T.card : ℝ) ≤ M)
    (F : Finset (EuclideanSpace ℝ (Fin (d + 1))))
    (hF : IsUnitPacking (F : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {y : EuclideanSpace ℝ (Fin (d + 1))}
    (hy : y ∉ F) (hyF : ∀ c ∈ F, dist c y * sin (δ / 2) ≤ 1) : (F.card : ℝ) ≤ M := by
  classical
  have hpi := pi_pos
  have hne : ∀ c ∈ F, c - y ≠ 0 := fun c hc h => hy (sub_eq_zero.1 h ▸ hc)
  let f : F → S d := fun c => ⟨‖c.1 - y‖⁻¹ • (c.1 - y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne c c.2))]⟩
  have hang : ∀ c c' : F, c ≠ c' → δ ≤ θ (f c) (f c') := fun c c' h => by
    have h1 : θ (f c) (f c') = InnerProductGeometry.angle (c.1 - y) (c'.1 - y) := by
      change InnerProductGeometry.angle (‖c.1 - y‖⁻¹ • (c.1 - y)) (‖c'.1 - y‖⁻¹ • (c'.1 - y)) = _
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _
        (inv_pos.2 (norm_pos_iff.2 (hne c c.2))), InnerProductGeometry.angle_smul_right_of_pos _ _
        (inv_pos.2 (norm_pos_iff.2 (hne c' c'.2)))]
    rw [h1]
    refine angle_ge_of_dist_ge_two hδ0 hδ1 (hne c c.2) (hne c' c'.2) ?_ ?_ ?_
    · rw [← dist_eq_norm]
      exact hyF c c.2
    · rw [← dist_eq_norm]
      exact hyF c' c'.2
    · rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact hF c.2 c'.2 fun h2 => h (Subtype.ext h2)
  have hinj : Function.Injective f := fun c c' h => by
    by_contra hcc
    have h1 := hang c c' hcc
    rw [h] at h1
    have h2 : θ (f c') (f c') = 0 := InnerProductGeometry.angle_self
      (norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 (f c').2]; exact one_ne_zero))
    linarith
  have h1 := hM (Finset.univ.image f) (by
    intro a ha b hb hab
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hb
    exact hang c c' fun h => hab (congrArg f h))
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at h1

/-- The number of points of a packing in a ball of radius `r`, by an average over the balls of
radius `R = 1 / sin (δ / 2)`. -/
theorem card_packing_le {δ M : ℝ} (hδ0 : π / 3 ≤ δ) (hδ1 : δ ≤ π)
    (hM : ∀ T : Finset (S d), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ θ x y) → (T.card : ℝ) ≤ M)
    (F : Finset (EuclideanSpace ℝ (Fin (d + 1))))
    (hF : IsUnitPacking (F : Set (EuclideanSpace ℝ (Fin (d + 1))))) {r : ℝ} (hr : 0 ≤ r)
    (hFr : ∀ c ∈ F, dist c 0 ≤ r) :
    (F.card : ℝ) ≤ M * (1 + r * sin (δ / 2)) ^ (d + 1) := by
  classical
  have hpi := pi_pos
  have hs : 0 < sin (δ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set R := (sin (δ / 2))⁻¹ with hR
  have hR0 : 0 < R := inv_pos.2 hs
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hvol : ∀ (x : E) {ρ : ℝ}, 0 ≤ ρ →
      volume.real (closedBall x ρ) = ρ ^ (d + 1) * volume.real (ball (0 : E) 1) := fun x ρ hρ => by
    rw [Measure.addHaar_real_closedBall _ _ hρ, finrank_euclideanSpace_fin]
  have hv1 : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hM0 : 0 ≤ M := by simpa using hM ∅ (by simp)
  have hint : ∀ (x : E) (ρ a : ℝ), Integrable ((closedBall x ρ).indicator fun _ => a) volume :=
    fun x ρ a => (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have key : ∫ y : E, ∑ c ∈ F, (closedBall c R).indicator (fun _ => (1 : ℝ)) y ≤
      ∫ y : E, (closedBall (0 : E) (r + R)).indicator (fun _ => M) y := by
    refine integral_mono_ae (integrable_finsetSum _ fun c _ => hint c R 1) (hint 0 _ M) ?_
    have hFnull : ∀ᵐ y : E, y ∉ F :=
      measure_eq_zero_iff_ae_notMem.1 (F.finite_toSet.measure_zero volume)
    filter_upwards [hFnull] with y hy
    have h1 : ∑ c ∈ F, (closedBall c R).indicator (fun _ => (1 : ℝ)) y =
        ((F.filter fun c => dist c y ≤ R).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : dist c y ≤ R
      · rw [indicator_of_mem (mem_closedBall'.2 h)]
        simp [h]
      · rw [indicator_of_notMem fun h' => h (mem_closedBall'.1 h')]
        simp [h]
    rw [h1]
    by_cases hyr : y ∈ closedBall (0 : E) (r + R)
    · rw [indicator_of_mem hyr]
      refine card_near_le hδ0 hδ1 hM _ (hF.mono fun c hc => ?_) (y := y) (fun h => ?_)
        fun c hc => ?_
      · exact (Finset.mem_filter.1 hc).1
      · exact hy (Finset.mem_filter.1 h).1
      · have h2 := mul_le_mul_of_nonneg_right (Finset.mem_filter.1 hc).2 hs.le
        rwa [hR, inv_mul_cancel₀ hs.ne'] at h2
    · rw [indicator_of_notMem hyr, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
      intro c hc h
      refine hyr (mem_closedBall.2 ?_)
      rw [dist_comm] at h
      linarith [dist_triangle y c 0, hFr c hc]
  rw [integral_finsetSum _ fun c _ => hint c R 1] at key
  simp only [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    mul_one] at key
  simp only [hvol _ hR0.le, Finset.sum_const, nsmul_eq_mul,
    hvol (0 : E) (show 0 ≤ r + R by linarith)] at key
  have h2 : (F.card : ℝ) * R ^ (d + 1) ≤ M * (r + R) ^ (d + 1) := by
    refine le_of_mul_le_mul_right ?_ hv1
    linarith
  have h3 : 1 + r * sin (δ / 2) = (r + R) / R := by
    rw [hR, div_inv_eq_mul, add_mul, inv_mul_cancel₀ hs.ne', add_comm]
  rw [h3, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  exact h2

/-- **The density of a sphere packing is bounded by spherical codes**: if the spherical codes in `S
^ d` with minimum angle `δ`, `π / 3 ≤ δ ≤ π`, have at most `M` points, the density of a packing of
unit balls in `ℝ ^ (d + 1)` is at most `M sin (δ / 2) ^ (d + 1)` (Proposition 2.1 of H. Cohn and Y.
Zhao, *Sphere packing bounds via spherical codes*, arXiv:1212.5966; G. A. Kabatiansky and V. I.
Levenshtein, *On bounds for packings on a sphere and in space*, 1978, with codes in `S ^ (d + 1)`).
-/
theorem packingDensity_le {δ M : ℝ} (hδ0 : π / 3 ≤ δ) (hδ1 : δ ≤ π)
    (hM : ∀ T : Finset (S d), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ θ x y) → (T.card : ℝ) ≤ M)
    {C : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hC : IsUnitPacking C) :
    packingDensity C ≤ M * sin (δ / 2) ^ (d + 1) := by
  classical
  have hpi := pi_pos
  have hs : 0 < sin (δ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hv1 : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : ∀ (x : E) {ρ : ℝ}, 0 ≤ ρ →
      volume.real (ball x ρ) = ρ ^ (d + 1) * volume.real (ball (0 : E) 1) := fun x ρ hρ => by
    rw [measureReal_def, Measure.addHaar_ball _ _ hρ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  -- the part of a ball that is covered
  have hbound : ∀ r : ℝ, 0 < r → volume.real (ball (0 : E) r ∩ ⋃ c ∈ C, ball c 1) /
      volume.real (ball (0 : E) r) ≤ M * ((1 + (r + 1) * sin (δ / 2)) / r) ^ (d + 1) := by
    intro r hr
    have hcount : ∀ F : Finset E, (F : Set E) ⊆ C ∩ closedBall 0 (r + 1) →
        (F.card : ℝ) ≤ M * (1 + (r + 1) * sin (δ / 2)) ^ (d + 1) := fun F hF =>
      card_packing_le hδ0 hδ1 hM F (hC.mono fun c hc => (hF hc).1) (by linarith)
        fun c hc => mem_closedBall.1 (hF hc).2
    have hfin : (C ∩ closedBall (0 : E) (r + 1)).Finite := by
      by_contra hinf
      obtain ⟨F, hF, hFc⟩ := (show (C ∩ closedBall (0 : E) (r + 1)).Infinite from
        hinf).exists_subset_card_eq (⌊M * (1 + (r + 1) * sin (δ / 2)) ^ (d + 1)⌋₊ + 1)
      have h1 := hcount F hF
      rw [hFc, Nat.cast_add, Nat.cast_one] at h1
      exact absurd h1 (not_le.2 (Nat.lt_floor_add_one _))
    have hsub : ball (0 : E) r ∩ ⋃ c ∈ C, ball c 1 ⊆ ⋃ c ∈ hfin.toFinset, ball c 1 := by
      rintro y ⟨hy, hyC⟩
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hyC
      refine mem_iUnion₂.2 ⟨c, hfin.mem_toFinset.2 ⟨hc, mem_closedBall.2 ?_⟩, hyc⟩
      have h1 := mem_ball'.1 hyc
      have h2 := mem_ball.1 hy
      linarith [dist_triangle c y 0]
    have h1 : volume.real (ball (0 : E) r ∩ ⋃ c ∈ C, ball c 1) ≤
        hfin.toFinset.card * volume.real (ball (0 : E) 1) := by
      refine (measureReal_mono hsub ?_).trans ((measureReal_biUnion_finset_le _ _).trans
        (le_of_eq ?_))
      · exact ((measure_biUnion_finset_le _ _).trans_lt
          (ENNReal.sum_lt_top.2 fun c _ => measure_ball_lt_top)).ne
      · rw [Finset.sum_congr rfl fun c _ => hvol c zero_le_one, Finset.sum_const, one_pow, one_mul,
          nsmul_eq_mul]
    have h2 := hcount hfin.toFinset (by rw [hfin.coe_toFinset])
    rw [hvol 0 hr.le, div_le_iff₀ (by positivity), div_pow]
    refine h1.trans ((mul_le_mul_of_nonneg_right h2 hv1.le).trans (le_of_eq ?_))
    field_simp
  have hlim : Tendsto (fun r : ℝ => M * ((1 + (r + 1) * sin (δ / 2)) / r) ^ (d + 1)) atTop
      (𝓝 (M * sin (δ / 2) ^ (d + 1))) := by
    refine (Tendsto.pow ?_ _).const_mul M
    have h1 : Tendsto (fun r : ℝ => (1 + sin (δ / 2)) / r + sin (δ / 2)) atTop
        (𝓝 (0 + sin (δ / 2))) := (tendsto_id.const_div_atTop _).add_const _
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
    ring
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with r hr using hbound r hr
  · exact (isBoundedUnder_of ⟨0, fun r => by positivity⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

/-- **The asymptotic bound for the density of sphere packings** (G. A. Kabatiansky and
V. I. Levenshtein, *On bounds for packings on a sphere and in space*, 1978): for
`π / 3 ≤ δ < π / 2` and `b > klRate (sin δ)` the density of every packing of unit balls in
`ℝ ^ (d + 1)` is at most `exp (b d) sin (δ / 2) ^ (d + 1)` if `d` is large. -/
theorem packingDensity_le_rate {δ b : ℝ} (hδ0 : π / 3 ≤ δ) (hδ1 : δ < π / 2)
    (hb : klRate (sin δ) < b) :
    ∀ᶠ d : ℕ in atTop, ∀ C : Set (EuclideanSpace ℝ (Fin (d + 1))), IsUnitPacking C →
      packingDensity C ≤ exp (b * d) * sin (δ / 2) ^ (d + 1) := by
  have hpi := pi_pos
  filter_upwards [kabatiansky_levenshtein (by linarith) hδ1 hb] with d hd C hC
  exact packingDensity_le hδ0 (by linarith) hd hC

/-- The comparison of integers behind the constant `0.599`. -/
theorem kl_integer_lt :
    (21 : ℕ) ^ 4410 < 2 ^ 2914 * 5 ^ 250 * 13 ^ 2080 * 233 ^ 1040 := by
  set_option exponentiation.threshold 5000 in
  norm_num

/-- The rate at the angle `δ` with `sin (δ / 2) = 8 / √233`. -/
theorem kl_rate_numeric :
    klRate (208 / 233) + (log 8 - log 233 / 2) < -(0.599 * log 2) := by
  have h1 : 4410 * log 21 < 2914 * log 2 + 250 * log 5 + 2080 * log 13 + 1040 * log 233 := by
    have h := log_lt_log (by positivity) (Nat.cast_lt (α := ℝ).2 kl_integer_lt)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
      log_pow, log_pow, log_pow, log_pow] at h
    exact_mod_cast h
  have h2 : klRate (208 / 233) = 441 / 416 * log (441 / 416) - 25 / 416 * log (25 / 416) := by
    unfold klRate binEntropy
    rw [show (1 - (208 / 233 : ℝ)) / (1 + 208 / 233) = 25 / 441 by norm_num,
      show (1 : ℝ) - 25 / 441 = 416 / 441 by norm_num,
      show (1 + (208 / 233 : ℝ)) / (2 * (208 / 233)) = 441 / 416 by norm_num,
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
    ring
  have h3 : log 441 = 2 * log 21 := by
    rw [show (441 : ℝ) = 21 ^ 2 by norm_num, log_pow]
    norm_num
  have h4 : log 25 = 2 * log 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_pow]
    norm_num
  have h5 : log 416 = 5 * log 2 + log 13 := by
    rw [show (416 : ℝ) = 2 ^ 5 * 13 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have h6 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : 0 < log 2 := log_pos (by norm_num)
  rw [h2, log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), h3, h4, h5, h6]
  linarith

/-- **The Kabatiansky–Levenshtein bound for sphere packings** (G. A. Kabatiansky and V. I.
Levenshtein, *On bounds for packings on a sphere and in space*, 1978): the density of a packing of
unit balls in `ℝ ^ n` is at most `2 ^ (- 0.599 n)` if `n` is large. -/
theorem packingDensity_le_two_rpow :
    ∀ᶠ n : ℕ in atTop, ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsUnitPacking C →
      packingDensity C ≤ (2 : ℝ) ^ (-(0.599 * n) : ℝ) := by
  have hpi := pi_pos
  -- the angle
  set δ := arccos (105 / 233) with hδ
  have hcos : cos δ = 105 / 233 := cos_arccos (by norm_num) (by norm_num)
  have hδ0 : π / 3 ≤ δ := by
    rw [← arccos_cos (show 0 ≤ π / 3 by linarith) (by linarith), cos_pi_div_three]
    exact arccos_le_arccos (by norm_num)
  have hδ1 : δ < π / 2 := arccos_lt_pi_div_two.2 (by norm_num)
  have hsin : sin δ = 208 / 233 := by
    rw [hδ, sin_arccos, show (1 : ℝ) - (105 / 233) ^ 2 = (208 / 233) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have hs : 0 < sin (δ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : sin (δ / 2) ^ 2 = 8 ^ 2 / 233 := by
    have h5 := cos_sq (δ / 2)
    have h6 := sin_sq_add_cos_sq (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring, hcos] at h5
    linarith
  have hlog : log (sin (δ / 2)) = log 8 - log 233 / 2 := by
    have h1 := congrArg log hs2
    rw [log_pow, log_div (by norm_num) (by norm_num), log_pow] at h1
    push_cast at h1
    linarith
  set b := -(0.599 * log 2) - log (sin (δ / 2)) with hb
  have hrate : klRate (sin δ) < b := by
    rw [hb, hlog, hsin]
    linarith [kl_rate_numeric]
  have hb0 : 0 ≤ b := by
    refine le_trans ?_ hrate.le
    rw [hsin]
    unfold klRate binEntropy
    have h1 : log ((1 - (208 / 233 : ℝ)) / (1 + 208 / 233)) ≤ 0 :=
      log_nonpos (by norm_num) (by norm_num)
    have h2 : log (1 - (1 - (208 / 233 : ℝ)) / (1 + 208 / 233)) ≤ 0 :=
      log_nonpos (by norm_num) (by norm_num)
    refine mul_nonneg (by norm_num) ?_
    norm_num at h1 h2 ⊢
    linarith
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [packingDensity_le_rate hδ0 hδ1 hrate] with d hd C hC
  refine (hd C hC).trans ?_
  have h1 : sin (δ / 2) ^ (d + 1) = exp ((d + 1) * log (sin (δ / 2))) := by
    rw [← Nat.cast_add_one, exp_nat_mul, exp_log hs]
  rw [h1, ← exp_add, rpow_def_of_pos (by norm_num)]
  refine exp_le_exp.2 ?_
  have h2 : log (sin (δ / 2)) = -(0.599 * log 2) - b := by rw [hb]; ring
  rw [h2]
  push_cast
  nlinarith

end TopComb.Rips
