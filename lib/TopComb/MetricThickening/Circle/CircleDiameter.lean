module

public import TopComb.MetricThickening.Circle.CircleCase
public import TopComb.MetricThickening.Circle.DiameterCondition
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# Conjecture 22 for `k = 1` and `r < 2π/3`

The remark after Theorem 23 of arXiv:1907.06276: Conjecture 22 holds for `k = 1`
(`diameterCondition_one`). For `μ ∈ VR^m(S¹; r)` with `r < 2π/3` the support of `μ` lies on an arc
`[m, M]` of length at most `D = diam(supp μ)`, because three points of pairwise distance `< 2π/3`
cannot surround the circle (`abs_sub_le_of_dist_le`); the barycenter `sm_2(μ)` of the support
then points in a direction `φ ∈ [m, M]` (`exists_angle_of_barycenter`), so its radial projection
`p(sm_2(μ))`, the only point of the support of `ι(p(sm_2(μ)))`, has distance at most `D` from
every point of the support of `μ`.
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips TopComb.Circle Real Set Metric

/-! ### Angles on the circle -/

theorem circlePoint_sub_int_mul_two_pi (t : ℝ) (n : ℤ) :
    circlePoint (t - n * (2 * π)) = circlePoint t := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circlePoint, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-- Every point of `S¹` has an angle in `(t₀ − π, t₀ + π]`. -/
theorem exists_circlePoint_mem_Ioc (t₀ : ℝ) (y : GeoSphere 1) :
    ∃ τ ∈ Ioc (t₀ - π) (t₀ + π), GeoSphere.ofSphere (circlePoint τ) = y := by
  obtain ⟨s, hs⟩ := circlePoint_surjective y.toSphere
  refine ⟨toIocMod two_pi_pos (t₀ - π) s, ?_, ?_⟩
  · have h := toIocMod_mem_Ioc two_pi_pos (t₀ - π) s
    rw [show t₀ - π + 2 * π = t₀ + π by ring] at h
    exact h
  · have h := toIocMod_add_toIocDiv_zsmul two_pi_pos (t₀ - π) s
    rw [zsmul_eq_mul] at h
    rw [show toIocMod two_pi_pos (t₀ - π) s =
      s - (toIocDiv two_pi_pos (t₀ - π) s : ℝ) * (2 * π) by linarith,
      circlePoint_sub_int_mul_two_pi, hs]
    rfl

theorem dist_circlePoint (s t : ℝ) :
    dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) =
      arccos (cos (s - t)) :=
  angle_circlePoint_eq_arccos s t

theorem dist_circlePoint_of_abs_le {s t : ℝ} (h : |s - t| ≤ π) :
    dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) = |s - t| := by
  rw [dist_circlePoint, ← cos_abs, arccos_cos (abs_nonneg _) h]

theorem dist_circlePoint_of_pi_le {s t : ℝ} (h₁ : π ≤ |s - t|) (h₂ : |s - t| ≤ 2 * π) :
    dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) =
      2 * π - |s - t| := by
  rw [dist_circlePoint, ← cos_abs, ← cos_two_pi_sub, arccos_cos (by linarith) (by linarith)]

/-- Two angles within `D < 2π/3` of a common angle and at distance at most `D` on the circle
differ by at most `D`. -/
theorem abs_sub_le_of_dist_le {t₀ s t D : ℝ} (hD : D < 2 * π / 3) (hs : |s - t₀| ≤ D)
    (ht : |t - t₀| ≤ D)
    (hst : dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) ≤ D) :
    |s - t| ≤ D := by
  have h2 : |s - t| ≤ 2 * D := by
    calc |s - t| = |(s - t₀) - (t - t₀)| := by ring_nf
      _ ≤ |s - t₀| + |t - t₀| := abs_sub _ _
      _ ≤ 2 * D := by linarith
  rcases le_or_gt |s - t| π with h | h
  · rwa [dist_circlePoint_of_abs_le h] at hst
  · rw [dist_circlePoint_of_pi_le h.le (by linarith [pi_pos])] at hst
    linarith

/-- The barycenter of points `(cos τ_i, sin τ_i)` with angles in an interval `[m, M]` of length
`< π` points in a direction `φ ∈ [m, M]`. -/
theorem exists_angle_of_barycenter {ι : Type*} (s : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) {m M : ℝ}
    (hτ : ∀ i ∈ s, τ i ∈ Icc m M) (hmM : M - m < π) :
    ∃ φ ∈ Icc m M, ∃ ρ : ℝ, 0 < ρ ∧ ∑ i ∈ s, w i * cos (τ i) = ρ * cos φ ∧
      ∑ i ∈ s, w i * sin (τ i) = ρ * sin φ := by
  set a := (m + M) / 2
  set h := (M - m) / 2
  have hm : ∀ i ∈ s, |τ i - a| ≤ h := fun i hi => by
    obtain ⟨h1, h2⟩ := hτ i hi
    rw [abs_le]
    constructor <;> simp only [a, h] <;> linarith
  obtain ⟨i₀, hi₀⟩ : s.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hh0 : 0 ≤ h := (abs_nonneg _).trans (hm i₀ hi₀)
  have hhπ : h < π / 2 := by simp only [h]; linarith
  have hcos_h : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hhπ⟩
  set X := ∑ i ∈ s, w i * cos (τ i - a)
  set Y := ∑ i ∈ s, w i * sin (τ i - a)
  -- each term: `cos h ≤ cos (τ i - a)` and `|sin (τ i - a)| cos h ≤ sin h cos (τ i - a)`
  have hterm_cos : ∀ i ∈ s, cos h ≤ cos (τ i - a) := fun i hi => by
    rw [← cos_abs (τ i - a)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (hm i hi)
  have hterm_sin : ∀ i ∈ s, |sin (τ i - a)| * cos h ≤ sin h * cos (τ i - a) := fun i hi => by
    have hx := hm i hi
    rcases le_total 0 (τ i - a) with hx0 | hx0
    · have hs0 : 0 ≤ sin (τ i - a) := sin_nonneg_of_nonneg_of_le_pi hx0 (by
        rw [abs_of_nonneg hx0] at hx; linarith [pi_pos])
      rw [abs_of_nonneg hs0]
      rw [abs_of_nonneg hx0] at hx
      have := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx) (by linarith [pi_pos])
      rw [sin_sub] at this
      linarith
    · have hs0 : sin (τ i - a) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hx0 (by
        rw [abs_of_nonpos hx0] at hx; linarith [pi_pos])
      rw [abs_of_nonpos hs0]
      rw [abs_of_nonpos hx0] at hx
      have := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ h + (τ i - a) by linarith)
        (by linarith [pi_pos])
      rw [sin_add] at this
      linarith
  have hX : cos h ≤ X := by
    calc cos h = ∑ i ∈ s, w i * cos h := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ X := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm_cos i hi) (hw i hi)
  have hXpos : 0 < X := hcos_h.trans_le hX
  have hY : |Y| * cos h ≤ sin h * X := by
    calc |Y| * cos h ≤ (∑ i ∈ s, w i * |sin (τ i - a)|) * cos h := by
          refine mul_le_mul_of_nonneg_right ?_ hcos_h.le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hw i hi)]
      _ = ∑ i ∈ s, w i * (|sin (τ i - a)| * cos h) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ s, w i * (sin h * cos (τ i - a)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm_sin i hi) (hw i hi)
      _ = sin h * X := by
          simp only [X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  -- the angle `ψ = arctan (Y / X)` of `(X, Y)` lies in `[-h, h]`
  set ψ := arctan (Y / X)
  have htan : |Y / X| ≤ tan h := by
    rw [abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos, tan_eq_sin_div_cos,
      div_mul_eq_mul_div, le_div_iff₀ hcos_h]
    linarith
  have hψ : ψ ∈ Icc (-h) h := by
    have h1 : arctan (tan h) = h := arctan_tan (by linarith [pi_pos]) hhπ
    obtain ⟨hl, hu⟩ := abs_le.mp htan
    constructor
    · have := arctan_strictMono.monotone hl
      rwa [arctan_neg, h1] at this
    · have := arctan_strictMono.monotone hu
      rwa [h1] at this
  set ρ := √(X ^ 2 + Y ^ 2)
  have hρ : 0 < ρ := sqrt_pos.mpr (by positivity)
  have hρsq : ρ ^ 2 = X ^ 2 + Y ^ 2 := sq_sqrt (by positivity)
  have hsq : √(1 + (Y / X) ^ 2) = ρ / X := by
    rw [show 1 + (Y / X) ^ 2 = (ρ / X) ^ 2 by
      rw [div_pow ρ X 2, hρsq]
      field_simp]
    exact sqrt_sq (div_nonneg hρ.le hXpos.le)
  have hcosψ : ρ * cos ψ = X := by
    rw [cos_arctan, hsq]
    field_simp
  have hsinψ : ρ * sin ψ = Y := by
    rw [sin_arctan, hsq]
    field_simp
  refine ⟨a + ψ, ⟨?_, ?_⟩, ρ, hρ, ?_, ?_⟩
  · simp only [a, h] at hψ ⊢
    linarith [hψ.1]
  · simp only [a, h] at hψ ⊢
    linarith [hψ.2]
  · have : ∀ i ∈ s, w i * cos (τ i) = w i * cos (τ i - a) * cos a - w i * sin (τ i - a) * sin a :=
      fun i _ => by
        rw [show τ i = (τ i - a) + a by ring, cos_add]
        ring_nf
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      cos_add]
    linear_combination cos a * hcosψ.symm - sin a * hsinψ.symm
  · have : ∀ i ∈ s, w i * sin (τ i) = w i * cos (τ i - a) * sin a + w i * sin (τ i - a) * cos a :=
      fun i _ => by
        rw [show τ i = (τ i - a) + a by ring, sin_add]
        ring_nf
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sin_add]
    linear_combination sin a * hcosψ.symm + cos a * hsinψ.symm

/-! ### Conjecture 22 for `k = 1` -/

/-- For `k = 1` the radial projection is the normalization `x ↦ x / ‖x‖`. -/
theorem radialProj_one (x : EuclideanSpace ℝ (Fin (2 * 1))) : radialProj 1 x = ‖x‖⁻¹ • x := by
  rw [radialProj, orbitope_one, gauge_closedBall zero_le_one, div_one]

/-- For `μ ∈ VR^m(S¹; r)` with `r < 2π/3`, the point `p(sm_2(μ))` of `S¹` has distance at most
`diam(supp μ)` from every point of the support of `μ`. -/
theorem dist_radialProj_le {r : ℝ} (hr : r < 2 * π / 3) (μ : MetricThickening (GeoSphere 1) r)
    (hx : radialProj 1 (smExt 1 μ) ∈ sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1)
    {y : GeoSphere 1} (hy : y ∈ μ.weights.support) :
    dist (circleOfSphere _ hx) y ≤ diam (↑μ.weights.support : Set (GeoSphere 1)) := by
  classical
  set S := μ.weights.support
  set D := diam (↑S : Set (GeoSphere 1))
  have hD : D < 2 * π / 3 := (diam_support_le μ).trans_lt hr
  have hbdd : Bornology.IsBounded (↑S : Set (GeoSphere 1)) := S.finite_toSet.isBounded
  have hdist : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D := fun p hp q hq =>
    dist_le_diam_of_mem hbdd hp hq
  obtain ⟨y₀, hy₀⟩ := μ.support_nonempty
  obtain ⟨t₀, ht₀⟩ := circlePoint_surjective y₀.toSphere
  have hy₀' : GeoSphere.ofSphere (circlePoint t₀) = y₀ := by rw [ht₀]; rfl
  choose τ hτI hτ using exists_circlePoint_mem_Ioc t₀
  -- angles of the support within `D` of `t₀`, and within `D` of one another
  have hτ₀ : ∀ p ∈ S, |τ p - t₀| ≤ D := fun p hp => by
    have habs : |τ p - t₀| ≤ π := by
      obtain ⟨h1, h2⟩ := hτI p
      rw [abs_le]
      constructor <;> linarith
    calc |τ p - t₀| = dist (GeoSphere.ofSphere (circlePoint (τ p)))
          (GeoSphere.ofSphere (circlePoint t₀)) := (dist_circlePoint_of_abs_le habs).symm
      _ = dist p y₀ := by rw [hτ p, hy₀']
      _ ≤ D := hdist p hp y₀ hy₀
  have hττ : ∀ p ∈ S, ∀ q ∈ S, |τ p - τ q| ≤ D := fun p hp q hq => by
    refine abs_sub_le_of_dist_le hD (hτ₀ p hp) (hτ₀ q hq) ?_
    rw [hτ p, hτ q]
    exact hdist p hp q hq
  set m := S.inf' ⟨y₀, hy₀⟩ τ
  set M := S.sup' ⟨y₀, hy₀⟩ τ
  have hmM : M - m ≤ D := by
    obtain ⟨p, hp, hpM⟩ := S.exists_mem_eq_sup' ⟨y₀, hy₀⟩ τ
    obtain ⟨q, hq, hqm⟩ := S.exists_mem_eq_inf' ⟨y₀, hy₀⟩ τ
    have hM : M = τ p := hpM
    have hm : m = τ q := hqm
    rw [hM, hm]
    exact (le_abs_self _).trans (hττ p hp q hq)
  have hτmem : ∀ p ∈ S, τ p ∈ Icc m M := fun p hp => ⟨S.inf'_le τ hp, S.le_sup' τ hp⟩
  obtain ⟨φ, hφ, ρ, hρ, hc, hs⟩ := exists_angle_of_barycenter S μ.weights τ
    (fun p _ => μ.nonneg p) (by simpa [Finsupp.sum] using μ.total) hτmem (by linarith [pi_pos])
  -- the barycenter `sm_2(μ)` is `ρ (cos φ, sin φ)`
  have hcoord : ∀ i : Fin 2, smExt 1 μ i = ∑ p ∈ S, μ.weights p * (circlePoint (τ p)).val i := by
    intro i
    rw [smExt, smLaw_apply]
    simp only [FiniteProbability.linearExt, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp' : p.toSphere = circlePoint (τ p) := congrArg GeoSphere.toSphere (hτ p).symm
    rw [symMomentGeo_one, hp']
    rfl
  have hb : smExt 1 μ = ρ • ((circlePoint φ).val : EuclideanSpace ℝ (Fin (2 * 1))) := by
    ext i
    rw [hcoord i]
    fin_cases i
    · simpa [circlePoint] using hc
    · simpa [circlePoint] using hs
  have hunit : ‖((circlePoint φ).val : EuclideanSpace ℝ (Fin (2 * 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (circlePoint φ).2
  have hnorm : ‖smExt 1 μ‖ = ρ := by
    rw [hb, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hunit, mul_one]
  have hp : radialProj 1 (smExt 1 μ) = (circlePoint φ).val := by
    rw [radialProj_one, hnorm, hb, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hc' : circleOfSphere _ hx = GeoSphere.ofSphere (circlePoint φ) := Subtype.ext hp
  have hφy : |φ - τ y| ≤ M - m := abs_sub_le_iff.mpr
    ⟨by linarith [hφ.2, (hτmem y hy).1], by linarith [hφ.1, (hτmem y hy).2]⟩
  calc dist (circleOfSphere _ hx) y
      = dist (GeoSphere.ofSphere (circlePoint φ)) (GeoSphere.ofSphere (circlePoint (τ y))) := by
        rw [hc', hτ y]
    _ = |φ - τ y| := dist_circlePoint_of_abs_le (by linarith [pi_pos])
    _ ≤ D := hφy.trans hmM

/-- Conjecture 22 of arXiv:1907.06276 holds for `k = 1` at every scale `r < 2π/3`. -/
theorem diameterConditionAt_one {r : ℝ} (hr : r < 2 * π / 3) : DiameterConditionAt 1 r := by
  intro μ ν hν
  have hr' : r < 2 * π * ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1) := by
    norm_num
    linarith
  have hx : radialProj 1 (smExt 1 μ) ∈ sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 :=
    frontier_orbitope_one ▸ radialProj_mem_frontier (smExt_ne_zero 1 hr' μ)
  have hν' := eq_dirac_of_smLaw_one_mem_sphere hx hν
  have hsupp : (↑ν.weights.support : Set (GeoSphere 1)) = {circleOfSphere _ hx} := by
    rw [MetricThickening.weights, hν']
    simp
  rw [hsupp]
  have hbdd : Bornology.IsBounded (↑μ.weights.support : Set (GeoSphere 1)) :=
    μ.weights.support.finite_toSet.isBounded
  apply le_antisymm
  · refine diam_le_of_forall_dist_le diam_nonneg ?_
    rintro p (hp | hp) q (hq | hq)
    · exact dist_le_diam_of_mem hbdd hp hq
    · rw [mem_singleton_iff.mp hq, dist_comm]
      exact dist_radialProj_le hr μ hx hp
    · rw [mem_singleton_iff.mp hp]
      exact dist_radialProj_le hr μ hx hq
    · rw [mem_singleton_iff.mp hp, mem_singleton_iff.mp hq, dist_self]
      exact diam_nonneg
  · exact diam_mono subset_union_left (hbdd.union Bornology.isBounded_singleton)

/-- **The remark after Theorem 23** of arXiv:1907.06276 (first part): Conjecture 22 holds for
`k = 1`, that is, for `0 ≤ r < 2π/3`. -/
theorem diameterCondition_one : DiameterCondition 1 := by
  intro r _ hr
  apply diameterConditionAt_one
  norm_num at hr
  linarith

end TopComb.CircleThickening
