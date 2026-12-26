module

public import TopComb.AlexandrovRegularPoints.Stability
import TopComb.QuasiIsometries.SeparatedNets

/-!
# Spaces of almost maximal radius or volume

The radius `metricRadius X` of a bounded metric space `X` is the infimum of the numbers `r` such
that `X` is a closed ball of radius `r`. Let `X` be an Alexandrov space of curvature at least `1`
and dimension `n`. Its radius is at most `π`.

* If the radius is `π`, then `X` is isometric to the unit sphere of `ℝⁿ⁺¹`
  (`nonempty_isometryEquiv_of_metricRadius_eq_pi`).
* If the radius is near `π`, then `X` is near this sphere for the Gromov-Hausdorff distance
  (`exists_forall_correspondenceEGHDist_lt_of_exists_dist`).
* If the `n`-dimensional volume of `X` is near that of the sphere, then `X` is near the sphere
  (`exists_forall_correspondenceEGHDist_lt_of_measure`).

A limit of spaces with radius near `π` has the radius `π`, and is a sphere. Its dimension is that of
the spaces, because spaces with a radius near `π` do not collapse to a space of smaller dimension
(`exists_forall_not_isApproxIsometry`): for each point `t` there is a point `q` at almost the
distance `π`, and by the inequality of Bishop and Gromov a large ball about `q` contains almost the
whole volume, so that the ball of radius `r` about `t` has at most a volume of the order `rⁿ`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercises 10.4.5 and
10.9.15. The proof that there is no collapse is not taken from there.
-/

@[expose] public section

open Real Set Metric Filter TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.AlexandrovDirections TopComb.MetricConvergence
open TopComb.MetricCones TopComb.AlexandrovLimits TopComb.AlexandrovVolume MeasureTheory TauCeti
open MeasureTheory.Measure
open scoped ENNReal Topology

namespace TopComb.AlexandrovRegularPoints

universe u

/-! ### The radius of a metric space -/

/-- The **radius** of a metric space: the infimum of the numbers `r ≥ 0` such that the space is a
closed ball of radius `r` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 10.4.5). -/
noncomputable def metricRadius (X : Type*) [PseudoMetricSpace X] : ℝ :=
  sInf {r | 0 ≤ r ∧ ∃ p : X, closedBall p r = univ}

section Radius

variable {X : Type*} [PseudoMetricSpace X] {r : ℝ} {p : X}

private theorem bddBelow_radii : BddBelow {r | 0 ≤ r ∧ ∃ p : X, closedBall p r = univ} :=
  ⟨0, fun _ h => h.1⟩

theorem metricRadius_nonneg : 0 ≤ metricRadius X := Real.sInf_nonneg fun _ h => h.1

theorem metricRadius_le (h : ∀ q, dist p q ≤ r) : metricRadius X ≤ r :=
  csInf_le bddBelow_radii ⟨by simpa using h p, p,
    eq_univ_of_forall fun q => mem_closedBall'.2 (h q)⟩

/-- For every point there are points at all distances smaller than the radius. -/
theorem exists_lt_dist_of_lt_metricRadius (h : r < metricRadius X) (p : X) : ∃ q, r < dist p q := by
  by_contra! h'
  exact h.not_ge (metricRadius_le h')

variable [Nonempty X] [BoundedSpace X]

private theorem nonempty_radii : {r | 0 ≤ r ∧ ∃ p : X, closedBall p r = univ}.Nonempty := by
  let p : X := Classical.arbitrary X
  exact ⟨diam (univ : Set X), diam_nonneg, p, eq_univ_of_forall fun q =>
    dist_le_diam_of_mem (Bornology.isBounded_univ.2 ‹_›) (mem_univ _) (mem_univ _)⟩

theorem metricRadius_le_diam : metricRadius X ≤ diam (univ : Set X) :=
  metricRadius_le (p := Classical.arbitrary X) fun _ =>
    dist_le_diam_of_mem (Bornology.isBounded_univ.2 ‹_›) (mem_univ _) (mem_univ _)

theorem diam_le_two_mul_metricRadius : diam (univ : Set X) ≤ 2 * metricRadius X := by
  rw [← div_le_iff₀' two_pos]
  refine le_csInf nonempty_radii fun r ⟨hr, p, hp⟩ => ?_
  rw [div_le_iff₀' two_pos, ← hp]
  exact diam_closedBall hr

/-- In a nonempty compact space the infimum in the definition of the radius is a minimum. -/
theorem exists_closedBall_metricRadius_eq_univ [CompactSpace X] :
    ∃ p : X, closedBall p (metricRadius X) = univ := by
  have h1 : ∀ k : ℕ, ∃ p : X, ∀ q, dist p q ≤ metricRadius X + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨r, ⟨-, p, hp⟩, hr⟩ := exists_lt_of_csInf_lt nonempty_radii
      (lt_add_of_pos_right (metricRadius X) (by positivity : 0 < 1 / ((k : ℝ) + 1)))
    exact ⟨p, fun q => (mem_closedBall'.1 (hp ▸ mem_univ q)).trans hr.le⟩
  choose p hp using h1
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq p
  refine ⟨a, eq_univ_of_forall fun q => mem_closedBall'.2 ?_⟩
  have h2 : Tendsto (fun k => metricRadius X + 1 / ((φ k : ℝ) + 1)) atTop
      (𝓝 (metricRadius X + 0)) := tendsto_const_nhds.add
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' (ha.dist tendsto_const_nhds) h2 fun k => hp (φ k) q

/-- In a nonempty compact space the radius is greater than `r` if and only if every point has a
point at a distance greater than `r`. -/
theorem lt_metricRadius_iff [CompactSpace X] : r < metricRadius X ↔ ∀ p : X, ∃ q, r < dist p q := by
  refine ⟨fun h => exists_lt_dist_of_lt_metricRadius h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := exists_closedBall_metricRadius_eq_univ (X := X)
  obtain ⟨q, hq⟩ := h p
  exact hq.trans_le (mem_closedBall'.1 (hp ▸ mem_univ q))

end Radius

/-- In a compact space every point has a point at a distance at least the radius. -/
theorem exists_metricRadius_le_dist {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (p : X) :
    ∃ q, metricRadius X ≤ dist p q := by
  have : Nonempty X := ⟨p⟩
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_const.dist continuous_id : Continuous fun q => dist p q).continuousOn
  exact ⟨q, metricRadius_le fun z => hq (mem_univ z)⟩

/-- **Alexandrov spaces of maximal radius** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 10.4.5 (2)): an Alexandrov space of curvature at least `1` and dimension
`n` with radius `π` is isometric to the unit sphere of `ℝⁿ⁺¹` with the angular metric. -/
theorem nonempty_isometryEquiv_of_metricRadius_eq_pi {X : Type*} [MetricSpace X]
    [H : IsAlexandrov 1 X] {n : ℕ} (hn : dimH (univ : Set X) = n) (hr : metricRadius X = π) :
    Nonempty (X ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hle := dist_le_pi_of_isAlexandrov_or (.inl H)
  have : BoundedSpace X := ⟨isBounded_iff.2 ⟨π, fun x _ y _ => hle x y⟩⟩
  have := compactSpace_of_dimH_ne_top 1 X (hn ▸ ENNReal.natCast_ne_top n)
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : metricRadius X = 0 := by simp [metricRadius]
    exact pi_ne_zero (hr.symm.trans this)
  refine nonempty_isometryEquiv_of_forall_exists_dist_eq_pi (.inl H) hn fun p => ?_
  obtain ⟨q, hq⟩ := exists_metricRadius_le_dist p
  exact ⟨q, (hle p q).antisymm (hr ▸ hq)⟩

/-! ### Volumes of large balls in the sphere -/

private theorem radialVolume_one_sub {n : ℕ} {s : ℝ} (hs : s ∈ Icc 0 π) :
    radialVolume 1 n π - radialVolume 1 n s = ∫ t in s..π, sin t ^ (n - 1) := by
  rw [radialVolume_sub]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hs.2] at ht
  simp [indicator_of_mem, ht.2, curvatureSine_of_pos one_pos]

private theorem radialVolume_one_sub_le {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 π) :
    radialVolume 1 n π - radialVolume 1 n (π - s) ≤ s ^ n := by
  rw [radialVolume_one_sub ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  have h1 : ∀ t ∈ uIoc (π - s) π, ‖sin t ^ (n - 1)‖ ≤ s ^ (n - 1) := fun t ht => by
    rw [uIoc_of_le (by linarith [hs.1])] at ht
    have h2 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2, ht.1]) ht.2
    rw [norm_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ h2 ?_ _
    rw [← sin_pi_sub]
    exact (sin_le (by linarith [ht.2])).trans (by linarith [ht.1])
  have h2 := (le_abs_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const h1)
  rw [sub_sub_cancel, abs_of_nonneg hs.1, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    at h2
  exact h2

/-! ### Spaces of radius near `π` do not collapse -/

/-- **No collapse for spaces of radius near `π`**: if `Y` is an Alexandrov space of curvature at
least `1` and of a dimension at most `m < n`, then there is `η > 0` such that there are no
`η`-approximate isometries to `Y` from Alexandrov spaces of curvature at least `1` and dimension `n`
in which every point has a point at a distance greater than `π - η`. The number `η` depends only
on `n` and `m`. -/
theorem exists_forall_not_isApproxIsometry {m n : ℕ} (hmn : m < n) :
    ∃ η > 0, ∀ (X : Type u) [MetricSpace X] [Nonempty X], IsAlexandrov 1 X →
      dimH (univ : Set X) = n → (∀ p : X, ∃ q, π - η < dist p q) → ∀ (Y : Type) [MetricSpace Y],
        IsAlexandrov 1 Y → dimH (univ : Set Y) ≤ m → ∀ f : X → Y, ¬ IsApproxIsometry η f := by
  have hn : n ≠ 0 := by omega
  set W := radialVolume 1 n π with hW
  have hW0 : 0 < W := radialVolume_pos pi_pos
  set C : ℝ := (10 * π) ^ m * 2 ^ n with hC
  have hC0 : 0 < C := by positivity
  set r := min 1 (W / (2 * C)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have h3 := pi_gt_three
  refine ⟨r / 4, by positivity, fun X _ _ H hdim hX Y _ HY hY f hf => ?_⟩
  borelize X
  have hle := dist_le_pi_of_isAlexandrov_or (.inl H)
  have hleY := dist_le_pi_of_isAlexandrov_or (.inl HY)
  -- a finite net of separated points
  obtain ⟨T, hT, hnet⟩ := QuasiIsometries.exists_pairwise_le_dist X hr0
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r / 2 ≤ dist (f x) (f y) := fun x hx y hy hxy => by
    have h1 := (abs_le.1 (hf.abs_dist_sub_le x y)).1
    have h2 : r ≤ dist x y := hT hx hy hxy
    linarith
  have hinj : InjOn f T := fun x hx y hy hxy => by
    by_contra hne
    have := hsep x hx y hy hne
    rw [hxy, dist_self] at this
    linarith
  obtain ⟨hfin, hcard⟩ := HY.finite_and_ncard_le_of_dimH_le 1 (p := f (Classical.arbitrary X))
    (S := f '' T) (R := π) (ε := r / (2 * π)) hY pi_pos (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) (fun y _ => mem_closedBall.2 (hleY _ _)) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have h1 : r / (2 * π) * π = r / 2 := by field_simp
      rw [h1]
      exact hsep x hx y hy fun h => hxy (h ▸ rfl))
  rw [hinj.ncard_image] at hcard
  have hTfin : T.Finite := (finite_image_iff hinj).1 hfin
  have h5 : √(-1 : ℝ) = 0 := sqrt_eq_zero_of_nonpos (by norm_num)
  rw [h5, zero_mul, cosh_zero, mul_one, ← div_pow] at hcard
  -- the volume
  have hfinite : ∀ s : Set X, μHE[n] s ≠ ∞ := fun s =>
    (H.measure_lt_top_of_isBounded 1 hdim (isBounded_iff.2 ⟨π, fun x _ y _ => hle x y⟩)).ne
  have hball : ∀ x : X, ball x (π + 1) = univ := fun x =>
    eq_univ_of_forall fun y => mem_ball.2 ((hle y x).trans_lt (by linarith))
  set M := (μHE[n]).real (univ : Set X) with hM
  have hM0 : 0 < M := by
    refine ENNReal.toReal_pos ?_ (hfinite _)
    rw [← hball (Classical.arbitrary X)]
    exact (H.measure_ball_pos 1 hdim _ (by positivity)).ne'
  have hsmall : ∀ t : X, (μHE[n]).real (ball t r) ≤ M * ((2 * r) ^ n / W) := fun t => by
    obtain ⟨q, hq⟩ := hX t
    set s := r / 4 + r with hs
    have hs' : s ∈ Icc 0 π := ⟨by positivity, by linarith⟩
    have h6 := H.measure_ball_mul_le 1 hn q (r := π - s) (R := π + 1) (by linarith) (by linarith)
    rw [hball, radialVolume_of_pi_le (r := π + 1) one_pos (by simp), sqrt_one, div_one] at h6
    have h7 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hfinite _) ENNReal.ofReal_ne_top) h6
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (radialVolume_nonneg (by linarith)),
      ENNReal.toReal_ofReal hW0.le] at h7
    change M * _ ≤ (μHE[n]).real (ball q (π - s)) * W at h7
    have h8 : Disjoint (ball t r) (ball q (π - s)) := ball_disjoint_ball (by linarith)
    have h9 : (μHE[n]).real (ball t r) + (μHE[n]).real (ball q (π - s)) ≤ M := by
      rw [← measureReal_union h8 measurableSet_ball (hfinite _) (hfinite _)]
      exact measureReal_mono (subset_univ _) (hfinite _)
    have h10 := radialVolume_one_sub_le hn hs'
    have h11 : s ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ hs'.1 (by linarith) _
    rw [mul_div_assoc', le_div_iff₀ hW0]
    nlinarith
  have h6 : (univ : Set X) ⊆ ⋃ t ∈ T, ball t r := fun x _ => by
    obtain ⟨t, ht, hxt⟩ := hnet x
    exact mem_biUnion ht (mem_ball.2 hxt)
  have h7 : M ≤ ∑ t ∈ hTfin.toFinset, (μHE[n]).real (ball t r) := by
    refine (measureReal_mono (s₂ := ⋃ t ∈ hTfin.toFinset, ball t r)
      (by simpa only [Finite.mem_toFinset] using h6) (hfinite _)).trans
        (measureReal_biUnion_finset_le _ _)
  have h8 : M ≤ T.ncard * (M * ((2 * r) ^ n / W)) := by
    refine h7.trans ((Finset.sum_le_sum fun t _ => hsmall t).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ hTfin]
  -- the numbers
  have h9 : (5 / (r / (2 * π))) ^ m * (2 * r) ^ n ≤ W / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
    have h10 : (5 / (r / (2 * π))) ^ m * (2 * r) ^ (m + k + 1) = C * r ^ k * r := by
      have h : 5 / (r / (2 * π)) = 10 * π / r := by field_simp; norm_num
      rw [hC, h, div_pow, mul_pow 2 r, pow_succ r, pow_add r]
      field_simp
    have h11 : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1
    have h12 : C * r ≤ W / 2 := by
      have : r ≤ W / (2 * C) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [h10]
    refine le_trans ?_ h12
    gcongr
    exact mul_le_of_le_one_right hC0.le h11
  have h10 : (T.ncard : ℝ) * (M * ((2 * r) ^ n / W)) ≤ M / 2 := by
    calc (T.ncard : ℝ) * (M * ((2 * r) ^ n / W))
        ≤ (5 / (r / (2 * π))) ^ m * (M * ((2 * r) ^ n / W)) := by gcongr
      _ = (5 / (r / (2 * π))) ^ m * (2 * r) ^ n * (M / W) := by ring
      _ ≤ W / 2 * (M / W) := by gcongr
      _ = M / 2 := by field_simp
  linarith

/-! ### Stability -/

/-- **Spaces of radius near `π`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 10.9.15 (2)): for `n` and `ε > 0` there is `δ > 0` such that every nonempty
Alexandrov space of curvature at least `1`, or pair of points at distance `π`, of dimension `n`, in
which every point has a point at a distance greater than `π - δ`, has a Gromov-Hausdorff distance
smaller than `ε` from the unit sphere of `ℝⁿ⁺¹` with the angular metric. -/
theorem exists_forall_correspondenceEGHDist_lt_of_exists_dist (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [Nonempty X], IsAlexandrov 1 X ∨ IsAntipodalPair X →
      dimH (univ : Set X) = n → (∀ p : X, ∃ q, π - δ < dist p q) →
        correspondenceEGHDist X (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) <
          ENNReal.ofReal ε := by
  have h1 : ∃ δ > 0, ∀ (X : Type u) [MetricSpace X], Nonempty X → IsAlexandrov 1 X →
      dimH (univ : Set X) = n → (∀ p : X, ∃ q, π - δ < dist p q) →
        correspondenceEGHDist X (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) <
          ENNReal.ofReal ε := by
    by_contra! h
    choose! X mX hne hX hdim hq hfar using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨φ, Y, _, hφ, hYc, hY, hYn, e, f, he, hf⟩ :=
      exists_subseq_isApproxIsometry (X := X) fun k => (hdim k).le
    have h2 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hYne : Nonempty Y := ⟨f 0 (Classical.arbitrary _)⟩
    have hanti : ∀ y : Y, ∃ z, dist y z = π := fun y => by
      choose x hx using fun k => (hf k).exists_dist_le y
      choose q hq' using fun k => hq (φ k) (x k)
      obtain ⟨z, ψ, hψ, hz⟩ := CompactSpace.tendsto_subseq fun k => f k (q k)
      refine ⟨z, (dist_le_pi_of_isAlexandrov_or (.inl hY) _ _).antisymm ?_⟩
      have h4 : Tendsto (fun k => π - 1 / ((φ (ψ k) : ℝ) + 1) - 2 * e (ψ k)) atTop
          (𝓝 (π - 0 - 2 * 0)) := (tendsto_const_nhds.sub (h2.comp hψ.tendsto_atTop)).sub
        ((he.comp hψ.tendsto_atTop).const_mul 2)
      rw [sub_zero, mul_zero, sub_zero] at h4
      refine le_of_tendsto_of_tendsto' h4 (tendsto_const_nhds.dist hz) fun k => ?_
      have h5 := (abs_le.1 ((hf (ψ k)).abs_dist_sub_le (x (ψ k)) (q (ψ k)))).1
      have h6 := dist_triangle_left y (f (ψ k) (q (ψ k))) (f (ψ k) (x (ψ k)))
      have h7 := hx (ψ k)
      have h8 := hq' (ψ k)
      have h9 := dist_triangle (f (ψ k) (x (ψ k))) y (f (ψ k) (q (ψ k)))
      simp only [Function.comp_apply]
      linarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, dimH (univ : Set Y) = m := by
      rcases hY.exists_dimH_eq Y 1 with h | h
      · exact absurd (h ▸ hYn) (by simp)
      · exact h
    have hmn : m ≤ n := by exact_mod_cast hm ▸ hYn
    rcases hmn.lt_or_eq with hmn | rfl
    · obtain ⟨η, hη, hno⟩ := exists_forall_not_isApproxIsometry.{u} hmn
      obtain ⟨k, hk1, hk2⟩ := ((h2.eventually (gt_mem_nhds hη)).and
        (he.eventually (gt_mem_nhds hη))).exists
      exact hno (X (φ k)) (hX _) (hdim _) (fun p => by
        obtain ⟨q, hq⟩ := hq (φ k) p
        exact ⟨q, by linarith⟩) Y hY hm.le (f k) ((hf k).mono hk2.le)
    · obtain ⟨g⟩ := nonempty_isometryEquiv_of_forall_exists_dist_eq_pi (.inl hY) hm hanti
      have h7 : Tendsto (fun k => correspondenceEGHDist (X (φ k))
          (AngSphere (EuclideanSpace ℝ (Fin (m + 1))))) atTop (𝓝 0) :=
        tendsto_correspondenceEGHDist_atTop_iff.2 ⟨e, he, .of_forall fun k =>
          ⟨g ∘ f k, by simpa using g.isApproxIsometry.comp (hf k)⟩⟩
      obtain ⟨k, hk⟩ := (h7.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
      exact absurd hk (hfar (φ k)).not_gt
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨δ, hδ, fun X _ hne hX hdim hq => ?_⟩
  rcases hX with hX | hX
  · exact h X hne hX hdim hq
  · obtain rfl : n = 0 := by
      rw [hX.dimH_eq_zero] at hdim
      exact_mod_cast hdim.symm
    obtain ⟨g⟩ := hX.nonempty_equiv isAntipodalPair_angSphere_one
    have h4 := g.isApproxIsometry.correspondenceEGHDist_le
    rw [mul_zero, ENNReal.ofReal_zero] at h4
    exact h4.trans_lt (ENNReal.ofReal_pos.2 hε)

/-! ### Spaces of almost maximal volume -/

private theorem radialVolume_one_lt {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsπ : s < π) :
    radialVolume 1 n s < radialVolume 1 n π := by
  rw [← sub_pos, radialVolume_one_sub ⟨hs, hsπ.le⟩]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable
    (by fun_prop) _ _) (fun t ht => pow_pos (sin_pos_of_pos_of_lt_pi (hs.trans_lt ht.1) ht.2) _) hsπ

/-- **Almost maximal volume gives almost maximal radius**: for `n ≠ 0` and `δ > 0` there is `η > 0`
such that in every Alexandrov space of curvature at least `1` and dimension at most `n`, whose
`n`-dimensional volume is greater than that of the unit sphere of `ℝⁿ⁺¹` minus `η`, every point has
a point at a distance greater than `π - δ`. -/
theorem exists_forall_exists_dist_of_measure {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
      IsAlexandrov 1 X → dimH (univ : Set X) ≤ n →
        μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) <
          μHE[n] (univ : Set X) + ENNReal.ofReal η → ∀ p : X, ∃ q, π - δ < dist p q := by
  have h3 := pi_gt_three
  set δ' := min δ 1
  have hδ' : 0 < δ' := by positivity
  have hδ1 : δ' ≤ 1 := min_le_right _ _
  have hS : modelVolume 1 n π =
      μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [modelVolume_eq_sphere one_pos hn (by simp)]
    simp
  have hlt : modelVolume 1 n (π - δ' / 2) < modelVolume 1 n π := by
    rw [modelVolume_eq 1 hn (by linarith), modelVolume_eq 1 hn pi_pos.le]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ENNReal.mul_lt_mul_left (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hn0 (radialVolume_pos pi_pos))).2
      (mul_lt_mul_of_pos_left (radialVolume_one_lt (by linarith) (by linarith)) hn0)
  have htop := modelVolume_ne_top 1 hn pi_pos.le
  have h4 : 0 < modelVolume 1 n π - modelVolume 1 n (π - δ' / 2) := tsub_pos_of_lt hlt
  have h5 : modelVolume 1 n π - modelVolume 1 n (π - δ' / 2) ≠ ∞ := ENNReal.sub_ne_top htop
  refine ⟨_, ENNReal.toReal_pos h4.ne' h5, fun X _ _ _ H hdim hμ p => ?_⟩
  rw [ENNReal.ofReal_toReal h5, ← hS] at hμ
  by_contra! h
  have h6 : (univ : Set X) = ball p (π - δ' / 2) := (eq_univ_of_forall fun q => mem_ball'.2
    ((h q).trans_lt (by linarith [min_le_left δ 1]))).symm
  refine hμ.not_ge ?_
  rw [h6]
  exact (add_le_add_left (H.measure_ball_le_modelVolume 1 hdim p _) _).trans_eq
    (add_tsub_cancel_of_le hlt.le)

/-- **Spaces of almost maximal volume** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 10.9.15 (3)): for `n ≠ 0` and `ε > 0` there is `δ > 0` such that every
Alexandrov space of curvature at least `1` and dimension `n`, whose `n`-dimensional volume is
greater than that of the unit sphere of `ℝⁿ⁺¹` minus `δ`, has a Gromov-Hausdorff distance smaller
than `ε` from this sphere. -/
theorem exists_forall_correspondenceEGHDist_lt_of_measure {n : ℕ} (hn : n ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
      IsAlexandrov 1 X → dimH (univ : Set X) = n →
        μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) <
          μHE[n] (univ : Set X) + ENNReal.ofReal δ →
            correspondenceEGHDist X (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) <
              ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_lt_of_exists_dist.{u} n hε
  obtain ⟨η, hη, h'⟩ := exists_forall_exists_dist_of_measure.{u} hn hδ
  refine ⟨η, hη, fun X _ _ _ H hdim hμ => ?_⟩
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    rw [univ_eq_empty_iff.2 hX, dimH_empty] at hdim
    exact hn (by exact_mod_cast hdim.symm)
  exact h X (.inl H) hdim (h' X H hdim.le hμ)

end TopComb.AlexandrovRegularPoints
