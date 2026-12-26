module

public import TopComb.HeisenbergGroup.Distance
public import TopComb.MetricCurves.ShortestPaths
public import TauCeti.Topology.MetricSpace.Length
import TopComb.CarnotCaratheodory.Curves
import TopComb.MetricCurves.FinslerLength
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The shortest paths of the Heisenberg group

A curve of finite length in the Heisenberg group is determined by its projection to the plane: its
height is the signed area of the projection (`height_eq_add_signedArea`), and it has the same length
as its projection (`eVariationOn_lift`). So the shortest paths are the lifts of the solutions of the
problem of Dido.

* `geodesic u k` is the lift of the segment (`k = 0`) or of the circular arc with the curvature `k`
  that starts at `0` with the velocity `u`. For `|u| = 1` it is a shortest path up to the parameter
  `L` if `|k| L ≤ 2π`, that is, if the arc is at most a full circle
  (`isShortestPath_geodesic`).
* `isShortestPath_iff`: **every shortest path of unit speed is a translate of such a path.**
* `eqOn_of_planar_ne`: shortest paths are unique, if the projections of the end points differ;
  `exists_geodesic_vertical`: the points `1` and `(0, h)` with `h ≠ 0` are joined by one shortest
  path for every initial direction.
* `Heis` is a geodesic space and closed balls are compact.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Set MeasureTheory TauCeti Complex TopComb.CarnotCaratheodory TopComb.LengthStructures
  TopComb.MetricCurves
open scoped Real ENNReal NNReal ComplexConjugate Topology

namespace TopComb.HeisenbergGroup

/-- A path that does not increase distances and whose length is at least the length of the interval
has unit speed. -/
theorem hasUnitSpeedOn_of_lipschitzOnWith {X : Type*} [PseudoEMetricSpace X] {η : ℝ → X} {L : ℝ}
    (h : LipschitzOnWith 1 η (Icc 0 L)) (hL : ENNReal.ofReal L ≤ eVariationOn η (Icc 0 L)) :
    HasUnitSpeedOn η (Icc 0 L) := by
  have key {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) (ht : t ≤ L) :
      eVariationOn η (Icc s t) ≤ ENNReal.ofReal (t - s) := by
    have h1 := (h.mono (Icc_subset_Icc hs ht)).comp_eVariationOn_le (g := id) (mapsTo_id _)
    rw [ENNReal.coe_one, one_mul] at h1
    refine h1.trans ?_
    have h2 := (monotone_id.monotoneOn (Icc s t)).eVariationOn_eq (left_mem_Icc.2 hst)
      (right_mem_Icc.2 hst)
    rw [inter_self] at h2
    exact h2.le
  refine (MetricCurves.hasConstantSpeedOnWith_iff_of_ordConnected ordConnected_Icc).2
    fun s hs t ht hst => ?_
  rw [NNReal.coe_one, one_mul]
  refine le_antisymm (key hst hs.1 ht.2) ?_
  have e1 := eVariationOn.Icc_add_Icc η hs.1 hst (mem_univ s)
  have e2 := eVariationOn.Icc_add_Icc η (hs.1.trans hst) ht.2 (mem_univ t)
  simp only [univ_inter] at e1 e2
  rw [← e2, ← e1] at hL
  have h1 := key hs.1 le_rfl hs.2
  have h2 := key ht.2 ht.1 le_rfl
  rw [sub_zero] at h1
  have h3 : ENNReal.ofReal L ≤ ENNReal.ofReal s + eVariationOn η (Icc s t) +
      ENNReal.ofReal (L - t) := hL.trans (by gcongr)
  have h4 : ENNReal.ofReal L =
      ENNReal.ofReal s + ENNReal.ofReal (t - s) + ENNReal.ofReal (L - t) := by
    rw [← ENNReal.ofReal_add hs.1 (by linarith), add_sub_cancel,
      ← ENNReal.ofReal_add ht.1 (by linarith [ht.2]), add_sub_cancel]
  rw [h4] at h3
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
    ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3)

/-- If the distances of the values of `f` are bounded by the lengths of the pieces of `g`, then `f`
is not longer than `g`. -/
theorem eVariationOn_le_of_edist_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ} (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      edist (f s) (f t) ≤ eVariationOn g (Icc s t)) :
    eVariationOn f (Icc a b) ≤ eVariationOn g (Icc a b) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, eVariationOn g (Icc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_comm]
          exact h _ _ (hus i).1 (hu i.le_succ) (hus (i + 1)).2
    _ = eVariationOn g (Icc (u 0) (u n)) := eVariationOn.sum' g hu
    _ ≤ eVariationOn g (Icc a b) := eVariationOn.mono g (Icc_subset_Icc (hus 0).1 (hus n).2)

/-- A `C¹` curve whose velocity vectors have norm `1` has unit speed. -/
theorem hasUnitSpeedOn_of_norm_deriv {η : ℝ → ℂ} (hη : ContDiff ℝ 1 η) (h : ∀ t, ‖deriv η t‖ = 1)
    {s : Set ℝ} (hs : s.OrdConnected) : HasUnitSpeedOn η s := by
  refine (MetricCurves.hasConstantSpeedOnWith_iff_of_ordConnected hs).2 fun x _ y _ hxy => ?_
  have h1 : IsPiecewiseC1 η x y := .of hxy hη.contDiffOn
  rw [h1.eVariationOn_eq]
  simp_rw [← ofReal_norm, h]
  simp

/-- The signed area of a translated curve. -/
theorem signedArea_sub_const {η : ℝ → ℂ} {a b : ℝ} (hη : AbsolutelyContinuousOnInterval η a b)
    (w : ℂ) : signedArea (fun t => η t - w) a b =
      signedArea η a b - (conj w * (η b - η a)).im / 2 := by
  have hint := hη.intervalIntegrable_deriv_of_finiteDimensional
  have hFTC := hη.integral_deriv_eq_sub_of_finiteDimensional
  have hre : ∫ t in a..b, (deriv η t).re = (η b - η a).re := by
    rw [← hFTC]
    exact reCLM.intervalIntegral_comp_comm hint
  have him : ∫ t in a..b, (deriv η t).im = (η b - η a).im := by
    rw [← hFTC]
    exact imCLM.intervalIntegral_comp_comm hint
  have hintre : IntervalIntegrable (fun t => (deriv η t).re) volume a b :=
    ⟨reCLM.integrable_comp hint.1, reCLM.integrable_comp hint.2⟩
  have hintim : IntervalIntegrable (fun t => (deriv η t).im) volume a b :=
    ⟨imCLM.integrable_comp hint.1, imCLM.integrable_comp hint.2⟩
  have hA := intervalIntegrable_signedArea hη
  have hF (t : ℝ) : (η t - w).re * (deriv (fun t => η t - w) t).im -
      (η t - w).im * (deriv (fun t => η t - w) t).re =
      (η t).re * (deriv η t).im - (η t).im * (deriv η t).re -
        (w.re * (deriv η t).im - w.im * (deriv η t).re) := by
    rw [deriv_sub_const, sub_re, sub_im]
    ring
  rw [signedArea_def, signedArea_def]
  simp only [hF]
  rw [intervalIntegral.integral_sub hA ((hintim.const_mul _).sub (hintre.const_mul _)),
    intervalIntegral.integral_sub (hintim.const_mul _) (hintre.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hre, him]
  simp only [mul_im, conj_re, conj_im]
  ring

namespace Heis

/-! ### Lifts -/

/-- **The length of a plane curve bounds the distance**: if the absolutely continuous curve `η`
leads from `0` to the projection of `p` and its signed area is the height of `p`, then the distance
of `1` and `p` is at most the length of `η`. -/
theorem dist_one_le_eVariationOn {p : Heis} {η : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hη : AbsolutelyContinuousOnInterval η a b) (ha : η a = 0) (hb : η b = planar p)
    (h : signedArea η a b = height p) : dist 1 p ≤ (eVariationOn η (Icc a b)).toReal := by
  have hfin : eVariationOn η (Icc a b) ≠ ∞ := by
    simpa [uIcc_of_le hab, BoundedVariationOn] using hη.boundedVariationOn
  wlog hh : 0 ≤ height p generalizing p η
  · have h1 : eVariationOn (fun t => conj (η t)) (Icc a b) = eVariationOn η (Icc a b) := by
      have := eVariationOn_comp_isometry isometry_conj η (Icc a b)
      simpa [Function.comp_def] using this
    have := this (p := reflection p) (η := fun t => conj (η t))
      ((isometry_conj.lipschitzWith.lipschitzOnWith (s := univ)).comp_absolutelyContinuousOnInterval
        (mapsTo_univ _ _) hη)
      (by simp [ha]) (by simp [hb]) (by rw [signedArea_conj, h, height_reflection])
      (h1 ▸ hfin) (by simp; linarith)
    rwa [dist_one_reflection, h1] at this
  rcases hh.eq_or_lt with h0 | h0
  · rw [dist_one_of_height_eq_zero h0.symm]
    have := eVariationOn.edist_le η (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    rw [ha, hb, edist_dist, dist_zero_left] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 this
  · obtain ⟨c, θ, -, hθ, h1, h2⟩ := exists_arc h0
    have hθ' : θ ∈ Icc 0 (2 * π) := ⟨hθ.1.le, hθ.2⟩
    rw [dist_one_eq_of_arc hθ' h1 h2]
    exact length_ge_arc hθ' hab hη ha (hb.trans h1) (by rw [h, h2])

/-- **The lift** of the plane curve `η` to the Heisenberg group, with the height `h` at the
parameter `a`: the height changes by the signed area of the curve. -/
noncomputable def lift (η : ℝ → ℂ) (h a : ℝ) (t : ℝ) : Heis := mk (η t) (h + signedArea η a t)

@[simp] theorem planar_lift (η : ℝ → ℂ) (h a t : ℝ) : planar (lift η h a t) = η t := planar_mk _ _

@[simp] theorem height_lift (η : ℝ → ℂ) (h a t : ℝ) :
    height (lift η h a t) = h + signedArea η a t := height_mk _ _

@[simp] theorem lift_self (η : ℝ → ℂ) (h a : ℝ) : lift η h a a = mk (η a) h := by
  ext1 <;> simp

/-- The distance of two points of the lift of an absolutely continuous curve is at most the length
of the curve between them. -/
theorem edist_lift_le {η : ℝ → ℂ} {h a s t : ℝ} (hs : AbsolutelyContinuousOnInterval η a s)
    (ht : AbsolutelyContinuousOnInterval η s t) (hst : s ≤ t) :
    edist (lift η h a s) (lift η h a t) ≤ eVariationOn η (Icc s t) := by
  have hfin : eVariationOn η (Icc s t) ≠ ∞ := by
    simpa [uIcc_of_le hst, BoundedVariationOn] using ht.boundedVariationOn
  have h1 : eVariationOn (fun r => η r - η s) (Icc s t) = eVariationOn η (Icc s t) := by
    have := eVariationOn_comp_isometry (IsometryEquiv.subRight (η s)).isometry η (Icc s t)
    simpa [Function.comp_def] using this
  rw [edist_eq_edist_one, edist_dist, ENNReal.ofReal_le_iff_le_toReal hfin, ← h1]
  refine dist_one_le_eVariationOn hst ?_ (sub_self _) (by
    rw [planar_inv_mul, planar_lift, planar_lift]) ?_
  · exact ((IsometryEquiv.subRight (η s)).isometry.lipschitzWith.lipschitzOnWith
      (s := univ)).comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) ht
  · rw [signedArea_sub_const ht, height_inv_mul]
    simp only [height_lift, planar_lift, ← signedArea_add hs ht]
    have : (conj (η s) * η s).im = 0 := by simp; ring
    rw [mul_sub, sub_im, this]
    ring

/-- **The lift of an absolutely continuous curve has the same length as the curve.** -/
theorem eVariationOn_lift {η : ℝ → ℂ} {a b : ℝ} (hη : AbsolutelyContinuousOnInterval η a b)
    (h : ℝ) (hab : a ≤ b) : eVariationOn (lift η h a) (Icc a b) = eVariationOn η (Icc a b) := by
  refine le_antisymm (eVariationOn_le_of_edist_le fun s t hs hst ht => ?_) ?_
  · refine edist_lift_le (hη.mono ?_) (hη.mono ?_) hst
    · rw [uIcc_of_le hs, uIcc_of_le hab]
      exact Icc_subset_Icc_right (hst.trans ht)
    · rw [uIcc_of_le hst, uIcc_of_le hab]
      exact Icc_subset_Icc hs ht
  · have h1 := (lipschitzWith_planar.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := lift η h a) (s := Icc a b) (mapsTo_univ _ _)
    simpa [Function.comp_def] using h1

/-- The height at the small scale: `|h(p⁻¹ q)| ≤ d(p, q)²`. -/
theorem abs_height_sub_sub_le (p q : Heis) :
    |height q - height p - (conj (planar p) * planar q).im / 2| ≤ dist p q ^ 2 := by
  have h := two_pi_mul_abs_height_le (p⁻¹ * q)
  rw [height_inv_mul, ← dist_eq_dist_one] at h
  have hπ := Real.pi_gt_three
  nlinarith [abs_nonneg (height q - height p - (conj (planar p) * planar q).im / 2)]

/-- **A Lipschitz curve in the group is the lift of its projection**: the height changes by the
signed area of the projection. -/
theorem height_eq_add_signedArea {γ : ℝ → Heis} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hγ : LipschitzOnWith K γ (Icc a b)) :
    height (γ b) = height (γ a) + signedArea (fun t => planar (γ t)) a b := by
  set η : ℝ → ℂ := fun t => planar (γ t) with hη
  have hηl : LipschitzOnWith K η (Icc a b) := by
    have := lipschitzWith_planar.comp_lipschitzOnWith hγ
    rwa [one_mul] at this
  have hηac : AbsolutelyContinuousOnInterval η a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])
  -- The height is a Lipschitz function.
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hηl.continuousOn).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_image_of_mem _ (left_mem_Icc.2 hab)))
  have hdist {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : dist (γ s) (γ t) ≤ K * |s - t| :=
    hγ.dist_le_mul s hs t ht
  have him (w : ℂ) : (conj w * w).im = 0 := by simp; ring
  have hf : LipschitzOnWith (Real.toNNReal (K ^ 2 * (b - a) + M * K / 2))
      (fun t => height (γ t)) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    have h1 := abs_height_sub_sub_le (γ s) (γ t)
    have h2 := hdist hs ht
    have h3 : |(conj (η s) * η t).im| ≤ M * (K * |t - s|) := by
      have h4 : (conj (η s) * η t).im = (conj (η s) * (η t - η s)).im := by
        rw [mul_sub, sub_im, him, sub_zero]
      rw [h4]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_conj, ← dist_eq_norm, ← Real.dist_eq]
      exact mul_le_mul (hM _ (mem_image_of_mem _ hs)) (hηl.dist_le_mul t ht s hs) dist_nonneg hM0
    have h5 : dist (γ s) (γ t) ^ 2 ≤ K ^ 2 * (b - a) * |t - s| := by
      have h6 : |t - s| ≤ b - a := abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2
      calc dist (γ s) (γ t) ^ 2 ≤ (K * |s - t|) ^ 2 := by gcongr
        _ = K ^ 2 * |t - s| * |t - s| := by rw [abs_sub_comm s t]; ring
        _ ≤ K ^ 2 * (b - a) * |t - s| := by gcongr
    rw [Real.coe_toNNReal _ (by have := sub_nonneg.2 hab; positivity), Real.dist_eq, Real.dist_eq]
    have h7 : height (γ t) - height (γ s) = (height (γ t) - height (γ s) -
        (conj (η s) * η t).im / 2) + (conj (η s) * η t).im / 2 := by ring
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    linarith
  have hfac : AbsolutelyContinuousOnInterval (fun t => height (γ t)) a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])
  rw [signedArea_eq_sub hfac, add_sub_cancel]
  filter_upwards [ae_differentiableAt_of_absolutelyContinuous hηac,
    volume.ae_ne a, volume.ae_ne b] with t h1 h2 h3 ht
  rw [uIoc_of_le hab] at ht
  have htI : t ∈ Icc a b := Ioc_subset_Icc_self ht
  have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.lt_of_ne h3)
  have h4 := (h1 (by rwa [uIcc_of_le hab])).hasDerivAt
  -- The remainder is quadratic.
  have h5 : HasDerivAt (fun s => height (γ s) - height (γ t) - (conj (η t) * η s).im / 2) 0 t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have : (fun s => height (γ s) - height (γ t) - (conj (η t) * η s).im / 2) =O[𝓝 t]
        fun s => ‖s - t‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (K ^ 2) (Filter.mem_of_superset hnhds fun s hs => ?_)
      have h6 := abs_height_sub_sub_le (γ t) (γ s)
      change |_| ≤ K ^ 2 * |‖s - t‖ ^ 2|
      rw [abs_of_nonneg (sq_nonneg ‖s - t‖), Real.norm_eq_abs, ← mul_pow]
      refine h6.trans ?_
      have := hdist htI hs
      rw [abs_sub_comm] at this
      gcongr
    simpa using this.hasFDerivAt one_lt_two
  have h6 : HasDerivAt (fun s => (conj (η t) * η s).im / 2) ((conj (η t) * deriv η t).im / 2) t :=
    (imCLM.hasFDerivAt.comp_hasDerivAt t (h4.const_mul (conj (η t)))).div_const 2
  have h7 := (h5.add h6).add_const (height (γ t))
  have h8 : (fun s => height (γ s)) = fun s => height (γ s) - height (γ t) -
      (conj (η t) * η s).im / 2 + (conj (η t) * η s).im / 2 + height (γ t) := by
    ext s
    ring
  rw [h8]
  refine h7.congr_deriv ?_
  simp
  ring

/-- A Lipschitz curve is the lift of its projection. -/
theorem eq_lift {γ : ℝ → Heis} {K : ℝ≥0} {a b : ℝ} (hγ : LipschitzOnWith K γ (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : γ t = lift (fun t => planar (γ t)) (height (γ a)) a t := by
  ext1
  · simp
  · rw [height_lift]
    exact height_eq_add_signedArea ht.1 (hγ.mono (Icc_subset_Icc_right ht.2))

/-! ### Lifts of segments and arcs -/

/-- The segment (`k = 0`) or circular arc of the curvature `k` that starts at `0` with the velocity
`u`: the curve `t ↦ u (e^{ikt} - 1) / (ik)`. -/
noncomputable def planarGeodesic (u : ℂ) (k : ℝ) (t : ℝ) : ℂ :=
  if k = 0 then t * u else arc (I * u / k) (k * t)

theorem planarGeodesic_zero (u : ℂ) (t : ℝ) : planarGeodesic u 0 t = t * u := ite_eq_left rfl

theorem planarGeodesic_of_ne {k : ℝ} (hk : k ≠ 0) (u : ℂ) (t : ℝ) :
    planarGeodesic u k t = arc (I * u / k) (k * t) := ite_eq_right hk

@[simp] theorem planarGeodesic_apply_zero (u : ℂ) (k : ℝ) : planarGeodesic u k 0 = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [planarGeodesic_zero]
  · simp [planarGeodesic_of_ne hk]

theorem contDiff_planarGeodesic (u : ℂ) (k : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planarGeodesic u k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp_rw [funext (planarGeodesic_zero u)]
    exact ofRealCLM.contDiff.mul contDiff_const
  · simp_rw [funext (planarGeodesic_of_ne hk u)]
    simpa using contDiff_arc (I * u / k) k 0

/-- The velocity vector of the arc is `u e^{ikt}`. -/
theorem hasDerivAt_planarGeodesic (u : ℂ) (k t : ℝ) :
    HasDerivAt (planarGeodesic u k) (u * exp ((k * t : ℝ) * I)) t := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp_rw [funext (planarGeodesic_zero u)]
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
  · simp_rw [funext (planarGeodesic_of_ne hk u)]
    have h := hasDerivAt_arc (I * u / k) k 0 t
    simp only [add_zero] at h
    refine h.congr_deriv ?_
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    field_simp
    rw [I_sq]
    ring

theorem norm_deriv_planarGeodesic (u : ℂ) (k t : ℝ) : ‖deriv (planarGeodesic u k) t‖ = ‖u‖ := by
  rw [(hasDerivAt_planarGeodesic u k t).deriv, norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem absolutelyContinuousOnInterval_planarGeodesic (u : ℂ) (k a b : ℝ) :
    AbsolutelyContinuousOnInterval (planarGeodesic u k) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  exact absolutelyContinuousOnInterval_of_isPiecewiseC1
    (.of hab (contDiff_planarGeodesic u k).contDiffOn)

theorem planarGeodesic_conj (u : ℂ) (k t : ℝ) :
    planarGeodesic (conj u) (-k) t = conj (planarGeodesic u k t) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [planarGeodesic_zero]
  · rw [planarGeodesic_of_ne hk, planarGeodesic_of_ne (neg_ne_zero.2 hk), arc, arc, map_mul,
      map_sub, ← exp_conj]
    simp
    left
    ring

/-- **The lifts of segments and of circular arcs**: the path of the group that starts at `1` and
whose projection is the segment (`k = 0`) or the circular arc of the curvature `k` that starts at
`0` with the velocity `u`. -/
noncomputable def geodesic (u : ℂ) (k : ℝ) : ℝ → Heis := lift (planarGeodesic u k) 0 0

@[simp] theorem planar_geodesic (u : ℂ) (k t : ℝ) :
    planar (geodesic u k t) = planarGeodesic u k t := planar_lift _ _ _ _

@[simp] theorem geodesic_apply_zero (u : ℂ) (k : ℝ) : geodesic u k 0 = 1 := by
  rw [geodesic, lift_self]
  ext1 <;> simp

@[simp] theorem height_geodesic_zero (u : ℂ) (t : ℝ) : height (geodesic u 0 t) = 0 := by
  rw [geodesic, height_lift, signedArea_def, zero_add]
  simp only [(hasDerivAt_planarGeodesic u 0 _).deriv, planarGeodesic_zero]
  have (t : ℝ) : ((t : ℂ) * u).re * (u * exp ((0 * t : ℝ) * I)).im -
      ((t : ℂ) * u).im * (u * exp ((0 * t : ℝ) * I)).re = 0 := by
    simp
    ring
  simp only [this]
  simp

/-- The height of the lift of an arc. -/
theorem height_geodesic {k : ℝ} (hk : k ≠ 0) (u : ℂ) (t : ℝ) :
    height (geodesic u k t) = ‖u‖ ^ 2 / (2 * k ^ 2) * (k * t - Real.sin (k * t)) := by
  rw [geodesic, height_lift, zero_add]
  have h : planarGeodesic u k = fun t => arc (I * u / k) (k * t + 0) := by
    ext t
    rw [planarGeodesic_of_ne hk, add_zero]
  rw [h, signedArea_arc]
  have h1 : ‖I * u / k‖ ^ 2 = ‖u‖ ^ 2 / k ^ 2 := by simp [div_pow]
  simp only [h1, add_zero, mul_zero, sub_zero, Real.sin_zero]
  field_simp

theorem reflection_geodesic (u : ℂ) (k t : ℝ) :
    reflection (geodesic u k t) = geodesic (conj u) (-k) t := by
  ext1
  · simp [planarGeodesic_conj]
  · rw [geodesic, geodesic, height_reflection, height_lift, height_lift, zero_add, zero_add,
      ← signedArea_conj]
    exact congrArg (signedArea · 0 t) (funext fun t => (planarGeodesic_conj u k t).symm)

variable {u : ℂ} {k L : ℝ}

/-- The lifts have unit speed if `|u| = 1`. -/
theorem hasUnitSpeedOn_geodesic (hu : ‖u‖ = 1) (k : ℝ) (hL : 0 ≤ L) :
    HasUnitSpeedOn (geodesic u k) (Icc 0 L) := by
  have h1 : HasUnitSpeedOn (planarGeodesic u k) (Icc 0 L) :=
    hasUnitSpeedOn_of_norm_deriv (contDiff_planarGeodesic u k)
      (fun t => (norm_deriv_planarGeodesic u k t).trans hu) ordConnected_Icc
  have hlen := h1 (left_mem_Icc.2 hL) (right_mem_Icc.2 hL)
  rw [inter_self, NNReal.coe_one, one_mul, sub_zero] at hlen
  refine hasUnitSpeedOn_of_lipschitzOnWith ?_ ?_
  · refine fun s hs t ht => ?_
    wlog hst : s ≤ t generalizing s t
    · rw [edist_comm, edist_comm s]
      exact this t ht s hs (le_of_not_ge hst)
    refine (edist_lift_le (absolutelyContinuousOnInterval_planarGeodesic _ _ _ _)
      (absolutelyContinuousOnInterval_planarGeodesic _ _ _ _) hst).trans ?_
    rw [(MetricCurves.hasConstantSpeedOnWith_iff_of_ordConnected ordConnected_Icc).1 h1 s hs t ht
      hst, edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    simp
  · rw [geodesic, eVariationOn_lift (absolutelyContinuousOnInterval_planarGeodesic _ _ _ _) _ hL,
      hlen]

/-- **The lift of an arc of at most one full circle is a shortest path**: the distance of its end
points is its length. -/
theorem dist_one_geodesic (hu : ‖u‖ = 1) (hL : 0 ≤ L) (hk : |k| * L ≤ 2 * π) :
    dist 1 (geodesic u k L) = L := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [dist_one_of_height_eq_zero (by simp), planar_geodesic, planarGeodesic_zero, norm_mul, hu,
      norm_real, Real.norm_of_nonneg hL, mul_one]
  have hk' := abs_pos.2 hk0
  have hc : ‖I * u / k‖ = |k|⁻¹ := by simp [hu]
  have hkL : |k * L| = |k| * L := by rw [abs_mul, abs_of_nonneg hL]
  rw [dist_one_eq_mul (r := |k|⁻¹) (θ := |k| * L) (by positivity) ⟨by positivity, hk⟩]
  · field_simp
  · rw [planar_geodesic, planarGeodesic_of_ne hk0, norm_arc_sq, hc, ← hkL, Real.cos_abs]
  · rw [height_geodesic hk0, hu, abs_mul, ← hkL]
    have h1 : |k * L - Real.sin (k * L)| = |k * L| - Real.sin |k * L| := by
      rcases le_total 0 (k * L) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 (Real.sin_le h))]
      · have h2 := Real.sin_le (neg_nonneg.2 h)
        rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        · ring
        · rw [Real.sin_neg] at h2
          linarith
    rw [h1, abs_of_pos (by positivity), inv_pow, sq_abs]
    field_simp

/-- **Every shortest path of unit speed that starts at `1` is the lift of a segment or of a circular
arc** of at most one full circle. -/
theorem exists_eq_geodesic {γ : ℝ → Heis} (hL : 0 ≤ L) (hγ : HasUnitSpeedOn γ (Icc 0 L))
    (h0 : γ 0 = 1) (h : dist 1 (γ L) = L) :
    ∃ (u : ℂ) (k : ℝ), ‖u‖ = 1 ∧ |k| * L ≤ 2 * π ∧ ∀ t ∈ Icc 0 L, γ t = geodesic u k t := by
  rcases hL.eq_or_lt with rfl | hL0
  · refine ⟨1, 0, by simp, by simp; positivity, fun t ht => ?_⟩
    obtain rfl : t = 0 := by simpa using ht
    simp [h0]
  have hlip : LipschitzOnWith 1 γ (Icc 0 L) := hγ.lipschitzOnWith
  set η : ℝ → ℂ := fun t => planar (γ t) with hη
  have hηl : LipschitzOnWith 1 η (Icc 0 L) := by
    have := lipschitzWith_planar.comp_lipschitzOnWith hlip
    rwa [one_mul] at this
  have hηac : AbsolutelyContinuousOnInterval η 0 L :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hL])
  have hη0 : η 0 = 0 := by simp [hη, h0]
  have harea : signedArea η 0 L = height (γ L) := by
    rw [height_eq_add_signedArea hL hlip, h0, height_one, zero_add]
  have hfin : eVariationOn η (Icc 0 L) ≠ ∞ := by
    simpa [uIcc_of_le hL, BoundedVariationOn] using hηac.boundedVariationOn
  have hηu : HasUnitSpeedOn η (Icc 0 L) := by
    refine hasUnitSpeedOn_of_lipschitzOnWith hηl ?_
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    exact h.symm.le.trans (dist_one_le_eVariationOn hL hηac hη0 rfl harea)
  -- It is enough to know the projection.
  suffices hs : ∃ (u : ℂ) (k : ℝ), ‖u‖ = 1 ∧ |k| * L ≤ 2 * π ∧
      ∀ t ∈ Icc 0 L, η t = planarGeodesic u k t by
    obtain ⟨u, k, h1, h2, h3⟩ := hs
    refine ⟨u, k, h1, h2, fun t ht => ?_⟩
    rw [eq_lift hlip ht, h0, height_one, geodesic, lift, lift,
      signedArea_congr ht.1 fun s hs => h3 s ⟨hs.1, hs.2.trans ht.2⟩]
    exact congrArg (mk · _) (h3 t ht)
  have hηL : η L = planar (γ L) := rfl
  clear_value η
  clear hη hfin hηl hηac hlip
  generalize γ L = p at h harea hηL
  clear hγ h0
  wlog hh : 0 ≤ height p generalizing p η
  · obtain ⟨u, k, h1, h2, h3⟩ := this (fun t => conj (η t))
      (by rw [hη0, map_zero])
      (fun s hs t ht => by
        have := eVariationOn_comp_isometry isometry_conj η (Icc 0 L ∩ Icc s t)
        exact this.trans (hηu hs ht)) (p := reflection p)
      (by rw [dist_one_reflection, h]) (by rw [signedArea_conj, harea, height_reflection])
      (by rw [hηL, planar_reflection]) (by rw [height_reflection]; linarith)
    refine ⟨conj u, -k, by rwa [norm_conj], by rwa [abs_neg], fun t ht => ?_⟩
    rw [planarGeodesic_conj, ← h3 t ht, conj_conj]
  rcases hh.eq_or_lt with hh | hh
  · have h1 : ‖η L‖ = L := by rw [hηL, ← dist_one_of_height_eq_zero hh.symm, h]
    refine ⟨L⁻¹ * η L, 0, ?_, by simp; positivity, fun t ht => ?_⟩
    · rw [norm_mul, h1]
      simp [abs_of_pos hL0, hL0.ne']
    · rw [eq_smul_of_hasUnitSpeedOn hL0 hηu hη0 h1 t ht, planarGeodesic_zero, real_smul]
      push_cast
      ring
  · obtain ⟨c, θ, hc, hθ, h1, h2⟩ := exists_arc hh
    have hLθ : L = ‖c‖ * θ := by rw [← h, dist_one_eq_of_arc ⟨hθ.1.le, hθ.2⟩ h1 h2]
    have hr : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨c', h3, h4⟩ := eq_arc_of_hasUnitSpeedOn (η := η) hc hθ.1 hθ.2 (hLθ ▸ hηu) hη0
      (by rw [← hLθ, hηL, h1]) (by rw [← hLθ, harea, h2])
    have hrC : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨-I * c' / ‖c‖, ‖c‖⁻¹, by simp [h3, hr.ne'], ?_, fun t ht => ?_⟩
    · rw [abs_of_pos (by positivity), hLθ, inv_mul_cancel_left₀ hr.ne']
      exact hθ.2
    · rw [h4 t (hLθ ▸ ht), planarGeodesic_of_ne (by positivity), div_eq_inv_mul]
      congr 1
      push_cast
      field_simp
      rw [I_sq]
      ring

/-! ### Shortest paths between arbitrary points -/

/-- **Shortest paths exist**: every point is the end point of a lift of a segment or of an arc of at
most one full circle. -/
theorem exists_geodesic (p : Heis) :
    ∃ (u : ℂ) (k : ℝ), ‖u‖ = 1 ∧ |k| * dist 1 p ≤ 2 * π ∧ geodesic u k (dist 1 p) = p := by
  wlog hh : 0 ≤ height p generalizing p
  · obtain ⟨u, k, h1, h2, h3⟩ := this (reflection p) (by simp; linarith)
    rw [dist_one_reflection] at h2 h3
    refine ⟨conj u, -k, by rwa [norm_conj], by rwa [abs_neg], ?_⟩
    rw [← reflection_geodesic, h3, reflection_reflection]
  rcases eq_or_ne p 1 with rfl | hp
  · exact ⟨1, 0, by simp, by simp; positivity, by simp⟩
  have hd : 0 < dist 1 p := dist_pos.2 hp.symm
  rcases hh.eq_or_lt with hh | hh
  · have h1 := dist_one_of_height_eq_zero hh.symm
    refine ⟨(dist 1 p)⁻¹ * planar p, 0, ?_, by simp; positivity, ?_⟩
    · rw [norm_mul, ← h1]
      simp [abs_of_pos hd, hd.ne']
    · have hd' : ((dist 1 p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      ext1
      · rw [planar_geodesic, planarGeodesic_zero, ofReal_inv, mul_inv_cancel_left₀ hd']
      · rw [height_geodesic_zero, hh]
  · obtain ⟨c, θ, hc, hθ, h1, h2⟩ := exists_arc hh
    have hr : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hrC : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hu : ‖-I * c / ‖c‖‖ = 1 := by simp [hr.ne']
    have hk : ‖c‖⁻¹ * (‖c‖ * θ) = θ := inv_mul_cancel_left₀ hr.ne' θ
    rw [dist_one_eq_of_arc ⟨hθ.1.le, hθ.2⟩ h1 h2]
    refine ⟨-I * c / ‖c‖, ‖c‖⁻¹, hu, ?_, ?_⟩
    · rw [abs_of_pos (by positivity), hk]
      exact hθ.2
    · ext1
      · rw [planar_geodesic, planarGeodesic_of_ne (by positivity), hk, h1]
        congr 1
        push_cast
        field_simp
        rw [I_sq]
        ring
      · rw [height_geodesic (by positivity), hu, hk, h2]
        field_simp

/-- **The Heisenberg group is a geodesic space.** -/
instance : IsGeodesicSpace Heis where
  exists_isGeodesicSegment p q := by
    obtain ⟨u, k, hu, hk, h⟩ := exists_geodesic (p⁻¹ * q)
    set L := dist 1 (p⁻¹ * q) with hLdef
    have hL : 0 ≤ L := dist_nonneg
    refine ⟨fun t => p * geodesic u k (t * L), by simp, by simp [h], fun s hs t ht => ?_⟩
    rw [dist_mul_left, dist_eq_dist_one p q, ← hLdef]
    -- A piece of a shortest path is a shortest path.
    have key {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) (ht : t ≤ L) :
        dist (geodesic u k s) (geodesic u k t) = t - s := by
      have hlip := (hasUnitSpeedOn_geodesic hu k hL).lipschitzOnWith
      have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
      have hs' : s ∈ Icc 0 L := ⟨hs, hst.trans ht⟩
      have ht' : t ∈ Icc 0 L := ⟨hs.trans hst, ht⟩
      have hL' : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
      have h1 := hlip.dist_le_mul s hs' t ht'
      have h2 := hlip.dist_le_mul 0 h0 s hs'
      have h3 := hlip.dist_le_mul t ht' L hL'
      have h4 : dist (geodesic u k 0) (geodesic u k L) = L := by
        rw [geodesic_apply_zero, dist_one_geodesic hu hL hk]
      have h5 := dist_triangle4 (geodesic u k 0) (geodesic u k s) (geodesic u k t) (geodesic u k L)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        at h1 h2 h3
      linarith
    have hm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ r * L ∧ r * L ≤ L :=
      ⟨mul_nonneg hr.1 hL, mul_le_of_le_one_left hL hr.2⟩
    rcases le_total s t with hst | hst
    · rw [key (by gcongr) (hm hs).1 (hm ht).2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      ring
    · rw [dist_comm, key (by gcongr) (hm ht).1 (hm hs).2, abs_of_nonneg (sub_nonneg.2 hst)]
      ring

/-- **Closed balls are compact.** -/
instance : ProperSpace Heis := by
  refine .of_isCompact_closedBall_of_le 0 fun p r _ => ?_
  have h1 : IsCompact (planarHomeomorph ⁻¹' (Metric.closedBall 0 r ×ˢ Icc (-(r ^ 2)) (r ^ 2))) :=
    planarHomeomorph.isCompact_preimage.2 ((isCompact_closedBall _ _).prod isCompact_Icc)
  have h2 : Metric.closedBall (1 : Heis) r ⊆
      planarHomeomorph ⁻¹' (Metric.closedBall 0 r ×ˢ Icc (-(r ^ 2)) (r ^ 2)) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_comm] at hq
    have h3 := two_pi_mul_abs_height_le q
    have h4 : dist 1 q ^ 2 ≤ r ^ 2 := by gcongr
    have hπ := Real.pi_gt_three
    refine ⟨by simpa using (norm_planar_le_dist_one q).trans hq,
      abs_le.1 (?_ : |height q| ≤ r ^ 2)⟩
    nlinarith [abs_nonneg (height q)]
  have h3 := h1.of_isClosed_subset Metric.isClosed_closedBall h2
  have h4 : Metric.closedBall p r = (p • ·) '' Metric.closedBall (1 : Heis) r := by
    have h5 : p • (1 : Heis) = p := mul_one p
    rw [image_smul, Metric.smul_closedBall, h5]
  rw [h4]
  exact h3.image (isometry_smul Heis p).continuous

/-- **The lift of an arc of at most one full circle is a shortest path.** -/
theorem isShortestPath_geodesic (hu : ‖u‖ = 1) (hL : 0 ≤ L) (hk : |k| * L ≤ 2 * π) (p : Heis) :
    IsShortestPath (fun t => p * geodesic u k t) 0 L := by
  have h1 := hasUnitSpeedOn_geodesic hu k hL
  have h2 : Continuous (p * · : Heis → Heis) := (isometry_smul Heis p).continuous
  have h3 : ContinuousOn (fun t => p * geodesic u k t) (Icc 0 L) :=
    h2.comp_continuousOn h1.lipschitzOnWith.continuousOn
  rw [isShortestPath_iff_eq_edist hL h3, edist_dist, dist_mul_left, geodesic_apply_zero,
    dist_one_geodesic hu hL hk]
  have h4 := eVariationOn_comp_isometry (isometry_smul Heis p) (geodesic u k) (Icc 0 L)
  have h5 := h1 (left_mem_Icc.2 hL) (right_mem_Icc.2 hL)
  rw [inter_self, NNReal.coe_one, one_mul, sub_zero] at h5
  rw [← h5, ← h4]
  rfl

/-- **The shortest paths of the Heisenberg group** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 5.4.17). A path of unit speed is a shortest path if and only if it
is a translate of the lift of a segment or of a circular arc of at most one full circle. -/
theorem isShortestPath_iff {γ : ℝ → Heis} (hL : 0 ≤ L) (hγ : HasUnitSpeedOn γ (Icc 0 L)) :
    IsShortestPath γ 0 L ↔ ∃ (u : ℂ) (k : ℝ), ‖u‖ = 1 ∧ |k| * L ≤ 2 * π ∧
      ∀ t ∈ Icc 0 L, γ t = γ 0 * geodesic u k t := by
  have h1 := hγ (left_mem_Icc.2 hL) (right_mem_Icc.2 hL)
  rw [inter_self, NNReal.coe_one, one_mul, sub_zero] at h1
  have hcont : ContinuousOn γ (Icc 0 L) := hγ.lipschitzOnWith.continuousOn
  constructor
  · intro h
    rw [isShortestPath_iff_eq_edist hL hcont, h1, edist_dist] at h
    have h2 : dist (γ 0) (γ L) = L := ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg hL).1 h.symm)
    have h3 : HasUnitSpeedOn (fun t => (γ 0)⁻¹ * γ t) (Icc 0 L) := fun s hs t ht => by
      rw [← hγ hs ht]
      exact eVariationOn_comp_isometry (isometry_smul Heis (γ 0)⁻¹) γ _
    obtain ⟨u, k, hu, hk, h4⟩ := exists_eq_geodesic hL h3 (by simp)
      (by rw [← dist_eq_dist_one, h2])
    exact ⟨u, k, hu, hk, fun t ht => by rw [← h4 t ht, mul_inv_cancel_left]⟩
  · rintro ⟨u, k, hu, hk, h⟩
    have h2 := isShortestPath_geodesic hu hL hk (γ 0)
    have h3 : EqOn (fun t => γ 0 * geodesic u k t) γ (Icc 0 L) := fun t ht => (h t ht).symm
    exact ((IsReparam.of_eqOn h3).isShortestPath_iff hL h2.continuousOn hcont).1 h2

/-! ### Uniqueness -/

/-- The lift of a full circle of the radius `1 / k` leads from `1` to the point `(0, π / k²)`. It
does not depend on the initial direction. -/
theorem geodesic_full_circle (hu : ‖u‖ = 1) (hk : 0 < k) :
    geodesic u k (2 * π / k) = mk 0 (π / k ^ 2) := by
  have h : k * (2 * π / k) = 2 * π := by field_simp
  ext1
  · rw [planar_geodesic, planarGeodesic_of_ne hk.ne', h, arc_two_pi, planar_mk]
  · rw [height_geodesic hk.ne', h, height_mk, hu, Real.sin_two_pi]
    field_simp
    ring

/-- **There are many shortest paths to a point over the same point of the plane**: for `h ≠ 0` and
every initial direction `u` there is a shortest path from `1` to `(0, h)`. -/
theorem exists_geodesic_vertical {h : ℝ} (hh : h ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ |k| = √(π / |h|) ∧ ∀ u : ℂ, ‖u‖ = 1 → |k| * dist 1 (mk 0 h) ≤ 2 * π ∧
      geodesic u k (dist 1 (mk 0 h)) = mk 0 h := by
  wlog h0 : 0 < h generalizing h
  · obtain ⟨k, hk, hk', H⟩ := this (h := -h) (by simpa) (by
      have := lt_of_le_of_ne (not_lt.1 h0) hh
      linarith)
    have h1 : reflection (mk 0 h) = mk 0 (-h) := by ext1 <;> simp
    refine ⟨-k, by simpa, by rwa [abs_neg, ← abs_neg h], fun u hu => ?_⟩
    obtain ⟨h2, h3⟩ := H (conj u) (by rwa [norm_conj])
    rw [← h1, dist_one_reflection] at h2 h3
    refine ⟨by rwa [abs_neg], ?_⟩
    have h4 := congrArg reflection h3
    rwa [reflection_geodesic, conj_conj, reflection_reflection] at h4
  have hk : 0 < √(π / h) := Real.sqrt_pos.2 (by positivity)
  have hk2 : √(π / h) ^ 2 = π / h := Real.sq_sqrt (by positivity)
  have hd : dist 1 (mk 0 h) = 2 * π / √(π / h) := by
    rw [dist_one_eq_of_planar_eq_zero (planar_mk _ _), height_mk, abs_of_pos h0,
      eq_div_iff hk.ne', mul_assoc, ← Real.sqrt_mul (by positivity),
      show π * h * (π / h) = π ^ 2 by field_simp, Real.sqrt_sq Real.pi_pos.le]
  refine ⟨√(π / h), hk.ne', by rw [abs_of_pos hk, abs_of_pos h0], fun u hu => ⟨?_, ?_⟩⟩
  · rw [hd, abs_of_pos hk, mul_div_cancel₀ _ hk.ne']
  · rw [hd, geodesic_full_circle hu hk, hk2, div_div_cancel₀ Real.pi_ne_zero]

/-- **Shortest paths split**: the paths `geodesic u k` with the same initial direction `u` and
different numbers `k` differ on every interval `[0, ε]`. -/
theorem not_eqOn_geodesic {u : ℂ} (hu : u ≠ 0) {k l ε : ℝ} (hkl : k ≠ l) (hε : 0 < ε) :
    ¬EqOn (geodesic u k) (geodesic u l) (Icc 0 ε) := by
  intro h
  have hm : 0 < |k - l| := abs_pos.2 (sub_ne_zero.2 hkl)
  set t := min (ε / 2) (π / |k - l|) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have ht2 : |k - l| * t ≤ π := by
    have := mul_le_mul_of_nonneg_left (min_le_right (ε / 2) (π / |k - l|)) hm.le
    rwa [mul_div_cancel₀ _ hm.ne'] at this
  have h1 : planarGeodesic u k =ᶠ[𝓝 t] planarGeodesic u l := by
    filter_upwards [Icc_mem_nhds ht0 ht1] with s hs
    simpa using congrArg planar (h hs)
  have h2 := (hasDerivAt_planarGeodesic u k t).unique
    ((hasDerivAt_planarGeodesic u l t).congr_of_eventuallyEq h1)
  have h3 := mul_left_cancel₀ hu h2
  have h4 : Real.cos ((k - l) * t) = 1 := by
    have h5 : exp (((k - l) * t : ℝ) * I) = 1 := by
      rw [show (((k - l) * t : ℝ) : ℂ) * I = (k * t : ℝ) * I - (l * t : ℝ) * I by push_cast; ring,
        exp_sub, h3, div_self (exp_ne_zero _)]
    rw [← exp_ofReal_mul_I_re, h5, one_re]
  rw [← Real.cos_abs, abs_mul, abs_of_pos ht0] at h4
  have h5 : 0 < |k - l| * t := by positivity
  have h6 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h5.le, ht2⟩ h5
  rw [Real.cos_zero, h4] at h6
  exact lt_irrefl _ h6

theorem planarGeodesic_eq_mul (u : ℂ) (k t : ℝ) :
    planarGeodesic u k t = u * planarGeodesic 1 k t := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [planarGeodesic_zero, mul_comm]
  · rw [planarGeodesic_of_ne hk, planarGeodesic_of_ne hk, arc, arc]
    ring

theorem height_geodesic_pos (hu : ‖u‖ = 1) (hk : 0 < k) (hL : 0 < L) :
    0 < height (geodesic u k L) := by
  rw [height_geodesic hk.ne', hu]
  have := sub_sin_pos (mul_pos hk hL)
  positivity

theorem height_geodesic_neg (hu : ‖u‖ = 1) (hk : k < 0) (hL : 0 < L) :
    height (geodesic u k L) < 0 := by
  have := height_geodesic_pos (u := conj u) (by rwa [norm_conj]) (neg_pos.2 hk) hL
  rwa [← reflection_geodesic, height_reflection, neg_pos] at this

/-- The curvature is determined by the end point. -/
private theorem curvature_eq {u v : ℂ} {k l : ℝ} (hL : 0 < L) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hk0 : 0 < k) (hl0 : 0 < l) (hk : k * L ≤ 2 * π) (hl : l * L ≤ 2 * π)
    (h : geodesic u k L = geodesic v l L) (h0 : planar (geodesic u k L) ≠ 0) : k = l := by
  have key {u : ℂ} {k : ℝ} (hu : ‖u‖ = 1) (hk0 : 0 < k) (hk : k * L ≤ 2 * π)
      (h0 : planar (geodesic u k L) ≠ 0) : k * L / 2 ∈ Ioo 0 π ∧
      4 * |height (geodesic u k L)| * Real.sin (k * L / 2) ^ 2 = ‖planar (geodesic u k L)‖ ^ 2 *
        (k * L / 2 - Real.sin (k * L / 2) * Real.cos (k * L / 2)) := by
    have h1 : k * L < 2 * π := hk.lt_of_ne fun h1 => h0 (by
      rw [planar_geodesic, planarGeodesic_of_ne hk0.ne', h1, arc_two_pi])
    refine ⟨⟨by positivity, by linarith⟩, ?_⟩
    have h2 := Real.sin_two_mul (k * L / 2)
    have h3 := Real.cos_two_mul (k * L / 2)
    have h4 := Real.sin_sq_add_cos_sq (k * L / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2 h3
    have hc : ‖I * u / k‖ ^ 2 = 1 / k ^ 2 := by simp [hu]
    rw [abs_of_pos (height_geodesic_pos hu hk0 hL), height_geodesic hk0.ne', planar_geodesic,
      planarGeodesic_of_ne hk0.ne', norm_arc_sq, hc, h2, h3, hu]
    field_simp
    linear_combination (4 : ℝ) * (k * L - 2 * Real.sin (k * L / 2) * Real.cos (k * L / 2)) * h4
  have h1 := key hu hk0 hk h0
  have h2 := key hv hl0 hl (h ▸ h0)
  rw [← h] at h2
  have h3 := (existsUnique_halfAngle h0 (height_geodesic_pos hu hk0 hL).ne').unique h1 h2
  exact mul_right_cancel₀ hL.ne' (by linarith)

/-- **Uniqueness.** Two lifts with the same end point that is not over `0` are equal. -/
theorem eq_of_geodesic_eq {u v : ℂ} {k l : ℝ} (hL : 0 ≤ L) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hk : |k| * L ≤ 2 * π) (hl : |l| * L ≤ 2 * π) (h : geodesic u k L = geodesic v l L)
    (h0 : planar (geodesic u k L) ≠ 0) : u = v ∧ k = l := by
  have hL0 : 0 < L := hL.lt_of_ne' fun h1 => h0 (by simp [h1])
  have hkl : k = l := by
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have h1 := height_geodesic_neg hu hk0 hL0
      rcases lt_trichotomy l 0 with hl0 | rfl | hl0
      · refine neg_injective (curvature_eq hL0 (u := conj u) (v := conj v) (by rwa [norm_conj])
          (by rwa [norm_conj]) (neg_pos.2 hk0) (neg_pos.2 hl0) (by rwa [← abs_of_neg hk0])
          (by rwa [← abs_of_neg hl0]) ?_ ?_)
        · rw [← reflection_geodesic, ← reflection_geodesic, h]
        · rw [← reflection_geodesic, planar_reflection]
          simpa using h0
      · rw [h, height_geodesic_zero] at h1
        exact absurd h1 (lt_irrefl _)
      · rw [h] at h1
        exact absurd h1 (height_geodesic_pos hv hl0 hL0).not_gt
    · have h1 := height_geodesic_zero u L
      rcases lt_trichotomy l 0 with hl0 | rfl | hl0
      · rw [h] at h1
        exact absurd h1 (height_geodesic_neg hv hl0 hL0).ne
      · rfl
      · rw [h] at h1
        exact absurd h1 (height_geodesic_pos hv hl0 hL0).ne'
    · have h1 := height_geodesic_pos hu hk0 hL0
      rcases lt_trichotomy l 0 with hl0 | rfl | hl0
      · rw [h] at h1
        exact absurd h1 (height_geodesic_neg hv hl0 hL0).not_gt
      · rw [h, height_geodesic_zero] at h1
        exact absurd h1 (lt_irrefl _)
      · exact curvature_eq hL0 hu hv hk0 hl0 (by rwa [← abs_of_pos hk0]) (by rwa [← abs_of_pos hl0])
          h h0
  subst hkl
  refine ⟨?_, rfl⟩
  have h1 := congrArg planar h
  rw [planar_geodesic, planarGeodesic_eq_mul] at h0
  rw [planar_geodesic, planar_geodesic, planarGeodesic_eq_mul, planarGeodesic_eq_mul v] at h1
  exact mul_right_cancel₀ (right_ne_zero_of_mul h0) h1

/-- **Shortest paths of unit speed are unique if the projections of the end points differ.** -/
theorem eqOn_of_planar_ne {γ δ : ℝ → Heis} (hL : 0 ≤ L) (hγ : HasUnitSpeedOn γ (Icc 0 L))
    (hδ : HasUnitSpeedOn δ (Icc 0 L)) (h1 : IsShortestPath γ 0 L) (h2 : IsShortestPath δ 0 L)
    (h3 : γ 0 = δ 0) (h4 : γ L = δ L) (h : planar (γ 0) ≠ planar (γ L)) :
    EqOn γ δ (Icc 0 L) := by
  obtain ⟨u, k, hu, hk, h5⟩ := (isShortestPath_iff hL hγ).1 h1
  obtain ⟨v, l, hv, hl, h6⟩ := (isShortestPath_iff hL hδ).1 h2
  have hL' := right_mem_Icc.2 hL
  have h7 : geodesic u k L = geodesic v l L := by
    refine mul_left_cancel (a := γ 0) ?_
    rw [← h5 L hL', h4, h6 L hL', h3]
  obtain ⟨rfl, rfl⟩ := eq_of_geodesic_eq hL hu hv hk hl h7 fun h8 => h (by
    rw [h5 L hL', planar_mul, h8, add_zero])
  intro t ht
  rw [h5 t ht, h6 t ht, h3]

end Heis

end TopComb.HeisenbergGroup
