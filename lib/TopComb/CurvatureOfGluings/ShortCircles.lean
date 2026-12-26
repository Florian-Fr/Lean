module

public import TopComb.CurvatureOfGluings.ShortestDigons
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Short circles in compact spaces with an upper curvature bound

Let `X` be a compact space of curvature at most `κ` in which points at distance less than `π / √κ`
are joined by a shortest path. Then `X` is a CAT(κ) space if and only if it does not contain an
isometric copy of a circle of length less than `2π / √κ`
(`isCATSpace_iff_forall_not_isometry_addCircle`).

If `X` is not a CAT(κ) space, let `x`, `y` be points at the smallest possible distance `r` that are
joined by two different shortest paths. Then `X` is a CAT(κ₀) space for the number `κ₀` with
`π / √κ₀ = r`, and `κ < κ₀`. If two points on the two paths with the distances `s` from `x` and
`r - s` from `x` had a distance less than `r`, then the comparison angles of curvature `κ₀` at `x`
would be constant along the two paths. This contradicts the comparison of curvature `κ` near `x`.
Hence the two paths together are an isometric copy of a circle of length `2r`.

## References

* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999.
* M. Gromov, *Hyperbolic groups*, 1987.
-/

@[expose] public section

open Real Set Metric Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.CurvatureOfGluings

/-! ### The model plane -/

section Model

variable {κ μ : ℝ}

/-- **The quotient `sn_κ / sn_μ` is strictly increasing** for `κ < μ`. -/
theorem sn_mul_sn_lt {u v : ℝ} (hκ : κ < μ) (hu : 0 < u) (huv : u < v) (hv : √μ * v < π) :
    curvatureSine κ u * curvatureSine μ v < curvatureSine μ u * curvatureSine κ v := by
  have hκμ : √κ ≤ √μ := sqrt_le_sqrt hκ.le
  have h0 := sqrt_nonneg μ
  have pμ {t : ℝ} (ht : 0 < t) (htv : t ≤ v) : 0 < curvatureSine μ t :=
    sn_pos ht ((mul_le_mul_of_nonneg_left htv h0).trans_lt hv)
  have pκ {t : ℝ} (ht : 0 < t) (htv : t ≤ v) : 0 < curvatureSine κ t :=
    sn_pos ht ((mul_le_mul hκμ htv ht.le h0).trans_lt hv)
  -- the numerator of the derivative
  let W (t : ℝ) := curvatureCosine κ t * curvatureSine μ t - curvatureSine κ t * curvatureCosine μ t
  have hW (t : ℝ) : HasDerivAt W ((μ - κ) * (curvatureSine κ t * curvatureSine μ t)) t := by
    have := ((hasDerivAt_curvatureCosine κ t).mul (hasDerivAt_curvatureSine μ t)).sub
      ((hasDerivAt_curvatureSine κ t).mul (hasDerivAt_curvatureCosine μ t))
    exact this.congr_deriv (by ring)
  have hWm : StrictMonoOn W (Icc 0 v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 v)
      (fun t _ => (hW t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hW t).deriv]
    exact mul_pos (sub_pos.2 hκ) (mul_pos (pκ ht.1 ht.2.le) (pμ ht.1 ht.2.le))
  have hWpos {t : ℝ} (ht : 0 < t) (htv : t ≤ v) : 0 < W t := by
    have := hWm ⟨le_rfl, hu.le.trans huv.le⟩ ⟨ht.le, htv⟩ ht
    simpa [W] using this
  have hq {t : ℝ} (ht : 0 < t) (htv : t ≤ v) : HasDerivAt
      (fun t => curvatureSine κ t / curvatureSine μ t) (W t / curvatureSine μ t ^ 2) t :=
    (hasDerivAt_curvatureSine κ t).div (hasDerivAt_curvatureSine μ t) (pμ ht htv).ne'
  have hqm : StrictMonoOn (fun t => curvatureSine κ t / curvatureSine μ t) (Icc u v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u v)
      (fun t ht => (hq (hu.trans_le ht.1) ht.2).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hq (hu.trans ht.1) ht.2.le).deriv]
    exact div_pos (hWpos (hu.trans ht.1) ht.2.le) (pow_pos (pμ (hu.trans ht.1) ht.2.le) 2)
  have := hqm ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv
  dsimp only at this
  rw [div_lt_div_iff₀ (pμ hu huv.le) (pμ (hu.trans huv) le_rfl)] at this
  linarith

/-- The quotient `sn_κ(t) / sn_μ(t)` tends to `1`. -/
theorem tendsto_sn_div_sn (κ μ : ℝ) :
    Tendsto (fun t => curvatureSine κ t / curvatureSine μ t) (𝓝[>] 0) (𝓝 1) := by
  have h (κ : ℝ) : Tendsto (fun t => curvatureSine κ t / t) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (hasDerivAt_curvatureSine κ 0).tendsto_slope
    rw [curvatureCosine_zero_right] at h1
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => (mem_Ioi.1 ht).ne'
    refine (h1.mono_left (nhdsWithin_mono 0 hsub)).congr fun t => ?_
    rw [slope_def_field, curvatureSine_zero_right, sub_zero, sub_zero]
  have := (h κ).div (h μ) one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (ne_of_gt ht) _ _

/-- For equal legs `compHav` is the square of the quotient of half of the base and the leg. -/
theorem compHav_self (κ a c : ℝ) :
    compHav κ a a c = (curvatureSine κ (c / 2) / curvatureSine κ a) ^ 2 := by
  rw [compHav, show (c + a - a) / 2 = c / 2 by ring, show (c - a + a) / 2 = c / 2 by ring, div_pow]
  ring

/-- Replacing two sides by their complements to half of a great circle does not change the angle.
-/
theorem compHav_complement {r : ℝ} (hr : 0 < r) (u v c : ℝ) :
    compHav ((π / r) ^ 2) (r - u) (r - v) c = compHav ((π / r) ^ 2) u v c := by
  have h (t : ℝ) : curvatureSine ((π / r) ^ 2) (r - t) = curvatureSine ((π / r) ^ 2) t := by
    rw [curvatureSine_of_pos (by positivity), curvatureSine_of_pos (by positivity),
      sqrt_sq_pi_div hr, show π / r * (r - t) = π - π / r * t by field_simp, sin_pi_sub]
  rw [compHav, compHav, h, h, show (c + (r - u) - (r - v)) / 2 = (c - u + v) / 2 by ring,
    show (c - (r - u) + (r - v)) / 2 = (c + u - v) / 2 by ring,
    mul_comm (curvatureSine _ ((c - u + v) / 2))]

end Model

/-! ### Two shortest paths of the minimal length -/

section Digon

variable {X : Type*} [MetricSpace X] {κ r : ℝ}

/-- Points on two different shortest paths of length `r` between the same points, with the distances
`s` and `r - s` from one end, have the distance `r`. -/
private theorem dist_antipodal [CurvatureLE κ X] (hr : 0 < r) (hκ : √κ * r < π)
    [IsCATSpace ((π / r) ^ 2) X] {γ σ : ℝ → X} (hγ : IsShortestOn γ (Icc 0 r))
    (hσ : IsShortestOn σ (Icc 0 r)) (h0 : γ 0 = σ 0) (h1 : γ r = σ r)
    (hne : γ (r / 2) ≠ σ (r / 2)) {s : ℝ} (hs : s ∈ Ioo 0 r) : dist (γ s) (σ (r - s)) = r := by
  set κ₀ := (π / r) ^ 2 with hκ₀
  have hκκ : κ < κ₀ := lt_sq_pi_div hr hκ
  have hlt {t : ℝ} : √κ₀ * t < π ↔ t < r := sqrt_sq_pi_div_mul_lt_iff hr
  have hlt2 {t : ℝ} (ht : t < 2 * r) : √κ₀ * t < 2 * π := by
    have := hlt.2 (show t / 2 < r by linarith)
    linarith
  have hsκ : √κ ≤ √κ₀ := sqrt_le_sqrt hκκ.le
  have k0 := sqrt_nonneg κ
  have hcat := IsCATSpace.isCATOn (κ := κ₀) (univ : Set X)
  have m0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have mr : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
  have xγ {t : ℝ} (ht : t ∈ Icc 0 r) : dist (γ 0) (γ t) = t := by
    rw [hγ 0 m0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have xσ {t : ℝ} (ht : t ∈ Icc 0 r) : dist (γ 0) (σ t) = t := by
    rw [h0, hσ 0 m0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have yγ {t : ℝ} (ht : t ∈ Icc 0 r) : dist (γ r) (γ t) = r - t := by
    rw [hγ r mr t ht, abs_of_nonneg (sub_nonneg.2 ht.2)]
  have yσ {t : ℝ} (ht : t ∈ Icc 0 r) : dist (γ r) (σ t) = r - t := by
    rw [h1, hσ r mr t ht, abs_of_nonneg (sub_nonneg.2 ht.2)]
  have dγ {t u : ℝ} (ht : t ∈ Icc 0 r) (hu : u ∈ Icc 0 r) (htu : t ≤ u) :
      dist (γ t) (γ u) = u - t := by
    rw [hγ t ht u hu, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htu)]
  have dσ {t u : ℝ} (ht : t ∈ Icc 0 r) (hu : u ∈ Icc 0 r) (htu : t ≤ u) :
      dist (σ t) (σ u) = u - t := by
    rw [hσ t ht u hu, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htu)]
  have hs' : r - s ∈ Ioo 0 r := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ms := Ioo_subset_Icc_self hs
  have ms' := Ioo_subset_Icc_self hs'
  set D := dist (γ s) (σ (r - s)) with hD
  have hDr : D ≤ r := by
    have := dist_triangle_left (γ s) (σ (r - s)) (γ 0)
    rw [xγ ms, xσ ms'] at this
    linarith
  by_contra hDne
  have hDlt : D < r := lt_of_le_of_ne hDr hDne
  -- the triangle at `γ 0` and its angle
  have T : IsModelTriangle κ₀ s (r - s) D := by
    have := isModelTriangle_dist (κ := κ₀) (x := γ s) (y := σ (r - s)) (z := γ 0) (hlt2 (by
      rw [dist_comm _ (γ 0), xσ ms', xγ ms, ← hD]; linarith))
    rw [xγ ms, xσ ms', ← hD] at this
    exact ⟨by linarith [this.le₁], by linarith [this.le₃], by linarith, hlt2 (by linarith)⟩
  let a := compHav κ₀ s (r - s) D
  have ha1 : compAngle κ₀ s (r - s) D < π := by
    refine lt_of_le_of_ne (compAngle_le_pi _ _ _ _) fun h => ?_
    rw [compAngle_eq_pi_iff T hs.1 hs'.1] at h
    linarith
  -- points near the end
  let e (ε : ℝ) := dist (γ ε) (σ ε)
  have e0 (ε : ℝ) : 0 ≤ e ε := dist_nonneg
  have he2 {ε : ℝ} (hε : ε ∈ Icc 0 r) : e ε ≤ 2 * ε := by
    have := dist_triangle_left (γ ε) (σ ε) (γ 0)
    rw [xγ hε, xσ hε] at this
    linarith
  let q := min s (r - s)
  have hq : 0 < q := lt_min hs.1 hs'.1
  have hq2 : q ≤ r / 2 := by
    rcases le_total s (r / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have Tε {ε : ℝ} (hε : 0 < ε) (hεq : ε < q) : IsModelTriangle κ₀ ε ε (e ε) :=
    have mε : ε ∈ Icc 0 r := ⟨hε.le, by linarith⟩
    ⟨by linarith [e0 ε], by linarith [e0 ε], by linarith [he2 mε],
      hlt2 (by linarith [he2 mε, hεq.trans_le hq2])⟩
  have key {ε : ℝ} (hε : 0 < ε) (hεq : ε < q) : compHav κ₀ ε ε (e ε) = a := by
    have mε : ε ∈ Icc 0 r := ⟨hε.le, by linarith⟩
    have hεs : ε ≤ s := hεq.le.trans (min_le_left _ _)
    have hεs' : ε ≤ r - s := hεq.le.trans (min_le_right _ _)
    have h2 := hcat.compAngle_le_compAngle (mem_univ (γ 0)) (mem_univ (γ s))
      (mem_univ (σ (r - s))) (mem_univ (γ ε)) (b' := σ ε)
      (by rw [xγ mε, dγ mε ms hεs, xγ ms]; ring)
      (by rw [xσ mε, dσ mε ms' hεs', xσ ms']; ring)
      (hlt2 (by rw [xγ ms, dist_comm _ (γ 0), xσ ms', ← hD]; linarith))
      (by rwa [xγ mε]) (by rwa [xσ mε])
    rw [xγ mε, xσ mε, xγ ms, xσ ms', ← hD] at h2
    have he : e ε < 2 * ε := by
      refine lt_of_le_of_ne (he2 mε) fun h => ?_
      have := (compAngle_eq_pi_iff (Tε hε hεq) hε hε).2 (by linarith)
      exact (h2.trans_lt ha1).ne this
    have hεr : ε < r := by linarith
    have h3 := hcat.compAngle_le_compAngle (mem_univ (γ r)) (mem_univ (γ ε))
      (mem_univ (σ ε)) (mem_univ (γ s)) (b' := σ (r - s))
      (by rw [yγ ms, dist_comm, dγ mε ms hεs, yγ mε]; ring)
      (by rw [yσ ms', dist_comm, dσ mε ms' hεs', yσ mε]; ring)
      (hlt2 (by
        rw [yγ mε, dist_comm _ (γ r), yσ mε]
        change r - ε + e ε + (r - ε) < 2 * r
        linarith))
      (by rw [yγ ms]; exact hs'.1) (by rw [yσ ms']; linarith [hs.1])
    rw [yγ mε, yσ mε, yγ ms, yσ ms', ← hD] at h3
    have T1 : IsModelTriangle κ₀ (r - s) (r - (r - s)) D :=
      ⟨by linarith [T.le₂], by linarith [T.le₁], by linarith, hlt2 (by linarith)⟩
    have T2 : IsModelTriangle κ₀ (r - ε) (r - ε) (e ε) :=
      ⟨by linarith [e0 ε], by linarith [e0 ε], by linarith [he2 mε], hlt2 (by linarith)⟩
    have h4 := (compAngle_le_compAngle_iff_compHav T1 T2).1 h3
    rw [compHav_complement hr, compHav_complement hr] at h4
    exact le_antisymm ((compAngle_le_compAngle_iff_compHav (Tε hε hεq) T).1 h2) h4
  -- the paths do not coincide near the end
  have epos {ε : ℝ} (hε : 0 < ε) (hεq : ε < q) : 0 < e ε := by
    refine dist_pos.2 fun h => hne ?_
    have mε : ε ∈ Icc 0 r := ⟨hε.le, by linarith⟩
    have mh : r / 2 ∈ Icc 0 r := ⟨by positivity, by linarith⟩
    refine IsCATSpace.uniqueBelow (κ := κ₀) (γ ε) (γ r) _ _ (hlt.2 ?_) ?_ ?_ ?_
    · rw [dist_comm, yγ mε]; linarith
    · rw [dγ mε mh (by linarith), dist_comm, yγ mh, dist_comm, yγ mε]; ring
    · rw [h, dσ mε mh (by linarith), dist_comm, yσ mh, dist_comm, yσ mε]; ring
    · rw [dγ mε mh (by linarith), h, dσ mε mh (by linarith)]
  have snpos {t : ℝ} (ht : 0 < t) (htr : t < r) : 0 < curvatureSine κ₀ t := sn_pos ht (hlt.2 htr)
  have snpos' {t : ℝ} (ht : 0 < t) (htr : t < r) : 0 < curvatureSine κ t :=
    sn_pos ht ((mul_le_mul_of_nonneg_left htr.le k0).trans_lt hκ)
  -- the comparison of curvature `κ` near the end
  obtain ⟨ρ, hρ, hball⟩ := CurvatureLE.exists_ball (κ := κ) (γ 0)
  obtain ⟨ε, hε, hεq, hερ⟩ : ∃ ε, 0 < ε ∧ ε < q ∧ ε < ρ :=
    ⟨min q ρ / 2, by positivity, (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  have mε : ε ∈ Icc 0 r := ⟨hε.le, by linarith⟩
  have he : e ε < 2 * ε := by
    refine lt_of_le_of_ne (he2 mε) fun h => ?_
    have h2 := (compAngle_eq_pi_iff (Tε hε hεq) hε hε).2 (by linarith)
    have h3 := (compAngle_le_compAngle_iff_compHav (Tε hε hεq) T).2 (key hε hεq).le
    exact (h3.trans_lt ha1).ne h2
  have hmono {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
      compHav κ δ δ (e δ) ≤ compHav κ ε ε (e ε) := by
    have mδ : δ ∈ Icc 0 r := ⟨hδ.le, by linarith⟩
    have hp {t : ℝ} (ht : t < 2 * r) (ht0 : 0 ≤ t) : √κ * t < 2 * π :=
      (mul_le_mul_of_nonneg_right hsκ ht0).trans_lt (hlt2 ht)
    have h2 := hball.compAngle_le_compAngle (mem_ball_self hρ) (a := γ ε) (b := σ ε) (a' := γ δ)
      (b' := σ δ) (by rwa [mem_ball, dist_comm, xγ mε]) (by rwa [mem_ball, dist_comm, xσ mε])
      (by rw [mem_ball, dist_comm, xγ mδ]; linarith)
      (by rw [xγ mδ, dγ mδ mε hδε, xγ mε]; ring)
      (by rw [xσ mδ, dσ mδ mε hδε, xσ mε]; ring)
      (by
        rw [xγ mε, dist_comm _ (γ 0), xσ mε]
        exact hp (by change ε + e ε + ε < 2 * r; linarith) (by positivity))
      (by rwa [xγ mδ]) (by rwa [xσ mδ])
    rw [xγ mδ, xσ mδ, xγ mε, xσ mε] at h2
    exact (compAngle_le_compAngle_iff_compHav ((Tε hδ (hδε.trans_lt hεq)).mono_curvature hκκ.le)
      ((Tε hε hεq).mono_curvature hκκ.le)).1 h2
  have hstrict : compHav κ ε ε (e ε) < a := by
    rw [← key hε hεq, compHav_self, compHav_self]
    have h2 := sn_mul_sn_lt hκκ (half_pos (epos hε hεq)) (show e ε / 2 < ε by linarith)
      (hlt.2 (by linarith))
    have p1 := snpos hε (by linarith)
    have p2 := snpos' hε (by linarith)
    have p3 := snpos' (half_pos (epos hε hεq)) (by linarith)
    refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
    rw [div_lt_div_iff₀ p2 p1]
    exact h2
  -- the limit
  have elim : Tendsto (fun δ => e δ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (Eventually.of_forall fun δ => by positivity) ?_
      filter_upwards [Ioo_mem_nhdsGT hq] with δ hδ
      have := he2 (ε := δ) ⟨hδ.1.le, by linarith [hδ.2]⟩
      change e δ / 2 ≤ δ
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hq] with δ hδ
      exact half_pos (epos hδ.1 hδ.2)
  have hl : Tendsto (fun δ => a * ((curvatureSine κ (e δ / 2) / curvatureSine κ₀ (e δ / 2)) *
      (curvatureSine κ₀ δ / curvatureSine κ δ)) ^ 2) (𝓝[>] 0) (𝓝 (a * (1 * 1) ^ 2)) :=
    ((((tendsto_sn_div_sn κ κ₀).comp elim).mul (tendsto_sn_div_sn κ₀ κ)).pow 2).const_mul a
  have hle : a * (1 * 1) ^ 2 ≤ compHav κ ε ε (e ε) := by
    refine le_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    have hδq : δ < q := hδ.2.trans hεq
    refine le_of_eq_of_le ?_ (hmono hδ.1 hδ.2.le)
    rw [← key hδ.1 hδq, compHav_self, compHav_self]
    have p1 := snpos hδ.1 (by linarith)
    have p2 := snpos' hδ.1 (by linarith)
    have p3 := snpos (half_pos (epos hδ.1 hδq))
      (by linarith [he2 (ε := δ) ⟨hδ.1.le, by linarith⟩])
    rw [← mul_pow]
    congr 1
    field_simp
  linarith

/-- **Two shortest paths of the minimal length form a circle.** -/
private theorem exists_isometry_addCircle [CurvatureLE κ X] (hr : 0 < r) (hκ : √κ * r < π)
    [IsCATSpace ((π / r) ^ 2) X] {γ σ : ℝ → X} (hγ : IsShortestOn γ (Icc 0 r))
    (hσ : IsShortestOn σ (Icc 0 r)) (h0 : γ 0 = σ 0) (h1 : γ r = σ r)
    (hne : γ (r / 2) ≠ σ (r / 2)) : ∃ f : AddCircle (2 * r) → X, Isometry f := by
  have hF : Fact (0 < 2 * r) := ⟨by positivity⟩
  have key {s t : ℝ} (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) :
      dist (γ s) (σ t) = min (s + t) (2 * r - (s + t)) := by
    have m0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
    have mr : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
    have b1 := dist_triangle_left (γ s) (σ t) (γ 0)
    have b2 := dist_triangle_left (γ s) (σ t) (γ r)
    rw [hγ 0 m0 s hs, h0, hσ 0 m0 t ht, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hs.1,
      abs_of_nonneg ht.1] at b1
    rw [hγ r mr s hs, h1, hσ r mr t ht, abs_of_nonneg (sub_nonneg.2 hs.2),
      abs_of_nonneg (sub_nonneg.2 ht.2)] at b2
    have hant : dist (γ s) (σ (r - s)) = r := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, sub_zero, ← h1, hγ 0 m0 r mr, zero_sub, abs_neg, abs_of_pos hr]
      rcases hs.2.eq_or_lt with h' | h'
      · rw [h', sub_self, ← h0, hγ r mr 0 m0, sub_zero, abs_of_pos hr]
      exact dist_antipodal hr hκ hγ hσ h0 h1 hne ⟨h, h'⟩
    have b3 := dist_triangle (γ s) (σ t) (σ (r - s))
    rw [hant, hσ t ht _ ⟨by linarith [hs.2], by linarith [hs.1]⟩] at b3
    refine le_antisymm (le_min b1 (by linarith)) ?_
    rcases le_total t (r - s) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at b3
      exact (min_le_left _ _).trans (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at b3
      exact (min_le_right _ _).trans (by linarith)
  let F (t : ℝ) : X := if t ≤ r then γ t else σ (2 * r - t)
  have hdist {s t : ℝ} (hs : s ∈ Ico 0 (2 * r)) (ht : t ∈ Ico 0 (2 * r)) (hst : s ≤ t) :
      dist (F s) (F t) = min (t - s) (2 * r - (t - s)) := by
    by_cases h1 : t ≤ r
    · have h2 : s ≤ r := hst.trans h1
      simp only [F, h1, h2, ite_true]
      rw [hγ s ⟨hs.1, h2⟩ t ⟨ht.1, h1⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst),
        min_eq_left (by linarith [hs.1])]
    · by_cases h2 : s ≤ r
      · simp only [F, h1, h2, ite_true, ite_false]
        rw [key ⟨hs.1, h2⟩ ⟨by linarith [ht.2], by linarith⟩, min_comm]
        congr 1 <;> ring
      · simp only [F, h1, h2, ite_false]
        rw [hσ _ ⟨by linarith [hs.2], by linarith⟩ _ ⟨by linarith [ht.2], by linarith⟩,
          abs_of_nonneg (by linarith), min_eq_left (by linarith [ht.2])]
        ring
  have hnorm {t : ℝ} (ht : t ∈ Ico 0 (2 * r)) :
      ‖((t : ℝ) : AddCircle (2 * r))‖ = min t (2 * r - t) := by
    have h2r : |2 * r| / 2 = r := by rw [abs_of_pos hF.out]; ring
    rcases le_total t r with h | h
    · rw [(AddCircle.norm_coe_eq_abs_iff _ hF.out.ne').2 (by rwa [abs_of_nonneg ht.1, h2r]),
        abs_of_nonneg ht.1, min_eq_left (by linarith)]
    · have h2 : ((t : ℝ) : AddCircle (2 * r)) = ((t - 2 * r : ℝ) : AddCircle (2 * r)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      have h3 : |t - 2 * r| = 2 * r - t := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      rw [h2, (AddCircle.norm_coe_eq_abs_iff _ hF.out.ne').2 (by rw [h3, h2r]; linarith), h3,
        min_eq_right (by linarith)]
  have hrep (z : AddCircle (2 * r)) : ∃ t ∈ Ico 0 (2 * r), (t : AddCircle (2 * r)) = z := by
    have := (AddCircle.coe_image_Ico_eq (2 * r) 0).ge (mem_univ z)
    rwa [zero_add] at this
  choose φ hφ hφz using hrep
  refine ⟨fun z => F (φ z), Isometry.of_dist_eq fun z w => ?_⟩
  have aux {z w : AddCircle (2 * r)} (h : φ z ≤ φ w) : dist (F (φ z)) (F (φ w)) = dist z w := by
    rw [hdist (hφ z) (hφ w) h, dist_comm z w, dist_eq_norm]
    conv_rhs => rw [← hφz z, ← hφz w, ← AddCircle.coe_sub]
    exact (hnorm ⟨sub_nonneg.2 h, by linarith [(hφ w).2, (hφ z).1]⟩).symm
  rcases le_total (φ z) (φ w) with h | h
  · exact aux h
  · rw [dist_comm, aux h, dist_comm]

end Digon

/-- **Short circles.** Let `X` be a compact space of curvature at most `κ` in which points at
distance less than `π / √κ` are joined by a shortest path. If `X` is not a CAT(κ) space, then it
contains an isometric copy of a circle of length less than `2π / √κ`. -/
theorem exists_isometry_addCircle_of_not_isCATSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    [CompactSpace X] [CurvatureLE κ X]
    (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y)
    (h : ¬ IsCATSpace κ X) :
    ∃ ℓ > 0, √κ * ℓ < 2 * π ∧ ∃ f : AddCircle ℓ → X, Isometry f := by
  obtain ⟨r, hr, hκ, hcat, x, y, c, c', hxy, h1, h2, h3, h4, hne⟩ := exists_minimal_digon hseg h
  have half {c : X} (h1 : dist x c = r / 2) (h2 : dist c y = r / 2) : ∃ γ : ℝ → X,
      IsShortestOn γ (Icc 0 r) ∧ γ 0 = x ∧ γ r = y ∧ γ (r / 2) = c := by
    have hκ' : √κ * (r / 2) < π := by nlinarith [sqrt_nonneg κ]
    obtain ⟨γ, hγ⟩ := hseg x c (by rwa [h1])
    obtain ⟨σ, hσ⟩ := hseg c y (by rwa [h2])
    have g1 := hγ.isShortestOn
    have g2 := hσ.isShortestOn
    rw [h1] at g1
    rw [h2] at g2
    have hr2 : r / 2 ≠ 0 := by positivity
    have := g1.append (by positivity) (by positivity) g2
      (by simp only [div_self hr2, zero_div, hγ.target, hσ.source])
      (by simp only [div_self hr2, zero_div, hγ.source, hσ.target, hxy, add_halves])
    rw [add_halves] at this
    refine ⟨_, this, ?_, ?_, ?_⟩
    · simp only [(show (0 : ℝ) ≤ r / 2 by positivity), ite_true, zero_div, hγ.source]
    · simp only [(show ¬ r ≤ r / 2 by linarith), ite_false, sub_half, div_self hr2, hσ.target]
    · simp only [le_refl, ite_true, div_self hr2, hγ.target]
  obtain ⟨γ, g1, g2, g3, g4⟩ := half h1 h2
  obtain ⟨σ, s1, s2, s3, s4⟩ := half h3 h4
  exact ⟨2 * r, by positivity, by linarith, exists_isometry_addCircle hr hκ g1 s1
    (g2.trans s2.symm) (g3.trans s3.symm) (by rwa [g4, s4])⟩

/-- **CAT(κ) spaces and short circles** (M. Gromov; M. Bridson, A. Haefliger, *Metric Spaces of
Non-Positive Curvature*, 1999): a compact space of curvature at most `κ` in
which points at distance less than `π / √κ` are joined by a shortest path is a CAT(κ) space if and
only if it does not contain an isometric copy of a circle of length less than `2π / √κ`. For
`κ ≤ 0` all circles are excluded. -/
theorem isCATSpace_iff_forall_not_isometry_addCircle {X : Type*} [MetricSpace X] {κ : ℝ}
    [CompactSpace X] [CurvatureLE κ X]
    (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) :
    IsCATSpace κ X ↔
      ∀ ℓ > 0, √κ * ℓ < 2 * π → ∀ f : AddCircle ℓ → X, ¬ Isometry f := by
  refine ⟨fun h ℓ hℓ hκ f hf => not_isCATOn_of_isometry_addCircle hℓ hκ hf (subset_univ _)
    (IsCATSpace.isCATOn univ), fun h => ?_⟩
  by_contra hcat
  obtain ⟨ℓ, hℓ, hκ, f, hf⟩ := exists_isometry_addCircle_of_not_isCATSpace hseg hcat
  exact h ℓ hℓ hκ f hf

end TopComb.CurvatureOfGluings
