module

public import TopComb.AlexandrovVolume.Dimension
public import TopComb.AlexandrovVolume.RadialVolume
import TopComb.AlexandrovVolume.MonotoneRatios
import TopComb.AlexandrovVolume.Shells
import TopComb.AlexandrovSpaces.Hinge
import TopComb.AlexandrovSpaces.Conditions

/-!
# The inequality of Bishop and Gromov

Let `X` be an Alexandrov space of curvature at least `κ`, let `p` be a point, and let `n ≥ 1` be an
integer. The quotient of the `n`-dimensional Hausdorff measure of the ball of radius `r` about `p`
by the volume of a ball of radius `r` in the `n`-dimensional space of constant curvature `κ` does
not increase with `r` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.6.6). Here the volume in the model space is replaced by the number `radialVolume κ n r`,
to which it is proportional; see `TopComb.AlexandrovVolume.ConeVolume` for the statement with the
model space itself.

* `IsAlexandrov.measure_closedBall_mul_le`: the inequality in `[0, ∞]`, for the closed ball of the
  larger radius `R` and the open ball of the smaller radius `r`. The measures may be infinite or
  zero, and `X` need not be locally compact.
* `IsAlexandrov.antitoneOn_measure_ball_div`: the quotient as a function of the radius.
* `IsAlexandrov.measure_sphere`: spheres have measure zero if the balls have finite measure.
* `IsAlexandrov.measure_ball_ne_top_iff`, `IsAlexandrov.measure_ball_eq_zero_iff`: the measure of
  one ball is finite, or zero, if and only if this holds for every ball.

## Proof

For `s' < s` the points at distance from `s` to `s + h` are moved along shortest paths towards `p`
to the shell from `s'` to `s' + l h` with `l = sn s' / sn s`. For small `h` this multiplies small
distances at least by about `l`, in all directions. This compares the increments of the volume
function at `s` and `s'`, and the inequality follows from `mul_le_mul_of_increments`. The formula
for the volume as an integral of the areas of spheres is not used.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces MeasureTheory Measure
  Metric
open scoped Topology ENNReal

namespace TopComb.AlexandrovVolume

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {κ : ℝ}

/-- The volumes of thin shells about a point of an Alexandrov space. -/
private theorem eventually_measure_shell_le_of_isAlexandrov [h : IsAlexandrov κ X] (n : ℕ) (p : X)
    {s s' K : ℝ} (hs' : 0 < s') (hss : s' < s) (hsπ : √κ * s < π) (hK0 : 0 < K)
    (hK : curvatureSine κ s < K * curvatureSine κ s') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), μHE[n] (ball p (s + t) \ ball p s) ≤ ENNReal.ofReal (K ^ n) *
      μHE[n] (ball p (s' + curvatureSine κ s' / curvatureSine κ s * t) \ ball p s') := by
  have := h.isGeodesicSpace
  have hs := hs'.trans hss
  have h1 := sn_pos hs hsπ
  have h2 := sn_pos hs' ((mul_le_mul_of_nonneg_left hss.le (sqrt_nonneg κ)).trans_lt hsπ)
  set l := curvatureSine κ s' / curvatureSine κ s with hl'
  have hl : 0 < l := div_pos h2 h1
  -- Radii for which the shells do not overlap and stay below `π / √κ`.
  obtain ⟨h₁, hh₁, hh₁l, hh₁π⟩ : ∃ h₁ > 0, l * h₁ ≤ s - s' ∧ √κ * (s + h₁) ≤ π := by
    refine ⟨min ((s - s') / l) ((π - √κ * s) / (√κ + 1)), lt_min (div_pos (by linarith) hl)
      (div_pos (by linarith) (by positivity)), ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ hl]; exact min_le_left _ _
    · have h3 := min_le_right ((s - s') / l) ((π - √κ * s) / (√κ + 1))
      have h4 : √κ * ((π - √κ * s) / (√κ + 1)) ≤ π - √κ * s := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [sqrt_nonneg κ]
      have := (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg κ)).trans h4
      linarith
  have hex (x : X) : ∃ x', s ≤ dist p x → dist p x < s + h₁ →
      dist p x' = s' + l * (dist p x - s) ∧ dist p x' + dist x' x = dist p x := by
    by_cases hx : s ≤ dist p x ∧ dist p x < s + h₁
    · have h3 : 0 ≤ l * (dist p x - s) := mul_nonneg hl.le (by linarith [hx.1])
      have h4 : l * (dist p x - s) ≤ l * h₁ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hl.le
      obtain ⟨x', h5, h6⟩ := exists_dist_eq_and_dist_eq_sub p x (r := s' + l * (dist p x - s))
        (by linarith) (by linarith [hx.1])
      exact ⟨x', fun _ _ => ⟨h5, by rw [h5, h6]; ring⟩⟩
    · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose f hf using hex
  refine eventually_measure_shell_le n h1 h2 hh₁ hK0 hK h.sqrt_mul_dist_le h.sqrt_mul_dist_le f
    (fun x hx hx' => (hf x hx hx').1) fun x y hx hx' hy hy' => ?_
  have hlt {z : X} (hz : dist p z < s + h₁) : √κ * dist p z < π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact pi_pos
    · exact (mul_lt_mul_of_pos_left hz h0).trans_le hh₁π
  exact ⟨_, compHav_dist_nonneg (h.sqrt_mul_dist_le p x) (h.sqrt_mul_dist_le p y)
    (h.sqrt_mul_dist_le x y), (hav_dist_eq_add_compHav (hlt hx') (hlt hy')).le,
    h.hav_hinge_le (hf x hx hx').2 (hf y hy hy').2 (hlt hx') (hlt hy')⟩

section Finiteness

variable (κ) [h : IsAlexandrov κ X]

include h

/-- The bound for concentric balls with a crude constant, for all curvature bounds. -/
private theorem exists_measure_closedBall_le (n : ℕ) (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ C : ℝ, μHE[n] (closedBall p R) ≤ ENNReal.ofReal C * μHE[n] (closedBall p r) := by
  have : IsAlexandrov (min κ 0) X := h.anti_curvature (min_le_left _ _)
  exact ⟨_, this.measure_closedBall_le (min_le_right _ _) n p hr hrR⟩

private theorem exists_measure_ball_le (n : ℕ) (p q : X) {r R : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, μHE[n] (closedBall q R) ≤ ENNReal.ofReal C * μHE[n] (ball p r) := by
  -- First from `q` to `p` with a large radius, then to the small ball about `p`.
  have h0 := dist_nonneg (x := q) (y := p)
  obtain ⟨C, hC⟩ := exists_measure_closedBall_le κ n p (r := r / 2)
    (R := max (R + dist q p) (r / 2)) (by positivity) (le_max_right _ _)
  refine ⟨C, (measure_mono ?_).trans (hC.trans (mul_le_mul_right
    (measure_mono (closedBall_subset_ball (by linarith))) _))⟩
  exact closedBall_subset_closedBall' (le_max_left _ _)

/-- If one ball of positive radius has finite `n`-dimensional measure, then every bounded set has
finite measure. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ne_top {n : ℕ} {p : X} {r : ℝ}
    (hr : 0 < r) (hμ : μHE[n] (ball p r) ≠ ∞) {s : Set X} (hs : Bornology.IsBounded s) :
    μHE[n] s ≠ ∞ := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall p
  obtain ⟨C, hC⟩ := exists_measure_ball_le κ n p p (R := R) hr
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)
    ((measure_mono hR).trans hC)

/-- The `n`-dimensional measure of one ball is finite if and only if that of every ball is. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ball_ne_top_iff {n : ℕ} {p q : X}
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    μHE[n] (ball p r) ≠ ∞ ↔ μHE[n] (ball q R) ≠ ∞ :=
  ⟨fun hμ => h.measure_ne_top κ hr hμ isBounded_ball,
    fun hμ => h.measure_ne_top κ hR hμ isBounded_ball⟩

/-- If one ball of positive radius has `n`-dimensional measure zero, then the space has. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_eq_zero {n : ℕ} {p : X} {r : ℝ}
    (hr : 0 < r) (hμ : μHE[n] (ball p r) = 0) : (μHE[n] : Measure X) = 0 := by
  rw [← measure_univ_eq_zero, ← iUnion_closedBall_nat p]
  refine measure_iUnion_null fun k => ?_
  obtain ⟨C, hC⟩ := exists_measure_ball_le κ n p p (R := k) hr
  rwa [hμ, mul_zero, nonpos_iff_eq_zero] at hC

/-- The `n`-dimensional measure of one ball is zero if and only if that of every ball is. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ball_eq_zero_iff {n : ℕ} {p q : X}
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) : μHE[n] (ball p r) = 0 ↔ μHE[n] (ball q R) = 0 :=
  ⟨fun hμ => by rw [h.measure_eq_zero κ hr hμ]; simp,
    fun hμ => by rw [h.measure_eq_zero κ hR hμ]; simp⟩

end Finiteness

/-! ### The inequality -/

section Inequality

variable [h : IsAlexandrov κ X] {n : ℕ} {p : X} {r R : ℝ}

include h

/-- The inequality for open balls of finite volume with radii less than `π / √κ`. -/
private theorem measureReal_ball_mul_le (hn : n ≠ 0) (hfin : ∀ t, μHE[n] (ball p t) ≠ ∞)
    (hr : 0 < r) (hrR : r ≤ R) (hR : √κ * R < π) :
    (μHE[n]).real (ball p R) * radialVolume κ n r ≤
      (μHE[n]).real (ball p r) * radialVolume κ n R := by
  obtain ⟨b, hRb, hb⟩ : ∃ b > R, √κ * b ≤ π := by
    refine ⟨R + (π - √κ * R) / (√κ + 1), by
      have := div_pos (sub_pos.2 hR) (show 0 < √κ + 1 by positivity); linarith, ?_⟩
    have h4 : √κ * ((π - √κ * R) / (√κ + 1)) ≤ π - √κ * R := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sqrt_nonneg κ]
    linarith
  refine mul_le_mul_of_increments (v := fun t => (μHE[n]).real (ball p t)) (b := b)
    (fun s _ t _ hst => measureReal_mono (ball_subset_ball hst) (hfin t))
    (fun s hs t _ hst => radialVolume_mono hs.1.le hst) (fun s _ => measureReal_nonneg)
    (fun s _ => continuousWithinAt_measureReal_ball (hfin s))
    (fun s _ => (continuous_radialVolume κ n).continuousWithinAt) ?_ ?_ hr hrR hRb
  · have := (continuous_radialVolume κ n).tendsto 0
    rw [radialVolume_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  intro s' s hs' hss hsb ε hε
  have hs := hs'.trans hss
  have hsπ : √κ * s < π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact pi_pos
    · exact (mul_lt_mul_of_pos_left hsb h0).trans_le hb
  have hsπ' : √κ * s' < π := (mul_le_mul_of_nonneg_left hss.le (sqrt_nonneg κ)).trans_lt hsπ
  have h1 := sn_pos hs hsπ
  have h2 := sn_pos hs' hsπ'
  set l := curvatureSine κ s' / curvatureSine κ s with hl'
  have hl : 0 < l := div_pos h2 h1
  refine ⟨l, hl, l ^ n, pow_pos hl n, ?_⟩
  -- The constant `K` with `K ^ (-n) ≥ (1 - ε) l ^ n`.
  set η := 1 - ε / n with hη'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hεn : ε / n < 1 := by rw [div_lt_one hn0]; linarith [hε.2]
  have hη : 0 < η := by linarith
  have hη1 : η < 1 := by have := div_pos hε.1 hn0; linarith
  have hηn : 1 - ε ≤ η ^ n := by
    have := one_add_mul_le_pow (a := -(ε / n)) (by linarith) n
    rw [mul_neg, mul_div_cancel₀ _ hn0.ne'] at this
    simpa [hη', sub_eq_add_neg] using this
  have hK0 : 0 < 1 / (l * η) := by positivity
  have hK : curvatureSine κ s < 1 / (l * η) * curvatureSine κ s' := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity), hl']
    calc curvatureSine κ s * (curvatureSine κ s' / curvatureSine κ s * η) =
        curvatureSine κ s' * η := by field_simp
      _ < _ := mul_lt_of_lt_one_right h2 hη1
  filter_upwards [eventually_measure_shell_le_of_isAlexandrov n p hs' hss hsπ hK0 hK,
    eventually_radialVolume_increment_le hn hs' hsπ' hs hsπ hε.1, self_mem_nhdsWithin]
    with t h3 h4 ht
  refine ⟨?_, h4⟩
  have ht : 0 < t := ht
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top_of_subset sdiff_subset (hfin _))) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
  change (μHE[n]).real _ ≤ _ * (μHE[n]).real _ at h5
  rw [measureReal_shell ht.le (hfin _), measureReal_shell (by positivity) (hfin _), div_pow,
    one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_pow] at h5
  have h6 : 0 ≤ (μHE[n]).real (ball p (s + t)) - (μHE[n]).real (ball p s) :=
    sub_nonneg.2 (measureReal_mono (ball_subset_ball (by linarith)) (hfin _))
  refine le_trans ?_ h5
  have := mul_le_mul_of_nonneg_right hηn (mul_nonneg h6 (pow_pos hl n).le)
  linarith

private theorem measure_ball_mul_le_of_lt (hn : n ≠ 0) (hfin : ∀ t, μHE[n] (ball p t) ≠ ∞)
    (hr : 0 < r) (hrR : r ≤ R) (hR : √κ * R < π) :
    μHE[n] (ball p R) * ENNReal.ofReal (radialVolume κ n r) ≤
      μHE[n] (ball p r) * ENNReal.ofReal (radialVolume κ n R) := by
  have := ENNReal.ofReal_le_ofReal (measureReal_ball_mul_le hn hfin hr hrR hR)
  rwa [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal (hfin _), ofReal_measureReal (hfin _)] at this

variable (κ) in
omit [MeasurableSpace X] [BorelSpace X] in
/-- For `κ > 0` there is at most one point at distance `π / √κ` from a given point. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.subsingleton_compl_ball (hκ : 0 < κ) (p : X) :
    ((ball p (π / √κ))ᶜ).Subsingleton := fun x hx y hy => by
  have hs := sqrt_pos.2 hκ
  rw [mem_compl_iff, mem_ball', not_lt, div_le_iff₀ hs, mul_comm] at hx hy
  have h1 := h.perimeter_le κ p x y
  rw [dist_comm y p] at h1
  have h2 : √κ * dist x y ≤ 0 := by nlinarith
  exact dist_le_zero.1 (nonpos_of_mul_nonpos_right h2 hs)

variable (κ) in
/-- **The inequality of Bishop and Gromov** in an Alexandrov space of curvature at least `κ`, for a
closed ball of radius `R`, the concentric open ball of radius `r ≤ R`, and the Hausdorff measure of
an integral dimension `n ≥ 1`. The numbers `radialVolume κ n r` are the volumes of the balls in the
`n`-dimensional space of constant curvature `κ`, up to a common factor. The measures are elements of
`[0, ∞]`, and nothing is assumed about them; the space need not be locally compact. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.6.6.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_closedBall_mul_le (hn : n ≠ 0) (p : X)
    (hr : 0 < r) (hrR : r ≤ R) :
    μHE[n] (closedBall p R) * ENNReal.ofReal (radialVolume κ n r) ≤
      μHE[n] (ball p r) * ENNReal.ofReal (radialVolume κ n R) := by
  have hR := hr.trans_le hrR
  have hRpos : ENNReal.ofReal (radialVolume κ n R) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (radialVolume_pos hR)).ne'
  by_cases htop : μHE[n] (ball p r) = ∞
  · rw [htop, ENNReal.top_mul hRpos]; exact le_top
  have hfin (t : ℝ) : μHE[n] (ball p t) ≠ ∞ := h.measure_ne_top κ hr htop isBounded_ball
  rcases lt_or_ge (√κ * R) π with hπ | hπ
  · -- Compare with open balls of slightly larger radii.
    have hlim : Tendsto (fun t => μHE[n] (ball p r) * ENNReal.ofReal (radialVolume κ n t)) (𝓝[>] R)
        (𝓝 (μHE[n] (ball p r) * ENNReal.ofReal (radialVolume κ n R))) :=
      ENNReal.Tendsto.const_mul (((ENNReal.continuous_ofReal.comp
        (continuous_radialVolume κ n)).tendsto R).mono_left nhdsWithin_le_nhds) (.inl hRpos)
    refine ge_of_tendsto hlim ?_
    have h1 : ∀ᶠ t in 𝓝[>] R, √κ * t < π := nhdsWithin_le_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const hπ)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht hRt
    have hRt : R < t := hRt
    exact (mul_le_mul_left (measure_mono (closedBall_subset_ball hRt)) _).trans
      (measure_ball_mul_le_of_lt hn hfin hr (by linarith) ht)
  · have hκ : 0 < κ := by
      by_contra! h0
      rw [sqrt_eq_zero_of_nonpos h0, zero_mul] at hπ
      linarith [pi_pos]
    have hs := sqrt_pos.2 hκ
    have hπR : π / √κ ≤ R := by rwa [div_le_iff₀ hs, mul_comm]
    have := nullSingletonClass_euclideanHausdorffMeasure (X := X) hn
    -- The ball of radius `π / √κ` is the whole space, up to a point.
    have h1 (s : Set X) : μHE[n] s ≤ μHE[n] (ball p (π / √κ)) := by
      refine measure_mono_ae ((ae_iff.2 ?_ : ∀ᵐ x ∂(μHE[n] : Measure X), x ∈ ball p (π / √κ)).mono
        fun x hx _ => hx)
      exact (h.subsingleton_compl_ball κ hκ p).measure_zero _
    rw [radialVolume_of_pi_le hκ hπ]
    refine (mul_le_mul_left (h1 _) _).trans ?_
    rcases le_or_gt π (√κ * r) with hrπ | hrπ
    · rw [radialVolume_of_pi_le hκ hrπ]
      exact mul_le_mul_left (measure_mono (ball_subset_ball (by
        rwa [div_le_iff₀ hs, mul_comm]))) _
    · rw [measure_ball_eq_iSup, ENNReal.iSup_mul]
      refine iSup_le fun k => ?_
      have hk : π / √κ - 1 / (k + 1) < π / √κ := by
        have : (0 : ℝ) < 1 / (k + 1) := by positivity
        linarith
      rcases le_total r (π / √κ - 1 / (k + 1)) with hrk | hrk
      · refine (measure_ball_mul_le_of_lt hn hfin hr hrk ?_).trans (mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (radialVolume_mono (hr.le.trans hrk) hk.le)) _)
        rwa [mul_comm, ← lt_div_iff₀ hs]
      · refine mul_le_mul' (measure_mono (ball_subset_ball hrk))
          (ENNReal.ofReal_le_ofReal (radialVolume_mono hr.le ?_))
        rw [le_div_iff₀ hs, mul_comm]
        exact hrπ.le

variable (κ) in
/-- The inequality of Bishop and Gromov for two open balls. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ball_mul_le (hn : n ≠ 0) (p : X)
    (hr : 0 < r) (hrR : r ≤ R) :
    μHE[n] (ball p R) * ENNReal.ofReal (radialVolume κ n r) ≤
      μHE[n] (ball p r) * ENNReal.ofReal (radialVolume κ n R) :=
  (mul_le_mul_left (measure_mono ball_subset_closedBall) _).trans
    (h.measure_closedBall_mul_le κ hn p hr hrR)

variable (κ) in
/-- **The inequality of Bishop and Gromov** as a statement on quotients: the measure of the ball of
radius `r`, divided by the corresponding number of the model space, does not increase with `r`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.antitoneOn_measure_ball_div (hn : n ≠ 0)
    (p : X) : AntitoneOn (fun r => μHE[n] (ball p r) / ENNReal.ofReal (radialVolume κ n r))
      (Ioi 0) := fun r hr R _ hrR => by
  have hr : 0 < r := hr
  have h1 := ENNReal.ofReal_pos.2 (radialVolume_pos (κ := κ) (n := n) hr)
  have h2 := ENNReal.ofReal_pos.2 (radialVolume_pos (κ := κ) (n := n) (hr.trans_le hrR))
  change _ / _ ≤ _ / _
  rw [ENNReal.div_le_iff_le_mul (.inl h2.ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl h1.ne') (.inl ENNReal.ofReal_ne_top)]
  exact h.measure_ball_mul_le κ hn p hr hrR

variable (κ) in
/-- **The inequality of Bishop and Gromov for curvature at least `κ ≥ 0`**, with the constant of
Euclidean space: the ball of radius `R` has at most `(R / r) ^ n` times the measure of the ball of
radius `r`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_closedBall_le_div_pow (hκ : 0 ≤ κ)
    (hn : n ≠ 0) (p : X) (hr : 0 < r) (hrR : r ≤ R) :
    μHE[n] (closedBall p R) ≤ ENNReal.ofReal ((R / r) ^ n) * μHE[n] (ball p r) := by
  have h' : IsAlexandrov 0 X := h.anti_curvature hκ
  have hR := hr.trans_le hrR
  have h1 := h'.measure_closedBall_mul_le 0 hn p hr hrR
  rw [radialVolume_zero_curvature hn hr.le, radialVolume_zero_curvature hn hR.le] at h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hW : 0 < r ^ n / n := by positivity
  rw [← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hW).ne') (.inl ENNReal.ofReal_ne_top)]
    at h1
  refine h1.trans_eq ?_
  rw [mul_div_assoc, ← ENNReal.ofReal_div_of_pos hW, mul_comm]
  congr 2
  rw [div_pow]
  field_simp

variable (κ) in
/-- Spheres of positive radius have measure zero in every integral dimension `n ≥ 1` in which the
balls have finite measure. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_sphere (hn : n ≠ 0) (p : X)
    (hr : 0 < r) (hμ : μHE[n] (ball p r) ≠ ∞) : μHE[n] (sphere p r) = 0 := by
  have h1 := h.measure_closedBall_mul_le κ hn p hr le_rfl
  rw [ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 (radialVolume_pos hr)).ne'
    ENNReal.ofReal_ne_top] at h1
  rw [← closedBall_sdiff_ball, measure_sdiff ball_subset_closedBall
    measurableSet_ball.nullMeasurableSet hμ]
  exact tsub_eq_zero_of_le h1

end Inequality

end TopComb.AlexandrovVolume
