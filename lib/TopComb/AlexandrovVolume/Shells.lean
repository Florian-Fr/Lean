module

public import TopComb.AlexandrovVolume.ModelShells
public import TopComb.AlexandrovVolume.LocalLipschitz

/-!
# The volume of thin shells

The shell of radii between `s` and `s + h` about a point `p` is the difference
`ball p (s + h) \ ball p s`. If a map from a shell about `p` to a shell about `q` changes the radius
`s + x` to `s' + l x` with `l = sn_κ'(s') / sn_κ(s)`, and does not decrease the angles at the
centre, in the sense of an inequality in the law of cosines for the curvatures `κ` and `κ'`, then
for small `h` the volume of the first shell is at most about `l ^ (-n)` times that of the second
(`eventually_measure_shell_le`). This is applied to Alexandrov spaces and to cones.

The file also contains two facts on the volume of balls: it depends on the radius continuously from
the left (`measure_ball_eq_iSup`), and the volume of a shell is a difference.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces MeasureTheory Measure Metric
open scoped Topology ENNReal

namespace TopComb.AlexandrovVolume

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y] {κ κ' : ℝ}

/-- **The volume of thin shells.** Let `f` map the points with distance from `s` to `s + h₁` from
`p` to points with distance `s' + l * (dist p x - s)` from `q`, where `l = sn_κ'(s') / sn_κ(s)`,
such that the angle at `q` is not smaller than the angle at `p` in the sense of the law of cosines.
If `K > 1 / l`, then for small `h` the volume of the shell from `s` to `s + h` is at most `K ^ n`
times the volume of the shell from `s'` to `s' + l h`. -/
theorem eventually_measure_shell_le (n : ℕ) {p : X} {q : Y} {s s' h₁ K : ℝ}
    (hs : 0 < curvatureSine κ s) (hs' : 0 < curvatureSine κ' s') (hh₁ : 0 < h₁) (hK0 : 0 < K)
    (hK : curvatureSine κ s < K * curvatureSine κ' s') (hX : ∀ x y : X, √κ * dist x y ≤ π)
    (hY : ∀ x y : Y, √κ' * dist x y ≤ π) (f : X → Y)
    (hf : ∀ x, s ≤ dist p x → dist p x < s + h₁ →
      dist q (f x) = s' + curvatureSine κ' s' / curvatureSine κ s * (dist p x - s))
    (hang : ∀ x y, s ≤ dist p x → dist p x < s + h₁ → s ≤ dist p y → dist p y < s + h₁ →
      ∃ S ≥ 0, hav κ (dist x y) ≤ hav κ (dist p x - dist p y) +
          curvatureSine κ (dist p x) * curvatureSine κ (dist p y) * S ∧
        hav κ' (dist q (f x) - dist q (f y)) + curvatureSine κ' (dist q (f x)) *
          curvatureSine κ' (dist q (f y)) * S ≤ hav κ' (dist (f x) (f y))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), μHE[n] (ball p (s + h) \ ball p s) ≤ ENNReal.ofReal (K ^ n) *
      μHE[n] (ball q (s' + curvatureSine κ' s' / curvatureSine κ s * h) \ ball q s') := by
  obtain ⟨h₀, hh₀, δ, hδ, H⟩ := exists_shell_estimate hs hs' hK
  set l := curvatureSine κ' s' / curvatureSine κ s with hl'
  have hl : 0 < l := div_pos hs' hs
  filter_upwards [Ioo_mem_nhdsGT (lt_min hh₀ hh₁)] with h hh
  have hh0 := hh.2.trans_le (min_le_left _ _)
  have hh1 := hh.2.trans_le (min_le_right _ _)
  have hmem {x : X} (hx : x ∈ ball p (s + h) \ ball p s) :
      s ≤ dist p x ∧ dist p x < s + h := by
    rw [Set.mem_sdiff, mem_ball', mem_ball', not_lt] at hx
    exact ⟨hx.2, hx.1⟩
  refine euclideanHausdorffMeasure_le_of_locally_dist_le n hK0 hδ (f := f) (fun x hx => ?_)
    fun x hx y hy hxy => ?_
  · obtain ⟨h1, h2⟩ := hmem hx
    rw [Set.mem_sdiff, mem_ball', mem_ball', not_lt, hf x h1 (by linarith)]
    exact ⟨by linarith [mul_lt_mul_of_pos_left (show dist p x - s < h by linarith) hl],
      by linarith [mul_nonneg hl.le (sub_nonneg.2 h1)]⟩
  · obtain ⟨hx1, hx2⟩ := hmem hx
    obtain ⟨hy1, hy2⟩ := hmem hy
    obtain ⟨S, hS, h3, h4⟩ := hang x y hx1 (by linarith) hy1 (by linarith)
    rw [hf x hx1 (by linarith), hf y hy1 (by linarith)] at h4
    refine H (dist p x - s) ⟨by linarith, by linarith⟩ (dist p y - s) ⟨by linarith, by linarith⟩ S
      _ _ hS dist_nonneg (hX x y) dist_nonneg (hY _ _) hxy ?_ ?_
    · convert h3 using 3 <;> ring_nf
    · convert h4 using 3
      ring_nf

omit [BorelSpace X] in
/-- The volume of the ball of radius `s` is the supremum of the volumes of the smaller concentric
balls. -/
theorem measure_ball_eq_iSup (μ : Measure X) (p : X) (s : ℝ) :
    μ (ball p s) = ⨆ k : ℕ, μ (ball p (s - 1 / (k + 1))) := by
  have h : ball p s = ⋃ k : ℕ, ball p (s - 1 / (k + 1)) := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨k, hx⟩ => ball_subset_ball ?_ hx⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hx))
      exact ⟨k, mem_ball.2 (by linarith)⟩
    · have : (0 : ℝ) < 1 / (k + 1) := by positivity
      linarith
  rw [h]
  refine Monotone.measure_iUnion fun i j hij => ball_subset_ball ?_
  have : (1 : ℝ) / (j + 1) ≤ 1 / (i + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  linarith

omit [BorelSpace X] in
/-- The volume of balls of finite volume is continuous from the left in the radius. -/
theorem continuousWithinAt_measureReal_ball {μ : Measure X} {p : X} {s : ℝ}
    (hμ : μ (ball p s) ≠ ∞) : ContinuousWithinAt (fun r => μ.real (ball p r)) (Iio s) s := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases lt_or_ge c 0 with h0 | h0
    · exact Eventually.of_forall fun r => h0.trans_le measureReal_nonneg
    have h1 : ENNReal.ofReal c < μ (ball p s) := (ENNReal.ofReal_lt_iff_lt_toReal h0 hμ).2 hc
    rw [measure_ball_eq_iSup, lt_iSup_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 : (0 : ℝ) < 1 / (k + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsLT (show s - 1 / (k + 1) < s by linarith)] with r hr
    exact (ENNReal.ofReal_lt_iff_lt_toReal h0
      (measure_ne_top_of_subset (ball_subset_ball hr.2.le) hμ)).1
      (hk.trans_le (measure_mono (ball_subset_ball hr.1.le)))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (measureReal_mono (ball_subset_ball (le_of_lt hr)) hμ).trans_lt hc

omit [BorelSpace X] in
theorem measureReal_shell [OpensMeasurableSpace X] {μ : Measure X} {p : X} {s h : ℝ} (hh : 0 ≤ h)
    (hμ : μ (ball p (s + h)) ≠ ∞) : μ.real (ball p (s + h) \ ball p s) =
      μ.real (ball p (s + h)) - μ.real (ball p s) :=
  measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball
    (measure_ne_top_of_subset (ball_subset_ball (by linarith)) hμ)

end TopComb.AlexandrovVolume
