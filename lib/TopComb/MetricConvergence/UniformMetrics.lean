module

public import TopComb.MetricConvergence.Convergence
public import TopComb.MetricConvergence.UniformDistance

/-!
# Uniform convergence of metrics on one set

A sequence of metrics `m n` on a set `S` converges uniformly to a function `d : S → S → ℝ` if for
every `ε > 0` the inequality `|m n (x, y) - d(x, y)| ≤ ε` holds for all large `n` and all `x`, `y`.

## Main results

* `exists_pseudoMetricSpace_of_tendsto`: the limit `d` is a semi-metric, and the spaces `(S, m n)`
  converge to the quotient metric space `S / d` for the Gromov–Hausdorff distance.
* `exists_homeomorph_iff_exists_metricSpace`: uniform convergence of metric spaces `X n` to `Y`,
  defined by homeomorphisms with small distortion, in terms of metrics on `Y` that induce the
  topology of `Y` and converge uniformly to its metric.
* `exists_metricSpace_unitInterval`: discrete metrics on `[0, 1]` that converge uniformly to the
  usual metric. So the condition on the topology cannot be left out.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal

namespace TopComb.MetricConvergence

/-- **Uniform limits of metrics.** If metrics `m n` on a set `S` converge uniformly to a function
`d`, then `d` is a semi-metric and the spaces `(S, m n)` converge to the metric space `S / d`
obtained by identifying points at distance zero (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001), Example 7.4.4). -/
theorem exists_pseudoMetricSpace_of_tendsto {S : Type*} (m : ℕ → MetricSpace S) (d : S → S → ℝ)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x y, |(m n).dist x y - d x y| ≤ ε) :
    ∃ p : PseudoMetricSpace S, (∀ x y, p.dist x y = d x y) ∧
      Tendsto (fun n ↦ @correspondenceEGHDist S (SeparationQuotient S) (m n).toPseudoMetricSpace _)
        atTop (𝓝 0) := by
  have hlim (x y : S) : Tendsto (fun n ↦ (m n).dist x y) atTop (𝓝 (d x y)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [h (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn x y).trans_lt (half_lt_self hε)
  let p : PseudoMetricSpace S :=
    { dist := d
      dist_self := fun x ↦ tendsto_nhds_unique (hlim x x)
        (tendsto_const_nhds.congr fun n ↦ ((m n).dist_self x).symm)
      dist_comm := fun x y ↦ tendsto_nhds_unique (hlim x y)
        ((hlim y x).congr fun n ↦ (m n).dist_comm y x)
      dist_triangle := fun x y z ↦ le_of_tendsto_of_tendsto' (hlim x z)
        ((hlim x y).add (hlim y z)) fun n ↦ (m n).dist_triangle x y z }
  refine ⟨p, fun _ _ ↦ rfl, ?_⟩
  refine @tendsto_correspondenceEGHDist_separationQuotient ℕ atTop (fun _ ↦ S)
    (fun n ↦ (m n).toPseudoMetricSpace) S p (fun _ x ↦ x)
    (.of_forall fun _ ↦ Function.surjective_id) fun ε hε ↦ ?_
  filter_upwards [h ε hε] with n hn x x'
  rw [abs_sub_comm]
  exact hn x x'

/-- For a finite set, pointwise convergence of the metrics suffices. -/
theorem eventually_abs_sub_le_of_finite {S : Type*} [Finite S] {δ : ℕ → S → S → ℝ} {d : S → S → ℝ}
    (h : ∀ x y, Tendsto (fun n ↦ δ n x y) atTop (𝓝 (d x y))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x y, |δ n x y - d x y| ≤ ε := by
  refine eventually_all.2 fun x ↦ eventually_all.2 fun y ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.1 (h x y)) ε hε] with n hn
  rw [Real.dist_eq] at hn
  exact hn.le

/-- **Uniform convergence by metrics on the limit space.** There are homeomorphisms `X n → Y` whose
distortions converge to zero if and only if there are metrics `m n` on the set `Y` that induce the
topology of `Y`, such that `(Y, m n)` is isometric to `X n`, and that converge uniformly to the
metric of `Y` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise
7.1.6). -/
theorem exists_homeomorph_iff_exists_metricSpace {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {Y : Type*} [MetricSpace Y] :
    (∃ e : ∀ n, X n ≃ₜ Y, Tendsto (fun n ↦ mapEDistortion (e n)) atTop (𝓝 0)) ↔
      ∃ m : ℕ → MetricSpace Y,
        (∀ n, (m n).toUniformSpace.toTopologicalSpace =
          ‹MetricSpace Y›.toUniformSpace.toTopologicalSpace) ∧
        (∀ n, ∃ e : X n ≃ Y, ∀ x x', (m n).dist (e x) (e x') = dist x x') ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ y y', |(m n).dist y y' - dist y y'| ≤ ε := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun n ↦ MetricSpace.induced (e n).symm (e n).symm.injective inferInstance,
      fun n ↦ (e n).symm.isInducing.eq_induced.symm, fun n ↦ ⟨(e n).toEquiv, fun x x' ↦ ?_⟩,
      fun ε hε ↦ ?_⟩
    · change dist ((e n).symm (e n x)) ((e n).symm (e n x')) = dist x x'
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    · filter_upwards [he.eventually_le_const (u := ENNReal.ofReal ε) (by simpa using hε)]
        with n hn y y'
      have h1 := (mapEDistortion_le_ofReal_iff hε.le).1 hn ((e n).symm y) ((e n).symm y')
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, abs_sub_comm] at h1
      exact h1
  · rintro ⟨m, htop, hiso, hm⟩
    choose e he using hiso
    have hcont (n : ℕ) : IsHomeomorph (e n) := by
      have h1 : @Isometry (X n) Y _ (m n).toPseudoMetricSpace.toPseudoEMetricSpace (e n) :=
        @Isometry.of_dist_eq (X n) Y _ (m n).toPseudoMetricSpace (e n) (he n)
      have h2 := @Homeomorph.isHomeomorph (X n) Y _ (m n).toUniformSpace.toTopologicalSpace
        (@IsometryEquiv.toHomeomorph (X n) Y _ (m n).toPseudoMetricSpace.toPseudoEMetricSpace
          (@IsometryEquiv.mk (X n) Y _ (m n).toPseudoMetricSpace.toPseudoEMetricSpace (e n) h1))
      rw [← htop n]
      exact h2
    refine ⟨fun n ↦ (hcont n).homeomorph (e n), ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hr0' : 0 < (r : ℝ) := by simpa using hr0
    filter_upwards [hm r hr0'] with n hn
    refine le_trans ((mapEDistortion_le_ofReal_iff hr0'.le).2 fun x x' ↦ ?_)
      (ENNReal.ofReal_coe_nnreal.trans_le hr.le)
    have h1 := hn (e n x) (e n x')
    rw [he n, abs_sub_comm] at h1
    exact h1

/-- The metric `|x - y| + c` for `x ≠ y` on the unit interval. -/
@[instance_reducible]
noncomputable def addConstMetric (c : ℝ) (hc : 0 < c) : MetricSpace unitInterval where
  dist x y := if x = y then 0 else |(x : ℝ) - y| + c
  dist_self x := by simp
  dist_comm x y := by simp only [eq_comm (a := x), abs_sub_comm (x : ℝ)]
  dist_triangle x y z := by
    have := abs_sub_le (x : ℝ) y z
    have h1 := abs_nonneg ((x : ℝ) - y)
    have h2 := abs_nonneg ((y : ℝ) - z)
    split_ifs with h3 h4 h5 h5 h4 h5 h5 <;> subst_vars <;> first | (simp at *; done) | linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    rw [ite_eq_right hne] at h
    linarith [abs_nonneg ((x : ℝ) - y)]

/-- A discrete space is not homeomorphic to `[0, 1]`. -/
theorem not_nonempty_homeomorph_unitInterval_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] : ¬ Nonempty (X ≃ₜ unitInterval) := fun ⟨e⟩ ↦ by
  have h1 : DiscreteTopology unitInterval := e.symm.isEmbedding.discreteTopology
  rcases isClopen_iff.1 (isClopen_discrete ({0} : Set unitInterval)) with h | h
  · exact singleton_ne_empty _ h
  · have h2 : (1 : unitInterval) ∈ ({0} : Set unitInterval) := h ▸ mem_univ 1
    exact one_ne_zero h2

/-- **Discrete metrics on `[0, 1]`** that converge uniformly to the usual metric: the spaces with
the metrics `|x - y| + 1 / (n + 1)`, `x ≠ y`, are not homeomorphic to `[0, 1]`. -/
theorem exists_metricSpace_unitInterval : ∃ m : ℕ → MetricSpace unitInterval,
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ x y, |(m n).dist x y - dist x y| ≤ ε) ∧
      ∀ n, ¬ Nonempty (@Homeomorph unitInterval unitInterval
        (m n).toUniformSpace.toTopologicalSpace _) := by
  refine ⟨fun n ↦ addConstMetric (1 / ((n : ℝ) + 1)) (by positivity), fun ε hε ↦ ?_, fun n ↦ ?_⟩
  · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε]
      with n hn x y
    change abs ((if x = y then 0 else |(x : ℝ) - y| + 1 / ((n : ℝ) + 1)) - abs ((x : ℝ) - y)) ≤ ε
    split_ifs with h
    · simp [h, hε.le]
    · rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact hn
  · rintro ⟨e⟩
    have hdisc : @DiscreteTopology unitInterval
        (addConstMetric (1 / ((n : ℝ) + 1)) (by positivity)).toUniformSpace.toTopologicalSpace := by
      refine @DiscreteTopology.of_forall_le_dist unitInterval
        (addConstMetric (1 / ((n : ℝ) + 1)) (by positivity)).toPseudoMetricSpace
        (1 / ((n : ℝ) + 1)) (by positivity) fun x y hxy ↦ ?_
      change _ ≤ if x = y then 0 else |(x : ℝ) - y| + 1 / ((n : ℝ) + 1)
      rw [ite_eq_right hxy]
      linarith [abs_nonneg ((x : ℝ) - y)]
    exact @not_nonempty_homeomorph_unitInterval_of_discrete unitInterval
      (addConstMetric (1 / ((n : ℝ) + 1)) (by positivity)).toUniformSpace.toTopologicalSpace
      hdisc ⟨e⟩

end TopComb.MetricConvergence
