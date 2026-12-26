module

public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import TopComb.MetricConvergence.Overview

/-!
# Chapter 7, Section 1: uniform convergence of metric spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 7.1, pp. 242–249.

The distortion of a map is `Metric.mapEDistortion`, with values in `[0, ∞]`. A sequence of metric
spaces converges uniformly to `X` if there are homeomorphisms `X n → X` whose distortions converge
to zero. This is the convergence for the distance `uniformEDist`, the infimum of the distortions of
the homeomorphisms.
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence
open scoped ENNReal

namespace MetricGeometry

/-- **Remark 7.1.1** (p. 246), the statement on the length: the length of curves is lower
semicontinuous for pointwise convergence, in particular for uniform convergence. The length on
`[a, b]` is `eVariationOn f (Icc a b)`. -/
theorem remark_7_1_1 {X : Type*} [PseudoEMetricSpace X] {a b : ℝ} {f : ℕ → ℝ → X} {g : ℝ → X}
    (h : ∀ t ∈ Icc a b, Tendsto (fun n ↦ f n t) atTop (𝓝 (g t))) :
    eVariationOn g (Icc a b) ≤ liminf (fun n ↦ eVariationOn (f n) (Icc a b)) atTop :=
  TauCeti.eVariationOn_le_liminf_of_eventually_le (.of_forall fun _ ↦ le_rfl) h

section Distortion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **Definition 7.1.4** (p. 249): the distortion of a map `f` (`mapEDistortion f`) is the supremum
of `|d(f x₁, f x₂) - d(x₁, x₂)|`. -/
theorem definition_7_1_4 (f : X → Y) : mapEDistortion f =
    ⨆ (x₁ : X) (x₂ : X), ENNReal.ofReal |dist (f x₁) (f x₂) - dist x₁ x₂| := by
  simp only [mapEDistortion_def, edist_dist, Real.dist_eq, abs_sub_comm]

end Distortion

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {Y : Type*} [MetricSpace Y]

/-- **Definition 7.1.5** (p. 249): the sequence `X n` converges uniformly to `Y`, that is, there are
homeomorphisms `X n → Y` whose distortions converge to zero, if and only if all `X n` are
homeomorphic to `Y` and the distances `uniformEDist (X n) Y` converge to zero. -/
theorem definition_7_1_5 :
    (∃ f : ∀ n, X n ≃ₜ Y, Tendsto (fun n ↦ mapEDistortion (f n)) atTop (𝓝 0)) ↔
      (∀ n, Nonempty (X n ≃ₜ Y)) ∧ Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨fun n ↦ ⟨h.choose n⟩, (tendsto_uniformEDist_atTop_iff fun n ↦ ⟨h.choose n⟩).2 h⟩,
    fun h ↦ (tendsto_uniformEDist_atTop_iff h.1).1 h.2⟩

/-- **Exercise 7.1.6** (p. 249): uniform convergence of `X n` to `Y` is equivalent to the existence
of metrics `d n` on the set `Y` such that `(Y, d n)` is isometric to `X n` and `d n` converges
uniformly to the metric of `Y`. The metrics `d n` are assumed to induce the topology of `Y`. -/
theorem exercise_7_1_6 :
    (∃ f : ∀ n, X n ≃ₜ Y, Tendsto (fun n ↦ mapEDistortion (f n)) atTop (𝓝 0)) ↔
      ∃ d : ℕ → MetricSpace Y,
        (∀ n, (d n).toUniformSpace.toTopologicalSpace =
          ‹MetricSpace Y›.toUniformSpace.toTopologicalSpace) ∧
        (∀ n, ∃ e : X n ≃ Y, ∀ x x', (d n).dist (e x) (e x') = dist x x') ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ y y', |(d n).dist y y' - dist y y'| ≤ ε :=
  exists_homeomorph_iff_exists_metricSpace

/-- **Exercise 7.1.6** (p. 249), the condition on the topology: there are metrics on `[0, 1]` that
converge uniformly to the usual metric, and none of them gives a space homeomorphic to `[0, 1]`. -/
theorem exercise_7_1_6_topology : ∃ d : ℕ → MetricSpace unitInterval,
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ x y, |(d n).dist x y - dist x y| ≤ ε) ∧
      ∀ n, ¬ Nonempty (@Homeomorph unitInterval unitInterval
        (d n).toUniformSpace.toTopologicalSpace _) :=
  exists_metricSpace_unitInterval

/-- **Exercise 7.1.7** (p. 249): `uniformEDist` is a distance between metric spaces, with values in
`[0, ∞]`, and the convergence for it is the uniform convergence: there are homeomorphisms
`X n → Y` for all large `n` whose distortions converge to zero. -/
theorem exercise_7_1_7 {A B C : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace C] :
    (uniformEDist A A = 0 ∧ uniformEDist A B = uniformEDist B A ∧
      uniformEDist A C ≤ uniformEDist A B + uniformEDist B C) ∧
    (Tendsto (fun n ↦ uniformEDist (X n) Y) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ f : X n ≃ₜ Y, mapEDistortion f ≤ ENNReal.ofReal ε) := by
  refine ⟨⟨uniformEDist_self, uniformEDist_comm A B, uniformEDist_triangle A B C⟩,
    tendsto_uniformEDist_iff.trans (forall₂_congr fun ε hε ↦ ?_)⟩
  simp only [mapEDistortion_le_ofReal_iff (le_of_lt hε)]

end MetricGeometry
