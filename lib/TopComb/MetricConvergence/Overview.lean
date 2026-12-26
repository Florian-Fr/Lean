module

public import TopComb.MetricConvergence.Cardinality
public import TopComb.MetricConvergence.FinslerComparison
public import TopComb.MetricConvergence.HausdorffLimits
public import TopComb.MetricConvergence.ScaledGeometry
public import TopComb.MetricConvergence.ThinTorus
public import TopComb.MetricConvergence.UniformMetrics

/-!
# Convergence of metric spaces

This folder describes three notions of convergence of metric spaces: Gromov–Hausdorff convergence,
uniform convergence and Lipschitz convergence. The Gromov–Hausdorff distance is
`Metric.correspondenceEGHDist X Y`, half the infimum of the distortions of the correspondences, with
values in `[0, ∞]`. It is defined for all metric spaces, and for nonempty compact spaces it is
Mathlib's `GromovHausdorff.ghDist`. A family `X i` converges to `Y` along a filter if
`correspondenceEGHDist (X i) Y` tends to zero.

* `ApproxIsometry`: `ε`-isometries `IsApproxIsometry ε f`, and convergence in terms of them.
* `ScaledSpace`, `ScaledGeometry`: the space `ScaledSpace c X` with the metric `|c| d`.
* `GromovHausdorffDistance`: embeddings, metrics on the disjoint union, correspondences given by
  maps, diameters, and spaces at distance zero.
* `UniformDistance`, `LipschitzDistance`: the distances given by homeomorphisms that change the
  distances of points by a small amount, or by a factor close to one. Lipschitz convergence implies
  uniform convergence, and this implies Gromov–Hausdorff convergence.
* `UniformMetrics`: uniform convergence of metrics on one set.
* `FinslerComparison`: Lipschitz convergence of Finsler metrics and of families of surfaces.
* `HausdorffLimits`: limits of closed subsets for the Hausdorff distance.
* `Convergence`: relation to the Gromov–Hausdorff space of Mathlib, uniqueness of limits, subsets,
  semi-metrics, convergence to a point.
* `FiniteSpaces`, `Nets`: convergence to finite spaces, and convergence of compact spaces in terms
  of finite nets.
* `Precompactness`: Gromov's precompactness theorem.
* `ThinTorus`: flat tori of area one without a converging subsequence.
* `Cardinality`: there are continuum many compact metric spaces up to isometry.

As an example, this file shows that a bounded space scaled by a factor that converges to zero
converges to a point, and that the segments `[0, r]` depend continuously on `r`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal

namespace TopComb.MetricConvergence

/-- **Shrinking spaces**: if `X` is bounded and nonempty, then the spaces `cX` converge to a point
for `c → 0`. -/
theorem tendsto_scaledSpace_nhds_zero (X : Type*) [PseudoMetricSpace X] [BoundedSpace X]
    [Nonempty X] :
    Tendsto (fun c : ℝ ↦ correspondenceEGHDist (ScaledSpace c X) PUnit) (𝓝 0) (𝓝 0) := by
  refine tendsto_correspondenceEGHDist_iff.2 fun ε hε ↦ ?_
  have h : Tendsto (fun c : ℝ ↦ |c| * diam (univ : Set X)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun c : ℝ ↦ |c| * diam (univ : Set X) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h.eventually_le_const hε] with c hc
  have hs : Function.Surjective fun _ : ScaledSpace c X ↦ PUnit.unit := fun y ↦
    ⟨toScaled c (Classical.arbitrary X), Subsingleton.elim _ y⟩
  refine ⟨_, hs.isApproxIsometry hε.le fun x x' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (toScaled c).surjective x
  obtain ⟨x', rfl⟩ := (toScaled c).surjective x'
  rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_toScaled]
  refine le_trans ?_ hc
  gcongr
  exact dist_le_diam_of_mem (Bornology.IsBounded.all univ) (mem_univ _) (mem_univ _)

/-- **Segments**: the Gromov–Hausdorff distance of `[0, r]` and `[0, s]` is `|r - s| / 2`. -/
theorem correspondenceEGHDist_Icc {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    correspondenceEGHDist (Icc 0 r) (Icc 0 s) = ENNReal.ofReal (|r - s| / 2) := by
  have : Nonempty (Icc 0 r) := ⟨⟨0, left_mem_Icc.2 hr⟩⟩
  have : Nonempty (Icc 0 s) := ⟨⟨0, left_mem_Icc.2 hs⟩⟩
  have hd {t : ℝ} (ht : 0 ≤ t) : diam (univ : Set (Icc 0 t)) = t := by
    have h := (isometry_subtype_coe (s := Icc 0 t)).diam_range
    rw [Subtype.range_coe, Real.diam_Icc ht, sub_zero] at h
    exact h.symm
  -- the points `t r` and `t s` correspond to each other
  have hmul {a : ℝ} (ha : 0 ≤ a) (t : unitInterval) : (t : ℝ) * a ∈ Icc 0 a :=
    ⟨mul_nonneg t.2.1 ha, mul_le_of_le_one_left ha t.2.2⟩
  have hsurj {a : ℝ} (ha : 0 ≤ a) :
      Function.Surjective fun t : unitInterval ↦ (⟨t * a, hmul ha t⟩ : Icc 0 a) := fun x ↦ by
    rcases ha.eq_or_lt with rfl | ha'
    · exact ⟨0, Subtype.ext (by simpa using le_antisymm x.2.1 x.2.2)⟩
    · exact ⟨⟨x / a, div_nonneg x.2.1 ha, (div_le_one ha').2 x.2.2⟩,
        Subtype.ext (div_mul_cancel₀ _ ha'.ne')⟩
  refine le_antisymm ?_ ?_
  · refine (isCorrespondence_range_prodMk (hsurj hr) (hsurj hs)).correspondenceEGHDist_le
      (by positivity) ?_
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩
    simp only [Subtype.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hr,
      abs_of_nonneg hs, ← mul_sub]
    rw [abs_abs, mul_div_cancel₀ _ two_ne_zero]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [t.2.1, t'.2.2]
    · linarith [t.2.2, t'.2.1]
  · have h := abs_diam_sub_diam_le (X := Icc 0 r) (Y := Icc 0 s)
    rw [hd hr, hd hs] at h
    refine ENNReal.ofReal_le_of_le_toReal ?_
    linarith

end TopComb.MetricConvergence
