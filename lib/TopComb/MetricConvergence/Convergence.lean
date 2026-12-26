module

public import TopComb.MetricConvergence.GromovHausdorffDistance

/-!
# Gromov–Hausdorff convergence

A family `X i` of metric spaces converges to `Y` along a filter if the distances
`correspondenceEGHDist (X i) Y` converge to zero. This file relates this notion to the convergence
in Mathlib's space `GHSpace` of isometry classes of nonempty compact metric spaces and gives the
first examples and properties.

## Main results

* `tendsto_toGHSpace_iff`: for compact spaces this is the convergence in `GHSpace`.
* `nonempty_isometryEquiv_of_tendsto`: the limit is unique up to isometry among complete spaces, if
  there is a compact one.
* `tendsto_correspondenceEGHDist_of_hausdorffEDist`: Hausdorff convergence of subsets implies
  Gromov–Hausdorff convergence.
* `tendsto_correspondenceEGHDist_of_surjective`,
  `tendsto_correspondenceEGHDist_separationQuotient`: uniform convergence to a semi-metric.
* `tendsto_correspondenceEGHDist_unique_iff`: spaces converge to a point if and only if their
  diameters converge to zero.
-/

@[expose] public section

open Filter Metric Set Topology GromovHausdorff
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

section Compact

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] {Y : Type*} [MetricSpace Y] [CompactSpace Y]
  [Nonempty Y]

theorem edist_toGHSpace {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    edist (toGHSpace X) (toGHSpace Y) = correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_eq_ofReal_ghDist, edist_dist]
  rfl

/-- For nonempty compact spaces, convergence of the distances to zero is convergence in the
Gromov–Hausdorff space. -/
theorem tendsto_toGHSpace_iff :
    Tendsto (fun i ↦ toGHSpace (X i)) l (𝓝 (toGHSpace Y)) ↔
      Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  simp only [edist_toGHSpace]

end Compact

section Limits

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Two limits of the same family have distance zero. -/
theorem correspondenceEGHDist_eq_zero_of_tendsto [l.NeBot] {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (hY : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hZ : Tendsto (fun i ↦ correspondenceEGHDist (X i) Z) l (𝓝 0)) :
    correspondenceEGHDist Y Z = 0 := by
  have h := hY.add hZ
  rw [add_zero] at h
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto h (.of_forall fun i ↦ ?_))
  rw [correspondenceEGHDist_comm (X i) Y]
  exact correspondenceEGHDist_triangle Y (X i) Z

/-- **Uniqueness of the limit**: a compact and a complete limit of the same family are isometric. -/
theorem nonempty_isometryEquiv_of_tendsto [l.NeBot] {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    [CompactSpace Y] [CompleteSpace Z]
    (hY : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    (hZ : Tendsto (fun i ↦ correspondenceEGHDist (X i) Z) l (𝓝 0)) : Nonempty (Y ≃ᵢ Z) :=
  nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero
    (correspondenceEGHDist_eq_zero_of_tendsto hY hZ)

/-- If `X i` converges to `Y` and the distance of `X i` and `X' i` converges to zero, then `X' i`
converges to `Y`. -/
theorem tendsto_correspondenceEGHDist_of_tendsto {X' : ι → Type*} [∀ i, PseudoMetricSpace (X' i)]
    {Y : Type*} [PseudoMetricSpace Y] (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0))
    (h' : Tendsto (fun i ↦ correspondenceEGHDist (X' i) (X i)) l (𝓝 0)) :
    Tendsto (fun i ↦ correspondenceEGHDist (X' i) Y) l (𝓝 0) := by
  have h1 := h'.add h
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun i ↦ correspondenceEGHDist_triangle (X' i) (X i) Y

/-- **Hausdorff convergence implies Gromov–Hausdorff convergence** for subsets of a metric space
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Example 7.4.1). -/
theorem tendsto_correspondenceEGHDist_of_hausdorffEDist {E : Type*} [PseudoMetricSpace E]
    {A : ι → Set E} {B : Set E} (h : Tendsto (fun i ↦ hausdorffEDist (A i) B) l (𝓝 0)) :
    Tendsto (fun i ↦ correspondenceEGHDist (A i) B) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ correspondenceEGHDist_le_hausdorffEDist (A i) B

/-- Surjective maps `X i → Y` whose distortions converge to zero imply convergence. -/
theorem tendsto_correspondenceEGHDist_of_surjective {Y : Type*} [PseudoMetricSpace Y]
    {f : ∀ i, X i → Y} (hf : ∀ᶠ i in l, Function.Surjective (f i))
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ x x', |dist (f i x) (f i x') - dist x x'| ≤ ε) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) :=
  tendsto_correspondenceEGHDist_iff.2 fun ε hε ↦ by
    filter_upwards [hf, h ε hε] with i h1 h2 using ⟨f i, h1.isApproxIsometry hε.le h2⟩

/-- A pseudometric space has distance zero from the metric space obtained by identifying the points
at distance zero. -/
theorem correspondenceEGHDist_separationQuotient (Y : Type*) [PseudoMetricSpace Y] :
    correspondenceEGHDist Y (SeparationQuotient Y) = 0 := by
  have h : Isometry (SeparationQuotient.mk : Y → SeparationQuotient Y) := fun _ _ ↦ rfl
  exact nonpos_iff_eq_zero.1 ((h.isApproxIsometry
    SeparationQuotient.surjective_mk).correspondenceEGHDist_le.trans (by simp))

/-- **Uniform convergence to a semi-metric.** If surjective maps `X i → S` to a pseudometric space
have distortions that converge to zero, then `X i` converges to the metric space obtained from `S`
by identifying the points at distance zero. For bijective maps this is the uniform convergence of
metrics on the set `S` to a semi-metric (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Example 7.4.4). -/
theorem tendsto_correspondenceEGHDist_separationQuotient {S : Type*} [PseudoMetricSpace S]
    {f : ∀ i, X i → S} (hf : ∀ᶠ i in l, Function.Surjective (f i))
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ x x', |dist (f i x) (f i x') - dist x x'| ≤ ε) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) (SeparationQuotient S)) l (𝓝 0) := by
  have h1 := tendsto_correspondenceEGHDist_of_surjective hf h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun i ↦ (correspondenceEGHDist_triangle (X i) S _).trans ?_
  rw [correspondenceEGHDist_separationQuotient, add_zero]

/-- The distance of a nonempty space from a one-point space is half the diameter, with values in
`[0, ∞]` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.3.15). -/
theorem correspondenceEGHDist_unique {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Unique Y] : correspondenceEGHDist X Y = ediam (univ : Set X) / 2 := by
  refine le_antisymm ?_ (ENNReal.div_le_of_le_mul' ?_)
  · rw [correspondenceEGHDist_def]
    gcongr
    refine (iInf₂_le univ ⟨fun _ ↦ ⟨default, trivial⟩,
      fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩).trans (edistortion_le_iff.2 fun p _ q _ ↦ ?_)
    rw [Subsingleton.elim p.2 q.2, dist_self, edist_dist, Real.dist_0_eq_abs, abs_dist,
      ← edist_dist]
    exact edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  · have h := ediam_le_ediam_add_correspondenceEGHDist (X := X) (Y := Y)
    rwa [ediam_subsingleton (subsingleton_univ (α := Y)), zero_add] at h

/-- Nonempty spaces converge to a point if and only if their diameters converge to zero (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.4.6). -/
theorem tendsto_correspondenceEGHDist_unique_iff [∀ i, Nonempty (X i)] {Y : Type*}
    [PseudoMetricSpace Y] [Unique Y] :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) ↔
      Tendsto (fun i ↦ ediam (univ : Set (X i))) l (𝓝 0) := by
  simp only [correspondenceEGHDist_unique]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ENNReal.Tendsto.const_mul h (.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] using this
  · simpa using ENNReal.Tendsto.div_const h (.inr two_ne_zero)

end Limits

end TopComb.MetricConvergence
