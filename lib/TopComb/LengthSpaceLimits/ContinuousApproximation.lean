module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TopComb.Homotopy.EuclideanRetract
public import TopComb.MetricConvergence.ApproxIsometry
import Mathlib.Analysis.Convex.PartitionOfUnity
import TopComb.Homotopy.EuclideanRetractExtension
import TopComb.Homotopy.ManifoldCWType

/-!
# Continuous approximations

If metric spaces `X i` converge to a compact metric space `X`, then there are `ε`-isometries
`X i → X` for all `ε > 0` and all large `i`, but in general not continuous ones. They can be chosen
to be continuous if `X` is a neighbourhood retract of a normed space, for example if `X` is a
Euclidean neighbourhood retract, such as a compact manifold with or without boundary, or if `X` is a
compact convex set. No condition on the spaces `X i` is needed: an `ε`-isometry followed by the
embedding of `X` in the normed space is almost locally constant, and a partition of unity replaces
it by a continuous map to a small neighbourhood of `X`.

## Main results

* `eventually_exists_continuous_isApproxIsometry_of_retract`: retracts of open sets.
* `IsEuclideanNeighborhoodRetract.eventually_exists_continuous_isApproxIsometry`,
  `eventually_exists_continuous_isApproxIsometry_of_chartedSpace`,
  `eventually_exists_continuous_isApproxIsometry_of_convex`: special cases.
* `exists_seq_continuous_isApproxIsometry`: for a sequence of spaces, a sequence of continuous
  `ε n`-isometries with `ε n → 0`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.5.8.
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence
open scoped ENNReal Manifold

namespace TopComb.LengthSpaceLimits

variable {X : Type*} [MetricSpace X]

section Family

variable {ι : Type*} {l : Filter ι} {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]

/-- Continuous maps to a normed space near a uniformly continuous image of an approximation. The
values can be chosen in a convex set that contains the image. -/
theorem exists_continuous_dist_lt {Z F : Type*} [PseudoMetricSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : X → F} {ε δ η : ℝ} (hεη : ε < η)
    (he : ∀ x y, dist x y < η → dist (e x) (e y) < δ) {f : Z → X} (hf : IsApproxIsometry ε f)
    {K : Set F} (hK : Convex ℝ K) (heK : ∀ x, e x ∈ K) :
    ∃ g : C(Z, F), ∀ z, dist (g z) (e (f z)) < δ ∧ g z ∈ K := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun z ↦ ball (e (f z)) δ ∩ K) (fun z ↦ (convex_ball _ _).inter hK) fun z ↦ by
    refine ⟨e (f z), ?_⟩
    filter_upwards [ball_mem_nhds z (sub_pos.2 hεη)] with z' hz'
    refine ⟨mem_ball.2 (he _ _ ?_), heK _⟩
    have := hf.dist_le z z'
    rw [mem_ball, dist_comm] at hz'
    linarith
  exact ⟨g, fun z ↦ ⟨mem_ball.1 (hg z).1, (hg z).2⟩⟩

variable [CompactSpace X]

/-- **Continuous approximations of neighbourhood retracts.** Let the compact metric space `X` be a
retract of a neighbourhood `U` of its image under an embedding `e` in a normed space, and let the
spaces `Y i` converge to `X`. Then for each `ε > 0` and all large `i` there are continuous
`ε`-isometries `Y i → X`. -/
theorem eventually_exists_continuous_isApproxIsometry_of_retract {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : X → F} (he : Continuous e) {U : Set F} (hU : IsOpen U) {r : F → X}
    (hr : ContinuousOn r U) (heU : ∀ x, e x ∈ U) (hre : ∀ x, r (e x) = x)
    (h : Tendsto (fun i ↦ correspondenceEGHDist (Y i) X) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ f : Y i → X, Continuous f ∧ IsApproxIsometry ε f := by
  -- Near the image of `X` the retraction moves the points only a little.
  obtain ⟨δ, hδ, hW⟩ : ∃ δ > 0, ∀ x z, dist z (e x) < δ → z ∈ U ∧ dist x (r z) < ε / 4 := by
    let W : Set (X × F) := {p | p.2 ∈ U ∧ dist p.1 (r p.2) < ε / 4}
    have hWo : IsOpen W := by
      have h1 : ContinuousOn (fun p : X × F ↦ dist p.1 (r p.2)) (Prod.snd ⁻¹' U) :=
        continuous_dist.comp_continuousOn (continuous_fst.continuousOn.prodMk
          (hr.comp continuous_snd.continuousOn fun p hp ↦ hp))
      exact h1.isOpen_inter_preimage (hU.preimage continuous_snd) isOpen_Iio
    have hK : IsCompact (range fun x : X ↦ (x, e x)) := isCompact_range (by fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hWo (by
      rintro _ ⟨x, rfl⟩
      exact ⟨heU x, by rw [hre, dist_self]; positivity⟩)
    refine ⟨δ, hδ, fun x z hz ↦ ?_⟩
    have : (x, z) ∈ W := hsub (mem_thickening_iff.2 ⟨(x, e x), mem_range_self x, by
      rw [Prod.dist_eq, dist_self]; exact max_lt hδ hz⟩)
    exact this
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous he) δ hδ
  filter_upwards [tendsto_correspondenceEGHDist_iff.1 h (min (η / 2) (ε / 2)) (by positivity)]
    with i ⟨f, hf⟩
  obtain ⟨g, hg⟩ := exists_continuous_dist_lt
    ((min_le_left _ _).trans_lt (half_lt_self hη)) (fun x y ↦ hη' (a := x) (b := y)) hf
    convex_univ fun _ ↦ mem_univ _
  refine ⟨fun z ↦ r (g z), hr.comp_continuous g.continuous fun z ↦ (hW _ _ (hg z).1).1, ?_⟩
  exact (hf.of_dist_le fun z ↦ (hW _ _ (hg z).1).2.le).mono (by
    linarith [min_le_right (η / 2) (ε / 2)])

/-- **Euclidean neighbourhood retracts**: if the spaces `Y i` converge to a compact Euclidean
neighbourhood retract `X`, then for each `ε > 0` and all large `i` there are continuous
`ε`-isometries `Y i → X`. -/
theorem _root_.TopComb.IsEuclideanNeighborhoodRetract.eventually_exists_continuous_isApproxIsometry
    (hX : IsEuclideanNeighborhoodRetract X)
    (h : Tendsto (fun i ↦ correspondenceEGHDist (Y i) X) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ f : Y i → X, Continuous f ∧ IsApproxIsometry ε f := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hX
  exact eventually_exists_continuous_isApproxIsometry_of_retract he.continuous hU hr
    (fun x ↦ heU (mem_range_self x)) hre h hε

/-- **Compact manifolds**, with or without boundary: if the spaces `Y i` converge to a metric space
`X` that is a compact topological manifold, then for each `ε > 0` and all large `i` there are
continuous `ε`-isometries `Y i → X`. -/
theorem eventually_exists_continuous_isApproxIsometry_of_chartedSpace {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [Nonempty X]
    (h : Tendsto (fun i ↦ correspondenceEGHDist (Y i) X) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ f : Y i → X, Continuous f ∧ IsApproxIsometry ε f :=
  (isEuclideanNeighborhoodRetract_of_chartedSpace I X).eventually_exists_continuous_isApproxIsometry
    h hε

end Family

/-- **Compact convex sets**, for example balls of Euclidean spaces: if the spaces `Y i` converge to
a space that is homeomorphic to a compact convex subset of a normed space, then for each `ε > 0` and
all large `i` there are continuous `ε`-isometries from `Y i`. -/
theorem eventually_exists_continuous_isApproxIsometry_of_convex {ι : Type*} {l : Filter ι}
    {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set F} (hK : Convex ℝ K) (hKc : IsCompact K) (φ : X ≃ₜ K)
    (h : Tendsto (fun i ↦ correspondenceEGHDist (Y i) X) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ f : Y i → X, Continuous f ∧ IsApproxIsometry ε f := by
  have := isCompact_iff_compactSpace.1 hKc
  have : CompactSpace X := φ.symm.compactSpace
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.symm.continuous) (ε / 4) (by positivity)
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) δ hδ
  filter_upwards [tendsto_correspondenceEGHDist_iff.1 h (min (η / 2) (ε / 2)) (by positivity)]
    with i ⟨f, hf⟩
  obtain ⟨g, hg⟩ := exists_continuous_dist_lt (e := fun x ↦ (φ x : F))
    ((min_le_left _ _).trans_lt (half_lt_self hη)) (fun x y ↦ hη' (a := x) (b := y)) hf hK
    fun x ↦ (φ x).2
  refine ⟨fun z ↦ φ.symm ⟨g z, (hg z).2⟩,
    φ.symm.continuous.comp (g.continuous.subtype_mk fun z ↦ (hg z).2), ?_⟩
  refine (hf.of_dist_le (δ := ε / 4) fun z ↦ ?_).mono (by linarith [min_le_right (η / 2) (ε / 2)])
  have := hδ' (a := φ (f z)) (b := ⟨g z, (hg z).2⟩) (by
    rw [dist_comm]
    exact (hg z).1)
  rw [φ.symm_apply_apply] at this
  exact this.le

/-- **Sequences of continuous approximations.** Let `Y n` be nonempty compact metric spaces, and
suppose that for each `ε > 0` and all large `n` there are continuous `ε`-isometries `Y n → X`. Then
there are continuous `ε n`-isometries `Y n → X` for all `n`, where `ε n → 0`. -/
theorem exists_seq_continuous_isApproxIsometry [CompactSpace X] {Y : ℕ → Type*}
    [∀ n, PseudoMetricSpace (Y n)] [∀ n, CompactSpace (Y n)] [∀ n, Nonempty (Y n)]
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ f : Y n → X, Continuous f ∧ IsApproxIsometry ε f) :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, C(Y n, X)), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, IsApproxIsometry (ε n) (f n) := by
  have hX : Nonempty X := let ⟨n, f, _⟩ := (h 1 one_pos).exists; ⟨f (Classical.arbitrary _)⟩
  -- The constant maps are approximations, too.
  have h0 (n : ℕ) : ∃ ε, ∃ f : Y n → X, Continuous f ∧ IsApproxIsometry ε f := by
    refine ⟨diam (univ : Set (Y n)) + diam (univ : Set X), fun _ ↦ Classical.arbitrary X,
      continuous_const, fun x y ↦ ?_, fun y ↦ ⟨Classical.arbitrary _, ?_⟩⟩
    · rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
      exact (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)).trans
        (le_add_of_nonneg_right diam_nonneg)
    · exact (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ y)).trans
        (le_add_of_nonneg_left diam_nonneg)
  let S (n : ℕ) : Set ℝ := {ε | ∃ f : Y n → X, Continuous f ∧ IsApproxIsometry ε f}
  have hS0 (n : ℕ) : ∀ ε ∈ S n, 0 ≤ ε := by
    rintro ε ⟨f, -, hf⟩
    obtain ⟨x, hx⟩ := hf.exists_dist_le (Classical.arbitrary X)
    exact dist_nonneg.trans hx
  have hSb (n : ℕ) : BddBelow (S n) := ⟨0, hS0 n⟩
  have hlt (n : ℕ) : ∃ ε ∈ S n, ε < sInf (S n) + 1 / ((n : ℝ) + 1) :=
    exists_lt_of_csInf_lt (h0 n) (lt_add_of_pos_right _ (by positivity))
  choose ε hε hεlt using hlt
  choose f hfc hf using hε
  refine ⟨ε, fun n ↦ ⟨f n, hfc n⟩, ?_, hf⟩
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have h1 := h (δ / 2) (by positivity)
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (half_pos hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hN n hn.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS0 n _ ⟨f n, hfc n, hf n⟩)]
  linarith [hεlt n, csInf_le (hSb n) h3]

end TopComb.LengthSpaceLimits
