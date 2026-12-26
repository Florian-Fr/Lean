module

public import TopComb.MetricVolume.HausdorffVolume
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Nets in compact Riemannian manifolds

A compact Riemannian manifold `M` of dimension `n` contains for each sufficiently small `ε > 0` an
`ε`-net with at most `C(n) ε⁻ⁿ Vol(M)` points, where the constant `C(n)` depends only on the
dimension. Indeed, in suitable charts the metric is almost Euclidean, so by compactness the balls of
radius `r` have volume at least `½ ωₙ (r / 2)ⁿ` for all small `r`, where `ωₙ` is the volume of the
unit ball. A maximal set of points with pairwise distances larger than `ε` is an `ε`-net, and the
balls of radius `ε / 2` about these points are disjoint. How small `ε` has to be depends on `M`.

## Main results

* `exists_forall_volume_ball_ge`: a lower bound for the volumes of all small balls.
* `exists_forall_exists_finset_net`: nets with at most `netConstant n * ε⁻ⁿ * Vol(M)` points.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.4.16.
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory Set Filter Module TauCeti Metric
  TopComb.MetricVolume
open scoped ENNReal NNReal Manifold Topology

namespace TopComb.LengthSpaceLimits

/-- The constant `2 · 4ⁿ / ωₙ`, where `ωₙ` is the volume of the unit ball of `ℝⁿ`. -/
noncomputable def netConstant (n : ℕ) : ℝ :=
  2 * 4 ^ n / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem netConstant_pos (n : ℕ) : 0 < netConstant n := by
  have : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  unfold netConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]

variable {M} in
omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- On a manifold without boundary the adapted chart maps open subsets of its source to open
sets. -/
theorem isOpen_adaptedChart_image (p : M) {W : Set M} (hW : IsOpen W)
    (hWs : W ⊆ (chartAt H p).source) : IsOpen (adaptedChart I p '' W) := by
  have h1 : adaptedChart I p '' W = adaptedEquiv I p '' (I '' (chartAt H p '' W)) := by
    simp only [image_image]; rfl
  rw [h1]
  exact (adaptedEquiv I p).toHomeomorph.isOpenMap _
    (I.toHomeomorph.isOpenMap _ ((chartAt H p).isOpen_image_of_subset_source hW hWs))

variable {M} in
/-- Near a point the volume of small balls is at least half the volume of Euclidean balls of half
the radius. -/
theorem exists_mem_nhds_volume_ball_ge [LindelofSpace M] (p : M) :
    ∃ V ∈ 𝓝 p, ∃ r₀ > 0, ∀ x ∈ V, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (r / 2)) ≤
        2 * riemannianVolume I M (eball x (ENNReal.ofReal r)) := by
  obtain ⟨U₂, hU₂, h₂⟩ := exists_riemannianEDist_le_edist_adaptedChart (I := I) p
    (c := 2) one_lt_two
  obtain ⟨U₃, hU₃, hU₃s, h₃⟩ := exists_volume_adaptedChart_image_le (I := I) p (c := 2) one_lt_two
  set φ := adaptedChart I p
  set W : Set M := interior (U₂ ∩ U₃)
  have hWsub : W ⊆ U₂ ∩ U₃ := interior_subset
  have hWs : W ⊆ (chartAt H p).source := fun y hy ↦ hU₃s (hWsub hy).2
  have hpW : p ∈ W := mem_interior_iff_mem_nhds.2 (inter_mem hU₂ hU₃)
  have hφW : IsOpen (φ '' W) := isOpen_adaptedChart_image I p isOpen_interior hWs
  have hφc : ContinuousOn φ W := (continuousOn_adaptedChart p).mono hWs
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.1 hφW (φ p) (mem_image_of_mem _ hpW)
  refine ⟨W ∩ φ ⁻¹' ball (φ p) (s / 2), (hφc.isOpen_inter_preimage isOpen_interior
    isOpen_ball).mem_nhds ⟨hpW, mem_ball_self (half_pos hs)⟩, s, hs, fun x hx r hr hrs ↦ ?_⟩
  set S : Set M := W ∩ φ ⁻¹' ball (φ x) (r / 2)
  have hS : IsOpen S := hφc.isOpen_inter_preimage isOpen_interior isOpen_ball
  have himage : φ '' S = ball (φ x) (r / 2) := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy ↦ hy.2) fun z hz ↦ ?_
    obtain ⟨y, hy, rfl⟩ := hsW (ball_subset_ball' (by linarith [mem_ball.1 hx.2]) hz)
    exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hsub : S ⊆ eball x (ENNReal.ofReal r) := fun y hy ↦ by
    rw [mem_eball, IsRiemannianManifold.out (I := I) y x]
    refine (h₂ y (hWsub hy.1).1 x (hWsub hx.1).1).trans_lt ?_
    have h4 : edist (φ y) (φ x) < ENNReal.ofReal (r / 2) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).2 (mem_ball.1 hy.2)
    calc ((2 : ℝ≥0) : ℝ≥0∞) * edist (φ y) (φ x) < (2 : ℝ≥0) * ENNReal.ofReal (r / 2) :=
          ENNReal.mul_lt_mul_right (by simp) (by simp) h4
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
          congr 1
          push_cast
          ring
  have h5 := (h₃ S (fun y hy ↦ (hWsub hy.1).2) hS.measurableSet).1
  rw [himage, Measure.addHaar_ball_center] at h5
  exact h5.trans (mul_le_mul_right (measure_mono hsub) _)

/-- **Volumes of small balls** in a compact Riemannian manifold of dimension `n` without boundary:
there is a number `r₀ > 0` such that all balls of radius `r ≤ r₀` have volume at least half the
volume of a Euclidean ball of radius `r / 2`. -/
theorem exists_forall_volume_ball_ge [CompactSpace M] :
    ∃ r₀ > 0, ∀ (x : M) (r : ℝ), 0 < r → r ≤ r₀ →
      volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (r / 2)) ≤
        2 * riemannianVolume I M (eball x (ENNReal.ofReal r)) := by
  choose V hV r₀ hr₀ h using exists_mem_nhds_volume_ball_ge (M := M) I
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ ↦ hV x
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ p ∈ t, δ ≤ r₀ p := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t.inf' hne r₀, (Finset.lt_inf'_iff _).2 fun p _ ↦ hr₀ p, fun p hp ↦
        Finset.inf'_le _ hp⟩
  refine ⟨δ, hδ, fun x r hr hrδ ↦ ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact h p x hx r hr (hrδ.trans (hδt p hp))

/-- **Nets in compact Riemannian manifolds** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 7.4.16). Let `M` be a compact Riemannian manifold of dimension `n` without
boundary. For all sufficiently small `ε > 0` there is an `ε`-net in `M` with at most
`netConstant n * ε⁻ⁿ * Vol(M)` points. -/
theorem exists_forall_exists_finset_net [CompactSpace M] :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ s : Finset M,
      (∀ x, ∃ y ∈ s, edist x y ≤ ENNReal.ofReal ε) ∧
      (s.card : ℝ≥0∞) ≤ ENNReal.ofReal (netConstant (finrank ℝ E) * (ε ^ finrank ℝ E)⁻¹) *
        riemannianVolume I M univ := by
  set n := finrank ℝ E
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_volume_ball_ge I M
  refine ⟨2 * r₀, by positivity, fun ε hε hεr ↦ ?_⟩
  -- A maximal separated set is a finite net.
  have hfin : packingNumber ε.toNNReal (univ : Set M) ≠ ⊤ := by
    have h1 := packingNumber_two_mul_le_externalCoveringNumber (ε.toNNReal / 2) (univ : Set M)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    obtain ⟨N, -, hN, hNc⟩ := exists_finite_isCover_of_totallyBounded (ε := ε.toNNReal / 2)
      (div_pos (Real.toNNReal_pos.2 hε) two_pos).ne' (isCompact_univ (X := M)).totallyBounded
    exact ne_top_of_le_ne_top (encard_ne_top_iff.2 hN)
      (h1.trans hNc.externalCoveringNumber_le_encard)
  set A := maximalSeparatedSet ε.toNNReal (univ : Set M)
  have hA : A.Finite := by
    rw [← encard_ne_top_iff, encard_maximalSeparatedSet hfin]
    exact hfin
  have hsep : IsSeparated (ε.toNNReal : ℝ≥0∞) A := isSeparated_maximalSeparatedSet
  refine ⟨hA.toFinset, fun x ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hfin (mem_univ x)
    exact ⟨y, hA.mem_toFinset.2 hy, hxy⟩
  -- The balls of half the radius are disjoint.
  have hdisj : (hA.toFinset : Set M).PairwiseDisjoint fun x ↦ eball x (ENNReal.ofReal (ε / 2)) := by
    intro x hx y hy hxy
    rw [Finite.coe_toFinset] at hx hy
    refine Metric.eball_disjoint ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (hsep hx hy hxy).le
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hω
  have hω0 : ω ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ε / 2 / 2)) =
      ENNReal.ofReal ((ε / 4) ^ n) * ω := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin,
      show ε / 2 / 2 = ε / 4 by ring]
  have hsum : (hA.toFinset.card : ℝ≥0∞) * (ENNReal.ofReal ((ε / 4) ^ n) * ω) ≤
      2 * riemannianVolume I M univ := by
    calc (hA.toFinset.card : ℝ≥0∞) * (ENNReal.ofReal ((ε / 4) ^ n) * ω)
        = ∑ _x ∈ hA.toFinset, ENNReal.ofReal ((ε / 4) ^ n) * ω := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ hA.toFinset, 2 * riemannianVolume I M (eball x (ENNReal.ofReal (ε / 2))) :=
          Finset.sum_le_sum fun x _ ↦ hball ▸ h x (ε / 2) (by positivity) (by linarith)
      _ = 2 * riemannianVolume I M (⋃ x ∈ hA.toFinset, eball x (ENNReal.ofReal (ε / 2))) := by
          rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun x _ ↦ isOpen_eball.measurableSet]
      _ ≤ 2 * riemannianVolume I M univ := by gcongr; exact subset_univ _
  have hconst : ENNReal.ofReal (netConstant n * (ε ^ n)⁻¹) * (ENNReal.ofReal ((ε / 4) ^ n) * ω) =
      2 := by
    have hω' : ω = ENNReal.ofReal ω.toReal := (ENNReal.ofReal_toReal hωt).symm
    have hω1 : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
    rw [hω', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
      (mul_nonneg (netConstant_pos n).le (by positivity))]
    rw [show netConstant n = 2 * 4 ^ n / ω.toReal from rfl, div_pow]
    field_simp
    simp
  have hne : ENNReal.ofReal ((ε / 4) ^ n) * ω ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hω0
  refine (ENNReal.mul_le_mul_iff_left hne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt)).1 ?_
  rw [mul_right_comm, hconst]
  exact hsum

end TopComb.LengthSpaceLimits
