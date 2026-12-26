module

public import TopComb.MetricVolume.LocalCharts
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# The Riemannian volume is the Hausdorff measure

The `n`-dimensional volume of a metric space is the Euclidean Hausdorff measure `μHE[n]` of Mathlib,
which is the `n`-dimensional Hausdorff measure with the factor that gives the unit cube of `ℝⁿ`
measure one. For a Riemannian manifold with a continuous metric, possibly with boundary or corners,
there is also the Riemannian volume `TauCeti.riemannianVolume`, with density `√det g` in a chart.

* `riemannianVolume_eq_euclideanHausdorffMeasure`: the two measures are equal. The proof compares
  both of them with Lebesgue measure in the adapted charts of `TopComb.MetricVolume.LocalCharts`,
  which distort distances and volumes by factors close to one.
* `measure_le_mul_of_locally_le`, `measure_le_of_locally_le_pow`: comparison of two measures on a
  Lindelöf space from a comparison near every point.
* `euclideanHausdorffMeasure_le_of_edist_le`: maps that do not decrease distances by more than a
  factor.

The equality is Exercise 5.1.17 (2) and, with the Hausdorff measure as definition of the volume,
Theorem 5.5.5 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti
open scoped ENNReal NNReal Manifold Topology

namespace TopComb.MetricVolume

section Comparison

variable {X : Type*} [TopologicalSpace X] [LindelofSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ ν : Measure X}

/-- Given a neighbourhood of every point of a Lindelöf space, there is a partition of the space into
countably many Borel sets each of which is contained in one of the neighbourhoods. -/
theorem exists_partition_of_mem_nhds {U : X → Set X}
    (hU : ∀ p, U p ∈ 𝓝 p) :
    ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      ⋃ n, A n = univ ∧ ∀ n, A n = ∅ ∨ ∃ p, A n ⊆ U p := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ ↦ ∅, fun _ ↦ .empty, fun _ _ _ ↦ disjoint_bot_left,
      Subsingleton.elim _ _, fun _ ↦ .inl rfl⟩
  obtain ⟨t, ht, htU⟩ := countable_cover_nhds_interior hU
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp [empty_ne_univ] at htU
    · exact h
  obtain ⟨f, rfl⟩ := ht.exists_eq_range htne
  refine ⟨disjointed fun n ↦ interior (U (f n)),
    fun n ↦ MeasurableSet.disjointed (fun _ ↦ isOpen_interior.measurableSet) n,
    disjoint_disjointed _, ?_, fun n ↦ .inr ⟨f n, ?_⟩⟩
  · rw [iUnion_disjointed]
    simpa using htU
  · exact (disjointed_subset _ n).trans interior_subset

/-- If `a ≤ c ^ k b` for every `c > 1`, then `a ≤ b`. -/
theorem le_of_forall_le_pow_mul {k : ℕ} {a b : ℝ≥0∞}
    (h : ∀ c : ℝ≥0, 1 < c → a ≤ (c : ℝ≥0∞) ^ k * b) : a ≤ b := by
  have hlim : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞) ^ k * b) (𝓝[>] 1) (𝓝 (1 * b)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have h1 : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞) ^ k) (𝓝 1) (𝓝 1) := by
      have h2 : Continuous fun c : ℝ≥0 ↦ ((c ^ k : ℝ≥0) : ℝ≥0∞) := by fun_prop
      simpa using h2.tendsto 1
    exact h1.mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c hc using h c hc

/-- If every point of a Lindelöf space has a neighbourhood on whose measurable subsets `μ ≤ C ν`,
then `μ ≤ C ν` on all measurable sets. -/
theorem measure_le_mul_of_locally_le {C : ℝ≥0∞}
    (h : ∀ p : X, ∃ U ∈ 𝓝 p, ∀ s ⊆ U, MeasurableSet s → μ s ≤ C * ν s) {s : Set X}
    (hs : MeasurableSet s) : μ s ≤ C * ν s := by
  choose U hU hle using h
  obtain ⟨A, hAm, hAd, hAU, hA⟩ := exists_partition_of_mem_nhds hU
  have hsA : ∀ κ : Measure X, κ s = ∑' n, κ (s ∩ A n) := fun κ ↦ by
    rw [← measure_iUnion (fun i j hij ↦ (hAd hij).mono inter_subset_right inter_subset_right)
      fun n ↦ hs.inter (hAm n), ← inter_iUnion, hAU, inter_univ]
  rw [hsA μ, hsA ν, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rcases hA n with hn | ⟨p, hp⟩
  · simp [hn]
  · exact hle p _ (inter_subset_right.trans hp) (hs.inter (hAm n))

/-- If near every point `μ ≤ c ^ k ν` for every `c > 1`, then `μ ≤ ν`. -/
theorem measure_le_of_locally_le_pow (k : ℕ)
    (h : ∀ c : ℝ≥0, 1 < c → ∀ p : X, ∃ U ∈ 𝓝 p, ∀ s ⊆ U, MeasurableSet s →
      μ s ≤ (c : ℝ≥0∞) ^ k * ν s) : μ ≤ ν :=
  Measure.le_iff.2 fun _ hs ↦
    le_of_forall_le_pow_mul fun c hc ↦ measure_le_mul_of_locally_le (h c hc) hs

end Comparison

section Lipschitz

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- If `f` increases distances at most `K` times as much as `g` on `s`, then the `d`-dimensional
volume of `f '' s` is at most `K ^ d` times that of `g '' s`. -/
theorem euclideanHausdorffMeasure_image_le_image {Z : Type*} {K : ℝ≥0} {f : Z → X} {g : Z → Y}
    {s : Set Z} (hf : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ K * edist (g x) (g y)) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] (g '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have : Nonempty Z := ⟨x₀⟩
  have hmem : ∀ x ∈ s, Function.invFunOn g s (g x) ∈ s ∧ g (Function.invFunOn g s (g x)) = g x :=
    fun x hx ↦ ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  have hφ : ∀ x ∈ s, f (Function.invFunOn g s (g x)) = f x := fun x hx ↦ by
    have := hf _ (hmem x hx).1 x hx
    rwa [(hmem x hx).2, edist_self, mul_zero, nonpos_iff_eq_zero, edist_eq_zero] at this
  have hL : LipschitzOnWith K (f ∘ Function.invFunOn g s) (g '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, hφ x hx, hφ y hy]
    exact hf x hx y hy
  have h := hL.euclideanHausdorffMeasure_image_le d
  rw [image_image] at h
  simp only [Function.comp_apply] at h
  rwa [image_congr hφ] at h

/-- If `f` decreases the distances of points of `s` at most by the factor `K`, then the
`d`-dimensional volume of `s` is at most `K ^ d` times that of its image. -/
theorem euclideanHausdorffMeasure_le_of_edist_le {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ K * edist (f x) (f y)) (d : ℕ) :
    μHE[d] s ≤ (K : ℝ≥0∞) ^ d * μHE[d] (f '' s) := by
  simpa using euclideanHausdorffMeasure_image_le_image (f := id) hf d

end Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **The Riemannian volume is the Hausdorff measure.** On a Riemannian manifold of dimension `n`
with a continuous metric, the measure with density `√det g` is the `n`-dimensional Hausdorff measure
of the Riemannian distance, normalized by the unit cube of `ℝⁿ`. (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 5.1.17 and Theorem 5.5.5.) -/
theorem riemannianVolume_eq_euclideanHausdorffMeasure :
    riemannianVolume I M = μHE[finrank ℝ E] := by
  set n := finrank ℝ E
  have key : ∀ c : ℝ≥0, 1 < c → ∀ p : M, ∃ U ∈ 𝓝 p, ∀ s ⊆ U, MeasurableSet s →
      riemannianVolume I M s ≤ (c : ℝ≥0∞) ^ (n + 1) * μHE[n] s ∧
      μHE[n] s ≤ (c : ℝ≥0∞) ^ (n + 1) * riemannianVolume I M s := by
    intro c hc p
    obtain ⟨U₁, hU₁, h₁⟩ := exists_edist_adaptedChart_le (I := I) p hc
    obtain ⟨U₂, hU₂, h₂⟩ := exists_riemannianEDist_le_edist_adaptedChart (I := I) p hc
    obtain ⟨U₃, hU₃, -, h₃⟩ := exists_volume_adaptedChart_image_le (I := I) p hc
    refine ⟨_, inter_mem hU₁ (inter_mem hU₂ hU₃), fun s hs hsm ↦ ?_⟩
    obtain ⟨h₄, h₅⟩ := h₃ s (fun x hx ↦ (hs hx).2.2) hsm
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h₄ h₅
    have h₆ : LipschitzOnWith c (adaptedChart I p) s := fun x hx y hy ↦ by
      rw [IsRiemannianManifold.out (I := I) x y]
      exact h₁ x (hs hx).1 y (hs hy).1
    have h₇ : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ c * edist (adaptedChart I p x) (adaptedChart I p y) :=
      fun x hx y hy ↦ by
        rw [IsRiemannianManifold.out (I := I) x y]
        exact h₂ x (hs hx).2.1 y (hs hy).2.1
    constructor
    · calc riemannianVolume I M s ≤ c * μHE[n] (adaptedChart I p '' s) := h₅
        _ ≤ c * (c ^ n * μHE[n] s) := by gcongr; exact h₆.euclideanHausdorffMeasure_image_le n
        _ = c ^ (n + 1) * μHE[n] s := by rw [← mul_assoc, pow_succ']
    · calc μHE[n] s ≤ c ^ n * μHE[n] (adaptedChart I p '' s) :=
            euclideanHausdorffMeasure_le_of_edist_le h₇ n
        _ ≤ c ^ n * (c * riemannianVolume I M s) := by gcongr
        _ = c ^ (n + 1) * riemannianVolume I M s := by rw [← mul_assoc, pow_succ]
  refine le_antisymm (measure_le_of_locally_le_pow (n + 1) fun c hc p ↦ ?_)
    (measure_le_of_locally_le_pow (n + 1) fun c hc p ↦ ?_)
  · obtain ⟨U, hU, h⟩ := key c hc p
    exact ⟨U, hU, fun s hs hsm ↦ (h s hs hsm).1⟩
  · obtain ⟨U, hU, h⟩ := key c hc p
    exact ⟨U, hU, fun s hs hsm ↦ (h s hs hsm).2⟩

end TopComb.MetricVolume
