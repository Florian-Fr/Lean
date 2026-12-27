module

public import TopComb.Examples.BallComplexes
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Power diagrams: boundaries of the cells and continuity in the sites and the weights

Let `x i` be finitely many different points of a finite-dimensional Euclidean space `E`, the
*sites*, and `w i` real numbers, the *weights*. The cells `TopComb.powerCell x w i` are closed
convex sets which cover `E`. Let `μ` be a measure with a density.

* `PowerDiagrams.powerCell_comp_equiv`: the cells of the permuted sites and weights;
* `PowerDiagrams.iUnion_powerCell`: the cells cover `E`;
* `PowerDiagrams.measure_powerCell_inter`: different cells overlap in a set of measure zero, and
  `PowerDiagrams.disjoint_interior_powerCell`: their interiors are disjoint;
* `PowerDiagrams.sum_measure_powerCell`: the measures of the cells add up to the measure of `E`;
* `PowerDiagrams.tendsto_measure_symmDiff_powerCell`: **for a finite measure the cells depend
  continuously on the sites and the weights**, for the distance `μ (A ∆ B)`.

## References

* F. Aurenhammer, F. Hoffmann, B. Aronov, *Minkowski-type theorems and least-squares clustering*,
  Algorithmica 20 (1998), 61–76.
* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77, Section 2 (arXiv:1202.5504).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology symmDiff ENNReal RealInnerProductSpace

namespace TopComb.PowerDiagrams

section Metric

variable {ι κ M : Type*} [PseudoMetricSpace M] {x : ι → M} {w w' : ι → ℝ}

theorem mem_powerCell {y : M} {i : ι} :
    y ∈ powerCell x w i ↔ ∀ j, dist y (x i) ^ 2 - w i ≤ dist y (x j) ^ 2 - w j := Iff.rfl

/-- The cells of the permuted sites with the permuted weights are the permuted cells. -/
theorem powerCell_comp_equiv (σ : κ ≃ ι) (i : κ) :
    powerCell (x ∘ σ) (w ∘ σ) i = powerCell x w (σ i) := by
  ext y
  simp only [mem_powerCell, Function.comp_apply]
  exact σ.forall_congr_left.trans (by simp)

/-- **The cells cover the space.** -/
theorem iUnion_powerCell [Finite ι] [Nonempty ι] : ⋃ i, powerCell x w i = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i, hi⟩ := Finite.exists_min fun j => dist y (x j) ^ 2 - w j
  exact mem_iUnion.2 ⟨i, hi⟩

/-- The points with the same squared distance from the `i`-th and the `j`-th weighted site. -/
def bisector (x : ι → M) (w : ι → ℝ) (i j : ι) : Set M :=
  {y | dist y (x i) ^ 2 - w i = dist y (x j) ^ 2 - w j}

theorem powerCell_inter_subset (i j : ι) :
    powerCell x w i ∩ powerCell x w j ⊆ bisector x w i j :=
  fun _ h => le_antisymm (h.1 j) (h.2 i)

theorem measurableSet_powerCell [MeasurableSpace M] [OpensMeasurableSpace M] (i : ι) :
    MeasurableSet (powerCell x w i) :=
  (isClosed_powerCell i).measurableSet

/-- A point of a cell of the weights `w` and of a cell of the weights `w'`. -/
theorem sub_le_sub_of_mem {y : M} {i j : ι} (h : y ∈ powerCell x w i)
    (h' : y ∈ powerCell x w' j) : w' i - w i ≤ w' j - w j := by
  have h₁ := h j
  have h₂ := h' i
  simp only [squaredDist] at h₁ h₂
  linarith

/-- If the increments of the weights agree, then a common point lies on a bisector. -/
theorem mem_bisector_of_mem {y : M} {i j : ι} (h : y ∈ powerCell x w i)
    (h' : y ∈ powerCell x w' j) (he : w' i - w i = w' j - w j) : y ∈ bisector x w i j := by
  have h₁ := h j
  have h₂ := h' i
  simp only [squaredDist] at h₁ h₂
  exact le_antisymm h₁ (by linarith)

/-- Away from the bisectors, membership in a cell does not change for sites and weights close to the
given ones. -/
theorem eventually_mem_powerCell_iff [Finite ι] {y : M} {i : ι}
    (hy : ∀ j, j ≠ i → y ∉ bisector x w i j) :
    ∀ᶠ q : (ι → M) × (ι → ℝ) in 𝓝 (x, w), y ∈ powerCell q.1 q.2 i ↔ y ∈ powerCell x w i := by
  have hc (j : ι) : Continuous fun q : (ι → M) × (ι → ℝ) => dist y (q.1 j) ^ 2 - q.2 j := by
    fun_prop
  by_cases h : y ∈ powerCell x w i
  · have : ∀ᶠ q : (ι → M) × (ι → ℝ) in 𝓝 (x, w), ∀ j,
        dist y (q.1 i) ^ 2 - q.2 i ≤ dist y (q.1 j) ^ 2 - q.2 j := by
      refine eventually_all.2 fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · exact Eventually.of_forall fun _ => le_rfl
      · have hlt : dist y (x i) ^ 2 - w i < dist y (x j) ^ 2 - w j :=
          lt_of_le_of_ne (h j) (hy j hj)
        exact ((hc i).continuousAt.eventually_lt (hc j).continuousAt hlt).mono fun _ h => h.le
    filter_upwards [this] with q hq
    exact iff_of_true hq h
  · obtain ⟨j, hj⟩ := not_forall.1 h
    have hlt : dist y (x j) ^ 2 - w j < dist y (x i) ^ 2 - w i := not_le.1 hj
    filter_upwards [(hc j).continuousAt.eventually_lt (hc i).continuousAt hlt] with q hq
    exact iff_of_false (fun h' => (h' j).not_gt hq) h

end Metric

section Euclidean

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {w : ι → ℝ}

theorem mem_bisector_iff_inner {i j : ι} {y : E} :
    y ∈ bisector x w i j ↔
      ⟪x i - x j, y⟫ = (‖x i‖ ^ 2 - w i - (‖x j‖ ^ 2 - w j)) / 2 := by
  have h (a : E) : dist y a ^ 2 = ‖y‖ ^ 2 - 2 * ⟪a, y⟫ + ‖a‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]
  simp only [bisector, mem_ofPred_eq, h, inner_sub_left]
  constructor <;> intro h <;> linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A hyperplane is a null set of a measure with a density. -/
theorem measure_setOf_inner_eq {μ : Measure E} (hμ : μ ≪ volume) {a : E} (ha : a ≠ 0) (t : ℝ) :
    μ {y | ⟪a, y⟫ = t} = 0 := by
  refine hμ ?_
  by_cases hne : ∃ p : E, ⟪a, p⟫ = t
  · obtain ⟨p, hp⟩ := hne
    have h : {y | ⟪a, y⟫ = t} = (AffineSubspace.mk' p (LinearMap.ker (innerₛₗ ℝ a)) : Set E) := by
      ext y
      simp [AffineSubspace.mem_mk', inner_sub_right, hp, sub_eq_zero]
    rw [h]
    refine Measure.addHaar_affineSubspace _ _ fun htop => ha ?_
    have hd := congrArg AffineSubspace.direction htop
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hd
    have : a ∈ LinearMap.ker (innerₛₗ ℝ a) := hd ▸ Submodule.mem_top
    simpa using this
  · have : {y | ⟪a, y⟫ = t} = ∅ := eq_empty_of_forall_notMem fun y hy => hne ⟨y, hy⟩
    rw [this, measure_empty]

/-- The bisector of two weighted sites is a null set. -/
theorem measure_bisector {μ : Measure E} (hμ : μ ≪ volume) (hx : Function.Injective x) {i j : ι}
    (hij : i ≠ j) : μ (bisector x w i j) = 0 := by
  have : bisector x w i j =
      {y | ⟪x i - x j, y⟫ = (‖x i‖ ^ 2 - w i - (‖x j‖ ^ 2 - w j)) / 2} := by
    ext y
    exact mem_bisector_iff_inner
  rw [this]
  exact measure_setOf_inner_eq hμ (sub_ne_zero.2 (hx.ne hij)) _

/-- **Different cells overlap in a null set.** -/
theorem measure_powerCell_inter {μ : Measure E} (hμ : μ ≪ volume) (hx : Function.Injective x)
    {i j : ι} (hij : i ≠ j) : μ (powerCell x w i ∩ powerCell x w j) = 0 :=
  measure_mono_null (powerCell_inter_subset i j) (measure_bisector hμ hx hij)

/-- The interiors of different cells are disjoint. -/
theorem disjoint_interior_powerCell (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) :
    Disjoint (interior (powerCell x w i)) (interior (powerCell x w j)) := by
  rw [disjoint_iff_inter_eq_empty, ← interior_inter]
  refine interior_eq_empty_iff_dense_compl.2 (Measure.dense_of_ae (μ := volume) ?_)
  rw [ae_iff]
  simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using
    measure_powerCell_inter (Measure.AbsolutelyContinuous.refl volume) hx hij

/-- The boundary of a cell is a null set. -/
theorem measure_frontier_powerCell {μ : Measure E} (hμ : μ ≪ volume) (i : ι) :
    μ (frontier (powerCell x w i)) = 0 :=
  hμ ((convex_powerCell i).addHaar_frontier volume)

/-- **The measures of the cells add up to the measure of the space.** -/
theorem sum_measure_powerCell [Fintype ι] [Nonempty ι] {μ : Measure E} (hμ : μ ≪ volume)
    (hx : Function.Injective x) : ∑ i, μ (powerCell x w i) = μ univ := by
  rw [← iUnion_powerCell (x := x) (w := w), measure_iUnion₀, tsum_fintype]
  · exact fun i j hij => measure_powerCell_inter hμ hx hij
  · exact fun i => (measurableSet_powerCell i).nullMeasurableSet

/-- Almost every point keeps its membership in a cell for all sites and weights close to the given
ones. -/
theorem ae_eventually_mem_powerCell_iff [Finite ι] {μ : Measure E} (hμ : μ ≪ volume)
    (hx : Function.Injective x) (i : ι) :
    ∀ᵐ y ∂μ, ∀ᶠ q : (ι → E) × (ι → ℝ) in 𝓝 (x, w),
      y ∈ powerCell q.1 q.2 i ↔ y ∈ powerCell x w i := by
  have : ∀ᵐ y ∂μ, ∀ j, j ≠ i → y ∉ bisector x w i j :=
    ae_all_iff.2 fun j => by
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj, ae_iff] using measure_bisector (w := w) hμ hx (Ne.symm hj)
  filter_upwards [this] with y hy using eventually_mem_powerCell_iff hy

/-- **The cells depend continuously on the sites and the weights**, for the distance `μ (A ∆ B)`
given by a finite measure with a density. -/
theorem tendsto_measure_symmDiff_powerCell [Finite ι] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (hx : Function.Injective x) (w : ι → ℝ) (i : ι) :
    Tendsto (fun q : (ι → E) × (ι → ℝ) => μ (powerCell q.1 q.2 i ∆ powerCell x w i))
      (𝓝 (x, w)) (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ)
    (𝓝 (x, w)) MeasurableSet.empty
    (As := fun q : (ι → E) × (ι → ℝ) => powerCell q.1 q.2 i ∆ powerCell x w i)
    (fun q => (measurableSet_powerCell i).symmDiff (measurableSet_powerCell i)) ?_
  · simpa using h
  · filter_upwards [ae_eventually_mem_powerCell_iff (w := w) hμ hx i] with y hy
    filter_upwards [hy] with q hq
    simp [mem_symmDiff, hq]

/-- The measure of a cell depends continuously on the sites and the weights. -/
theorem tendsto_measure_powerCell [Finite ι] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (hx : Function.Injective x) (w : ι → ℝ) (i : ι) :
    Tendsto (fun q : (ι → E) × (ι → ℝ) => μ (powerCell q.1 q.2 i))
      (𝓝 (x, w)) (𝓝 (μ (powerCell x w i))) :=
  tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (measurableSet_powerCell i)
    (fun _ => measurableSet_powerCell i) (ae_eventually_mem_powerCell_iff hμ hx i)

end Euclidean

end TopComb.PowerDiagrams
