module

public import TopComb.PowerDiagrams.Cells
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Power diagrams with prescribed measures of the cells

Let `μ` be a finite measure with a density on a finite-dimensional Euclidean space `E`, and `x i`
finitely many different sites.

* `PowerDiagrams.exists_measure_powerCell_eq`: **for all positive numbers `m i` whose sum is the
  measure of `E` there are weights `w` such that the `i`-th cell has the measure `m i`**;
* `PowerDiagrams.exists_measure_powerCell_eq_div`: weights with cells of equal measure;
* `PowerDiagrams.measure_symmDiff_powerCell_eq_zero`: **the cells are determined by their measures**
  up to sets of measure zero. The weights need not be unique up to a common summand, if the support
  of `μ` is not connected; see `TopComb.PowerDiagrams.UniqueWeights` for a convex support;
* `PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_tendsto`: **the cells depend continuously on
  the sites and on the measures of the cells**, for the distance `μ (A ∆ B)`. No assumption on the
  convergence of the weights is needed;
* `PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_etvDist`: **the same if also `μ` varies**, in
  the total variation distance;
* `PowerDiagrams.tendsto_measure_symmDiff_inter_powerCell`: the same for the restrictions of one
  measure to sets `C k` with `μ (C k ∆ C) → 0`.

The proofs are elementary. Existence follows by maximizing the sum of the weights among those for
which no cell but one is too large. For uniqueness, a common point of the `i`-th cell of `w` and the
`j`-th cell of `w'` gives the inequality `w' i - w i ≤ w' j - w j`; the sum of the differences of
both sides, weighted with the measures of the intersections, is zero.

## References

* F. Aurenhammer, F. Hoffmann, B. Aronov, *Minkowski-type theorems and least-squares clustering*,
  Algorithmica 20 (1998), 61–76.
* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77, Theorem 2.1 (arXiv:1202.5504).
* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*
  (arXiv:1804.03057).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology symmDiff ENNReal

namespace TopComb.PowerDiagrams

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {w w' : ι → ℝ}

/-! ### Bounds for the weights -/

/-- On a compact set the squared distances from two sites have a bounded difference, uniformly for
all sites close to the given ones. -/
theorem exists_sq_dist_sub_le [Fintype ι] [FiniteDimensional ℝ E] (x : ι → E) {K : Set E}
    (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ x' ∈ Metric.closedBall x 1, ∀ y ∈ K, ∀ i j,
      dist y (x' j) ^ 2 - dist y (x' i) ^ 2 ≤ C := by
  have hc (j : ι) : Continuous fun q : (ι → E) × E => dist q.2 (q.1 j) ^ 2 := by fun_prop
  have h (j : ι) := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    (hc j).continuousOn
  choose B hB using h
  refine ⟨∑ j, |B j|, by positivity, fun x' hx' y hy i j => ?_⟩
  have h₁ := (le_abs_self _).trans (hB j (x', y) ⟨hx', hy⟩)
  have h₂ := (le_abs_self (B j)).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have h₃ := sq_nonneg (dist y (x' i))
  linarith

/-- A set of large measure meets the compact set. -/
theorem exists_mem_of_measure_compl_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K A : Set α} (h : μ Kᶜ < μ A) : ∃ y ∈ K, y ∈ A := by
  by_contra! hK
  exact h.not_ge (measure_mono fun y hy hy' => hK y hy' hy)

omit [InnerProductSpace ℝ E] in
theorem weight_sub_le {C : ℝ} {K : Set E} {i j : ι}
    (hC : ∀ y ∈ K, dist y (x j) ^ 2 - dist y (x i) ^ 2 ≤ C) {y : E} (hy : y ∈ K)
    (h : y ∈ powerCell x w i) : w j - w i ≤ C := by
  have h₁ := h j
  have h₂ := hC y hy
  simp only [squaredDist] at h₁
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The complement of some compact set has a measure below finitely many positive bounds. -/
theorem exists_isCompact_measure_compl_lt [Finite ι] (μ : Measure E) [IsFiniteMeasure μ]
    {m : ι → ℝ≥0∞} (hm : ∀ i, m i ≠ 0) : ∃ K : Set E, IsCompact K ∧ ∀ i, μ Kᶜ < m i := by
  have := Fintype.ofFinite ι
  obtain ⟨δ, hδ, h⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i, δ < m i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min m
      obtain ⟨δ, h₀, h₁⟩ := exists_between (pos_iff_ne_zero.2 (hm i))
      exact ⟨δ, h₀, fun j => h₁.trans_le (hi j)⟩
  obtain ⟨K, hK, h'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := μ)) δ hδ
  exact ⟨K, hK, fun i => (h' μ rfl).trans_lt (h i)⟩

variable {μ : Measure E} [IsFiniteMeasure μ]

/-! ### Existence -/

/-- **Power diagrams with prescribed measures of the cells.** Let `μ` be a finite measure with a
density on a finite-dimensional Euclidean space, `x i` finitely many different points and `m i`
positive numbers whose sum is the measure of the space. Then there are weights such that the `i`-th
cell has the measure `m i`. See F. Aurenhammer, F. Hoffmann and B. Aronov, *Minkowski-type theorems
and least-squares clustering*, Algorithmica 20 (1998), and Theorem 2.1 of P. V. M. Blagojević and
G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*, Israel J. Math. 200
(2014). -/
theorem exists_measure_powerCell_eq [Fintype ι] (hμ : μ ≪ volume) (hx : Function.Injective x)
    {m : ι → ℝ≥0∞} (hm₀ : ∀ i, m i ≠ 0) (hm : ∑ i, m i = μ univ) :
    ∃ w : ι → ℝ, ∀ i, μ (powerCell x w i) = m i := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have : Nonempty ι := ⟨i₀⟩
  have hfin (i : ι) : m i ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ)
    (hm ▸ Finset.single_le_sum (f := m) (fun _ _ => zero_le) (Finset.mem_univ i))
  obtain ⟨K, hK, hKm⟩ := exists_isCompact_measure_compl_lt μ hm₀
  obtain ⟨C, hC₀, hC⟩ := exists_sq_dist_sub_le x hK
  replace hC := hC x (Metric.mem_closedBall_self zero_le_one)
  have hcont (i : ι) : Continuous fun w : ι → ℝ => μ (powerCell x w i) :=
    continuous_iff_continuousAt.2 fun w =>
      (tendsto_measure_powerCell hμ hx w i).comp (f := fun w' : ι → ℝ => (x, w'))
        (Continuous.prodMk_right x).continuousAt
  let S : Set (ι → ℝ) := {w | w i₀ = 0 ∧ (∀ i, -(C + 1) ≤ w i) ∧
    ∀ i, i ≠ i₀ → μ (powerCell x w i) ≤ m i}
  -- the exceptional cell is large
  have hlarge {w : ι → ℝ} (h : ∀ i, i ≠ i₀ → μ (powerCell x w i) ≤ m i) :
      m i₀ ≤ μ (powerCell x w i₀) := by
    have h₁ := sum_measure_powerCell (w := w) hμ hx
    rw [← hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ m (Finset.mem_univ i₀)] at h₁
    have h₂ : ∑ i ∈ Finset.univ.erase i₀, μ (powerCell x w i) ≤
        ∑ i ∈ Finset.univ.erase i₀, m i :=
      Finset.sum_le_sum fun i hi => h i (Finset.ne_of_mem_erase hi)
    have h₃ : ∑ i ∈ Finset.univ.erase i₀, m i ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => hfin i
    refine (ENNReal.add_le_add_iff_left h₃).1 ?_
    rw [add_comm, ← h₁, add_comm]
    gcongr
  have hS₁ : S ⊆ Set.Icc (fun _ => -(C + 1)) (fun _ => C) := by
    rintro w ⟨h₀, h₁, h₂⟩
    refine ⟨h₁, fun j => ?_⟩
    obtain ⟨y, hy, hy'⟩ := exists_mem_of_measure_compl_lt ((hKm i₀).trans_le (hlarge h₂))
    simpa [h₀] using weight_sub_le (j := j) (fun y hy => hC y hy i₀ j) hy hy'
  have hS₂ : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    refine (isClosed_eq (continuous_apply i₀) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (hcont i) continuous_const))
  have hS₃ : S.Nonempty := by
    refine ⟨fun i => if i = i₀ then 0 else -(C + 1), by simp, fun i => ?_, fun i hi => ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · by_contra! h
      obtain ⟨y, hy, hy'⟩ := exists_mem_of_measure_compl_lt ((hKm i).trans h)
      have := weight_sub_le (j := i₀) (fun y hy => hC y hy i i₀) hy hy'
      simp only [ite_true, ite_eq_right hi] at this
      linarith
  obtain ⟨w, hw, hmax⟩ := (isCompact_Icc.of_isClosed_subset hS₂ hS₁).exists_isMaxOn hS₃
    (f := fun w => ∑ i, w i) (by fun_prop)
  have hw' (i : ι) (hi : i ≠ i₀) : μ (powerCell x w i) = m i := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hw.2.2 i hi) hne
    -- raise the `i`-th weight a little
    have hup : Continuous fun t : ℝ => Function.update w i (w i + t) :=
      continuous_const.update i (by fun_prop)
    have hev := ((hcont i).comp hup).continuousAt (x := 0) |>.eventually_lt_const
      (show μ (powerCell x (Function.update w i (w i + 0)) i) < m i by simpa using hlt)
    obtain ⟨t, ht, ht₀⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have ht₀ : 0 < t := ht₀
    have hmem : Function.update w i (w i + t) ∈ S := by
      refine ⟨by rw [Function.update_of_ne hi.symm]; exact hw.1, fun j => ?_, fun j hj => ?_⟩
      · rcases eq_or_ne j i with rfl | hj
        · have := hw.2.1 j
          simp only [Function.update_self]
          linarith
        · simpa [hj] using hw.2.1 j
      · rcases eq_or_ne j i with rfl | hji
        · exact ht.le
        · have hsub : powerCell x (Function.update w i (w i + t)) j ⊆ powerCell x w j := by
            intro y hy k
            have := hy k
            simp only [squaredDist, Function.update_of_ne hji] at this ⊢
            rcases eq_or_ne k i with rfl | hk
            · simp only [Function.update_self] at this
              linarith
            · simpa [hk] using this
          exact (measure_mono hsub).trans (hw.2.2 j hj)
    have h₁ : ∑ j, Function.update w i (w i + t) j ≤ ∑ j, w j := hmax hmem
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      ← Finset.add_sum_erase _ w (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase] at h₁
    linarith
  refine ⟨w, fun i => ?_⟩
  by_cases hi : i = i₀
  · subst hi
    have h₁ := sum_measure_powerCell (w := w) hμ hx
    rw [← hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ m (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj => hw' j (Finset.ne_of_mem_erase hj)] at h₁
    exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.2 fun j _ => hfin j)).1 h₁
  · exact hw' i hi

/-- **Power diagrams with cells of equal measure**: for a finite measure with a density and `n`
different sites there are weights such that every cell has the measure `μ E / n`. -/
theorem exists_measure_powerCell_eq_div [Fintype ι] (hμ : μ ≪ volume)
    (hx : Function.Injective x) :
    ∃ w : ι → ℝ, ∀ i, μ (powerCell x w i) = μ univ / Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, fun i => isEmptyElim i⟩
  rcases eq_or_ne μ 0 with rfl | h₀
  · exact ⟨0, by simp⟩
  refine exists_measure_powerCell_eq hμ hx (fun _ => ?_) ?_
  · exact ENNReal.div_ne_zero.2 ⟨by simpa using h₀, ENNReal.natCast_ne_top _⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_div_cancel (by simp) (ENNReal.natCast_ne_top _)

/-! ### Uniqueness -/

omit [IsFiniteMeasure μ] in
/-- The cells divide every measurable set. -/
theorem sum_measure_inter_powerCell [Fintype ι] [Nonempty ι] (hμ : μ ≪ volume)
    (hx : Function.Injective x) (w : ι → ℝ) (A : Set E) :
    ∑ i, μ (A ∩ powerCell x w i) = μ A := by
  have h := sum_measure_powerCell (w := w) (μ := μ.restrict A)
    (Measure.restrict_le_self.absolutelyContinuous.trans hμ) hx
  rw [Measure.restrict_apply_univ] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.restrict_apply (measurableSet_powerCell i), inter_comm]

/-- **The cells of a power diagram are determined by their measures** up to sets of measure zero.
This is the uniqueness in Theorem 2.1 of P. V. M. Blagojević and G. M. Ziegler, *Convex
equipartitions via equivariant obstruction theory*, Israel J. Math. 200 (2014), stated for the cells
instead of the weights and for every finite measure with a density. -/
theorem measure_symmDiff_powerCell_eq_zero [Finite ι] (hμ : μ ≪ volume)
    (hx : Function.Injective x)
    (h : ∀ i, μ (powerCell x w i) = μ (powerCell x w' i)) (i : ι) :
    μ (powerCell x w i ∆ powerCell x w' i) = 0 := by
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨i⟩
  have hrow (i : ι) : ∑ j, μ.real (powerCell x w i ∩ powerCell x w' j) =
      μ.real (powerCell x w i) := by
    rw [Measure.real, ← sum_measure_inter_powerCell hμ hx w' (powerCell x w i),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    rfl
  have hcol (j : ι) : ∑ i, μ.real (powerCell x w i ∩ powerCell x w' j) =
      μ.real (powerCell x w j) := by
    rw [Measure.real, h j, ← sum_measure_inter_powerCell hμ hx w (powerCell x w' j),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [inter_comm]; rfl
  have hnonneg (i j : ι) : 0 ≤ μ.real (powerCell x w i ∩ powerCell x w' j) *
      ((w' j - w j) - (w' i - w i)) := by
    rcases (powerCell x w i ∩ powerCell x w' j).eq_empty_or_nonempty with he | ⟨y, hy, hy'⟩
    · simp [he]
    · exact mul_nonneg measureReal_nonneg (sub_nonneg.2 (sub_le_sub_of_mem hy hy'))
  have hsum : ∑ i, ∑ j, μ.real (powerCell x w i ∩ powerCell x w' j) *
      ((w' j - w j) - (w' i - w i)) = 0 := by
    generalize hδ : (fun i => w' i - w i) = δ
    have he (i : ι) : w' i - w i = δ i := congrFun hδ i
    simp only [he, mul_sub, Finset.sum_sub_distrib]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_mul, hrow, hcol, sub_self]
  have hzero (i j : ι) (hij : i ≠ j) : μ (powerCell x w i ∩ powerCell x w' j) = 0 := by
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hnonneg i j).1 hsum i (Finset.mem_univ i)
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg i j).1 h₁ j (Finset.mem_univ j)
    rcases mul_eq_zero.1 h₂ with h₃ | h₃
    · exact (measureReal_eq_zero_iff).1 h₃
    · exact measure_mono_null (fun y hy => mem_bisector_of_mem hy.1 hy.2 (by linarith))
        (measure_bisector (w := w) hμ hx hij)
  have hcover (v : ι → ℝ) (y : E) : ∃ j, y ∈ powerCell x v j :=
    mem_iUnion.1 ((iUnion_powerCell (x := x) (w := v)).symm ▸ mem_univ y)
  refine measure_mono_null (t := (⋃ j ∈ {j | j ≠ i}, powerCell x w i ∩ powerCell x w' j) ∪
    ⋃ j ∈ {j | j ≠ i}, powerCell x w j ∩ powerCell x w' i) ?_ ?_
  · rintro y (⟨hy, hy'⟩ | ⟨hy, hy'⟩)
    · obtain ⟨j, hj⟩ := hcover w' y
      exact .inl (mem_iUnion₂.2 ⟨j, fun he => hy' (he ▸ hj), hy, hj⟩)
    · obtain ⟨j, hj⟩ := hcover w y
      exact .inr (mem_iUnion₂.2 ⟨j, fun he => hy' (he ▸ hj), hj, hy⟩)
  · refine measure_union_null ?_ ?_ <;>
      refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj => ?_
    · exact hzero i j (Ne.symm hj)
    · exact hzero j i hj

/-! ### Continuity -/

/-- Let the sites converge to different points, and the measures of the cells to the measures of the
cells of a diagram for the limit sites, all positive. Then the weights, normalized to be `0` at one
index, converge along every ultrafilter, and the limit weights give cells of the same measures. -/
theorem exists_tendsto_weights_ultrafilter [Finite ι] {κ : Type*} {U : Ultrafilter κ}
    {x' : κ → ι → E} {w' : κ → ι → ℝ} (hμ : μ ≪ volume) (hx : Function.Injective x)
    (hx' : Tendsto x' U (𝓝 x)) (h₀ : ∀ i, μ (powerCell x w i) ≠ 0)
    (h : ∀ i, Tendsto (fun k => μ (powerCell (x' k) (w' k) i)) U (𝓝 (μ (powerCell x w i))))
    (i : ι) :
    ∃ u : ι → ℝ, Tendsto (fun k j => w' k j - w' k i) U (𝓝 u) ∧
      ∀ j, μ (powerCell x u j) = μ (powerCell x w j) := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK, hKm⟩ := exists_isCompact_measure_compl_lt μ h₀
  obtain ⟨C, hC₀, hC⟩ := exists_sq_dist_sub_le x hK
  let v : κ → ι → ℝ := fun k j => w' k j - w' k i
  have hv (k : κ) (j : ι) : powerCell (x' k) (v k) j = powerCell (x' k) (w' k) j := by
    simp only [v, sub_eq_add_neg]
    exact powerCell_add_const _ _
  have hbound : ∀ᶠ k in U, v k ∈ Icc (fun _ : ι => -C) (fun _ => C) := by
    have h₁ : ∀ᶠ k in U, ∀ j, μ Kᶜ < μ (powerCell (x' k) (w' k) j) :=
      eventually_all.2 fun j => (h j).eventually_const_lt (hKm j)
    filter_upwards [h₁, hx' (Metric.closedBall_mem_nhds x one_pos)] with k hk hk'
    have h₂ (a b : ι) : w' k b - w' k a ≤ C := by
      obtain ⟨y, hy, hy'⟩ := exists_mem_of_measure_compl_lt (hk a)
      exact weight_sub_le (fun y hy => hC _ hk' y hy a b) hy hy'
    constructor <;> intro j <;> simp only [v]
    · linarith [h₂ j i]
    · linarith [h₂ i j]
  obtain ⟨u, -, hu⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map v) hbound
  refine ⟨u, hu, fun j => ?_⟩
  refine tendsto_nhds_unique ((tendsto_measure_powerCell hμ hx u j).comp (hx'.prodMk_nhds hu)) ?_
  simpa only [Function.comp_def, hv] using h j

/-- **Continuity of power diagrams in the sites and the measures of the cells.** If the sites
converge to different points and the measures of the cells converge to the measures of the cells of
a diagram for the limit sites, all positive, then the cells converge in the distance `μ (A ∆ B)`,
whatever the weights are. -/
theorem tendsto_measure_symmDiff_powerCell_of_tendsto [Finite ι] {κ : Type*} {l : Filter κ}
    {x' : κ → ι → E} {w' : κ → ι → ℝ} (hμ : μ ≪ volume) (hx : Function.Injective x)
    (hx' : Tendsto x' l (𝓝 x)) (h₀ : ∀ i, μ (powerCell x w i) ≠ 0)
    (h : ∀ i, Tendsto (fun k => μ (powerCell (x' k) (w' k) i)) l (𝓝 (μ (powerCell x w i))))
    (i : ι) :
    Tendsto (fun k => μ (powerCell (x' k) (w' k) i ∆ powerCell x w i)) l (𝓝 0) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨u, hu, h₁⟩ := exists_tendsto_weights_ultrafilter hμ hx (hx'.mono_left hU) h₀
    (fun j => (h j).mono_left hU) i
  have h₂ := (tendsto_measure_symmDiff_powerCell hμ hx u i).comp
    ((hx'.mono_left hU).prodMk_nhds hu)
  simp only [Function.comp_def, sub_eq_add_neg, powerCell_add_const] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
    fun k => (measure_symmDiff_le _ (powerCell x u i) _).trans ?_
  rw [measure_symmDiff_powerCell_eq_zero hμ hx h₁ i, add_zero]

/-- If two measures of a family are close on all measurable sets, then the convergence of the
measures of sets carries over. -/
theorem tendsto_measure_of_tendsto_of_le_add {α κ : Type*} [MeasurableSpace α] {l : Filter κ}
    {μ ν : κ → Measure α} {e : κ → ℝ≥0∞} (he : Tendsto e l (𝓝 0)) {A : κ → Set α} {c : ℝ≥0∞}
    (h₁ : ∀ᶠ k in l, μ k (A k) ≤ ν k (A k) + e k) (h₂ : ∀ᶠ k in l, ν k (A k) ≤ μ k (A k) + e k)
    (h : Tendsto (fun k => ν k (A k)) l (𝓝 c)) : Tendsto (fun k => μ k (A k)) l (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k => ν k (A k) - e k)
    (h := fun k => ν k (A k) + e k) ?_ ?_ ?_ h₁
  · simpa using ENNReal.Tendsto.sub h he (.inr ENNReal.zero_ne_top)
  · simpa using h.add he
  · filter_upwards [h₂] with k hk using tsub_le_iff_right.2 hk

/-- The values of two finite measures differ at most by their total variation distance. -/
theorem measure_le_add_etvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    μ A ≤ ν A + etvDist μ ν := by
  have h : ‖(μ.toSignedMeasure - ν.toSignedMeasure) A‖ₑ ≤ etvDist μ ν := by
    rw [etvDist_eq_etvDist_toSignedMeasure]
    exact (VectorMeasure.eNorm_measure_le_variation _ A).trans (measure_mono (subset_univ A))
  rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, Real.eNorm_eq_ofReal_abs] at h
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
  refine le_trans ?_ (add_le_add_right h _)
  rw [← ENNReal.ofReal_add measureReal_nonneg (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (μ.real A - ν.real A)])

/-- **Continuity of power diagrams in the sites, the measure and the measures of the cells.** Let
the sites `x' k` converge to different points `x`, and the finite measures `ν k` to `μ` in the
total variation distance, where `μ` has a density. If the `ν k`-measures of the cells converge to
the `μ`-measures of the cells of a diagram for `x`, all positive, then the cells converge in the
distance `μ (A ∆ B)`. -/
theorem tendsto_measure_symmDiff_powerCell_of_etvDist [Finite ι] {κ : Type*} {l : Filter κ}
    {x' : κ → ι → E} {w' : κ → ι → ℝ} {ν : κ → Measure E} [∀ k, IsFiniteMeasure (ν k)]
    (hμ : μ ≪ volume) (hx : Function.Injective x) (hx' : Tendsto x' l (𝓝 x))
    (hν : Tendsto (fun k => etvDist (ν k) μ) l (𝓝 0)) (h₀ : ∀ i, μ (powerCell x w i) ≠ 0)
    (h : ∀ i, Tendsto (fun k => ν k (powerCell (x' k) (w' k) i)) l (𝓝 (μ (powerCell x w i))))
    (i : ι) :
    Tendsto (fun k => μ (powerCell (x' k) (w' k) i ∆ powerCell x w i)) l (𝓝 0) :=
  tendsto_measure_symmDiff_powerCell_of_tendsto hμ hx hx' h₀
    (fun i => tendsto_measure_of_tendsto_of_le_add (μ := fun _ => μ) hν
      (.of_forall fun k => by
        rw [etvDist_comm]
        exact measure_le_add_etvDist _ _ (measurableSet_powerCell i))
      (.of_forall fun k => measure_le_add_etvDist _ _ (measurableSet_powerCell i)) (h i)) i

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [IsFiniteMeasure μ] [BorelSpace E]
  [NormedAddCommGroup E] in
theorem restrict_apply_le_add (C C' : Set E) {A : Set E} (hA : MeasurableSet A) :
    μ.restrict C A ≤ μ.restrict C' A + μ (C ∆ C') := by
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
  by_cases h : y ∈ C'
  · exact .inl ⟨hy.1, h⟩
  · exact .inr (.inl ⟨hy.2, h⟩)

omit [IsFiniteMeasure μ] in
/-- **Continuity of power diagrams in the sites and the set that is divided.** Let `C k` be sets
with `μ (C k ∆ C) → 0`, and let the sites `x' k` converge to different points `x`. If the parts
`C k ∩ powerCell (x' k) (w' k) i` have measures that converge to the ones of the parts
`C ∩ powerCell x w i`, all positive, then the parts converge in the distance `μ (A ∆ B)`. -/
theorem tendsto_measure_symmDiff_inter_powerCell [Finite ι] {κ : Type*} {l : Filter κ}
    {x' : κ → ι → E} {w' : κ → ι → ℝ} {C' : κ → Set E} {C : Set E} (hμ : μ ≪ volume)
    (hC : μ C ≠ ∞) (hx : Function.Injective x) (hx' : Tendsto x' l (𝓝 x))
    (hC' : Tendsto (fun k => μ (C' k ∆ C)) l (𝓝 0)) (h₀ : ∀ i, μ (C ∩ powerCell x w i) ≠ 0)
    (h : ∀ i, Tendsto (fun k => μ (C' k ∩ powerCell (x' k) (w' k) i)) l
      (𝓝 (μ (C ∩ powerCell x w i)))) (i : ι) :
    Tendsto (fun k => μ ((C' k ∩ powerCell (x' k) (w' k) i) ∆ (C ∩ powerCell x w i))) l
      (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using hC.lt_top⟩
  have hr (B : Set E) (y : ι → E) (v : ι → ℝ) (i : ι) :
      μ (B ∩ powerCell y v i) = μ.restrict B (powerCell y v i) := by
    rw [Measure.restrict_apply (measurableSet_powerCell i), inter_comm]
  have hac : μ.restrict C ≪ volume := Measure.restrict_le_self.absolutelyContinuous.trans hμ
  have h₁ := tendsto_measure_symmDiff_powerCell_of_tendsto (w := w) (w' := w') hac hx hx'
    (fun i => by simpa only [hr] using h₀ i)
    (fun i => tendsto_measure_of_tendsto_of_le_add (μ := fun _ => μ.restrict C)
      (ν := fun k => μ.restrict (C' k)) hC'
      (.of_forall fun k => by
        rw [symmDiff_comm]
        exact restrict_apply_le_add _ _ (measurableSet_powerCell i))
      (.of_forall fun k => restrict_apply_le_add _ _ (measurableSet_powerCell i))
      (by simpa only [hr] using h i)) i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hC'.add h₁) (fun _ => zero_le) fun k => ?_
  rw [Measure.restrict_apply ((measurableSet_powerCell i).symmDiff (measurableSet_powerCell i))]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro y (⟨⟨hy₁, hy₂⟩, hy₃⟩ | ⟨⟨hy₁, hy₂⟩, hy₃⟩)
  · by_cases hy : y ∈ C
    · exact .inr ⟨.inl ⟨hy₂, fun h => hy₃ ⟨hy, h⟩⟩, hy⟩
    · exact .inl (.inl ⟨hy₁, hy⟩)
  · by_cases hy : y ∈ C' k
    · exact .inr ⟨.inr ⟨hy₂, fun h => hy₃ ⟨hy, h⟩⟩, hy₁⟩
    · exact .inl (.inr ⟨hy₁, hy⟩)

end TopComb.PowerDiagrams
