module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UrysohnsLemma
public import TopComb.Piercing.Duality

/-!
# Duality of packings and transversals for closed sets in compact spaces

Let `U i`, `i ∈ ι`, be an arbitrary family of subsets of a space `X`.

* `TopComb.Piercing.fractionalPackingNumber U`: the supremum `ν*` of the total weights over
  all nonnegative weights on finitely many of the sets such that the sets that contain a given
  point have total weight at most `1`.
* `TopComb.Piercing.measureTransversalNumber U`: the infimum `τ*` of the total masses `μ(X)` of
  the measures `μ` with `μ(U i) ≥ 1` for all `i`.
* `TopComb.Piercing.fractionalPackingNumber_le_measureTransversalNumber`: `ν* ≤ τ*` for measurable
  sets.
* `TopComb.Piercing.fractionalPackingNumber_eq_measureTransversalNumber`: **`ν* = τ*` for families
  of closed sets in a compact Hausdorff space**, also if both numbers are infinite.
* `TopComb.Piercing.exists_regular_measure_univ_eq`: if `ν*` is finite, then `τ*` is attained by a
  regular measure.

For finite families the equality is the duality in `TopComb.Piercing.Duality`, and the measures are
finite sums of point masses. In a compact space the measures of total mass at most `ν*` form a
compact set for the weak topology, and the conditions `∫ g dμ ≥ 1` for the continuous functions
`g ≥ 0` with `g ≥ 1` on `U i` define closed subsets. So there is a measure that satisfies all of
them, and by Urysohn's lemma a regular measure with this property satisfies `μ(U i) ≥ 1`.

## References

* G. Kalai, J. Matoušek, *Guarding galleries where every point sees a large area*, Israel J. Math.
  101 (1997), 125–140.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 10.1.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TopComb.Piercing

variable {ι X : Type*}

open scoped Classical in
/-- A *fractional packing* of an arbitrary family of sets `U i`: nonnegative weights on finitely
many of the sets such that the sets that contain a given point have total weight at most `1`. -/
def IsFractionalPacking (U : ι → Set X) (y : ι →₀ ℝ≥0) : Prop :=
  ∀ x, ∑ i ∈ y.support with x ∈ U i, y i ≤ 1

/-- The *fractional packing number* `ν*` of an arbitrary family of sets: the supremum of the total
weights of the fractional packings. -/
def fractionalPackingNumber (U : ι → Set X) : ℝ≥0∞ :=
  ⨆ (y : ι →₀ ℝ≥0) (_ : IsFractionalPacking U y), ((∑ i ∈ y.support, y i : ℝ≥0) : ℝ≥0∞)

/-- The *fractional transversal number* `τ*` of an arbitrary family of sets: the infimum of the
total masses of the measures for which all sets have mass at least `1`. -/
def measureTransversalNumber [MeasurableSpace X] (U : ι → Set X) : ℝ≥0∞ :=
  ⨅ (μ : Measure X) (_ : ∀ i, 1 ≤ μ (U i)), μ Set.univ

theorem IsFractionalPacking.le_fractionalPackingNumber {U : ι → Set X} {y : ι →₀ ℝ≥0}
    (h : IsFractionalPacking U y) :
    ((∑ i ∈ y.support, y i : ℝ≥0) : ℝ≥0∞) ≤ fractionalPackingNumber U :=
  le_iSup₂ (f := fun (y : ι →₀ ℝ≥0) (_ : IsFractionalPacking U y) =>
    ((∑ i ∈ y.support, y i : ℝ≥0) : ℝ≥0∞)) y h

/-- **Weak duality**: `ν* ≤ τ*` for every family of measurable sets. -/
theorem fractionalPackingNumber_le_measureTransversalNumber [MeasurableSpace X] {U : ι → Set X}
    (hU : ∀ i, MeasurableSet (U i)) :
    fractionalPackingNumber U ≤ measureTransversalNumber U := by
  classical
  refine iSup₂_le fun y hy => le_iInf₂ fun μ hμ => ?_
  push_cast
  calc ∑ i ∈ y.support, (y i : ℝ≥0∞) ≤ ∑ i ∈ y.support, y i * μ (U i) :=
        sum_le_sum fun i _ => le_mul_of_one_le_right zero_le (hμ i)
    _ = ∫⁻ x, ∑ i ∈ y.support, (U i).indicator (fun _ => (y i : ℝ≥0∞)) x ∂μ := by
        rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hU i)]
        exact sum_congr rfl fun i _ => (lintegral_indicator_const (hU i) _).symm
    _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun x => by
        have h1 := hy x
        rw [sum_filter, ← ENNReal.coe_le_coe, ENNReal.ofNNReal_finsetSum, ENNReal.coe_one] at h1
        refine (sum_congr rfl fun i _ => ?_).trans_le h1
        by_cases hx : x ∈ U i <;> simp [hx]
    _ = μ Set.univ := lintegral_one

/-- A family with an empty member has fractional packings of arbitrarily large total weight. -/
theorem fractionalPackingNumber_eq_top_of_eq_empty {U : ι → Set X} {i : ι} (hi : U i = ∅) :
    fractionalPackingNumber U = ∞ := by
  classical
  refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
  have h : IsFractionalPacking U (Finsupp.single i c) := fun x => by
    rw [sum_filter]
    refine (sum_eq_zero fun j hj => ?_).trans_le zero_le_one
    rw [mem_singleton.1 (Finsupp.support_single_subset hj), hi]
    simp
  refine le_trans (le_of_eq ?_) h.le_fractionalPackingNumber
  rw [ENNReal.coe_inj]
  exact (Finsupp.sum_single_index (h := fun _ c => c) rfl).symm

/-- For finitely many of the sets there is a measure of total mass at most `ν*` such that these sets
have measure at least `1`. -/
private theorem exists_measure_of_finset [MeasurableSpace X] {U : ι → Set X} {C : ℝ≥0}
    (hC : fractionalPackingNumber U ≤ C) (hU : ∀ i, MeasurableSet (U i)) (s : Finset ι) :
    ∃ μ : Measure X, μ Set.univ ≤ C ∧ ∀ i ∈ s, 1 ≤ μ (U i) := by
  classical
  have hne : ∀ i, (U i).Nonempty := fun i => by
    by_contra h
    rw [fractionalPackingNumber_eq_top_of_eq_empty (Set.not_nonempty_iff_eq_empty.1 h)] at hC
    exact absurd hC (by simp)
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching
    (U := fun i : s => U i) fun i => hne i
  -- the total mass is the weight of a fractional packing
  have hle : ∑ i, y i ≤ C := by
    let z : ι →₀ ℝ≥0 := ∑ i : s, Finsupp.single (i : ι) (y i).toNNReal
    have hz : ∀ i : s, z i = (y i).toNNReal := fun i => by
      simp only [z, Finsupp.finsetSum_apply]
      rw [sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne fun h => hj (Subtype.ext h.symm))
        fun h => (h (mem_univ i)).elim, Finsupp.single_eq_same]
    have hzs : z.support ⊆ s := fun i hi => by
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hi)
      rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
      exact j.2
    have hsum : ∀ (p : ι → Prop) [DecidablePred p],
        ((∑ i ∈ z.support with p i, z i : ℝ≥0) : ℝ) =
          ∑ i ∈ univ.filter fun i : s => p i, y i := fun p _ => by
      have h1 : ∑ i ∈ z.support with p i, z i = ∑ i ∈ s with p i, z i :=
        sum_subset (filter_subset_filter _ hzs) fun i hi hi' => by
          by_contra h
          exact hi' (mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, (mem_filter.1 hi).2⟩)
      rw [h1, sum_filter, ← sum_coe_sort s, sum_filter, NNReal.coe_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [hz, Real.coe_toNNReal _ (hy.1 i)]
      · rfl
    have hzp : IsFractionalPacking U z := fun x => by
      rw [← NNReal.coe_le_coe, hsum]
      refine le_trans (le_of_eq ?_) (hy.2 x)
      simp only [load]
    have h1 := hzp.le_fractionalPackingNumber.trans hC
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h1
    have h2 := hsum fun _ => True
    simp only [filter_true] at h2
    rwa [h2] at h1
  let μ : Measure X := ∑ x ∈ w.support, ENNReal.ofReal (w x) • Measure.dirac x
  have hμ : ∀ S : Set X, MeasurableSet S → μ S = ENNReal.ofReal (mass w S) := fun S hS => by
    simp only [μ, mass, sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    rw [sum_filter, ENNReal.ofReal_sum_of_nonneg fun x _ => by split_ifs; exacts [hw.1 x, le_rfl]]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  refine ⟨μ, ?_, fun i hi => ?_⟩
  · rw [hμ _ MeasurableSet.univ, hwy, ENNReal.ofReal_le_coe]
    exact hle
  · rw [hμ _ (hU i), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hw.2 ⟨i, hi⟩)

section Compact

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {U : ι → Set X}

/-- For closed sets in a compact Hausdorff space there is a regular measure of total mass at most
`ν*` such that all sets have measure at least `1`. -/
private theorem exists_regular_measure (hU : ∀ i, IsClosed (U i)) {C : ℝ≥0}
    (hC : fractionalPackingNumber U ≤ C) :
    ∃ μ : Measure X, μ.Regular ∧ (∀ i, 1 ≤ μ (U i)) ∧ μ Set.univ ≤ C := by
  -- the conditions for the integrals of continuous functions
  let T : ι → Set C(X, ℝ) := fun i => {g | 0 ≤ g ∧ ∀ x ∈ U i, 1 ≤ g x}
  let Z : (Σ i, T i) → Set (FiniteMeasure X) := fun p =>
    {μ | 1 ≤ ∫ x, (p.2 : C(X, ℝ)) x ∂(μ : Measure X)}
  have hint : ∀ (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℝ)), Integrable g μ := fun μ _ g =>
    (BoundedContinuousFunction.mkOfCompact g).integrable μ
  obtain ⟨μ, hμC, hμ⟩ : ({μ : FiniteMeasure X | μ.mass ≤ C} ∩ ⋂ p, Z p).Nonempty := by
    refine (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C).inter_iInter_nonempty Z
      (fun p => isClosed_le continuous_const
        (FiniteMeasure.continuous_integral_continuousMap (p.2 : C(X, ℝ)))) fun s => ?_
    classical
    obtain ⟨μ, hμC, hμ⟩ := exists_measure_of_finset hC (fun i => (hU i).measurableSet)
      (s.image Sigma.fst)
    have : IsFiniteMeasure μ := ⟨hμC.trans_lt ENNReal.coe_lt_top⟩
    let μ' : FiniteMeasure X := ⟨μ, this⟩
    refine ⟨μ', ?_, Set.mem_iInter₂.2 fun p hp => ?_⟩
    · change μ'.mass ≤ C
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      exact hμC
    · obtain ⟨⟨g, hg0, hg1⟩, hpg⟩ : ∃ g : T p.1, p.2 = g := ⟨p.2, rfl⟩
      change 1 ≤ ∫ x, (p.2 : C(X, ℝ)) x ∂μ
      rw [hpg]
      have h1 : 1 ≤ μ.real (U p.1) := by
        have h2 := hμ p.1 (mem_image_of_mem _ hp)
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono (measure_ne_top _ _) h2
      calc (1 : ℝ) ≤ ∫ x, (U p.1).indicator (fun _ => 1) x ∂μ := by
            rwa [integral_indicator_const _ (hU _).measurableSet, smul_eq_mul, mul_one]
        _ ≤ ∫ x, g x ∂μ := by
            refine integral_mono ((integrable_const 1).indicator (hU _).measurableSet)
              (hint μ g) fun x => ?_
            by_cases hx : x ∈ U p.1
            · simpa [hx] using hg1 x hx
            · simpa [hx] using hg0 x
  -- a regular measure with the same integrals
  obtain ⟨ν, hνr, hνf, hν⟩ := Measure.exists_regular_eq_of_compactSpace (μ : Measure X)
  have hν' : ∀ g : C(X, ℝ), ∫ x, g x ∂(μ : Measure X) = ∫ x, g x ∂ν := fun g =>
    hν (BoundedContinuousFunction.mkOfCompact g)
  refine ⟨ν, hνr, fun i => ?_, ?_⟩
  · rw [(U i).measure_eq_iInf_isOpen]
    refine le_iInf₂ fun V hUV => le_iInf fun hV => ?_
    obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl (hU i)
      (Set.disjoint_compl_left_iff_subset.2 hUV)
    have h1 : 1 ≤ ∫ x, g x ∂(μ : Measure X) := Set.mem_iInter.1 hμ
      ⟨i, g, fun x => (hg x).1, fun x hx => (hg1 hx).ge⟩
    rw [hν'] at h1
    have h2 : ∫ x, g x ∂ν ≤ ν.real V := by
      calc ∫ x, g x ∂ν ≤ ∫ x, V.indicator (fun _ => 1) x ∂ν := by
            refine integral_mono (hint ν g) ((integrable_const 1).indicator hV.measurableSet)
              fun x => ?_
            by_cases hx : x ∈ V
            · simpa [hx] using (hg x).2
            · simpa [hx] using (hg0 hx).le
        _ = ν.real V := by
            rw [integral_indicator_const _ hV.measurableSet, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact h1.trans h2
  · have h1 := hν' 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
    change ENNReal.ofReal (ν.real Set.univ) ≤ C
    rw [← h1, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_le_coe]
    exact hμC

/-- **Duality in compact spaces** (G. Kalai, J. Matoušek): for every family of closed sets in a
compact Hausdorff space the supremum `ν*` of the total weights of the fractional packings, with
weights on finitely many sets, is the infimum `τ*` of the total masses of the Borel measures for
which all sets have measure at least `1`. -/
theorem fractionalPackingNumber_eq_measureTransversalNumber (hU : ∀ i, IsClosed (U i)) :
    fractionalPackingNumber U = measureTransversalNumber U := by
  refine le_antisymm
    (fractionalPackingNumber_le_measureTransversalNumber fun i => (hU i).measurableSet) ?_
  by_cases h : fractionalPackingNumber U = ∞
  · rw [h]
    exact le_top
  · obtain ⟨μ, -, hμ, hμC⟩ := exists_regular_measure hU (ENNReal.coe_toNNReal h).ge
    rw [ENNReal.coe_toNNReal h] at hμC
    exact (iInf₂_le μ hμ).trans hμC

/-- **The infimum `τ*` is attained** if it is finite: for closed sets in a compact Hausdorff space
with `ν* < ∞` there is a regular measure `μ` with `μ(X) = ν*` such that all sets have measure at
least `1`. -/
theorem exists_regular_measure_univ_eq (hU : ∀ i, IsClosed (U i))
    (h : fractionalPackingNumber U ≠ ∞) :
    ∃ μ : Measure X, μ.Regular ∧ (∀ i, 1 ≤ μ (U i)) ∧
      μ Set.univ = fractionalPackingNumber U := by
  obtain ⟨μ, hμr, hμ, hμC⟩ := exists_regular_measure hU (ENNReal.coe_toNNReal h).ge
  rw [ENNReal.coe_toNNReal h] at hμC
  refine ⟨μ, hμr, hμ, le_antisymm hμC ?_⟩
  rw [fractionalPackingNumber_eq_measureTransversalNumber hU]
  exact iInf₂_le μ hμ

end Compact

end TopComb.Piercing
