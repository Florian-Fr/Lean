module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TopComb.Piercing.Duality

/-!
# Fractional transversals of infinite families

For infinite families of sets the duality between fractional transversals and fractional matchings
needs compactness, and weights on finitely many points do not suffice.

* `TopComb.Piercing.not_forall_one_le_measure_Ici`: for the intervals `[i, ∞)`, `i ∈ ℕ`, there is no
  finite measure on the line, and so no fractional transversal, that gives every interval at least
  the weight `1`. Every fractional matching has total weight at most `1`, because finitely many
  intervals have a common point.
* `TopComb.Piercing.sum_le_one_div_of_le_measureReal`: for sets of measure at least `c` for a
  probability measure, every fractional matching has total weight at most `1 / c`.
* `TopComb.Piercing.exists_isCompact_subset_diff_volume_eq`: for every finite set `N` there is a
  compact set in `[0, 1]` of Lebesgue measure `1 / 2` that is disjoint from `N`. So the family of
  the compact subsets of `[0, 1]` of measure `1 / 2` has no fractional transversal with weights on
  finitely many points, although the fractional matchings have total weight at most `2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.1.
-/

@[expose] public section

open Finset MeasureTheory

namespace TopComb.Piercing

/-- No finite measure on the line gives all the intervals `[i, ∞)`, `i ∈ ℕ`, at least the measure
`1`. -/
theorem not_forall_one_le_measure_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ¬ ∀ i : ℕ, 1 ≤ μ (Set.Ici (i : ℝ)) := by
  intro h
  have h1 : (⋂ i : ℕ, Set.Ici (i : ℝ)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact absurd (Set.mem_iInter.1 hx n) (not_le.2 hn)
  have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := fun i : ℕ => Set.Ici (i : ℝ))
    (fun i => measurableSet_Ici.nullMeasurableSet)
    (fun i j hij => Set.Ici_subset_Ici.2 (Nat.cast_le.2 hij)) ⟨0, measure_ne_top _ _⟩
  rw [h1, measure_empty] at h2
  exact absurd (ge_of_tendsto' h2 h) (by simp)

open scoped Classical in
/-- Let `ψ` be nonnegative weights on finitely many measurable sets of measure at least `c > 0`, for
a probability measure. If for every point the sets that contain it have total weight at most `1`,
then the total weight is at most `1 / c`. -/
theorem sum_le_one_div_of_le_measureReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) {ψ : Set X →₀ ℝ} (hψ : 0 ≤ ψ)
    (hm : ∀ S ∈ ψ.support, MeasurableSet S ∧ c ≤ μ.real S)
    (h : ∀ x, ∑ S ∈ ψ.support with x ∈ S, ψ S ≤ 1) : ∑ S ∈ ψ.support, ψ S ≤ 1 / c := by
  have hint : ∀ S ∈ ψ.support, Integrable (S.indicator fun _ => ψ S) μ := fun S hS =>
    (integrable_const _).indicator (hm S hS).1
  rw [le_div_iff₀ hc]
  calc (∑ S ∈ ψ.support, ψ S) * c ≤ ∑ S ∈ ψ.support, ∫ x, S.indicator (fun _ => ψ S) x ∂μ := by
        rw [sum_mul]
        refine sum_le_sum fun S hS => ?_
        rw [integral_indicator_const _ (hm S hS).1, smul_eq_mul, mul_comm (μ.real S)]
        exact mul_le_mul_of_nonneg_left (hm S hS).2 (hψ S)
    _ = ∫ x, ∑ S ∈ ψ.support, S.indicator (fun _ => ψ S) x ∂μ := (integral_finsetSum _ hint).symm
    _ ≤ ∫ _x, 1 ∂μ := by
        refine integral_mono (integrable_finsetSum _ hint) (integrable_const _) fun x => ?_
        refine le_trans (le_of_eq ?_) (h x)
        rw [sum_filter]
        exact sum_congr rfl fun S _ => by simp [Set.indicator_apply]
    _ = 1 := by simp

/-- For every finite set `N` of real numbers there is a compact subset of `[0, 1]` of Lebesgue
measure `1 / 2` that is disjoint from `N`. -/
theorem exists_isCompact_subset_diff_volume_eq {N : Set ℝ} (hN : N.Finite) :
    ∃ K, IsCompact K ∧ K ⊆ Set.Icc 0 1 \ N ∧ volume K = 1 / 2 := by
  -- a compact set of measure more than `1 / 2`
  have hU : IsOpen (Set.Ioo (0 : ℝ) 1 \ N) := isOpen_Ioo.sdiff hN.isClosed
  have hUv : volume (Set.Ioo (0 : ℝ) 1 \ N) = 1 := by
    rw [measure_sdiff_null (hN.measure_zero volume), Real.volume_Ioo]
    simp
  obtain ⟨K, hKU, hK, hKv⟩ := hU.exists_lt_isCompact (μ := volume) (r := 1 / 2) (by
    rw [hUv, one_div]
    exact ENNReal.inv_lt_one.2 (by norm_num))
  have hKt : volume K ≠ ⊤ := hK.measure_lt_top.ne
  -- cut it off at a suitable point
  let f : ℝ → ℝ := fun t => volume.real (K ∩ Set.Iic t)
  have hfin (t : ℝ) : volume (K ∩ Set.Iic t) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left hKt
  have hf : Continuous f := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun s t => ?_)
    have h1 : K ∩ Set.Iic s ⊆ K ∩ Set.Iic t ∪ Set.Icc t s := by
      rintro x ⟨hx, hxs⟩
      rcases le_total x t with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨h, hxs⟩
    refine (measureReal_mono h1 (measure_union_ne_top (hfin t) (by simp))).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
    rw [Real.volume_real_Icc, Real.dist_eq]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h0 : f 0 = 0 := by
    have h1 : K ∩ Set.Iic 0 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => not_le.2 (hKU hx.1).1.1 hx.2
    simp only [f, h1, measureReal_empty]
  have h1 : 1 / 2 ≤ f 1 := by
    have h2 : K ∩ Set.Iic 1 = K := Set.inter_eq_left.2 fun x hx => (hKU hx).1.2.le
    simp only [f, h2, measureReal_def]
    have h3 := (ENNReal.toReal_lt_toReal (by simp) hKt).2 hKv
    simpa using h3.le
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    ⟨h0.le.trans (by norm_num), h1⟩
  refine ⟨K ∩ Set.Iic t, hK.inter_right isClosed_Iic, fun x hx =>
    ⟨Set.Ioo_subset_Icc_self (hKU hx.1).1, (hKU hx.1).2⟩, ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin t), ← measureReal_def]
  change ENNReal.ofReal (f t) = _
  rw [ht, one_div, ENNReal.ofReal_inv_of_pos two_pos]
  simp

end TopComb.Piercing
