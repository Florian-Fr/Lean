module

public import TopComb.Piercing.CompactDuality

/-!
# Chapter 10: Fractional transversals and packings in compact spaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.1, pp. 234–235.

For an arbitrary family of sets `U i`, `i ∈ ι`, a fractional packing has nonzero weights on finitely
many of the sets only, and a fractional transversal is a Borel measure `μ` with `μ(U i) ≥ 1` for all
`i`. The numbers `ν*` and `τ*` have values in `[0, ∞]`.
-/

public section

open Finset MeasureTheory TopComb.Piercing
open scoped ENNReal NNReal

namespace LecturesOnDiscreteGeometry

variable {ι X : Type*}

open scoped Classical in
/-- **Fractional numbers of infinite families** (pp. 234–235). For a family of nonempty sets `ν*` is
the supremum of the total weights `∑ ψ(i)` over all functions `ψ` with values in `[0, 1]` and
finitely many nonzero values such that for each point the weights of the sets that contain it have
the sum at most `1`. The number `τ*` is the infimum of `μ(X)` over all measures `μ` with
`μ(U i) ≥ 1` for all `i`, that is, over all Borel measures if `X` has the Borel `σ`-algebra. -/
theorem page_234_infinite_families [MeasurableSpace X] {U : ι → Set X}
    (hU : ∀ i, (U i).Nonempty) :
    fractionalPackingNumber U = ⨆ (ψ : ι →₀ ℝ≥0) (_ : (∀ i, ψ i ≤ 1) ∧
        ∀ x, ∑ i ∈ ψ.support with x ∈ U i, ψ i ≤ 1), ((∑ i ∈ ψ.support, ψ i : ℝ≥0) : ℝ≥0∞) ∧
      measureTransversalNumber U = ⨅ (μ : Measure X) (_ : ∀ i, 1 ≤ μ (U i)), μ Set.univ := by
  refine ⟨iSup_congr fun ψ => iSup_congr_Prop ⟨fun h => ⟨fun i => ?_, h⟩, fun h => h.2⟩
    fun _ => rfl, rfl⟩
  by_cases hi : i ∈ ψ.support
  · obtain ⟨x, hx⟩ := hU i
    exact (single_le_sum (f := ψ) (fun _ _ => zero_le) (mem_filter.2 ⟨hi, hx⟩)).trans (h x)
  · rw [Finsupp.notMem_support_iff.1 hi]
    exact zero_le

/-- **Duality in compact spaces** (p. 235), a theorem of Kalai and Matoušek. Let `U i`, `i ∈ ι`, be
an arbitrary family of closed sets in a compact Hausdorff space. Then `ν* = τ*`. If this number is
finite, then it is the total mass of a regular Borel measure `μ` with `μ(U i) ≥ 1` for all `i`. -/
theorem page_235_compact_duality [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {U : ι → Set X} (hU : ∀ i, IsClosed (U i)) :
    fractionalPackingNumber U = measureTransversalNumber U ∧
      (measureTransversalNumber U ≠ ∞ → ∃ μ : Measure X, μ.Regular ∧ (∀ i, 1 ≤ μ (U i)) ∧
        μ Set.univ = measureTransversalNumber U) := by
  have h := fractionalPackingNumber_eq_measureTransversalNumber hU
  refine ⟨h, fun hne => ?_⟩
  rw [← h] at hne ⊢
  exact exists_regular_measure_univ_eq hU hne

end LecturesOnDiscreteGeometry
