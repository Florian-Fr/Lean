module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TopComb.Convex.PositiveFractionSelection

/-!
# Chapter 9: The positive-fraction selection lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.5, pp. 228–229.
-/

public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

/-- **Theorem 9.5.1** (p. 228), the positive-fraction selection lemma. For every `d` there is a
constant `c > 0` such that for all finite sets `X 1, …, X (d + 1)` of the same size in `ℝ^d` there
are a point `a` and subsets `Z i ⊆ X i` with `|Z i| ≥ c |X i|` such that `a` lies in the convex hull
of every transversal of the sets `Z i`. The sets need not be disjoint, and their union need not be
in general position. -/
theorem theorem_9_5_1 (d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ X : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)), (∀ i j, #(X i) = #(X j)) →
      ∃ (a : EuclideanSpace ℝ (Fin d)) (Z : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))),
        (∀ i, Z i ⊆ X i) ∧ (∀ i, c * #(X i) ≤ #(Z i)) ∧
          ∀ z : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, z i ∈ Z i) →
            a ∈ convexHull ℝ (Set.range z) := by
  obtain ⟨c, hc, h⟩ := exists_positive_fraction_selection.{0, 0} d
  refine ⟨c, hc, fun X hX => ?_⟩
  let e : ∀ i, X i ≃ Fin #(X 0) := fun i => (X i).equivFinOfCardEq (hX i 0)
  let f : ∀ i, Fin #(X 0) ↪ EuclideanSpace ℝ (Fin d) := fun i =>
    (e i).symm.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨a, Z, hZ, ha⟩ := h (by simp) fun i v => f i v
  refine ⟨a, fun i => (Z i).map (f i), fun i x hx => ?_, fun i => ?_, fun z hz => ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_map.1 hx
    exact ((e i).symm v).2
  · rw [card_map, hX i 0]
    simpa using hZ i
  · choose v hv hvz using fun i => mem_map.1 (hz i)
    rw [← funext hvz]
    exact ha v hv

end LecturesOnDiscreteGeometry
