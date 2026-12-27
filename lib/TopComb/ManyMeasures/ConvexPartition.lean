module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TopComb.PowerDiagrams.EqualMeasurePartition

/-!
# Convex partitions of a vector space

A *convex partition* of a real normed space `E` is a family of closed convex sets with nonempty
interiors that cover `E` and have pairwise disjoint interiors (`IsConvexPartition`; Definition 1.1
of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part from many measures*,
arXiv:1710.05118).

* `IsConvexPartition.comp_equiv`: the parts can be reindexed.
* `isConvexPartition_of_equalMeasurePartition`: a partition into closed convex sets of equal measure
  is a convex partition if the measure is absolutely continuous with respect to the Lebesgue
  measure and not zero.
-/

@[expose] public section

open MeasureTheory Set

namespace TopComb.ManyMeasures

variable {ι κ E : Type*} [NormedAddCommGroup E]

/-- A *convex partition* of `E`: closed convex sets with nonempty interiors that cover `E` and have
pairwise disjoint interiors (Definition 1.1 of arXiv:1710.05118). -/
structure IsConvexPartition [NormedSpace ℝ E] (C : ι → Set E) : Prop where
  isClosed : ∀ i, IsClosed (C i)
  convex : ∀ i, Convex ℝ (C i)
  interior_nonempty : ∀ i, (interior (C i)).Nonempty
  iUnion_eq : ⋃ i, C i = univ
  disjoint_interior : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))

/-- The parts of a convex partition can be reindexed. -/
theorem IsConvexPartition.comp_equiv [NormedSpace ℝ E] {C : ι → Set E} (hC : IsConvexPartition C)
    (e : κ ≃ ι) : IsConvexPartition (C ∘ e) where
  isClosed _ := hC.isClosed _
  convex _ := hC.convex _
  interior_nonempty _ := hC.interior_nonempty _
  iUnion_eq := (e.surjective.iUnion_comp C).trans hC.iUnion_eq
  disjoint_interior _ _ h := hC.disjoint_interior (e.injective.ne h)

/-- A partition into closed convex sets of equal measure is a convex partition if the measure is
absolutely continuous and not zero. -/
theorem isConvexPartition_of_equalMeasurePartition {ι : Type*} [Fintype ι] {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume) (hμ₀ : μ ≠ 0)
    (P : EqualMeasurePartition μ ι) : IsConvexPartition P.cell where
  isClosed := P.isClosed_cell
  convex := P.convex_cell
  interior_nonempty i := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h0 : volume (P.cell i) = 0 := by
      rw [← measure_congr
        (interior_ae_eq_of_null_frontier ((P.convex_cell i).addHaar_frontier volume)), h,
        measure_empty]
    have h1 := P.measure_cell i
    rw [hμ h0, eq_comm, ENNReal.div_eq_zero_iff] at h1
    exact h1.elim (fun h => hμ₀ (Measure.measure_univ_eq_zero.mp h)) (ENNReal.natCast_ne_top _)
  iUnion_eq := P.iUnion_cell
  disjoint_interior := P.disjoint_interior

end TopComb.ManyMeasures
