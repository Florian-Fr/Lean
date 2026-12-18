module

public import TopComb.CompactLie.LieBridge
public import TopComb.Dimension.OrbitSpace

/-!
# Exercises for Chapter II

Statements of exercises of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Chapter II (pp. 112–114).

Encodings. As in Section 9, a compact Lie group is a compact group with a smooth structure
`LieGroup I ∞ G` modelled on a finite-dimensional real space `E`; `X/G` is
`MulAction.orbitRel.Quotient G X`, and the orbit types occurring in `X` are the values of
`TopComb.orbitTypeOf G : X → OrbitType G`. A separable metric space is a metrizable separable
space. Dimension is the Lebesgue covering dimension `coveringDim` of the vendored PaperLib (a value
in `WithBot ℕ∞`). Exercise II.3 is stated for `G`-spaces with finitely many orbit types.
-/

@[expose] public section

open Set MulAction TopComb TopologicalSpace

open scoped ContDiff

namespace CompactTransformationGroups

/-- **Exercise II.3** (p. 112), for finitely many orbit types. If `X` is a separable metric
`G`-space, `G` compact Lie, with finitely many orbit types, then `dim X/G ≤ dim X`. -/
theorem exercise_II_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
    [CompactSpace G] {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    coveringDim (orbitRel.Quotient G X) ≤ coveringDim X :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  coveringDim_orbitRel_quotient_le (isFiniteDimRealLieGroup_of_lieGroup I G) hfin.countable

end CompactTransformationGroups
