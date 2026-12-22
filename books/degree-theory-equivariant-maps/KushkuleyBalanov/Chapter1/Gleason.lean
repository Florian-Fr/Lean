module

public import KushkuleyBalanov.Chapter1.Actions
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.LieRank

/-!
# Chapter 1, §1.1.1. Compact Lie groups

A torus in a compact Lie group is a compact connected commutative subgroup
(`TauCeti.Lie.IsTorus`). The rank of a closed subgroup is `TopComb.lieRank`,
the dimension of a maximal torus.
-/

@[expose] public section

open MulAction TopComb
open scoped ContDiff

namespace KushkuleyBalanov

variable {G : Type*} [Group G] in
/-- Maximal rank means equality with the rank of the ambient group. -/
def HasMaximalRank [TopologicalSpace G] (H : Subgroup G) : Prop :=
  lieRank H = lieRank (⊤ : Subgroup G)

/-- **Lemma 1.1** (Gleason, p. 15). If every orbit of the compact Lie group has
type `(H)`, the projection to the orbit space is a bundle with fiber `G/H`.
The charts are equivariant, with structure group `W(H)` acting by right translation. -/
theorem lemma_1_1 {E M G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [CompletelyRegularSpace X] [T2Space X] {H : Subgroup G}
    (h : ∀ x : X, x ∈ orbitStratum X H) :
    IsStructureBundle (fun (q : G ⧸ H) (k : WeylGroup H) => rightTranslate k q)
      (Quotient.mk (orbitRel G X)) (orbitCharts G X H) :=
  isStructureBundle_orbitMap_of_lieGroup I fun x =>
    orbitTypeOf_eq_mk_iff_isOrbitOfType.mp (h x)

end KushkuleyBalanov
