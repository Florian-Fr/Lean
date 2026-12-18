module

public import TopComb.Cech.FullRel

/-!
# Chapter III, Section 6: the pairs `(K(𝒰|A), K(𝒰|B))` in the limit

Bredon, *Introduction to Compact Transformation Groups*, p. 139, the statement after Lemma III.6.4.
For subsets `B ⊆ A` of `X` and a covering `𝒰` of `X`, the cohomology of the pair of subcomplexes
`(K(𝒰|A), K(𝒰|B))` of the nerve is computed from the chains of `(K(𝒰), K(𝒰|B))` on the faces of
`K(𝒰|A)` (`TopComb.Smith.tripleChainComplex`); `TopComb.Cech.cohomologyInDiagram G X k hBA M n`
is the diagram `𝒰 ↦ Hⁿ(K(𝒰|A), K(𝒰|B); M)` over the `G`-coverings of `X` (`k = rel`), or
`𝒰 ↦ Hⁿ(K̄(𝒰|A), K̄(𝒰|B); M)` (`k = full`), and
`TopComb.Cech.cohomologyInDiagramFullToRel` is the map of diagrams induced by the inclusions of
pairs. Coverings of `X` are `G`-coverings for the trivial group `PUnit`; a paracompact space is a
paracompact Hausdorff space. The coefficients are a module `M` over a commutative ring; the limit
is taken in cohomology.

* The statement after Lemma III.6.4: `remark_III_6_4`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopComb TopComb.Cech

namespace CompactTransformationGroups

universe u v

/-- **The statement after Lemma III.6.4** (p. 139). Let `X` be paracompact and let `A ⊇ B` be
closed subsets of `X`. Then, for coverings `𝒰` of `X`, the inclusions of pairs
`(K(𝒰|A), K(𝒰|B)) → (K̄(𝒰|A), K̄(𝒰|B))` induce isomorphisms in the limit on the cohomology of
these simplicial pairs: `lim→ Hⁿ(K̄(𝒰|A), K̄(𝒰|B); M) ≅ lim→ Hⁿ(K(𝒰|A), K(𝒰|B); M)`. -/
theorem remark_III_6_4 {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    {A B : Set X} (_hA : IsClosed A) (_hB : IsClosed B) (hBA : B ⊆ A) {R : Type v}
    [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) :
    IsIso (colimMap (cohomologyInDiagramFullToRel PUnit.{1} hBA M n)) :=
  isIso_colimMap_cohomologyInDiagramFullToRel PUnit.{1} hBA M n

end CompactTransformationGroups
