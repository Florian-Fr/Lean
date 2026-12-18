module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.CodimensionTwo

/-!
# Actions with orbits of codimension two: Section IV.8

Statement of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Proposition IV.8.3 of Section IV.8 (p. 207).

Encodings. As in Sections IV.3 and IV.4: a compact Lie group `G` (`LieGroup I ∞ G`) acts
continuously and locally smoothly on a topological `n`-manifold `M` (Hausdorff, second countable,
with charts to `ℝⁿ`), with connected orbit space `M* = M/G`; `H` is a principal isotropy group and
`d = dim G/H` is the dimension of the principal orbits, so that `d = n - 2` is `n = d + 2`. The
orbit space is then a `2`-manifold with boundary (`TopComb.IsManifoldWithBoundaryOfDim M* 1`), with
boundary `TopComb.manifoldBoundary M* 1`. `B*` is the image in `M*` of the singular orbits
(`TopComb.IsSingularOrbit`) and `SE*` the image of the special exceptional orbits
(`TopComb.IsSpecialExceptionalOrbit`, p. 185: exceptional orbits with a linear slice in which the
fixed set of the isotropy group has codimension `1`).
-/

@[expose] public section

open Set MulAction TopComb Topology

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Proposition IV.8.3** (p. 207). If `d = n - 2`, then the boundary of the `2`-manifold `M*`
consists exactly of `B* ∪ cl(SE*)`. -/
theorem proposition_IV_8_3 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hn : n = d + 2) :
    IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) 1 ∧
      manifoldBoundary (orbitRel.Quotient G M) 1 =
        Quotient.mk (orbitRel G M) '' {x : M | IsSingularOrbit G x} ∪
          closure (Quotient.mk (orbitRel G M) '' {x : M | IsSpecialExceptionalOrbit G x}) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn' : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM hn' hH hd
  rw [show n - d = 2 by omega] at hD
  exact ⟨isManifoldWithBoundaryOfDim_orbitSpace_codimTwo hG hM hD,
    manifoldBoundary_eq_codimTwo hG hM hD⟩

end CompactTransformationGroups
