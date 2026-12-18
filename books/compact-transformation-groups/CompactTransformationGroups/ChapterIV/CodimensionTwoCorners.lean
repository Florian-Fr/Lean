module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.CodimensionTwoCorners

/-!
# Actions with orbits of codimension two: the corners of the boundary

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section IV.8 (p. 207): the sentence after Proposition IV.8.3 (`C*` is discrete) and
Lemma IV.8.4.

Encodings. As for Proposition IV.8.3: a compact Lie group `G` (`LieGroup I ∞ G`) acts
continuously and locally smoothly on a topological `n`-manifold `M` (Hausdorff, second countable,
with charts to `ℝⁿ`), with connected orbit space `M* = M/G`; `H` is a principal isotropy group and
`d = dim G/H` is the dimension of the principal orbits, so that `d = n - 2` is `n = d + 2`. The
boundary `∂M*` of the `2`-manifold `M*` is `TopComb.manifoldBoundary M* 1`, and `SE*` is the image
of the special exceptional orbits. The type of an orbit is its orbit type
(`TopComb.orbitStructure`, the conjugacy class of its isotropy groups), and `C*`
(`TopComb.orbitTypeCorners`) is the set of points `x* ∈ ∂M*` such that every neighbourhood of `x*`
contains a point of `∂M*` whose type differs from that of `x*`. The dimension of an orbit `G(y)`
is the covering dimension of `G(y) ⊆ M`, and "nearby orbits" are the orbits in some neighbourhood
of `x*` in `M*`.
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

/-- **`C*` is discrete** (p. 207). If `d = n - 2`, the set `C*` of the points `x* ∈ ∂M*` such that
the type of the orbits in `∂M*` near `x*` is not constant is discrete. -/
theorem remark_IV_8_corners (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hn : n = d + 2) :
    DiscreteTopology (orbitTypeCorners G M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn' : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM hn' hH hd
  rw [show n - d = 2 by omega] at hD
  exact discreteTopology_orbitTypeCorners hG hM hD

/-- **Lemma IV.8.4** (p. 207). If `d = n - 2` and `x* ∈ C* − cl(SE*)`, then the dimension of the
orbit `x*` is strictly smaller than that of any other nearby orbit. -/
theorem lemma_IV_8_4 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hn : n = d + 2) {x : M}
    (hx : Quotient.mk (orbitRel G M) x ∈ orbitTypeCorners G M \
      closure (Quotient.mk (orbitRel G M) '' {y : M | IsSpecialExceptionalOrbit G y})) :
    ∃ U ∈ 𝓝 (Quotient.mk (orbitRel G M) x), ∀ y : M, Quotient.mk (orbitRel G M) y ∈ U →
      Quotient.mk (orbitRel G M) y ≠ Quotient.mk (orbitRel G M) x →
        coveringDim (orbit G x) < coveringDim (orbit G y) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : Nonempty M := ⟨x⟩
  have hn' : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have hD := dense_isLocallyEuclideanAt_orbitSpace hG hM hn' hH hd
  rw [show n - d = 2 by omega] at hD
  exact coveringDim_orbit_lt_of_mem_orbitTypeCorners hG hM hD hx.1 hx.2

end CompactTransformationGroups
