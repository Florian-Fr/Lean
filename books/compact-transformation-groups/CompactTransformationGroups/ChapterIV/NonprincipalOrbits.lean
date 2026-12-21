module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.NonprincipalConnected

/-!
# Components of `B ∪ E`: Lemma IV.7.1 and Theorem IV.7.2

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Lemma IV.7.1 and Theorem IV.7.2 (p. 201).

Encodings, as in Sections IV.3 and IV.5. `G` is a compact Lie group (`LieGroup I ∞ G`,
`CompactSpace G`) acting continuously and locally smoothly (`TopComb.IsLocallySmooth`) on an
`n`-manifold `M` (a Hausdorff, second countable space with charts to `ℝⁿ`). A maximal torus of
`G` is `TauCeti.Lie.IsMaximalTorus T'` (a maximal compact connected commutative subgroup), and
`N(T')` is `Subgroup.normalizer (T' : Set G)`. A `p`-group `P ⊆ G` is a finite subgroup with
`IsPGroup p P`; "`P` is conjugate to a subgroup of `N(T')`" is `g P g⁻¹ ⊆ N(T')` for some `g`.
"`M` is acyclic over the integers" is `TopComb.Cech.IsAcyclic M`: `M` is nonempty and `M → pt`
induces isomorphisms in integral Čech cohomology. A stationary point is a point `x₀` with
`g x₀ = x₀` for all `g`. "The principal isotropy subgroup has nonmaximal rank in `G`" is stated
for the isotropy group `G_x` of a point `x` on a principal orbit (`TopComb.IsPrincipalOrbit`),
with the rank `TopComb.lieRank` (the dimension of a maximal torus): `rank G_x < rank G`; the
principal isotropy groups are conjugate, so this does not depend on `x`. `B ∪ E` is the set of
points of `M` on singular or exceptional orbits (`TopComb.IsSingularOrbit`,
`TopComb.IsExceptionalOrbit`), and "connected" is `IsPreconnected` (`B ∪ E` is empty when `G`
acts trivially).
-/

@[expose] public section

open Set MulAction TopComb TauCeti.Lie

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Lemma IV.7.1** (p. 201). Let `G` be a compact Lie group and `T'` a maximal torus of `G`.
If `P ⊆ G` is any `p`-group, then `P` is conjugate to a subgroup of `N(T')`. -/
theorem lemma_IV_7_1 {p : ℕ} [Fact p.Prime] {T' : Subgroup G} (hT' : IsMaximalTorus T')
    {P : Subgroup G} [Finite P] (hP : IsPGroup p P) :
    ∃ g : G, P.map (MulAut.conj g).toMonoidHom ≤ Subgroup.normalizer (T' : Set G) :=
  exists_map_conj_le_normalizer_of_isPGroup (isFiniteDimRealLieGroup_of_lieGroup I G) hT' hP

include I in
/-- **Theorem IV.7.2** (p. 201). Let the compact Lie group `G` act locally smoothly on the
`n`-manifold `M`. Let `M` be acyclic over the integers (e.g., `M = ℝⁿ`) and assume either that
a stationary point exists for `G` on `M` or that the principal isotropy subgroup has nonmaximal
rank in `G`. Then `B ∪ E` is connected. -/
theorem theorem_IV_7_2 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M) (hacyc : Cech.IsAcyclic M)
    (h : (∃ x₀ : M, ∀ g : G, g • x₀ = x₀) ∨
      ∃ x : M, IsPrincipalOrbit G x ∧ lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    IsPreconnected {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact isPreconnected_singular_union_exceptional (isFiniteDimRealLieGroup_of_lieGroup I G) hM
    (n := n) hacyc.forall_isModCohomologyDisk h

end CompactTransformationGroups
