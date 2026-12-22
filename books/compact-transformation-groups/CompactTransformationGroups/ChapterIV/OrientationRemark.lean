module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.FixedStratumIntegral

/-!
# The remark after Proposition IV.3.9 over `ℤ`

Statement of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): the integral part of the remark after Proposition IV.3.9 (p. 185).

Encodings, as in `CompactTransformationGroups/ChapterIV/OrientationOrbits.lean`. A compact Lie
group is a compact group with a smooth structure `LieGroup I ∞ G` modelled on a
finite-dimensional real space `E`. `M` is a topological `n`-manifold: a Hausdorff, second
countable space with charts to `ℝⁿ`, on which `G` acts continuously and locally smoothly
(`TopComb.IsLocallySmooth`). `M^K` is `MulAction.fixedPoints K M`, `G(M^K)` is
`(univ : Set G) • MulAction.fixedPoints K M`, and `M_(K)` is `TopComb.pointsOfType G K`. "`U` is a
`k`-manifold" is `TopComb.Cech.IsLocallyEuclidean k U`, "`U` is open in `A`" is the openness of
`U` in the subspace topology of `A`, and "nonorientable" is `¬ TopComb.Cech.IsOrientable ℤ k U`
(Čech orientation over `ℤ`). `Ȟᵏ(A⁺, ∞; ℤ)` is
`TopComb.Cech.cohomology PUnit.{1} (OnePoint A) {∞} TopComb.Cech.intCoeff k`, and "contains
`2`-torsion" means that it has an element `c ≠ 0` with `2 • c = 0`.

* The remark after IV.3.9, over `ℤ`: `remark_IV_3_9_integral`.
-/

@[expose] public section

open Set MulAction TopComb Pointwise

open scoped ContDiff

namespace CompactTransformationGroups

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M] [ContinuousSMul G M]

include I n

/-- **Remark after Proposition IV.3.9** (p. 185, the statement over `ℤ`). Let `K` be a subgroup
of `G`, let `A` be a closed set containing `G(M^K)`, and let `U` be a `k`-manifold which is an
open subset of `A` with `U ⊆ A ∩ M_(K)`. If `U` is nonorientable, then `Ȟᵏ(A⁺, ∞; ℤ)` contains
`2`-torsion. -/
theorem remark_IV_3_9_integral (hM : IsLocallySmooth G M) (K : Subgroup G) {A : Set M}
    (hA : IsClosed A) (hKA : (univ : Set G) • fixedPoints K M ⊆ A) {U : Set M}
    (hUK : U ⊆ A ∩ pointsOfType G K) (hU : IsOpen (Subtype.val ⁻¹' U : Set A)) {k : ℕ}
    (hUk : Cech.IsLocallyEuclidean k U) (hUo : ¬ Cech.IsOrientable ℤ k U) :
    ∃ c : Cech.cohomology PUnit.{1} (OnePoint A) {OnePoint.infty} Cech.intCoeff.{u} k,
      c ≠ 0 ∧ 2 • c = 0 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact exists_two_torsion_cohomology_of_subset I hM K hA
    ((univ_smul_fixedPoints_eq K).symm.subset.trans hKA) hU (fun x hx => (hUK hx).2) hUk hUo

end CompactTransformationGroups
