module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.FixedStratumCohomology
public import TopComb.TransformationGroups.PrincipalOrbitOrientation

/-!
# Top classes of `G(M^K)` and orientability of orbits: Propositions IV.3.9 and IV.3.11

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Proposition IV.3.9 (p. 184), the remark after it (p. 185, over `ℤ₂`), and Proposition
IV.3.11 (p. 185).

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`. `M` is a topological `n`-manifold: a Hausdorff,
second countable space with charts to `ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), on which
`G` acts continuously and locally smoothly (`TopComb.IsLocallySmooth`), with `M/G` connected (the
standing assumption of Section IV.3). `G` and `M` lie in the same universe, as the orbits of `G`
are compared with open sets of `M` in Čech cohomology.

Orientation is the Čech orientation `TopComb.Cech.IsOrientable R k X`: compatible generators
of `Ȟᵏ(X⁺, X⁺ − U; R)` over the open `k`-cells `U` of a space `X` that is locally Euclidean of
dimension `k` (`TopComb.Cech.IsLocallyEuclidean k X`, every point lies in an open subset
homeomorphic to `ℝᵏ`). "Orientable" is orientability over `ℤ`. An orbit `G(x)` is a subspace of
`M`; it is locally Euclidean of some dimension `k` (`G(x) ≅ G/G_x`), and its orientability is
stated in that dimension. Principal orbits are `TopComb.IsPrincipalOrbit`; a special exceptional
orbit (p. 185) is `TopComb.IsSpecialExceptionalOrbit`: an exceptional orbit with a linear slice
in which the fixed set of the isotropy group has codimension `1`.

For Proposition IV.3.9, `M^K` is the fixed set `MulAction.fixedPoints K M`, `G(M^K)` is
`(univ : Set G) • MulAction.fixedPoints K M`, `M_(K)` is `TopComb.pointsOfType G K` (the points
whose isotropy group is conjugate to `K`), and its dimension is the covering dimension
`coveringDim`. `Ȟᵏ(A⁺, ∞; ℤ₂)` is the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} (OnePoint A) {∞} (TopComb.Smith.fieldCoeff (ZMod 2)) k` of the
one-point compactification `OnePoint A` of a subspace `A` relative to the point at infinity. In
the remark, "`U` is a `k`-manifold" is `TopComb.Cech.IsLocallyEuclidean k U` with `U` nonempty
(`U` is Hausdorff and second countable as a subspace of `M`), and "`U` is open in `A`" is the
openness of `U` in the subspace topology of `A`.
-/

@[expose] public section

open Set MulAction TopComb Pointwise

open scoped ContDiff

namespace CompactTransformationGroups

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Proposition IV.3.11** (p. 185). Let the compact Lie group `G` act locally smoothly on the
`n`-manifold `M` with `M/G` connected. If `M` is orientable, then principal orbits are
orientable. If `M` is orientable and the principal orbits are connected, then the special
exceptional orbits are nonorientable. -/
theorem proposition_IV_3_11 {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] (hMo : Cech.IsOrientable ℤ n M) :
    (∀ x : M, IsPrincipalOrbit G x →
      ∃ k, Cech.IsLocallyEuclidean k (orbit G x) ∧ Cech.IsOrientable ℤ k (orbit G x)) ∧
    ((∀ y : M, IsPrincipalOrbit G y → IsConnected (orbit G y)) →
      ∀ x : M, IsSpecialExceptionalOrbit G x →
        ∃ k, Cech.IsLocallyEuclidean k (orbit G x) ∧ ¬Cech.IsOrientable ℤ k (orbit G x)) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have hMe : Cech.IsLocallyEuclidean n M := Cech.isLocallyEuclidean_of_chartedSpace
  refine ⟨fun x hx => ?_, fun hconn x hx => ?_⟩
  · obtain ⟨k, hk⟩ := exists_isLocallyEuclidean_orbit hG x
    exact ⟨k, hk, hx.isOrientable_orbit hG hM hMe hMo hk⟩
  · obtain ⟨k, hk⟩ := exists_isLocallyEuclidean_orbit hG x
    exact ⟨k, hk, hx.not_isOrientable_orbit hG hM hMe hMo two_ne_zero
      (fun y hy => (hconn y hy).isPreconnected) hk⟩

section FixedStratum

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I n

/-- **Proposition IV.3.9** (p. 184). Let `K` be a subgroup of `G` and suppose that `M_(K)` has
dimension `k`. Then `Ȟᵏ(G(M^K)⁺, ∞; ℤ₂) ≠ 0`. -/
theorem proposition_IV_3_9 (hM : IsLocallySmooth G M) (K : Subgroup G) {k : ℕ}
    (hk : coveringDim (pointsOfType G K : Set M) = k) :
    Nontrivial (Cech.cohomology PUnit.{1} (OnePoint ((univ : Set G) • fixedPoints K M : Set M))
      {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod 2)) k) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  exact nontrivial_cohomology_zmod_two_univ_smul_fixedPoints I hM K hk

/-- **Remark after Proposition IV.3.9** (p. 185, the statement over `ℤ₂`). Let `K` be a subgroup
of `G`, let `A` be a closed set containing `G(M^K)`, and let `U` be a nonempty `k`-manifold which
is an open subset of `A` with `U ⊆ A ∩ M_(K)`. Then `Ȟᵏ(A⁺, ∞; ℤ₂) ≠ 0`. -/
theorem remark_IV_3_9 (hM : IsLocallySmooth G M) (K : Subgroup G) {A : Set M}
    (hA : IsClosed A) (hKA : (univ : Set G) • fixedPoints K M ⊆ A) {U : Set M}
    (hUK : U ⊆ A ∩ pointsOfType G K) (hU : IsOpen (Subtype.val ⁻¹' U : Set A)) {k : ℕ}
    (hUk : Cech.IsLocallyEuclidean k U) (hUne : U.Nonempty) :
    Nontrivial (Cech.cohomology PUnit.{1} (OnePoint A) {OnePoint.infty}
      (Smith.fieldCoeff.{0, u} (ZMod 2)) k) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨x₀, hx₀⟩ := hUne
  refine nontrivial_cohomology_zmod_two_of_subset I hM K hA
    ((univ_smul_fixedPoints_eq K).symm.subset.trans hKA) hU (fun x hx => (hUK hx).2) hx₀ ?_
  exact Cech.isLocallyEuclidean_iff.1 hUk ⟨x₀, hx₀⟩

end FixedStratum

end CompactTransformationGroups
