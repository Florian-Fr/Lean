module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ReductionPrincipal
public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.FixedTorusSphere
public import TopComb.TransformationGroups.FixedPrincipalOrbits

/-!
# Reduction to finite principal isotropy groups: Section IV.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.5.2 (p. 191), Theorem IV.5.3 (p. 194) and Corollary IV.5.4 (pp. 195–196).

Encodings, as in Section IV.3. `G` is a compact Lie group (`LieGroup I ∞ G`, `CompactSpace G`)
acting continuously and locally smoothly (`TopComb.IsLocallySmooth`) on an `n`-manifold `M` (a
Hausdorff, second countable space with charts to `ℝⁿ`) with `M/G` connected; `H` is a principal
isotropy group (`TopComb.IsPrincipalIsotropy`). A maximal torus `T` of the subgroup `H` is
encoded by `TopComb.IsMaximalTorusOf H T`: `T ≤ H` and `T`, viewed in `H`, is a maximal torus
of `H` (`TauCeti.Lie.IsMaximalTorus`, a maximal compact connected commutative subgroup). The
normalizer `N(T)` is `Subgroup.normalizer (T : Set G)`. The union `M₀^T` of the components of
`M^T` meeting `M_(H)` is `TopComb.principalFixedComponents G H T M`, an invariant set of
`N(T)`; the natural map `M₀^T/N(T) → M/G` sends the orbit `N(T)(x)` to `G(x)`. The set of
principal orbits of `N(T)` on `M₀^T` is the set of classes of points `x` with
`TopComb.IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x`, and similarly for `G` on `M`.

The rank of a closed subgroup `K` of `G` is `TopComb.lieRank K`, the largest covering dimension
of a torus contained in `K` (the dimension of a maximal torus of `K`); dimensions are covering
dimensions (`TopComb.coveringDim`, with value `⊥` on the empty space, which plays the part of the
book's convention `dim ∅ = -1`). An inequality `dim A ≤ n - d - r` with `r = rank G - rank H` is
stated as `dim A + d + rank G ≤ n + rank H`. A rational homology `n`-sphere is a compact
manifold which is a rational Čech cohomology `n`-sphere (`TopComb.Cech.IsRatCohomologySphere`).
Corollary IV.5.4 is stated for connected `G` (see the docstring of `corollary_IV_5_4`).
-/

@[expose] public section

open Set MulAction TopComb

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

section Manifold

include I in
/-- **Theorem IV.5.2** (p. 191). Let the compact Lie group `G` act locally smoothly on the
`n`-manifold `M` with `M/G` connected. Let `H` be a principal isotropy group and let `T` be a
maximal torus of `H`. Let `M₀^T` denote the union of those components of `M^T` which meet
`M_(H)`. Then the natural map `M₀^T/N(T) → M/G` is a homeomorphism which takes the set of
principal orbits for `N(T)` on `M₀^T` onto the set of principal orbits for `G` on `M`. -/
theorem theorem_IV_5_2 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H T : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hT : IsMaximalTorusOf H T) :
    ∃ e : orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T M)
        ≃ₜ orbitRel.Quotient G M,
      (∀ x : principalFixedComponents G H T M, e (Quotient.mk _ x) = Quotient.mk _ (x : M)) ∧
      e '' {q | ∃ x : principalFixedComponents G H T M, Quotient.mk _ x = q ∧
          IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x} =
        {q | ∃ y : M, Quotient.mk _ y = q ∧ IsPrincipalOrbit G y} :=
  ⟨fixedOrbitHomeomorph (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH hT,
    fixedOrbitHomeomorph_mk (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH hT,
    image_fixedOrbitHomeomorph_principal (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH hT⟩

include I in
/-- **Theorem IV.5.2, the homeomorphism** (p. 191). Let the compact Lie group `G` act locally
smoothly on the `n`-manifold `M` with `M/G` connected. Let `H` be a principal isotropy group and
let `T` be a maximal torus of `H`. Let `M₀^T` denote the union of those components of `M^T`
which meet `M_(H)`. Then the natural map `M₀^T/N(T) → M/G` is a homeomorphism. -/
theorem theorem_IV_5_2_homeomorph {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H T : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hT : IsMaximalTorusOf H T) :
    ∃ e : orbitRel.Quotient (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T M)
        ≃ₜ orbitRel.Quotient G M,
      ∀ x : principalFixedComponents G H T M, e (Quotient.mk _ x) = Quotient.mk _ (x : M) :=
  ⟨fixedOrbitHomeomorph (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH hT,
    fixedOrbitHomeomorph_mk (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH hT⟩

include I in
/-- **Theorem IV.5.2, principal orbits of `G` give principal orbits of `N(T)`** (pp. 191–192).
In the situation of Theorem IV.5.2, `N(T)/(N(T) ∩ H)` is the principal orbit type of `N(T)` on
`M₀^T`, and every point of `M₀^T` on a principal orbit of `G` lies on a principal orbit of
`N(T)` on `M₀^T`. -/
theorem theorem_IV_5_2_isPrincipalOrbit {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H T : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hT : IsMaximalTorusOf H T) :
    IsPrincipalIsotropy (Subgroup.normalizer (T : Set G)) (principalFixedComponents G H T M)
        (H.subgroupOf (Subgroup.normalizer (T : Set G))) ∧
      ∀ x : principalFixedComponents G H T M, IsPrincipalOrbit G (x : M) →
        IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x :=
  ⟨isPrincipalIsotropy_principalFixedComponents (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH
      hT,
    fun _ hx => isPrincipalOrbit_of_isPrincipalOrbit (isFiniteDimRealLieGroup_of_lieGroup I G)
      hM hH hT hx⟩

include I in
/-- **Corollary IV.5.4, effectiveness on the principal orbit** (p. 196, proof). Let the compact
Lie group `G` act effectively and locally smoothly on the `n`-manifold `M` with `M/G` connected,
and let `H` be a principal isotropy group. Then `G` acts effectively on `G/H`. -/
theorem corollary_IV_5_4_faithfulSMul {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] [FaithfulSMul G M] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) : FaithfulSMul G (G ⧸ H) :=
  faithfulSMul_quotient_of_isPrincipalIsotropy (isFiniteDimRealLieGroup_of_lieGroup I G) hM hH

include I in
/-- **Theorem IV.5.3** (p. 194). Let `H` be the principal isotropy group of the locally smooth
action of `G` on the `n`-manifold `M` (with `M/G` connected), with maximal orbit dimension
`d = dim G/H`. Put `r = rank G - rank H`, and let `T'` be a maximal torus of `G`. Then
`dim M^T' ≤ n - d - r`, stated here as `dim M^T' + d + rank G ≤ n + rank H`. -/
theorem theorem_IV_5_3 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {T' : Subgroup G} (hT' : TauCeti.Lie.IsMaximalTorus T') :
    coveringDim (fixedPoints T' M) + coveringDim (G ⧸ H) + lieRank (⊤ : Subgroup G) ≤
      n + lieRank H :=
  coveringDim_fixedPoints_add_le (isFiniteDimRealLieGroup_of_lieGroup I G) hM
    (fun x => by simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x)
    hH hT'

include I in
/-- **Theorem IV.5.3, rational homology spheres** (p. 194). In the situation of Theorem IV.5.3,
if `M` is a rational homology `n`-sphere, then the inequality `dim M^T' ≤ n - d - r` also holds
when `M^T' = ∅`, where `dim M^T'` is taken to be `-1`: `-1 ≤ n - d - r`, stated here as
`d + rank G ≤ n + 1 + rank H`. -/
theorem theorem_IV_5_3_sphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] (hS : Cech.IsRatCohomologySphere M n)
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {T' : Subgroup G} (hT' : TauCeti.Lie.IsMaximalTorus T') (hempty : fixedPoints T' M = ∅) :
    coveringDim (G ⧸ H) + lieRank (⊤ : Subgroup G) ≤ n + 1 + lieRank H :=
  coveringDim_quotient_add_le_of_fixedPoints_eq_empty (isFiniteDimRealLieGroup_of_lieGroup I G) hM
    (fun x => by simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x)
    hS hH hT' hempty

include I in
/-- **Corollary IV.5.4** (pp. 195–196), for connected `G`. Let `H` be a closed subgroup of the
compact connected Lie group `G`. If `G` is effective on `G/H`, then
`dim G/H ≥ rank G + rank H`. For a disconnected `G` the space `G/H` need not be connected, and
the statement is read here for connected `G`: for the semidirect product `G = T² ⋊ ℤ/2` (the
generator of `ℤ/2` exchanging the two circle factors) and `H = S¹ × 1`, `G` is effective on
`G/H`, and `dim G/H = 1 < 3 = rank G + rank H`. -/
theorem corollary_IV_5_4 [ConnectedSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    [FaithfulSMul G (G ⧸ H)] :
    ((lieRank (⊤ : Subgroup G) + lieRank H : ℕ) : WithBot ℕ∞) ≤ coveringDim (G ⧸ H) :=
  have : ConnectedSpace (G ⧸ H) := QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk
  lieRank_add_lieRank_le_coveringDim_quotient (isFiniteDimRealLieGroup_of_lieGroup I G) hH

include I in
/-- **Corollary IV.5.4, the effective action on a manifold** (p. 196). If the compact connected
Lie group `G` acts effectively in the situation of Theorem IV.5.3, then `n - d - r ≤ n - 2 rank G`,
that is, `rank G + rank H ≤ d = dim G/H`. -/
theorem corollary_IV_5_4_manifold [ConnectedSpace G] {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] [FaithfulSMul G M] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) :
    ((lieRank (⊤ : Subgroup G) + lieRank H : ℕ) : WithBot ℕ∞) ≤ coveringDim (G ⧸ H) :=
  have := corollary_IV_5_4_faithfulSMul I (n := n) hM hH
  corollary_IV_5_4 I hH.isClosed

end Manifold

end CompactTransformationGroups
