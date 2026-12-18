module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.ManifoldPart

/-!
# The manifold part of the orbit space: Section IV.4

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Lemma IV.4.1, Lemma IV.4.2 and Theorem IV.4.3 of Section IV.4 (pp. 186–187).

Encodings. As in Section IV.3: a compact Lie group `G` (`LieGroup I ∞ G`) acts continuously and
locally smoothly on a topological `n`-manifold `M` (Hausdorff, second countable, with charts to
`ℝⁿ`), with connected orbit space `M* = M/G`; `H` is a principal isotropy group and
`d = dim G/H` is the dimension of the principal orbits. `M*_(K)` is
`TopComb.quotientPointsOfType G K` and a component of it is `connectedComponentIn (M*_(K)) q`;
dimension is covering dimension `coveringDim` with values in `WithBot ℕ∞`, and a bound
`dim A ≤ n - d - k` is stated as `dim A + d + k ≤ n`.

A manifold with boundary of dimension `k + 1` is `TopComb.IsManifoldWithBoundaryOfDim X k`: every
point has an open neighbourhood homeomorphic to an open subset of the half-space
`EuclideanHalfSpace (k + 1)`. The book's `(n - d)`-manifold with boundary is stated for
`n = d + k + 1`; for `n = d` a `0`-manifold is a discrete space.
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

/-- The points of `M*` with a neighbourhood homeomorphic to `ℝᵏ⁺¹` are dense when
`n = d + k + 1`. -/
private theorem dense_isLocallyEuclideanAt_of_eq (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) {k : ℕ} (hk : n = d + k + 1) :
    Dense {q : orbitRel.Quotient G M | IsLocallyEuclideanAt q (k + 1)} := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have := dense_isLocallyEuclideanAt_orbitSpace hG hM hn hH hd
  rwa [show n - d = k + 1 by omega] at this

/-- The orbit space is discrete when `n = d`. -/
private theorem discreteTopology_of_eq (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hn : n = d) :
    DiscreteTopology (orbitRel.Quotient G M) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn' : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have := dense_isLocallyEuclideanAt_orbitSpace hG hM hn' hH hd
  rw [show n - d = 0 by omega] at this
  exact discreteTopology_orbitSpace_of_dense hM this

/-- **Lemma IV.4.1** (p. 186). If `n - d ≤ 2`, then `M*` is a manifold with boundary: discrete
for `n = d`, and of dimension `n - d = k + 1` for `n = d + k + 1`. -/
theorem lemma_IV_4_1 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (h2 : n ≤ d + 2) :
    (n = d → DiscreteTopology (orbitRel.Quotient G M)) ∧
      ∀ k : ℕ, n = d + k + 1 → IsManifoldWithBoundaryOfDim (orbitRel.Quotient G M) k := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  refine ⟨discreteTopology_of_eq I hM hH hd, fun k hk => ?_⟩
  exact isManifoldWithBoundaryOfDim_orbitSpace_of_dense hG hM (by omega)
    (dense_isLocallyEuclideanAt_of_eq I hM hH hd hk)

/-- **Lemma IV.4.2** (p. 187). Let `K ⊆ G` and let `D` be a component of `M*_(K)` having
dimension at least `n - d - 2`. Then `M*` is an `(n - d)`-manifold (possibly with boundary) in
the neighbourhood of any point of `D`. -/
theorem lemma_IV_4_2 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (K : Subgroup G) (q : orbitRel.Quotient G M)
    (hD : (n : WithBot ℕ∞) ≤ coveringDim (connectedComponentIn (quotientPointsOfType G K) q) +
      d + 2) :
    (n = d → ∀ q' ∈ connectedComponentIn (quotientPointsOfType G K) q,
        IsOpen ({q'} : Set (orbitRel.Quotient G M))) ∧
      ∀ k : ℕ, n = d + k + 1 → ∀ q' ∈ connectedComponentIn (quotientPointsOfType G K) q,
        ∃ U : Set (orbitRel.Quotient G M), IsOpen U ∧ q' ∈ U ∧
          IsManifoldWithBoundaryOfDim U k := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  refine ⟨fun hn q' _ => by
    have := discreteTopology_of_eq I hM hH hd hn
    exact isOpen_discrete _,
    fun k hk q' hq' => ?_⟩
  induction q' using Quotient.inductionOn with | h z => ?_
  have hzK : z ∈ pointsOfType G K := by
    have := connectedComponentIn_subset _ _ hq'
    rw [← preimage_quotientPointsOfType]
    exact this
  have hF : quotientPointsOfType G K = quotientPointsOfType G (stabilizer G z) (X := M) := by
    rw [quotientPointsOfType, quotientPointsOfType, pointsOfType_eq_of_mem hzK]
  refine exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace hG hM
    (dense_isLocallyEuclideanAt_of_eq I hM hH hd hk) ?_
  rw [← hF, ← connectedComponentIn_eq hq']
  subst hk
  exact natCast_le_add_one_of_le_add_add hD

/-- **Theorem IV.4.3** (p. 187). Let `C* ⊆ M*` be the union of all components of dimension at most
`n - d - 3` of `M*_(K)` for all `K ⊆ G`. Then `C*` is a closed set, `dim C* ≤ n - d - 3`, and
`M* - C*` is an `(n - d)`-manifold with boundary. -/
theorem theorem_IV_4_3 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d) :
    let C : Set (orbitRel.Quotient G M) := {q | ∃ K : Subgroup G,
      q ∈ quotientPointsOfType G K ∧
        coveringDim (connectedComponentIn (quotientPointsOfType G K) q) + d + 3 ≤ n}
    IsClosed C ∧ coveringDim C + d + 3 ≤ n ∧ (n = d → DiscreteTopology (Cᶜ : Set _)) ∧
      ∀ k : ℕ, n = d + k + 1 → IsManifoldWithBoundaryOfDim (Cᶜ : Set _) k := by
  intro C
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have hC : C = lowDimComponents G M (d + 3) n := by
    ext q
    simp only [C, lowDimComponents, mem_ofPred_eq, Nat.cast_add, add_assoc]
    rfl
  rw [hC]
  refine ⟨isClosed_lowDimComponents hG hM _ _, ?_, fun hn => ?_, fun k hk => ?_⟩
  · simpa [add_assoc] using coveringDim_lowDimComponents_add_le hG hM (d + 3) n
  · have := discreteTopology_of_eq I hM hH hd hn
    infer_instance
  · exact isManifoldWithBoundaryOfDim_compl_lowDimComponents hG hM
      (dense_isLocallyEuclideanAt_of_eq I hM hH hd hk) (by omega)

end CompactTransformationGroups
