module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.StrataComponents
public import TopComb.TransformationGroups.StrataEstimates

/-!
# Dimensions of the orbit-type strata: Section IV.3

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Theorem IV.3.3, Lemma IV.3.4, Lemma IV.3.5, Theorem IV.3.6, Proposition IV.3.7,
Theorem IV.3.8 and the estimates (3.10) of Section IV.3 (pp. 182–185).

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`. `M` is a topological `n`-manifold: a Hausdorff,
second countable space with charts to `ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), on which
`G` acts continuously and locally smoothly (`TopComb.IsLocallySmooth`). Dimension is covering
dimension `coveringDim`, with values in `WithBot ℕ∞` (`⊥` for the empty space), and a bound
`dim A ≤ dim B - k` of the book is stated as `dim A + k ≤ dim B`.

The set `M_(K)` of points on orbits of type `G/K` is `TopComb.pointsOfType G K`, as a set or as
the invariant subspace `TopComb.pointsOfTypeSubMulAction G K`; its image `M*_(K)` in `M/G` is
`TopComb.quotientPointsOfType G K`. A topological manifold whose components may have different
dimensions is encoded by "every point has an open neighbourhood homeomorphic to some `ℝᵏ`"
(`TopComb.IsLocallyEuclideanAt`). A component of `M*_(K)` is `connectedComponentIn (M*_(K)) q`.
The sets `B_(K)` and `E_(K)` of p. 183 are `TopComb.singularSet G K` and
`TopComb.exceptionalSet G K`, with the dimension of an orbit `G(x)` its covering dimension.
Principal, exceptional and singular orbits are `TopComb.IsPrincipalOrbit`,
`TopComb.IsExceptionalOrbit` and `TopComb.IsSingularOrbit`; a special exceptional orbit
(p. 185) is `TopComb.IsSpecialExceptionalOrbit`: an exceptional orbit with a linear slice in which
the fixed set of the isotropy group has codimension `1`.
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

/-- **Theorem IV.3.3** (p. 182). Let `K` be a subgroup of `G` and let `M_(K)` be the set of points
on orbits of type `G/K`. Then `M_(K)` is a topological manifold, locally closed in `M`, and its
closure consists of orbits of type less than or equal to `G/K`. The orbit map `M_(K) → M*_(K)` is
a fiber bundle projection with fiber `G/K` and structure group `N(K)/K`: the orbit space of
`M_(K)` is identified with `M*_(K) ⊆ M/G`, and the orbit map of `M_(K)` is a bundle for the
right translation action of `N(K)/K` on `G/K`, with equivariant charts. -/
theorem theorem_IV_3_3 (hM : IsLocallySmooth G M) (K : Subgroup G) :
    (∀ x : pointsOfTypeSubMulAction G K (X := M), ∃ k : ℕ, IsLocallyEuclideanAt x k) ∧
      IsLocallyClosed (pointsOfType G K : Set M) ∧
      closure (pointsOfType G K : Set M) ⊆ pointsOfTypeLE G K ∧
      (∃ e : orbitRel.Quotient G (pointsOfTypeSubMulAction G K (X := M)) ≃ₜ
          quotientPointsOfType G K (X := M),
        ∀ y : pointsOfTypeSubMulAction G K (X := M),
          (e (Quotient.mk _ y) : orbitRel.Quotient G M) = Quotient.mk _ (y : M)) ∧
      ∃ Φ : Set (BundleChart (G ⧸ K)
          (Quotient.mk (orbitRel G (pointsOfTypeSubMulAction G K (X := M))))),
        IsStructureBundle (fun (q : G ⧸ K) (k : NormalizerQuotient K) => rightTranslate k q)
          (Quotient.mk (orbitRel G (pointsOfTypeSubMulAction G K (X := M)))) Φ ∧
        ∀ φ ∈ Φ, ∀ (g : G) (q : G ⧸ K) (u : φ.base), φ (g • q, u) = g • φ (q, u) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  refine ⟨exists_isLocallyEuclideanAt_pointsOfType hG hM K,
    isLocallyClosed_pointsOfType hG K, closure_pointsOfType_subset K,
    ⟨(isEmbedding_orbitSpaceMap_subtype (pointsOfTypeSubMulAction G K) (G := G)).toHomeomorph.trans
      (Homeomorph.setCongr (range_orbitSpaceMap_pointsOfType K)), fun y => rfl⟩,
    orbitCharts G _ K, isStructureBundle_orbitMap_of_lieGroup I fun y => ?_, fun _ hφ => hφ⟩
  have hy : OrbitType.mk (stabilizer G (y : M)) = OrbitType.mk K := y.2
  refine orbitTypeOf_eq_mk_iff_isOrbitOfType.1 ?_
  change OrbitType.mk (stabilizer G y) = _
  rw [SubMulAction.stabilizer_of_subMul]
  exact hy

omit [SecondCountableTopology M] in
/-- **Lemma IV.3.4** (p. 182). For any subgroup `K` of `G`, `M_(K)` has only finitely many
components in a neighbourhood of any orbit: every orbit `G(x)` has an invariant open
neighbourhood `U` such that `U ∩ M_(K)` has finitely many connected components. -/
theorem lemma_IV_3_4 (hM : IsLocallySmooth G M) (K : Subgroup G) (x : M) :
    ∃ U : Set M, IsOpen U ∧ orbit G x ⊆ U ∧ (∀ (g : G), ∀ y ∈ U, g • y ∈ U) ∧
      Finite (ConnectedComponents (U ∩ pointsOfType G K : Set M)) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  obtain ⟨U, hU, hxU, hinv, hfin⟩ := hM.exists_finite_connectedComponents hG x
  exact ⟨U, hU, by rintro _ ⟨g, rfl⟩; exact hinv g x hxU, hinv, hfin K⟩

/-- **Lemma IV.3.5** (p. 182). For `C ⊆ M`, `dim C = max dim (C ∩ M_(K))` and
`dim C* = max dim (C* ∩ M*_(K))`, where `K` ranges over the subgroups of `G`. -/
theorem lemma_IV_3_5 (hM : IsLocallySmooth G M) (C : Set M) :
    coveringDim C = ⨆ K : Subgroup G, coveringDim (C ∩ pointsOfType G K : Set M) ∧
      coveringDim (Quotient.mk (orbitRel G M) '' C) =
        ⨆ K : Subgroup G, coveringDim
          (Quotient.mk (orbitRel G M) '' C ∩ quotientPointsOfType G K : Set _) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  exact ⟨coveringDim_eq_iSup_inter_pointsOfType hG hM C,
    coveringDim_eq_iSup_inter_quotientPointsOfType hG hM _⟩

/-- **Theorem IV.3.6** (p. 183). Let `K` be a subgroup of `G`. If `D` is a component of `M*_(K)`,
then `dim (D̄ - D) < dim D`. Thus `dim (M̄*_(K) - M*_(K)) < dim M*_(K)`. -/
theorem theorem_IV_3_6 (hM : IsLocallySmooth G M) (K : Subgroup G)
    (q : orbitRel.Quotient G M) :
    coveringDim (closure (connectedComponentIn (quotientPointsOfType G K) q) \
        connectedComponentIn (quotientPointsOfType G K) q : Set _) + 1 ≤
        coveringDim (connectedComponentIn (quotientPointsOfType G K) q) ∧
      coveringDim (closure (quotientPointsOfType G K) \ quotientPointsOfType G K :
          Set (orbitRel.Quotient G M)) + 1 ≤
        coveringDim (quotientPointsOfType G K : Set (orbitRel.Quotient G M)) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  exact ⟨coveringDim_closure_diff_connectedComponentIn_add_one_le hG hM K q,
    coveringDim_closure_diff_quotientPointsOfType_add_one_le hG hM K⟩

/-- **Proposition IV.3.7** (p. 183). For any subgroup `K` of `G`,
`dim B_(K) ≤ dim M̄_(K) - 2` and `dim E_(K) ≤ dim M̄_(K) - 1`. -/
theorem proposition_IV_3_7 (hM : IsLocallySmooth G M) (K : Subgroup G) :
    coveringDim (singularSet G K : Set M) + 2 ≤ coveringDim (closure (pointsOfType G K : Set M)) ∧
      coveringDim (exceptionalSet G K : Set M) + 1 ≤
        coveringDim (closure (pointsOfType G K : Set M)) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hM.metrizableSpace hG
  have hcl : coveringDim (pointsOfType G K : Set M) ≤
      coveringDim (closure (pointsOfType G K : Set M)) :=
    (IsEmbedding.inclusion subset_closure).coveringDim_le
  exact ⟨(coveringDim_singularSet_add_two_le hG hM K).trans hcl,
    (coveringDim_exceptionalSet_add_one_le hG hM K).trans hcl⟩

/-- **Theorem IV.3.8** (p. 184). Let `M/G` be connected and let `d` be the dimension of a principal
orbit `G/H` (the maximal dimension among all orbits). Then `dim M* = n - d` and
`dim (B* ∪ E*) ≤ n - d - 1`, where `B` and `E` are the sets of points on singular and on
exceptional orbits. Also the union of all nonprincipal orbits of dimension at most `t` is a
closed set of dimension at most `n - d + t - 1`. Thus `dim B ≤ n - 2` and `dim (B ∪ E) ≤ n - 1`. -/
theorem theorem_IV_3_8 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) :
    (∀ x : M, coveringDim (orbit G x) ≤ coveringDim (G ⧸ H)) ∧
      coveringDim (orbitRel.Quotient G M) + coveringDim (G ⧸ H) = n ∧
      coveringDim (Quotient.mk (orbitRel G M) ''
          ({x | IsSingularOrbit G x} ∪ {x | IsExceptionalOrbit G x})) +
        coveringDim (G ⧸ H) + 1 ≤ n ∧
      (∀ t : ℕ, IsClosed {x : M | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ t} ∧
        coveringDim {x : M | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ t} +
          coveringDim (G ⧸ H) + 1 ≤ (n : WithBot ℕ∞) + t) ∧
      coveringDim {x : M | IsSingularOrbit G x} + 2 ≤ n ∧
      coveringDim ({x : M | IsSingularOrbit G x} ∪ {x | IsExceptionalOrbit G x} : Set M) + 1 ≤
        n := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have hB : {x : M | IsSingularOrbit G x} = singularSet G H :=
    (ext fun x => mem_singularSet_iff hG hM hH x).symm
  have hE : {x : M | IsExceptionalOrbit G x} = exceptionalSet G H :=
    (ext fun x => mem_exceptionalSet_iff hG hM hH x).symm
  obtain ⟨h1, h2⟩ := coveringDim_singularSet_add_two_le_and_union_add_one_le hG hM hn hH
  rw [hB, hE]
  exact ⟨coveringDim_orbit_le_of_isPrincipalIsotropy hG hH,
    coveringDim_orbitSpace_add_eq hG hM hn hH,
    coveringDim_image_singularSet_union_exceptionalSet_add_le hG hM hn hH,
    fun t => ⟨isClosed_setOf_not_isPrincipalOrbit_coveringDim_le hG hM hH t,
      coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le hG hM hn hH t⟩, h1, h2⟩

/-- **Display (3.10)** (p. 185). Let `M/G` be connected and let `d` be the dimension of a principal
orbit `G/H`. Let `E` be the set of points on exceptional orbits and `SE` the set of points on
special exceptional orbits. Then `dim (E - SE) ≤ n - 2` and `dim (E* - SE*) ≤ n - d - 2`. -/
theorem equation_IV_3_10 (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)]
    {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) :
    coveringDim ({x : M | IsExceptionalOrbit G x} \ {x | IsSpecialExceptionalOrbit G x} :
        Set M) + 2 ≤ n ∧
      coveringDim (Quotient.mk (orbitRel G M) ''
          ({x : M | IsExceptionalOrbit G x} \ {x | IsSpecialExceptionalOrbit G x})) +
        coveringDim (G ⧸ H) + 2 ≤ n := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have hE : {x : M | IsExceptionalOrbit G x} = exceptionalSet G H :=
    (ext fun x => mem_exceptionalSet_iff hG hM hH x).symm
  rw [hE]
  exact ⟨coveringDim_exceptionalSet_diff_add_two_le hG hM hn hH,
    coveringDim_image_exceptionalSet_diff_add_le hG hM hn hH⟩

end CompactTransformationGroups
