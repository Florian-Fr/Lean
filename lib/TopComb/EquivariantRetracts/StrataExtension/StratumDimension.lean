module

public import TopComb.TransformationGroups.CountableStrata
public import TopComb.TransformationGroups.StrataEstimates
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylTori

/-!
# The dimension of the orbit space of a stratum and of the fixed point set

Let `G` be a compact Lie group, `X` a metrizable `G`-space and `K` a closed subgroup, `WK = NK/K`.
A tube around an orbit of type `G/K` in the stratum `X_(K)` is a product `G/K × A` with `A` open in
`X_(K)/G`. Its intersection with `X^K` is `(G/K)^K × A`, and `(G/K)^K` contains `WK`.

* `TopComb.coveringDim_quotientPointsOfType_add_weyl_le`: if `X_(K)/G` is locally Euclidean, then
  `dim X_(K)/G + dim WK ≤ dim X^K`.
* `TopComb.IsLocallySmooth.coveringDim_quotientPointsOfType_add_weyl_le`: this holds for locally
  smooth actions.
* `TopComb.exists_coveringDim_normalizerQuotient`: `dim WK` is a natural number, and it is positive
  if `WK` is infinite.

T. tom Dieck, *Transformation Groups*, Section II.4, uses this inequality for the cells of a
`G`-complex.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

section Weyl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {K : Subgroup G}

/-- The map `WK → G/K` onto the orbit of the coset `K` under the action of `WK`. -/
def weylCoset (K : Subgroup G) (w : NormalizerQuotient K) : G ⧸ K := w • ((1 : G) : G ⧸ K)

omit [TopologicalSpace G] [CompactSpace G] in
theorem smul_weylCoset (w : NormalizerQuotient K) {k : G} (hk : k ∈ K) :
    k • weylCoset K w = weylCoset K w := by
  rw [weylCoset, smul_comm]
  congr 1
  exact QuotientGroup.eq.2 (by simpa using hk)

omit [TopologicalSpace G] [CompactSpace G] in
theorem weylCoset_injective : Function.Injective (weylCoset K) := fun w w' h ↦ by
  have h' : w • ((1 : G) : G ⧸ K) = w' • ((1 : G) : G ⧸ K) := h
  rw [← inv_smul_eq_iff, ← mul_smul] at h'
  refine (inv_mul_eq_one.1 ?_).symm
  generalize w'⁻¹ * w = v at h'
  induction v using QuotientGroup.induction_on with | H n => ?_
  refine (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 ?_)
  have h1 : ((1 * (n : G)⁻¹ : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := h'
  rw [QuotientGroup.eq] at h1
  simpa using h1

omit [CompactSpace G] in
theorem continuous_weylCoset [IsTopologicalGroup G] : Continuous (weylCoset K) := by
  refine (isQuotientMap_quot_mk (r := _)).continuous_iff.2 ?_
  change Continuous fun n : Subgroup.normalizer (K : Set G) ↦ ((1 * (n : G)⁻¹ : G) : G ⧸ K)
  exact QuotientGroup.continuous_mk.comp (by fun_prop)

/-- **The dimension of `WK = NK/K`** for a closed subgroup `K` of a compact Lie group is a natural
number. It is positive if `WK` is infinite. -/
theorem exists_coveringDim_normalizerQuotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hK : IsClosed (K : Set G)) :
    ∃ d : ℕ, coveringDim (NormalizerQuotient K) = d ∧
      (∀ w : NormalizerQuotient K, IsLocallyEuclideanAt w d) ∧
      (Infinite (NormalizerQuotient K) → 0 < d) := by
  have := hG.isTopologicalGroup
  obtain ⟨hWc, hWL⟩ := SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient hG
    (SubgroupSpace.mk K hK)
  have hWc : CompactSpace (NormalizerQuotient K) := hWc
  have hWL : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient K) := hWL
  obtain ⟨d, hd, hloc⟩ := exists_coveringDim_group_eq (G := NormalizerQuotient K) hWL
  refine ⟨d, hd, hloc, fun hW ↦ Nat.pos_of_ne_zero ?_⟩
  rintro rfl
  have : DiscreteTopology (NormalizerQuotient K) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun w ↦ ?_
    obtain ⟨φ, hφ, y, rfl⟩ := hloc w
    have h : range φ = {φ y} := by
      ext z
      constructor
      · rintro ⟨y', rfl⟩
        rw [Subsingleton.elim y' y]
        rfl
      · rintro rfl
        exact mem_range_self y
    exact h ▸ hφ.isOpen_range
  exact _root_.not_finite_iff_infinite.2 hW finite_of_compact_of_discrete

end Weyl

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The dimension of the orbit space of a stratum.** Let `G` be a compact Lie group, `X` a
metrizable `G`-space and `K` a closed subgroup such that `X_(K)/G` is locally Euclidean, with a
dimension which may depend on the component. Then `dim X_(K)/G + dim WK ≤ dim X^K`. -/
theorem coveringDim_quotientPointsOfType_add_weyl_le [MetrizableSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hl : ∀ q : quotientPointsOfType G K (X := X), ∃ k, IsLocallyEuclideanAt q k) :
    coveringDim (quotientPointsOfType G K : Set (orbitRel.Quotient G X)) +
      coveringDim (NormalizerQuotient K) ≤ coveringDim (MulAction.fixedPoints K X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  let T := pointsOfTypeSubMulAction G K (X := X)
  have : MetrizableSpace T := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := T)
  let e : orbitRel.Quotient G T ≃ₜ quotientPointsOfType G K (X := X) :=
    (isEmbedding_orbitSpaceMap_subtype T).toHomeomorph.trans
      (Homeomorph.setCongr (range_orbitSpaceMap_pointsOfType K))
  have ht (y : T) : IsOrbitOfType (orbit G y) K := by
    refine orbitTypeOf_eq_mk_iff_isOrbitOfType.mp ?_
    rw [orbitTypeOf, SubMulAction.stabilizer_of_subMul]
    exact y.2
  obtain ⟨d, hd, hWloc, -⟩ := exists_coveringDim_normalizerQuotient hG hK
  have hWc : CompactSpace (NormalizerQuotient K) :=
    (SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient hG (SubgroupSpace.mk K hK)).1
  have : T2Space (G ⧸ K) := 
    have : IsClosed (K : Set G) := hK
    inferInstance
  have hj : IsEmbedding (weylCoset K) :=
    (continuous_weylCoset.isClosedEmbedding weylCoset_injective).isEmbedding
  have : MetrizableSpace (NormalizerQuotient K) :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (X := NormalizerQuotient K) fun w ↦ ⟨d, hWloc w⟩).1
  rw [hd, ← e.coveringDim_congr]
  refine coveringDim_add_le_of_forall_exists_isOpen fun q ↦ ?_
  obtain ⟨A, φ, hA, hqA, -, hφ⟩ := exists_localTrivialization_of_isSlice ht
    (exists_isSlice_of_isFiniteDimRealLieGroup hG) q
  refine ⟨A, hA, hqA, ?_⟩
  have hAl : ∀ a : A, ∃ k, IsLocallyEuclideanAt a k := fun a ↦ by
    obtain ⟨k, hk⟩ := hl (e a)
    exact ⟨k, hk.of_map (e.isOpenEmbedding.comp hA.isOpenEmbedding_subtypeVal)⟩
  refine (coveringDim_add_le_prod_of_locallyEuclidean hAl hWloc).trans ?_
  let ψ : A × NormalizerQuotient K → MulAction.fixedPoints K X := fun p ↦
    ⟨((φ (weylCoset K p.2, p.1) : T) : X), fun k ↦ by
      have h := hφ k (weylCoset K p.2, p.1)
      rw [smul_weylCoset p.2 k.2] at h
      exact (congrArg Subtype.val h).symm⟩
  have hψ : IsEmbedding ((↑) ∘ ψ : A × NormalizerQuotient K → X) := by
    have h1 : IsEmbedding fun p : A × NormalizerQuotient K ↦ (weylCoset K p.2, p.1) :=
      (hj.prodMap IsEmbedding.id).comp (Homeomorph.prodComm _ _).isEmbedding
    have h2 := IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp h1))
    exact h2
  have hψ' : IsEmbedding ψ := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 hψ
  exact hψ'.coveringDim_le

/-- **The dimension of the orbit space of a stratum of a locally smooth action**: for a closed
subgroup `K` of the compact Lie group `G` one has `dim X_(K)/G + dim WK ≤ dim X^K`. -/
theorem IsLocallySmooth.coveringDim_quotientPointsOfType_add_weyl_le [T2Space X]
    [SecondCountableTopology X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    coveringDim (quotientPointsOfType G K : Set (orbitRel.Quotient G X)) +
      coveringDim (NormalizerQuotient K) ≤ coveringDim (MulAction.fixedPoints K X) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  exact TopComb.coveringDim_quotientPointsOfType_add_weyl_le hG hK
    (exists_isLocallyEuclideanAt_quotientPointsOfType hG hX K)

end TopComb
