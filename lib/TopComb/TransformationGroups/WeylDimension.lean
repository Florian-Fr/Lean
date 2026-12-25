module

public import TopComb.Dimension.HopfExtension.ProductFormula
public import TopComb.TransformationGroups.CountableStrata
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylTori

@[expose] public section

/-!
# Dimension of orbit spaces of compact Lie groups acting on metrizable spaces

Let the compact Lie group `G` act on the metrizable space `X`. The product formula
`dim (Y × ℝᵈ) = dim Y + d` for metrizable `Y` and the local products of orbit maps give the
following results; the dimension of `X` may be infinite.

* `coveringDim_prod_of_locallyEuclidean`: `dim (Y × F) = dim Y + d` for a nonempty metrizable
  space `F` that is locally Euclidean of dimension `d`;
* `coveringDim_eq_orbitRel_quotient_add_of_free`: `dim X = dim (X/G) + dim G` for a free action;
* `coveringDim_quotientPointsOfType_add_orbit_le`: `dim (X_(H)/G) + dim (G/H) ≤ dim X`, where
  `X_(H)` consists of the points of orbit type `G/H`;
* `coveringDim_quotientPointsOfType_add_normalizerQuotient_le`:
  `dim (X_(H)/G) + dim (N(H)/H) ≤ dim X^H`. The group `N(H)/H` acts freely on the points with
  isotropy group `H`, and the orbit space of this action is `X_(H)/G`;
* `hasCoveringDimLE_quotientPointsOfType_of_fixed_le`: `dim (X_(H)/G) ≤ n` if
  `dim X^H ≤ n + dim (N(H)/H)`.

The dimension formula for free actions is Lemma 1.5 of A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps*; the inequalities are used there in Lemma 1.6 and
Corollary 1.6.
-/

open Set Topology TopologicalSpace MulAction TauCeti

namespace TopComb

/-- `dim (Y × F) = dim Y + d` for a metrizable space `Y` and a nonempty metrizable space `F` that
is locally Euclidean of dimension `d`. -/
theorem coveringDim_prod_of_locallyEuclidean (Y : Type*) {F : Type*} [TopologicalSpace Y]
    [TopologicalSpace F] [MetrizableSpace Y] [MetrizableSpace F] [Nonempty F] {d : ℕ}
    (hF : ∀ f : F, IsLocallyEuclideanAt f d) : coveringDim (Y × F) = coveringDim Y + d :=
  (coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean Y hF).trans
    (coveringDim_prod_euclideanSpace d)

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- **Dimension of a free orbit space.** For a free action of a compact Lie group `G` on a
metrizable space `X`, `dim X = dim (X/G) + dim G`. -/
theorem coveringDim_eq_orbitRel_quotient_add_of_free (hf : ∀ x : X, stabilizer G x = ⊥) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  have h := coveringDim_preimage_orbitRel_eq_prod_of_free hG hf univ
  rw [preimage_univ, (Homeomorph.Set.univ X).coveringDim_congr,
    ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl G)).coveringDim_congr,
    coveringDim_prod_of_locallyEuclidean _ hg] at h
  rw [h, hd]

/-- The dimension of an orbit stratum in the orbit space plus the dimension of one of its orbits is
at most the dimension of the whole space. -/
theorem coveringDim_quotientPointsOfType_add_orbit_le (x : X) :
    coveringDim (quotientPointsOfType G (stabilizer G x) : Set (orbitRel.Quotient G X)) +
      coveringDim (orbit G x) ≤ coveringDim X := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact coveringDim_quotientPointsOfType_add_le_of_prod_euclidean hG x fun d =>
    (coveringDim_prod_euclideanSpace d).ge

/-- If all orbits have type `G/H`, then `dim (X/G) + dim (N(H)/H) ≤ dim X^H`. -/
theorem coveringDim_orbitRel_quotient_add_normalizerQuotient_le {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (ht : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    coveringDim (orbitRel.Quotient G X) + coveringDim (NormalizerQuotient H) ≤
      coveringDim (fixedSubMulAction H X) := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨hWc, hWL⟩ := SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient hG
    (SubgroupSpace.mk H hH)
  have hWc : CompactSpace (NormalizerQuotient H) := hWc
  have hWL : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) := hWL
  have := metrizableSpace_of_isFiniteDimRealLieGroup hWL
  obtain ⟨d, hd, hW⟩ := exists_coveringDim_group_eq hWL
  rw [hd]
  refine coveringDim_add_le_of_forall_exists_isOpen fun q => ?_
  obtain ⟨A, φ, hA, hq, -, hφ⟩ := exists_localTrivialization_of_isSlice ht
    (exists_isSlice_of_isFiniteDimRealLieGroup hG) q
  refine ⟨A, hA, hq, ?_⟩
  rw [← coveringDim_prod_of_locallyEuclidean A hW]
  let i : A × NormalizerQuotient H → X := fun p => (φ (normalizerQuotientToCoset p.2, p.1) : X)
  have hi : IsEmbedding i := by
    have h1 : IsEmbedding fun p : A × NormalizerQuotient H =>
        (normalizerQuotientToCoset p.2, p.1) :=
      ((isClosedEmbedding_normalizerQuotientToCoset hH).isEmbedding.prodMap IsEmbedding.id).comp
        (Homeomorph.prodComm _ _).isEmbedding
    exact IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp h1)
  refine (hi.codRestrict (fixedSubMulAction H X : Set X) fun p h hh => ?_).coveringDim_le
  change h • (φ (normalizerQuotientToCoset p.2, p.1) : X) = _
  rw [← hφ h (normalizerQuotientToCoset p.2, p.1)]
  have h2 : h • normalizerQuotientToCoset p.2 = normalizerQuotientToCoset p.2 := by
    induction p.2 using QuotientGroup.induction_on with | H n =>
    rw [normalizerQuotientToCoset_mk, MulAction.Quotient.smul_coe, smul_eq_mul]
    refine QuotientGroup.eq.2 ?_
    have h3 := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ n.2) h⁻¹).1 (H.inv_mem hh)
    simpa [mul_assoc] using h3
  change (φ (h • normalizerQuotientToCoset p.2, p.1) : X) = _
  rw [h2]

/-- **Dimension of an orbit stratum and of the fixed point set.** For a closed subgroup `H` of a
compact Lie group `G` acting on a metrizable space `X`, the image `X_(H)/G` in `X/G` of the points
of orbit type `G/H` satisfies `dim (X_(H)/G) + dim (N(H)/H) ≤ dim X^H`. -/
theorem coveringDim_quotientPointsOfType_add_normalizerQuotient_le {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    coveringDim (quotientPointsOfType G H : Set (orbitRel.Quotient G X)) +
      coveringDim (NormalizerQuotient H) ≤ coveringDim (fixedSubMulAction H X) := by
  have := hG.isTopologicalGroup
  let T := pointsOfTypeSubMulAction G H (X := X)
  have : MetrizableSpace T := IsEmbedding.subtypeVal.metrizableSpace
  let e : orbitRel.Quotient G T ≃ₜ quotientPointsOfType G H (X := X) :=
    (isEmbedding_orbitSpaceMap_subtype T).toHomeomorph.trans
      (Homeomorph.setCongr (range_orbitSpaceMap_pointsOfType H))
  have ht (y : T) : IsOrbitOfType (orbit G y) H := by
    apply orbitTypeOf_eq_mk_iff_isOrbitOfType.mp
    have he : stabilizer G y = stabilizer G y.val := by
      ext g
      simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
    change OrbitType.mk (stabilizer G y) = _
    rw [he]
    exact y.2
  rw [← e.coveringDim_congr]
  refine (coveringDim_orbitRel_quotient_add_normalizerQuotient_le hG hH ht).trans ?_
  let j : fixedSubMulAction H T → fixedSubMulAction H X :=
    fun y => ⟨y.1.1, fun h hh => congrArg Subtype.val (y.2 h hh)⟩
  have h1 : IsEmbedding fun y : fixedSubMulAction H T => (y.1.1 : X) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 h1
  exact hj.coveringDim_le

/-- If `dim X^H ≤ n + dim (N(H)/H)`, then the image in `X/G` of the points of orbit type `G/H` has
dimension at most `n`. -/
theorem hasCoveringDimLE_quotientPointsOfType_of_fixed_le {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {n : ℕ}
    (hn : coveringDim (fixedSubMulAction H X) ≤ n + coveringDim (NormalizerQuotient H)) :
    HasCoveringDimLE (quotientPointsOfType G H : Set (orbitRel.Quotient G X)) n := by
  have := hG.isTopologicalGroup
  obtain ⟨hWc, hWL⟩ := SubgroupSpace.isFiniteDimRealLieGroup_normalizerQuotient hG
    (SubgroupSpace.mk H hH)
  have hWc : CompactSpace (NormalizerQuotient H) := hWc
  have hWL : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient H) := hWL
  obtain ⟨d, hd, -⟩ := exists_coveringDim_group_eq hWL
  have h := (coveringDim_quotientPointsOfType_add_normalizerQuotient_le (X := X) hG hH).trans hn
  rw [hd, ← Nat.cast_add] at h
  have h1 := le_natCast_sub_of_add_le h
  rw [Nat.add_sub_cancel] at h1
  exact coveringDim_le_iff.mp h1

end TopComb
