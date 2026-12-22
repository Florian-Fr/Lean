module

public import TopComb.TransformationGroups.PrincipalPreimage

/-!
# Countably many orbit types on second countable spaces

A slice gives each point an open neighbourhood on which its stabilizer is
maximal up to conjugacy. A basis element in that neighbourhood containing
the point therefore determines its orbit type.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

/-- A compact Lie group acting continuously on a second countable completely
regular Hausdorff space has at most countably many orbit types. -/
theorem countable_range_orbitTypeOf_of_secondCountableTopology
    {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [SecondCountableTopology X] [CompletelyRegularSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (range (orbitTypeOf G : X → OrbitType G)).Countable := by
  have := hG.isTopologicalGroup
  have aux (x : X) : ∃ U : countableBasis X, x ∈ U.val ∧
      ∀ y ∈ U.val, orbitTypeOf G y ≤ orbitTypeOf G x := by
    obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG x
    obtain ⟨N, hN, hx, hle⟩ := hS.exists_isOpen_conj_le
    obtain ⟨U, hu, hxu, hun⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (hx (mem_orbit_self x)) hN
    exact ⟨⟨U, hu⟩, hxu, fun y hy => orbitType_mk_le_mk_iff.mpr (hle y (hun hy))⟩
  choose U hx hle using aux
  let T := range (orbitTypeOf G : X → OrbitType G)
  choose x he using fun t : T => t.property
  have hinj : Function.Injective (fun t : T => U (x t)) := by
    intro a b hab
    change U (x a) = U (x b) at hab
    apply Subtype.ext
    rw [← he a, ← he b]
    exact orbitType_mk_eq_of_le_of_le
      (TauCeti.isClosed_stabilizer (x := x a) (continuous_id.smul continuous_const))
      (hle (x b) _ (hab ▸ hx (x a))) (hle (x a) _ (hab.symm ▸ hx (x b)))
  have := (countable_countableBasis X).to_subtype
  exact countable_coe_iff.mp hinj.countable

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The additive bound on a single orbit type follows from the product
dimension formula with a Euclidean factor for its quotient stratum. -/
theorem coveringDim_quotientPointsOfType_add_le_of_prod_euclidean
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (x : X)
    (hp : let B := quotientPointsOfType G (stabilizer G x) (X := X)
      ∀ d : ℕ, coveringDim B + d ≤ coveringDim (B × EuclideanSpace ℝ (Fin d))) :
    coveringDim (quotientPointsOfType G (stabilizer G x) : Set (orbitRel.Quotient G X)) +
      coveringDim (orbit G x) ≤ coveringDim X := by
  have := hG.isTopologicalGroup
  let H := stabilizer G x
  let T := pointsOfTypeSubMulAction G H (X := X)
  have : MetrizableSpace T := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := T)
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
  have hc : IsClosed (H : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨d, hd, hloc⟩ := exists_coveringDim_quotient_eq hG hc
  have : MetrizableSpace (G ⧸ H) :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (X := G ⧸ H) fun q => ⟨d, hloc q⟩).1
  have hdim := coveringDim_preimage_eq_prod_of_bundleCharts continuous_quotient_mk'
    (exists_bundleChart_orbitRel_of_oneType hG ht) univ
  let u := (Homeomorph.Set.univ (orbitRel.Quotient G T)).trans e
  rw [preimage_univ, (Homeomorph.Set.univ T).coveringDim_congr,
    coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean _ hloc,
    (u.prodCongr (Homeomorph.refl (EuclideanSpace ℝ (Fin d)))).coveringDim_congr] at hdim
  rw [coveringDim_orbit]
  change coveringDim (quotientPointsOfType G H (X := X)) + coveringDim (G ⧸ H) ≤ coveringDim X
  rw [hd]
  exact (hp d).trans (hdim.ge.trans (coveringDim_subtype_le (T : Set X)))

/-- A locally Euclidean quotient stratum contributes its dimension plus
the orbit dimension to the dimension of the ambient space. The local
dimensions of the quotient may vary between connected components. -/
theorem coveringDim_quotientPointsOfType_add_le_of_locallyEuclidean
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (x : X)
    (hl : ∀ q : quotientPointsOfType G (stabilizer G x) (X := X),
      ∃ k, IsLocallyEuclideanAt q k) :
    coveringDim (quotientPointsOfType G (stabilizer G x) : Set (orbitRel.Quotient G X)) +
      coveringDim (orbit G x) ≤ coveringDim X := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact coveringDim_quotientPointsOfType_add_le_of_prod_euclidean hG x fun d =>
    coveringDim_add_le_prod_of_locallyEuclidean hl isLocallyEuclideanAt_euclideanSpace

end TopComb
