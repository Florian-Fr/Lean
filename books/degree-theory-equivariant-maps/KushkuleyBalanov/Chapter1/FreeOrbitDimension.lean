module

public import TopComb.TransformationGroups.FreeOrbitDimension

/-!
# Chapter 1. Dimension of a free orbit space

Kushkuley and Balanov, Lemma 1.5 (p. 16). For a free compact Lie action
on a metrizable space, the orbit projection is a principal bundle. Even
when the bundle is nontrivial, dimension is the same as for a product.
For the full dimension formula this reduces the problem to the lower
bound in Morita's product theorem. Here we prove the upper bound in
general and equality for bases covered by countably many locally closed
manifolds, or whose dimension is witnessed by a Euclidean subspace.
For a one-dimensional group acting on a manifold, a dimension bound for
a slice gives equality without assuming that the base is a manifold.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hf : ∀ x : X, stabilizer G x = ⊥)

include hG hf

/-- **Lemma 1.5**, reduction to the product with the acting group. -/
theorem lemma_1_5_eq_prod :
    coveringDim X = coveringDim (orbitRel.Quotient G X × G) := by
  have h := coveringDim_preimage_orbitRel_eq_prod_of_free hG hf univ
  rw [preimage_univ, (Homeomorph.Set.univ X).coveringDim_congr,
    ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl G)).coveringDim_congr] at h
  exact h

/-- A product with the Euclidean model of the group suffices. This
identifies the remaining dimension question with a product question. -/
theorem lemma_1_5_eq_prod_euclidean {d : ℕ} (hg : ∀ g : G, IsLocallyEuclideanAt g d) :
    coveringDim X = coveringDim (orbitRel.Quotient G X × EuclideanSpace ℝ (Fin d)) := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  exact (lemma_1_5_eq_prod hG hf).trans
    (coveringDim_prod_eq_prod_euclidean_of_locallyEuclidean _ hg)

/-- **Lemma 1.5**, the upper bound on the dimension of the total space.
This holds for an arbitrary metrizable source. -/
theorem lemma_1_5_le :
    coveringDim X ≤ coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  have h := coveringDim_preimage_orbitRel_le_add_of_free hG hf univ
  rwa [preimage_univ, (Homeomorph.Set.univ X).coveringDim_congr,
    (Homeomorph.Set.univ _).coveringDim_congr] at h

/-- **Lemma 1.5** for a locally Euclidean orbit space. The local dimension
can vary between components. -/
theorem lemma_1_5_of_locallyEuclidean (hq : ∀ q : orbitRel.Quotient G X, ∃ n,
    IsLocallyEuclideanAt q n) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  have h := coveringDim_preimage_orbitRel_eq_add_of_free hG hf (B := univ) fun b => by
    obtain ⟨n, hn⟩ := hq b
    exact ⟨n, hn.of_map isOpen_univ.isOpenEmbedding_subtypeVal⟩
  rwa [preimage_univ, (Homeomorph.Set.univ X).coveringDim_congr,
    (Homeomorph.Set.univ _).coveringDim_congr] at h

/-- **Lemma 1.5** for orbit spaces covered by countably many locally closed
manifolds, including the case of a countable decomposition into cells. -/
theorem lemma_1_5_of_locallyClosed_cover {ι : Type*} [Countable ι]
    {A : ι → Set (orbitRel.Quotient G X)} (hc : ∀ i, IsLocallyClosed (A i))
    (hcov : ⋃ i, A i = univ) (hA : ∀ i, ∀ a : A i, ∃ n, IsLocallyEuclideanAt a n) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  refine le_antisymm (lemma_1_5_le hG hf) ?_
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  rw [hd, lemma_1_5_eq_prod hG hf]
  exact coveringDim_add_le_prod_of_locallyClosed_cover hc hcov hA hg

/-- **Lemma 1.5** for orbit spaces of dimension at most `n` containing
an embedded Euclidean `n`-space. The image need not be open or closed. -/
theorem lemma_1_5_of_isEmbedding {n : ℕ} (hn : HasCoveringDimLE (orbitRel.Quotient G X) n)
    {f : EuclideanSpace ℝ (Fin n) → orbitRel.Quotient G X} (hf' : IsEmbedding f) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  refine le_antisymm (lemma_1_5_le hG hf) ?_
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  rw [lemma_1_5_eq_prod_euclidean hG hf hg, hd]
  refine (add_le_add_left (coveringDim_le_iff.mpr hn) _).trans ?_
  rw [← Nat.cast_add]
  have hx := isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin n))
  have hy := isLocallyEuclideanAt_euclideanSpace (0 : EuclideanSpace ℝ (Fin d))
  exact (hx.prod hy).le_coveringDim_of_isEmbedding (hf'.prodMap IsEmbedding.id)

/-- **Lemma 1.5** for a free action of a one-dimensional compact Lie group
on a metrizable topological manifold. In a bundle chart the identity slice
has empty interior, giving the reverse bound on the dimension of the base. -/
theorem lemma_1_5_of_dim_one {n : ℕ} (hg : ∀ g : G, IsLocallyEuclideanAt g 1)
    (hX : ∀ x : X, IsLocallyEuclideanAt x (n + 1)) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  refine le_antisymm (lemma_1_5_le hG hf) ?_
  rcases isEmpty_or_nonempty X with h | h
  · rw [coveringDim_of_isEmpty (orbitRel.Quotient G X), WithBot.bot_add]
    exact bot_le
  have := metrizableSpace_of_isFiniteDimRealLieGroup hG
  have := infinite_of_isLocallyEuclideanAt (hg 1) one_pos
  have hd := hasCoveringDimLE_orbitRel_of_free_infinite hG hf hX
  rw [coveringDim_eq_of_forall_isLocallyEuclideanAt hX,
    coveringDim_eq_of_forall_isLocallyEuclideanAt hg, Nat.cast_add]
  exact add_le_add_left (coveringDim_le_iff.mpr hd) _

end KushkuleyBalanov
