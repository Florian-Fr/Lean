module

public import KushkuleyBalanov.Chapter1.FreeOrbitDimension
public import TopComb.Dimension.Morita

/-!
# Chapter 1. Dimension of free actions via Čech cohomology

More cases of Kushkuley and Balanov, Lemma 1.5 (p. 16). The lower bound
comes from Morita's product theorem for spaces whose dimension is detected
by relative Čech cohomology. In dimensions zero and one, and also for
infinite-dimensional orbit spaces, there is no cohomological hypothesis.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

universe u v

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hf : ∀ x : X, stabilizer G x = ⊥)

include hG hf

/-- Lemma 1.5 conditional on Morita's product formula, a reduction: the
statement assumes `dim ((X/G) × ℝᵈ) = dim (X/G) + d` for the orbit space and
every `d`, and applies it at the dimension of the acting group. The cases
below discharge this hypothesis under their own assumptions. -/
theorem lemma_1_5_of_morita
    (h : ∀ [MetrizableSpace (orbitRel.Quotient G X)] (d : ℕ),
      coveringDim (orbitRel.Quotient G X × EuclideanSpace ℝ (Fin d)) =
        coveringDim (orbitRel.Quotient G X) + d) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  rw [lemma_1_5_eq_prod_euclidean hG hf hg, hd, h d]

/-- **Lemma 1.5** when a closed pair in the quotient has nonzero Čech
cohomology in the dimension of the quotient, with arbitrary coefficients. -/
theorem lemma_1_5_of_cohomology {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
    {n : ℕ} {A : Set (orbitRel.Quotient G X)} (hd : HasCoveringDimLE (orbitRel.Quotient G X) n)
    (hA : IsClosed A) (h : Nontrivial (Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) A M n)) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G :=
  lemma_1_5_of_morita hG hf fun d =>
    coveringDim_prod_euclidean_eq_of_nontrivial_cohomology hd hA h d

/-- **Lemma 1.5** for arbitrary orbit spaces of dimension at most one. -/
theorem lemma_1_5_of_dim_le_one (hd : HasCoveringDimLE (orbitRel.Quotient G X) 1) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G :=
  lemma_1_5_of_morita hG hf fun d =>
    coveringDim_prod_euclidean_eq_of_dim_le_one hd d

/-- **Lemma 1.5** for infinite-dimensional orbit spaces. -/
theorem lemma_1_5_of_infiniteDim (hd : coveringDim (orbitRel.Quotient G X) = ⊤) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G :=
  lemma_1_5_of_morita hG hf fun d =>
    coveringDim_prod_euclidean_eq_of_top hd d

/-- A free action has a zero-dimensional or empty orbit space if and only
if the dimension of the total space is at most the dimension of the group. -/
theorem lemma_1_5_zero_iff :
    HasCoveringDimLE (orbitRel.Quotient G X) 0 ↔ coveringDim X ≤ coveringDim G := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  rw [lemma_1_5_eq_prod_euclidean hG hf hg, hd, coveringDim_le_iff,
    hasCoveringDimLE_prod_euclidean_iff_zero]

/-- **Lemma 1.5** in the borderline case where the total space has dimension
at most that of an orbit, with no hypothesis on the dimension of the quotient. -/
theorem lemma_1_5_of_dim_le_group (hd : coveringDim X ≤ coveringDim G) :
    coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G :=
  lemma_1_5_of_dim_le_one hG hf (((lemma_1_5_zero_iff hG hf).mpr hd).mono zero_le_one)

/-- In the borderline case every connected subset lies in a single orbit. -/
theorem exists_smul_eq_of_dim_le_group (hd : coveringDim X ≤ coveringDim G)
    {S : Set X} (hS : IsPreconnected S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ g : G, g • x = y := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := zeroDimensionalSpace_of_hasCoveringDimLE_zero ((lemma_1_5_zero_iff hG hf).mpr hd)
  let p := Quotient.mk (orbitRel G X)
  have hp : Continuous p := continuous_quotient_mk'
  have he : p y = p x :=
    (hS.image p hp.continuousOn).subsingleton (mem_image_of_mem p hy) (mem_image_of_mem p hx)
  exact Quotient.exact he

end KushkuleyBalanov
