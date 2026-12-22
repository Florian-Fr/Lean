module

public import KushkuleyBalanov.Chapter1.FundamentalDomain
public import KushkuleyBalanov.Chapter1.FreeOrbitDimension
public import KushkuleyBalanov.Chapter1.Dimension

/-!
# Chapter 1, §1.2. Dimension of the exceptional orbits

When the dimension formula of Lemma 1.5 holds, saturating the remainder of
a fundamental domain still gives a set of strictly smaller dimension than
the source. For a finite group the section itself is open, and this statement
bounds the union of the translates of its frontier.
-/

@[expose] public section

open Set Topology TopologicalSpace TopComb MulAction Pointwise

namespace KushkuleyBalanov

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {n : ℕ} {D : Set X}

section Lie

variable [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] [MetrizableSpace X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hf : IsFreeAction G X)

include hG hf

/-- The dimension formula for the action implies strict dimension drop
for the saturated remainder of a fundamental domain. -/
theorem IsFundamentalDomain.saturation_remainder_lt_of_add (hD : IsFundamentalDomain G D n)
    (hq : coveringDim (orbitRel.Quotient G X) = n)
    (ha : coveringDim X = coveringDim (orbitRel.Quotient G X) + coveringDim G) :
    coveringDim ((univ : Set G) • (closure D \ D) : Set X) < coveringDim X := by
  obtain ⟨d, hd, hg⟩ := exists_coveringDim_group_eq hG
  rw [ha, hq, hd, ← Nat.cast_add, coveringDim_lt_iff]
  exact hD.saturation_remainder hG hf hg

/-- For locally Euclidean orbit spaces the strict inequality follows from Lemma 1.5. -/
theorem IsFundamentalDomain.saturation_remainder_lt_of_locallyEuclidean
    (hD : IsFundamentalDomain G D n) (hq : coveringDim (orbitRel.Quotient G X) = n)
    (he : ∀ q : orbitRel.Quotient G X, ∃ m, IsLocallyEuclideanAt q m) :
    coveringDim ((univ : Set G) • (closure D \ D) : Set X) < coveringDim X :=
  hD.saturation_remainder_lt_of_add hG hf hq (lemma_1_5_of_locallyEuclidean hG hf he)

end Lie

/-- The same strict bound holds on a manifold, since the exceptional set
is closed with empty interior. The orbit space may have singularities. -/
theorem IsFundamentalDomain.saturation_remainder_manifold [TopologicalSpace G]
    [IsTopologicalGroup G] [ContinuousSMul G X] [MetrizableSpace X]
    (hD : IsFundamentalDomain G D n) {k : ℕ}
    (hx : ∀ x : X, IsLocallyEuclideanAt x (k + 1)) :
    HasCoveringDimLE ((univ : Set G) • (closure D \ D) : Set X) k := by
  rw [← hD.compl]
  apply hasCoveringDimLE_of_interior_eq_empty hx hD.saturation.1.isClosed_compl
  rw [interior_eq_empty_iff_dense_compl, compl_compl]
  exact hD.saturation.2

variable [Finite G] [ContinuousConstSMul G X]

/-- The section of a finite group action is open. Remove from the open
saturation all points carried into the closed domain by a nonidentity element. -/
theorem IsFundamentalDomain.isOpen_of_finite (hD : IsFundamentalDomain G D n) : IsOpen D := by
  let T := ⋃ g : {g : G // g ≠ 1}, (fun x : X => g.val • x) ⁻¹' closure D
  have ht : IsClosed T := isClosed_iUnion_of_finite fun g =>
    isClosed_closure.preimage (continuous_const_smul g.val)
  have he : D = (univ : Set G) • D \ T := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨1, mem_univ _, x, hx, one_smul G x⟩, ?_⟩
      intro hm
      obtain ⟨g, hg⟩ := mem_iUnion.mp hm
      have h : g.val • x ∈ D := by
        by_contra hc
        have ha : g.val • x ∈ (univ : Set G) • (closure D \ D) :=
          ⟨1, mem_univ _, _, ⟨hg, hc⟩, one_smul G _⟩
        rw [← hD.compl] at ha
        exact ha ⟨_, mem_univ _, _, hx, rfl⟩
      exact disjoint_left.mp (hD.disjoint g.property) (smul_mem_smul_set hx)
        (by simpa using h)
    · rintro ⟨⟨g, -, y, hy, rfl⟩, hm⟩
      by_cases hg : g = 1
      · simpa [hg] using hy
      exact (hm (mem_iUnion.mpr ⟨⟨g⁻¹, inv_ne_one.mpr hg⟩,
        show g⁻¹ • g • y ∈ closure D by simpa using subset_closure hy⟩)).elim
  have ho : IsOpen ((univ : Set G) • D) := by
    rw [← preimage_image_orbitRel_mk]
    exact hD.sectionImage.isOpen.preimage continuous_quotient_mk'
  exact he.symm ▸ ho.sdiff ht

/-- **Theorem 1.1** for finite groups. There is an open fundamental domain of
full dimension, with all translates of its frontier together of smaller dimension. -/
theorem theorem_1_1_finite [MetrizableSpace X] [SeparableSpace X]
    (hf : IsFreeAction G X) (hd : coveringDim X = n) :
    ∃ D : Set X, IsFundamentalDomain G D n ∧ IsOpen D ∧ coveringDim D = n ∧
      coveringDim (closure D) = n ∧ coveringDim ((univ : Set G) • frontier D : Set X) <
        coveringDim X := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  have hq := (lemma_1_5_finite (X := X) G).trans hd
  obtain ⟨D, hD⟩ := theorem_1_1 hG hf (coveringDim_le_iff.mp hq.le)
  obtain ⟨h₀, h₁⟩ := hD.dimension hq
  have ho := hD.isOpen_of_finite
  refine ⟨D, hD, ho, h₀, h₁, ?_⟩
  rw [frontier, ho.interior_eq]
  apply hD.saturation_remainder_lt_of_add hG hf hq
  rw [coveringDim_eq_zero_of_finite_of_t1Space G, add_zero, hq, hd]

end KushkuleyBalanov
