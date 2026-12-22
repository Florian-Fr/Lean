module

public import KushkuleyBalanov.Chapter1.Section2
public import KushkuleyBalanov.Chapter1.MetricFrontier
public import TopComb.TransformationGroups.SectionDimension
public import TopComb.TransformationGroups.FreeOrbitDimension

/-!
# Chapter 1, §1.2. Fundamental domains with dimension bounds

For a free action with orbit space of covering dimension at most `n`, choose
sections on disjoint open sets whose closures cover the orbit space. The union
of these sections has a closure of dimension at most `n`. The extra points in
the closure, and the exceptional orbits in the quotient, have dimension
strictly less than `n`. The strict inequality includes the case `n = 0`,
in which the section is global.
-/

@[expose] public section

open Set Topology TopologicalSpace TopComb MulAction Pointwise

namespace KushkuleyBalanov

/-- Choose a section over a dense open set with a lower-dimensional complement,
using Lemma 1.14 on a cover by domains of local sections. -/
theorem exists_section_of_dim {X B : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace B] [MetrizableSpace B] [SeparableSpace B] {p : X → B}
    (hp : Continuous p) {n : ℕ} (hd : HasCoveringDimLE B n)
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ s : U → X, Continuous s ∧ ∀ u : U, p (s u) = u) :
    ∃ D : Set X, IsOpenSectionImage p D ∧ Dense (p '' D) ∧
      HasCoveringDimLE (closure D) n ∧ HasCoveringDimLT (closure D \ D : Set X) n ∧
      HasCoveringDimLT ((p '' D)ᶜ : Set B) n := by
  choose U ho hmem s hs he using h
  have hc : ⋃ b, U b = univ := eq_univ_of_forall fun b => mem_iUnion.mpr ⟨b, hmem b⟩
  cases n with
  | zero =>
    obtain ⟨V, -, hv, hu, hdis, hcov⟩ := lemma_1_14_zero hd ho hc
    obtain ⟨D, hD, hproj⟩ :=
      exists_global_section_of_disjoint s hs he (fun i => (hv i).2) hu hdis hcov
    have hcl := hD.closure_inter_preimage hp
    rw [hproj, preimage_univ, inter_univ] at hcl
    refine ⟨D, hD, hproj.symm ▸ dense_univ, ?_, ?_, ?_⟩
    · rw [hcl]
      exact (hD.isOpenEmbedding hp).isEmbedding.hasCoveringDimLE hd
    · rw [hcl, Set.sdiff_self, hasCoveringDimLT_zero_iff]
      infer_instance
    · rw [hproj, compl_univ, hasCoveringDimLT_zero_iff]
      infer_instance
  | succ k =>
    obtain ⟨V, hl, hv, hu, hdis, hcov, hdim, -⟩ := lemma_1_14_closure_separable hd ho hc
    exact exists_dense_section_small_frontier hp hd s hs he hl hv hu hdis hcov hdim

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {n : ℕ} {D : Set X}

/-- Dimension bounds for a fundamental domain in Theorem 1.1 (p. 20), indexed
by an upper bound on the dimension of the quotient. The large domain is
`closure D` and `D` is the section on the dense open set. -/
structure IsFundamentalDomain (G : Type*) [Group G] [MulAction G X] (D : Set X) (n : ℕ) : Prop
    extends IsQuasiFundamentalDomain G (closure D) D where
  sectionImage : IsOpenSectionImage (Quotient.mk (orbitRel G X)) D
  dense : Dense (Quotient.mk (orbitRel G X) '' D)
  dim : HasCoveringDimLE (closure D) n
  remainder : HasCoveringDimLT (closure D \ D : Set X) n
  exceptional : HasCoveringDimLT ((Quotient.mk (orbitRel G X) '' D)ᶜ :
    Set (orbitRel.Quotient G X)) n

variable [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] [MetrizableSpace X]

/-- Both domains have the full dimension of the quotient when the bound is sharp. -/
theorem IsFundamentalDomain.dimension [IsTopologicalGroup G] (hD : IsFundamentalDomain G D n)
    (hq : coveringDim (orbitRel.Quotient G X) = n) :
    coveringDim D = n ∧ coveringDim (closure D) = n := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  exact hD.sectionImage.coveringDim_eq continuous_quotient_mk' hq hD.dim hD.exceptional

omit [CompactSpace G] [MetrizableSpace X] in
/-- The saturation of the section is dense and open in the source. -/
theorem IsFundamentalDomain.saturation [IsTopologicalGroup G] (hD : IsFundamentalDomain G D n) :
    IsOpen ((univ : Set G) • D) ∧ Dense ((univ : Set G) • D) := by
  rw [← preimage_image_orbitRel_mk]
  exact ⟨hD.sectionImage.isOpen.preimage continuous_quotient_mk',
    hD.dense.preimage isOpenMap_quotient_mk'_mul⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hf : IsFreeAction G X)

include hG hf

/-- For a Lie group of dimension `d`, the exceptional orbits together have
dimension strictly less than `n + d` in the original space. -/
theorem IsFundamentalDomain.saturation_remainder {d : ℕ}
    (hg : ∀ g : G, IsLocallyEuclideanAt g d) (hD : IsFundamentalDomain G D n) :
    HasCoveringDimLT ((univ : Set G) • (closure D \ D) : Set X) (n + d) := by
  have := hG.isTopologicalGroup
  rw [← hD.compl, ← preimage_image_orbitRel_mk, ← preimage_compl]
  have he := hD.exceptional
  cases n with
  | zero =>
    have := hasCoveringDimLT_zero_iff.mp he
    have : IsEmpty (Quotient.mk (orbitRel G X) ⁻¹'
        (Quotient.mk (orbitRel G X) '' D)ᶜ : Set X) :=
      ⟨fun x => this.false ⟨_, x.2⟩⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  | succ k =>
    rw [Nat.succ_add]
    exact hasCoveringDimLE_preimage_orbitRel_of_free hG hf hg he

variable [SeparableSpace X]

/-- **Theorem 1.1** (pp. 20–22) for a separable metrizable space. A free
compact Lie action admits a fundamental domain with the prescribed upper
bound on the dimension of its orbit space. -/
theorem theorem_1_1 (hd : HasCoveringDimLE (orbitRel.Quotient G X) n) :
    ∃ D : Set X, IsFundamentalDomain G D n := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨D, hD, hdense, hdim, he, hx⟩ :=
    exists_section_of_dim continuous_quotient_mk' hd
      (exists_local_section_of_free_slices hf (exists_isSlice_of_isFiniteDimRealLieGroup hG))
  exact ⟨D, isQuasiFundamentalDomain_of_dense_section hf hD hdense, hD, hdense, hdim, he, hx⟩

/-- **Theorem 1.1**, starting from finite dimensionality of the original
space. The two domains have the dimension of the orbit space, and the
remainder has strictly smaller dimension. -/
theorem theorem_1_1_of_finite_dim [Nonempty X] (hX : HasFiniteCoveringDim X) :
    ∃ (n : ℕ) (D : Set X), IsFundamentalDomain G D n ∧
      coveringDim (orbitRel.Quotient G X) = n ∧ coveringDim D = n ∧
      coveringDim (closure D) = n := by
  have := hG.isTopologicalGroup
  obtain ⟨m, hm⟩ := hX
  have hq := hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq hG
    (fun x => congrArg OrbitType.mk (hf x)) hm
  have : Nonempty (orbitRel.Quotient G X) :=
    ⟨Quotient.mk (orbitRel G X) (Classical.arbitrary X)⟩
  obtain ⟨n, hn⟩ := exists_nat_coveringDim_eq hq.hasFiniteCoveringDim
  obtain ⟨D, hD⟩ := theorem_1_1 hG hf (coveringDim_le_iff.mp hn.le)
  exact ⟨n, D, hD, hn, hD.dimension hn⟩

end KushkuleyBalanov
