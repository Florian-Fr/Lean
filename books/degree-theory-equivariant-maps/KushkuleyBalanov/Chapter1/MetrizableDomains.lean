module

public import KushkuleyBalanov.Chapter1.DomainDimension
import KushkuleyBalanov.Chapter1.MetrizableFrontier

/-!
# Chapter 1, §1.2. Fundamental domains in metrizable spaces

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 1.1, pp. 20–22, for arbitrary metrizable spaces. The spaces are not assumed separable. The
disjoint refinement of a cover comes from `lemma_1_14_closure_metric`.

* `theorem_1_1_metric`: a fundamental domain with dimension bounds, for an upper bound `n` on the
  dimension of the orbit space;
* `theorem_1_1_metric_of_finite_dim`: the domains have the dimension of the orbit space, for a space
  of finite dimension;
* `theorem_1_1_metric_finite`: an open fundamental domain for a finite group.
-/

@[expose] public section

open Set Topology TopologicalSpace TopComb MulAction Pointwise

namespace KushkuleyBalanov

/-- Let the metrizable space `B` have dimension at most `n`, and let the map `p` to `B` have local
sections. There is a section over a dense open set such that its complement, and the remainder of
the section in its closure, have dimension less than `n`. -/
theorem exists_section_of_dim_metric {X B : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace B] [MetrizableSpace B] {p : X → B} (hp : Continuous p) {n : ℕ}
    (hd : HasCoveringDimLE B n)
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
    obtain ⟨V, hl, hv, hu, hdis, hcov, hdim, -⟩ := lemma_1_14_closure_metric hd ho hc
    exact exists_dense_section_small_frontier hp hd s hs he hl hv hu hdis hcov hdim

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [MetrizableSpace X] {n : ℕ}

section Lie

variable [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hf : IsFreeAction G X)

include hG hf

/-- **Theorem 1.1** (pp. 20–22) for a metrizable space. A free action of a compact Lie group with an
orbit space of dimension at most `n` has a fundamental domain with the dimension bounds of
`IsFundamentalDomain`. -/
theorem theorem_1_1_metric (hd : HasCoveringDimLE (orbitRel.Quotient G X) n) :
    ∃ D : Set X, IsFundamentalDomain G D n := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨D, hD, hdense, hdim, he, hx⟩ :=
    exists_section_of_dim_metric continuous_quotient_mk' hd
      (exists_local_section_of_free_slices hf (exists_isSlice_of_isFiniteDimRealLieGroup hG))
  exact ⟨D, isQuasiFundamentalDomain_of_dense_section hf hD hdense, hD, hdense, hdim, he, hx⟩

/-- **Theorem 1.1** (pp. 20–22) for a nonempty metrizable space of finite dimension. The two domains
have the dimension of the orbit space, and the remainder has smaller dimension. -/
theorem theorem_1_1_metric_of_finite_dim [Nonempty X] (hX : HasFiniteCoveringDim X) :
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
  obtain ⟨D, hD⟩ := theorem_1_1_metric hG hf (coveringDim_le_iff.mp hn.le)
  exact ⟨n, D, hD, hn, hD.dimension hn⟩

end Lie

/-- **Theorem 1.1** (pp. 20–22) for a free action of a finite group on a metrizable space of
dimension `n`. There is an open fundamental domain of dimension `n`, and all translates of its
frontier together have smaller dimension. -/
theorem theorem_1_1_metric_finite [Finite G] [ContinuousConstSMul G X] (hf : IsFreeAction G X)
    (hd : coveringDim X = n) :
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
  obtain ⟨D, hD⟩ := theorem_1_1_metric hG hf (coveringDim_le_iff.mp hq.le)
  obtain ⟨h₀, h₁⟩ := hD.dimension hq
  have ho := hD.isOpen_of_finite
  refine ⟨D, hD, ho, h₀, h₁, ?_⟩
  rw [frontier, ho.interior_eq]
  apply hD.saturation_remainder_lt_of_add hG hf hq
  rw [coveringDim_eq_zero_of_finite_of_t1Space G, add_zero, hq, hd]

end KushkuleyBalanov
