module

public import TopComb.Dimension.SeparableFrontier
public import TopComb.TransformationGroups.InvariantFrontier
import TopComb.Dimension.DisjointRefinement
import TopComb.Dimension.Refinement
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.ShrinkingLemma

/-!
# Chapter 1, §§1.1–1.2. Small frontiers in separable metrizable spaces

Lemmas 1.3, 1.6 and 1.14 follow from covering dimension on separable
metrizable spaces, with a finite acting group in Lemma 1.6. Compact metrizable
spaces are separable, so these results apply in particular to them. In
dimension zero one can choose clopen sets, and the invariant neighborhood
result works for every compact group.
-/

@[expose] public section

open Set Topology TopologicalSpace TopComb Pointwise

namespace KushkuleyBalanov

variable {X : Type*} [TopologicalSpace X] {K W : Set X} {ι : Type*} {U : ι → Set X}

section Zero

/-- **Lemma 1.3** (p. 16) in dimension zero. A clopen neighborhood has empty frontier. -/
theorem lemma_1_3_zero (hd : HasCoveringDimLE X 0) (hK : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ V : Set X, IsClopen V ∧ K ⊆ V ∧ V ⊆ W := by
  obtain ⟨V, hv, hkv, hvw⟩ :=
    (hasCoveringDimLE_zero_iff_ultranormalSpace.mp hd).exists_isClopen_of_disjoint
      hK ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hs)
  exact ⟨V, hv, hkv, disjoint_compl_right_iff_subset.mp hvw⟩

/-- **Lemma 1.6** (p. 16) in dimension zero. Saturation by a compact group
preserves both openness and closedness. -/
theorem lemma_1_6_zero {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MulAction G X] [ContinuousSMul G X]
    (hd : HasCoveringDimLE X 0) (hK : IsClosed K) (ho : IsOpen W)
    (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsClopen V ∧ K ⊆ V ∧ V ⊆ W ∧ ∀ g : G, ∀ x ∈ V, g • x ∈ V := by
  obtain ⟨V, hv, hkv, hvw⟩ := lemma_1_3_zero hd hK ho hs
  refine ⟨(univ : Set G) • V,
    ⟨hv.isClosed.smul_left_of_isCompact isCompact_univ, hv.isOpen.smul_left⟩,
    fun x hx => ⟨1, mem_univ _, x, hkv hx, one_smul _ _⟩, ?_, ?_⟩
  · rintro _ ⟨g, -, y, hy, rfl⟩
    exact hi g y (hvw hy)
  · rintro g _ ⟨a, -, y, hy, rfl⟩
    exact ⟨g * a, mem_univ _, y, hy, mul_smul _ _ _⟩

/-- **Lemma 1.6** in dimension zero for a finite group given without a topology. -/
theorem lemma_1_6_finite_zero {G : Type*} [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hd : HasCoveringDimLE X 0) (hK : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsClopen V ∧ K ⊆ V ∧ V ⊆ W ∧ ∀ g : G, ∀ x ∈ V, g • x ∈ V := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact lemma_1_6_zero hd hK ho hs hi

/-- **Lemma 1.14** (pp. 20–21) in dimension zero. An arbitrary open cover of a
paracompact Hausdorff space of dimension zero shrinks to a clopen partition. -/
theorem lemma_1_14_zero [ParacompactSpace X] [T2Space X] (hd : HasCoveringDimLE X 0)
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, LocallyFinite V ∧ (∀ i, IsClopen (V i)) ∧
      (∀ i, V i ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (⋃ i, V i) = univ := by
  obtain ⟨V, hv, hvu, hl, hcov, hord⟩ :=
    TopComb.HasCoveringDimLE.exists_locallyFinite_shrinking hd U ho hc
  have hdisj : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    exact encard_le_one_iff.mp (show {i | x ∈ V i}.encard ≤ 1 by simpa using hord x) i j hi hj
  refine ⟨V, hl, fun i => ?_, hvu, hdisj, hcov⟩
  refine isClopen_of_disjoint_cover_open (b := ⋃ j : {j // j ≠ i}, V j) ?_
    (hv i) (isOpen_iUnion fun j => hv j) ?_
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov.ge hx)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  · exact disjoint_iUnion_right.mpr fun j => hdisj j.2.symm

end Zero

section Separable

variable [MetrizableSpace X] [SeparableSpace X] {n : ℕ}

/-- **Lemma 1.3** (p. 16) for separable metrizable spaces of dimension at most
`n + 1`. The chosen open set contains the given closed set and its closure
stays inside the prescribed neighborhood. -/
theorem lemma_1_3_separable (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧ HasCoveringDimLE (frontier V) n :=
  exists_open_separable_frontier hd hK ho hs

/-- **Lemma 1.6** (p. 16) for finite groups acting on separable metrizable spaces.
The original closed set can have arbitrary stabilizers. -/
theorem lemma_1_6_finite_separable {G : Type*} [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  obtain ⟨A, ha, hka, hc, hf⟩ := lemma_1_3_separable hd hK ho hs
  obtain ⟨V, hv, hav, hc', hi', hf'⟩ := exists_invariant_open_of_small_frontier ha hc hf hi
  exact ⟨V, hv, hka.trans hav, hc', hi', hf'⟩

/-- **Lemma 1.14** (pp. 20–21) for separable metrizable spaces, with the covering
condition on the closures. Both the uncovered set and each individual frontier
have dimension at most `n`. The original open cover can be arbitrary. -/
theorem lemma_1_14_closure_separable (hd : HasCoveringDimLE X (n + 1))
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, LocallyFinite V ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, closure (V i) ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (⋃ i, closure (V i)) = univ ∧ HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n ∧
      ∀ i, HasCoveringDimLE (frontier (V i)) n := by
  obtain ⟨R, hr, hrc, hrl, hru⟩ := precise_refinement U ho hc
  obtain ⟨F, hf, hF, hfr⟩ := exists_iUnion_eq_closed_subset hr hrl.point_finite hrc
  choose A ha hfa har hdim using fun i => lemma_1_3_separable hd (hF i) (hr i) (hfr i)
  have hla : LocallyFinite A := hrl.subset fun i => subset_closure.trans (har i)
  have hca : ⋃ i, A i = univ := eq_univ_of_univ_subset (hf.ge.trans (iUnion_mono hfa))
  obtain ⟨V, hv, hva, hdisj, hcov, hbound⟩ :=
    exists_disjoint_refinement_of_small_frontiers ha hla hca hdim
  refine ⟨V, hla.subset hva, hv, fun i => (closure_mono (hva i)).trans ((har i).trans (hru i)),
    hdisj, hcov, hbound, fun i => ?_⟩
  refine (IsEmbedding.inclusion ?_).hasCoveringDimLE hbound
  intro x hx hx'
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
  by_cases hij : i = j
  · subst j
    exact hx.2 (by rwa [(hv i).interior_eq])
  · have hs : V i ⊆ (V j)ᶜ := fun _ hy => disjoint_left.mp (hdisj hij) hy
    exact closure_minimal hs (hv j).isClosed_compl hx.1 hj

end Separable

section Compact

variable [MetrizableSpace X] [CompactSpace X] {n : ℕ}

/-- **Lemma 1.3** (p. 16) for compact metrizable spaces. -/
theorem lemma_1_3_compact (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧ HasCoveringDimLE (frontier V) n :=
  lemma_1_3_separable hd hK ho hs

/-- **Lemma 1.6** (p. 16) for finite groups acting on compact metrizable spaces. -/
theorem lemma_1_6_finite_compact {G : Type*} [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hd : HasCoveringDimLE X (n + 1)) (hK : IsClosed K)
    (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n :=
  lemma_1_6_finite_separable hd hK ho hs hi

/-- **Lemma 1.14** (pp. 20–21) for compact metrizable spaces, with the covering
condition on the closures. -/
theorem lemma_1_14_closure_compact (hd : HasCoveringDimLE X (n + 1))
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, LocallyFinite V ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, closure (V i) ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (⋃ i, closure (V i)) = univ ∧ HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n ∧
      ∀ i, HasCoveringDimLE (frontier (V i)) n :=
  lemma_1_14_closure_separable hd ho hc

end Compact

end KushkuleyBalanov
