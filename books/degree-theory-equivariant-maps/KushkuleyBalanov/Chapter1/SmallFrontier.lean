module

public import TopComb.Dimension.DisjointRefinement
public import TopComb.TransformationGroups.InvariantFrontier

/-!
# Chapter 1, §§1.1–1.2. Neighborhoods and disjoint refinements

We use the locally Euclidean case of the small frontier theorem. The dimension
is positive. For the disjoint refinement in Lemma 1.14 we use the formulation in
which the closures of the refining sets cover the space.
-/

@[expose] public section

open Set TopComb TopologicalSpace

namespace KushkuleyBalanov

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {n : ℕ} {K W : Set X}

/-- **Lemma 1.3** (p. 16), locally Euclidean case. The local dimension assumption
is needed only on the given closed set. -/
theorem lemma_1_3 (hK : IsClosed K) (h : ∀ x ∈ K, IsLocallyEuclideanAt x (n + 1))
    (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ HasCoveringDimLE (frontier U) n :=
  exists_open_small_frontier_of_isClosed hK h ho hs

/-- **Lemma 1.6** (p. 16), finite groups. For a closed set of locally Euclidean
points in an invariant open set we can choose the neighborhood invariant. This
works in particular for compact invariant sets and allows nontrivial stabilizers. -/
theorem lemma_1_6_finite {G : Type*} [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hK : IsClosed K) (h : ∀ x ∈ K, IsLocallyEuclideanAt x (n + 1))
    (ho : IsOpen W) (hs : K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ W ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  obtain ⟨U, hu, hku, hc, hd⟩ := lemma_1_3 hK h ho hs
  obtain ⟨V, hv, huv, hc', hi', hd'⟩ := exists_invariant_open_of_small_frontier hu hc hd hi
  exact ⟨V, hv, hku.trans huv, hc', hi', hd'⟩

/-- **Lemma 1.14** (pp. 20–21), covering by closures, locally Euclidean case. The
entire complement of the disjoint open refinement has dimension at most n. -/
theorem lemma_1_14_closure {ι : Type*} {U : ι → Set X} (h : ∀ x : X, IsLocallyEuclideanAt x (n + 1))
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, LocallyFinite V ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, closure (V i) ⊆ U i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (⋃ i, closure (V i)) = univ ∧ HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n ∧
      ∀ i, HasCoveringDimLE (frontier (V i)) n :=
  exists_disjoint_refinement_of_locallyEuclidean h ho hl hc

end KushkuleyBalanov
