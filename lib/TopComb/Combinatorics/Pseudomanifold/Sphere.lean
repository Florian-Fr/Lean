module

public import TopComb.Combinatorics.Pseudomanifold.Stacking
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

/-!
# Combinatorial spheres are pseudomanifolds

A combinatorial `n`-sphere (TauCeti's `IsCombinatorialSphere`: stellar equivalent to the boundary
of an `(n + 1)`-simplex) is an `n`-pseudomanifold in the sense of arXiv:1701.04955, §4
(`IsClosedPseudomanifold`): it is finite, every ridge lies in exactly two facets, it is strongly
connected, and the links of its faces of codimension at least two are connected.

* `isConnectedComplex_of_isPseudomanifold`: a strongly connected pure complex of dimension at
  least one with a vertex is connected.
* `IsCombinatorialSphere.isConnectedComplex`: a combinatorial `n`-sphere with `n ≥ 1` is
  connected.
* `IsCombinatorialSphere.isClosedPseudomanifold`: a combinatorial `n`-sphere is a closed
  `n`-pseudomanifold.
* `IsStacked.exists_isStackingVertex`: a stacked complex other than the boundary of a simplex has
  a stacking vertex.

The ridge condition, strong connectivity and the fact that links of combinatorial spheres are
combinatorial spheres are PaperLib's `IsCombinatorialSphere.isClosedWeakPseudomanifold`,
`IsCombinatorialSphere.isPseudomanifold` and `IsCombinatorialSphere.link_isCombinatorialSphere`.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι : Type*} [DecidableEq ι]

/-- Two vertices of a face are joined by an edge (or are equal). -/
theorem pair_mem_of_mem {K : PreAbstractSimplicialComplex ι} {F : Finset ι} (hF : F ∈ K)
    {a b : ι} (ha : a ∈ F) (hb : b ∈ F) : ({a, b} : Finset ι) ∈ K :=
  (K.isRelLowerSet_faces hF).2 (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    (Finset.insert_nonempty a {b})

/-- A strongly connected pure complex of dimension at least one with a vertex is connected: two
facets that share a ridge share a vertex, and the vertices of a facet are pairwise joined by
edges. -/
theorem isConnectedComplex_of_isPseudomanifold {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hn : 1 ≤ n) (hK : K.IsPseudomanifold n) {x₀ : ι} (hx₀ : ({x₀} : Finset ι) ∈ K) :
    IsConnectedComplex K := by
  obtain ⟨hw, hconn⟩ := isPseudomanifold_iff.mp hK
  set R : ι → ι → Prop := fun a b => ({a, b} : Finset ι) ∈ K
  -- along a chain of ridge-adjacent facets, any vertex of the first is joined to any vertex of
  -- the last
  have key : ∀ F G : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1},
      Relation.ReflTransGen (fun τ₁ τ₂ => RidgeAdjacent n τ₁.1 τ₂.1) F G →
      ∀ a ∈ F.1, ∀ b ∈ G.1, Relation.ReflTransGen R a b := by
    intro F G h
    induction h with
    | refl =>
      intro a ha b hb
      exact Relation.ReflTransGen.single (pair_mem_of_mem F.2.1 ha hb)
    | @tail G' G'' _ hadj ih =>
      intro a ha b hb
      have hne : ((G'.1 : Set ι) ∩ (G''.1 : Set ι)).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [(ridgeAdjacent_def n _ _).mp hadj |>.2]; omega)
      obtain ⟨c, hc1, hc2⟩ := hne
      exact (ih a ha c hc1).tail (pair_mem_of_mem G''.2.1 hc2 hb)
  refine ⟨⟨x₀, hx₀⟩, fun x y hx hy => ?_⟩
  obtain ⟨F, hF, hxF, hFc⟩ := hw.isPure.exists_coface hx
  obtain ⟨G, hG, hyG, hGc⟩ := hw.isPure.exists_coface hy
  exact key ⟨F, hF, hFc⟩ ⟨G, hG, hGc⟩ (hconn _ _) x (Finset.singleton_subset_iff.mp hxF) y
    (Finset.singleton_subset_iff.mp hyG)

omit [DecidableEq ι] in
/-- A nonvoid complex has a vertex. -/
theorem exists_singleton_mem_of_ne_bot {K : PreAbstractSimplicialComplex ι} (h : K ≠ ⊥) :
    ∃ x, ({x} : Finset ι) ∈ K := by
  by_contra hno
  push Not at hno
  refine h (PreAbstractSimplicialComplex.ext (Set.eq_empty_iff_forall_notMem.mpr fun σ hσ => ?_))
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
  exact hno x ((K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x))

/-- A combinatorial `n`-sphere with `n ≥ 1` is connected. -/
theorem IsCombinatorialSphere.isConnectedComplex {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hn : 1 ≤ n) (hK : K.IsCombinatorialSphere n) : IsConnectedComplex K := by
  obtain ⟨x, hx⟩ := exists_singleton_mem_of_ne_bot hK.ne_bot
  exact isConnectedComplex_of_isPseudomanifold hn hK.isPseudomanifold hx

/-- **Combinatorial spheres are pseudomanifolds.** A combinatorial `n`-sphere is a closed
`n`-pseudomanifold in the sense of arXiv:1701.04955, §4: finite, pure, strongly connected, every
ridge in exactly two facets, and the links of the faces of codimension at least two connected
(they are combinatorial spheres of dimension at least one). -/
theorem IsCombinatorialSphere.isClosedPseudomanifold {K : PreAbstractSimplicialComplex ι}
    {n : ℕ} (hK : K.IsCombinatorialSphere n) : IsClosedPseudomanifold K n := by
  refine ⟨⟨hK.finite_faces, hK.isPseudomanifold, fun τ hτ hτc => ?_⟩,
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).2⟩
  have hlk := hK.link_isCombinatorialSphere hτ (by omega)
  exact IsCombinatorialSphere.isConnectedComplex (by omega) hlk

/-- A stacked complex is either the boundary of a simplex or has a stacking vertex: the vertex of
the last stacking. -/
theorem IsStacked.exists_isStackingVertex {B : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : IsStacked n B) :
    (∃ V : Finset ι, V.card = n + 2 ∧ B = PreAbstractSimplicialComplex.simplexBoundary V) ∨
      ∃ v, IsStackingVertex B n v := by
  cases h with
  | simplexBoundary hV => exact Or.inl ⟨_, hV, rfl⟩
  | stack hB hσ hσc hv =>
    exact Or.inr ⟨_, _, _, IsCombinatorialSphere.isClosedPseudomanifold hB.isCombinatorialSphere,
      hσ, hσc, hv, rfl⟩

end TopComb.Pseudomanifold
