module

public import TopComb.Greedoids.Overview

/-!
# Section 6: greedoids

A. Björner, *Topological methods*, Section 6, pp. 1830–1831: the axioms, matroids and branching
greedoids, connectivity, and Proposition 6.2.

`Greedoid E` is the type of the greedoids on a set `E`, with the feasible sets `F.Feasible A` for
finite subsets `A` of `E`. The ground set is finite where the rank or bases occur.
`FeasiblePoset F` is the poset of the nonempty feasible sets. `IsConnBelow n X` says that the space
`X` is `(n - 1)`-connected.

In Proposition 6.2 the rank `r` of the greedoid is assumed to be at least `k`. Without this
condition the poset is `(min k r - 2)`-connected (`proposition_6_2_min`), and the condition cannot
be omitted (`proposition_6_2_example`).
-/

@[expose] public section

open Finset TauCeti.AbstractSimplicialComplex TopComb TopComb.Carriers TopComb.Greedoids
  TopologicalSpace

namespace TopologicalMethods

variable {E : Type*} [DecidableEq E]

/-! ### Greedoids -/

/-- **The axioms (G1), (G2), (G3)** (p. 1830): a family of finite subsets of `E` is the family of
the feasible sets of a greedoid if and only if it satisfies the three axioms. -/
theorem section_6_greedoid_axioms (𝓕 : Finset E → Prop) :
    (∃ F : Greedoid E, F.Feasible = 𝓕) ↔ 𝓕 ∅ ∧
      (∀ A, 𝓕 A → A ≠ ∅ → ∃ x ∈ A, 𝓕 (A.erase x)) ∧
      ∀ A B, 𝓕 A → 𝓕 B → B.card < A.card → ∃ x ∈ A \ B, 𝓕 (insert x B) := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.feasible_empty, fun A hA hne => F.exists_erase hA (nonempty_iff_ne_empty.2 hne),
      fun A B hA hB h => ?_⟩
    obtain ⟨x, hx, hxB, h'⟩ := F.exists_insert hA hB h
    exact ⟨x, mem_sdiff.2 ⟨hx, hxB⟩, h'⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨𝓕, h1, fun A hA hne => h2 A hA hne.ne_empty, fun A B hA hB h => ?_⟩, rfl⟩
    obtain ⟨x, hx, h'⟩ := h3 A B hA hB h
    exact ⟨x, (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2, h'⟩

/-- **The axiom (G4) of interval greedoids** (p. 1830). -/
theorem section_6_isInterval_iff {F : Greedoid E} : F.IsInterval ↔
    ∀ ⦃A B C x⦄, F.Feasible A → F.Feasible B → F.Feasible C → A ⊂ B → B ⊂ C → x ∉ C →
      F.Feasible (insert x A) → F.Feasible (insert x C) → F.Feasible (insert x B) :=
  Iff.rfl

/-- **Bases** (p. 1830): the maximal feasible sets all have the same cardinality, the rank. -/
theorem section_6_card_bases [Finite E] {F : Greedoid E} {B : Finset E}
    (hB : Maximal F.Feasible B) : B.card = F.rank :=
  Greedoid.IsBase.card hB

/-- **Matroids are interval greedoids** (p. 1830); the feasible sets are the independent sets, and
the bases are the bases of the matroid. -/
theorem section_6_matroid (M : Matroid E) : (ofMatroid M).IsInterval ∧
    (∀ A : Finset E, (ofMatroid M).Feasible A ↔ M.Indep A) ∧
      ∀ [Finite E] (B : Finset E), (ofMatroid M).IsBase B ↔ M.IsBase B :=
  ⟨isInterval_ofMatroid M, fun _ => Iff.rfl, fun _ => ofMatroid_isBase_iff M⟩

/-- **Branching greedoids are interval greedoids** (p. 1830): the feasible sets of the branching
greedoid of a finite graph with root `a` are the edge sets of the trees that contain `a`. -/
theorem section_6_branching {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) (a : V) :
    (branching G a).IsInterval ∧ ∀ T : Finset (Sym2 V), (branching G a).Feasible T ↔
      ∃ H : G.Subgraph, a ∈ H.verts ∧ H.coe.IsTree ∧ H.edgeSet = T :=
  ⟨isInterval_branching, fun _ => branching_feasible_iff⟩

/-- **Simplicial complexes** (p. 1831): the feasible sets of a greedoid are closed under subsets if
and only if they are the independent sets of a matroid. -/
theorem section_6_matroid_iff {F : Greedoid E} :
    (∀ A B, F.Feasible B → A ⊆ B → F.Feasible A) ↔ ∃ M : Matroid E, ofMatroid M = F :=
  exists_ofMatroid_eq_iff.symm

/-! ### Connectivity -/

section Finite

variable [Finite E] {F : Greedoid E} {k : ℕ}

omit [Finite E] in
/-- **`k`-connected greedoids** (p. 1831), the definition. -/
theorem section_6_isKConnected_iff : F.IsKConnected k ↔ ∀ A, F.Feasible A → ∃ B, F.Feasible B ∧
    A ⊆ B ∧ (B \ A).card = min k (F.rank - A.card) ∧ ∀ C, A ⊆ C → C ⊆ B → F.Feasible C :=
  Iff.rfl

/-- **Matroids of rank `r` are `r`-connected** (p. 1831), and `k`-connected for every `k`. -/
theorem section_6_matroid_connected (M : Matroid E) (k : ℕ) : (ofMatroid M).IsKConnected k :=
  isKConnected_ofMatroid M

/-- **The branching greedoid of a `k`-connected rooted graph is `k`-connected** (p. 1831). It is
enough that the root cannot be separated from another vertex by removing fewer than `k` vertices. -/
theorem section_6_branching_connected {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} (hG : ∀ (v : V) (s : Set V), s.encard < k → (ha : a ∉ s) → (hv : v ∉ s) →
      (G.induce sᶜ).Reachable ⟨a, ha⟩ ⟨v, hv⟩) : (branching G a).IsKConnected k :=
  isKConnected_branching fun v => SimpleGraph.isVertexReachable_def.2 fun s hs ha hv =>
    hG v s hs ha hv

/-- **The branching greedoid of a `k`-connected graph is `k`-connected** (p. 1831), for every
root. -/
theorem section_6_branching_connected' {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected k) (a : V) : (branching G a).IsKConnected k :=
  isKConnected_branching_of_isVertexConnected hG

/-- **Proposition 6.2** (Björner, Korte and Lovász; p. 1831): let `F` be a `k`-connected interval
greedoid of rank at least `k`, `k ≥ 2`. Then the poset of the nonempty feasible sets is
`(k - 2)`-connected. The statement holds for `k = 1` as well. -/
theorem proposition_6_2 (hF : F.IsInterval) (hk : F.IsKConnected k) (hk1 : 1 ≤ k)
    (hr : k ≤ F.rank) : IsConnBelow (k - 1) (orderComplex (FeasiblePoset F)).Realization := by
  have h := isConnBelow_feasiblePoset hF hk hk1 (hk1.trans hr)
  rwa [min_eq_left hr] at h

/-- **Proposition 6.2 for arbitrary rank** (p. 1831): the poset of the nonempty feasible sets of a
`k`-connected interval greedoid of rank `r ≥ 1` is `(min k r - 2)`-connected. -/
theorem proposition_6_2_min (hF : F.IsInterval) (hk : F.IsKConnected k) (hk1 : 1 ≤ k)
    (hr : 1 ≤ F.rank) :
    IsConnBelow (min k F.rank - 1) (orderComplex (FeasiblePoset F)).Realization :=
  isConnBelow_feasiblePoset hF hk hk1 hr

/-- **The condition on the rank in Proposition 6.2**: the uniform matroid of rank one on two
elements is `k`-connected for every `k`, and the poset of its nonempty feasible sets is not
connected. -/
theorem proposition_6_2_example : ∃ F : Greedoid (Fin 2), F.rank = 1 ∧ F.IsInterval ∧
    (∀ k, F.IsKConnected k) ∧ ¬ IsConnBelow 1 (orderComplex (FeasiblePoset F)).Realization :=
  let ⟨F, h1, h2, _, h3, h4⟩ := exists_isKConnected_not_isConnBelow
  ⟨F, h1, h2, h3, h4⟩

omit [Finite E] in
/-- **After Proposition 6.2** (p. 1831): the minimal nonempty feasible sets of an interval greedoid
are a crosscut of the poset of the nonempty feasible sets, and the crosscut complex is the complex
of a matroid; if the greedoid is `k`-connected of rank at least `k`, the matroid has rank at least
`k`. A set of minimal feasible sets, which have one element each, is identified with its union. -/
theorem section_6_crosscut (hF : F.IsInterval) :
    IsCrosscut {A : FeasiblePoset F | IsMin A} ∧ (∀ A : FeasiblePoset F, IsMin A ↔ A.1.card = 1) ∧
      ∃ M : Matroid E, (∀ σ, σ ∈ boundedSubsets {A : FeasiblePoset F | IsMin A} ↔
          σ.Nonempty ∧ M.Indep (σ.biUnion fun A => A.1.1 : Finset E)) ∧
        ∀ k : ℕ, F.IsKConnected k → k ≤ F.rank → k ≤ M.eRank :=
  ⟨isCrosscut_minimal hF, fun _ => isMin_feasiblePoset_iff, singletonMatroid hF,
    fun _ => mem_boundedSubsets_minimal_iff hF, fun _ => le_eRank_singletonMatroid hF⟩

end Finite

end TopologicalMethods
