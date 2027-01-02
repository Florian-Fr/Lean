module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import TopComb.Boxicity.Interval
public import TopComb.Kneser.GeneralPositionCover

/-!
# Definitions and facts from Sections 1–3 of arXiv:2611.17183

L. S. Chandran, S. K. Sahoo, *New bounds on the boxicity of Kneser graphs*, arXiv:2611.17183.

The library defines the boxicity (`TopComb.Boxicity.boxicity`), the intersection dimension
(Definition 1.1, `TopComb.Boxicity.intersectionDim`) and the covering number (Definition 2.1,
`TopComb.Boxicity.coveringNumber`). This file has the facts that the paper states about them, the
adjacency in the complement of the Kneser graph, Greene's theorem (Theorem 3.2) and points in
general position on a sphere (Lemma 3.3).
-/

@[expose] public section

open SimpleGraph Finset TopComb TopComb.Boxicity
open scoped RealInnerProductSpace

namespace KneserBoxicity

/-- The Kneser graph `K(n,k)`: the vertices are the `k`-element subsets of a set with `n` elements,
and two vertices are adjacent if and only if they are disjoint. -/
abbrev K (n k : ℕ) : SimpleGraph {A : Finset (Fin n) // #A = k} := kneserGraph (Fin n) k

/-- In `K(n,k)` with `k ≥ 1`, two vertices are adjacent if and only if they are disjoint sets. -/
theorem K_adj {n k : ℕ} (hk : 1 ≤ k) {A B : {A : Finset (Fin n) // #A = k}} :
    (K n k).Adj A B ↔ Disjoint A.1 B.1 :=
  kneserGraph_adj_iff_disjoint hk A B

/-- In the complement of `K(n,k)`, two vertices are adjacent if and only if they are different sets
that intersect. -/
theorem compl_K_adj {n k : ℕ} (hk : 1 ≤ k) {A B : {A : Finset (Fin n) // #A = k}} :
    (K n k)ᶜ.Adj A B ↔ A ≠ B ∧ ¬Disjoint A.1 B.1 := by
  rw [compl_adj, K_adj hk]

universe u

variable {V W : Type u}

/-- **Section 2 of arXiv:2611.17183.** The boxicity of a graph is its intersection dimension for the
class of interval graphs. -/
theorem boxicity_eq (G : SimpleGraph V) :
    boxicity G = intersectionDim {H | IsIntervalGraph H} G :=
  boxicity_eq_intersectionDim G

/-- **Section 2 of arXiv:2611.17183.** The covering number of `G` for a class `𝒜` is the
intersection dimension of the complement of `G` for the class of the complements. -/
theorem coveringNumber_eq (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) :
    coveringNumber 𝒜 G = intersectionDim {H | Hᶜ ∈ 𝒜} Gᶜ :=
  coveringNumber_eq_intersectionDim_compl 𝒜 G

/-- **Observation 2.2 of arXiv:2611.17183.** Let `𝒜` be a class of graphs that contains all complete
graphs without one edge and is closed under isomorphisms and the deletion of vertices. Then the
intersection dimension of an induced subgraph of a graph `G` is at most that of `G`. -/
theorem observation_2_2 [Finite V] (𝒜 : ∀ V : Type u, Set (SimpleGraph V))
    (h𝒜 : ∀ (V : Type u) (u v : V), ⊤ \ edge u v ∈ 𝒜 V)
    (hdel : ∀ (V W : Type u) (f : W ↪ V), ∀ H ∈ 𝒜 V, H.comap f ∈ 𝒜 W)
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.IsIndContained G) :
    intersectionDim (𝒜 W) H ≤ intersectionDim (𝒜 V) G := by
  obtain ⟨f⟩ := hH
  have h : H = G.comap f.toEmbedding := by
    ext a b
    exact f.map_adj_iff.symm
  rw [h]
  exact intersectionDim_comap_le (h𝒜 V) _ (hdel V W _) G

/-- **Theorem 3.2 of arXiv:2611.17183** (J. E. Greene). If the sphere `S^{d-1}` in `ℝ^d` is the
union of `d` sets, each of which is open or closed, then one of the sets contains two antipodal
points. -/
theorem theorem_3_2 {d : ℕ} (hd : 1 ≤ d)
    (C : Fin d → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hC : ∀ i, IsOpen (C i) ∨ IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ) :
    ∃ j x, x ∈ C j ∧ -x ∈ C j := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact BorsukUlam.exists_antipodal_mem_of_open_or_closed C hC hcov

/-- **Lemma 3.3 of arXiv:2611.17183.** For `d ≥ 1` and every `N` there are `N` points on the sphere
`S^{d-1}` in `ℝ^d` such that no hyperplane through the origin contains `d` of them. -/
theorem lemma_3_3 {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ x : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 → #{i | ⟪a, (x i).1⟫ = 0} < d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨x, hx⟩ := exists_generalPosition_sphere m N
  exact ⟨x, fun a ha => Nat.lt_succ_of_le (hx a ha)⟩

end KneserBoxicity
