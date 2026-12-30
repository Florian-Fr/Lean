module

public import TopComb.EquivariantDiagonal.ManifoldCollar
public import TopComb.EquivariantDiagonal.AlmostEmbedding
public import TopComb.Heawood.VanKampen.JoinBound

/-!
# Joins of discrete sets in manifolds with boundary

Let `M` be a topological manifold of dimension `2k` with boundary, and let `M⁺` be the manifold
without boundary that is obtained from `M` by gluing an open collar to the boundary. Intersection
numbers of chains in `M` are defined as intersection numbers in `M⁺`, so a homological
`ℤ/2`-embedding in `M` is a chain map with values in the chains of `M` that is a homological
`ℤ/2`-embedding in `M⁺` (`TopComb.Heawood.VanKampen.IsHomologicalEmbeddingWithBoundary`). The
inclusion of `M` in `M⁺` is a homotopy equivalence, and the bounds for the joins `[n]^{*(k+1)}` in
manifolds without boundary give the same bounds for `M`
(`TopComb.Heawood.VanKampen.join_bound_cardinal_of_boundary`,
`TopComb.Heawood.VanKampen.join_bound_of_boundary`,
`TopComb.Heawood.VanKampen.one_le_of_join_of_boundary`).
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal
open scoped BigOperators

namespace TopComb.Heawood.VanKampen

variable {k n j : ℕ} {M : Type} [TopologicalSpace M]

/-- **A homological `ℤ/2`-embedding in a manifold with boundary** of dimension `j + 1 = 2k`. The
intersection numbers are taken in the union of the manifold with an open collar. -/
def IsHomologicalEmbeddingWithBoundary {V : Type} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (k j : ℕ) (a : ∀ q, Finset V → Chain M q) : Prop :=
  IsHomologicalEmbedding K k fun q s ↦ InvolutionDegree.push (collarIncl M j) q (a q s)

/-- A homological almost embedding in a manifold with boundary is a homological
`ℤ/2`-embedding. -/
theorem isHomologicalEmbeddingWithBoundary {V : Type} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {a : ∀ q, Finset V → Chain M q}
    (ha : IsHomologicalAlmostEmbedding K a) (k j : ℕ) :
    IsHomologicalEmbeddingWithBoundary K k j a :=
  (ha.push (collarIncl M j) isClosedEmbedding_collarIncl.injective).isHomologicalEmbedding k

variable [T2Space M] {a : ∀ q, Finset (Fin (k + 1) × Fin n) → Chain M q}

/-- **Joins in manifolds with boundary.** Let `k ≥ 1` and `n ≥ 4`, and let `M` be a manifold of
dimension `2k` with boundary. If the join of `k + 1` copies of the discrete set with `n` elements
has a homological `ℤ/2`-embedding in `M`, then `n^{k+1} ≤ 2^{(k+1)²-1} (β + (2k+3) n^k)` for the
dimension `β` of `H_k(M; ℤ/2)`, as cardinal numbers. -/
theorem join_bound_cardinal_of_boundary (hk : 1 ≤ k) (hn : 4 ≤ n) (hj : j + 1 = 2 * k)
    (hM : IsManifoldWithBoundaryOfDim M j)
    (ha : IsHomologicalEmbeddingWithBoundary (discreteJoin (k + 1) n) k j a) :
    ((n ^ (k + 1) : ℕ) : Cardinal) ≤
      2 ^ ((k + 1) ^ 2 - 1) * (Module.rank (ZMod 2) (H M k) + (2 * k + 3) * n ^ k) := by
  obtain ⟨hc⟩ := nonempty_chartedSpace_withCollar hM
  rw [(collarHomology (M := M) (k := j) k).rank_eq]
  exact join_bound_cardinal (E := EuclideanSpace ℝ (Fin (j + 1))) hk hn
    (finrank_euclideanSpace_fin.trans hj) ha

/-- **Joins in manifolds with boundary**, for finite `β = dim H_k(M; ℤ/2)`:
`β ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k`. -/
theorem join_bound_of_boundary (hk : 1 ≤ k) (hn : 4 ≤ n) (hj : j + 1 = 2 * k)
    (hM : IsManifoldWithBoundaryOfDim M j) [Module.Finite (ZMod 2) (H M k)]
    (ha : IsHomologicalEmbeddingWithBoundary (discreteJoin (k + 1) n) k j a) :
    (2 : ℝ) ^ (1 - ((k : ℤ) + 1) ^ 2) * n ^ (k + 1) - (2 * k + 3) * n ^ k ≤
      Module.finrank (ZMod 2) (H M k) := by
  obtain ⟨hc⟩ := nonempty_chartedSpace_withCollar hM
  have := Module.Finite.equiv (collarHomology (M := M) (k := j) k)
  rw [(collarHomology (M := M) (k := j) k).finrank_eq]
  exact join_bound (E := EuclideanSpace ℝ (Fin (j + 1))) hk hn
    (finrank_euclideanSpace_fin.trans hj) ha

/-- If the join of `k + 1` copies of the discrete set with `n ≥ 3` elements has a homological
`ℤ/2`-embedding in a manifold `M` of dimension `2k` with boundary, then `H_k(M; ℤ/2) ≠ 0`. -/
theorem one_le_of_join_of_boundary (hk : 1 ≤ k) (hn : 3 ≤ n) (hj : j + 1 = 2 * k)
    (hM : IsManifoldWithBoundaryOfDim M j) [Module.Finite (ZMod 2) (H M k)]
    (ha : IsHomologicalEmbeddingWithBoundary (discreteJoin (k + 1) n) k j a) :
    1 ≤ Module.finrank (ZMod 2) (H M k) := by
  obtain ⟨hc⟩ := nonempty_chartedSpace_withCollar hM
  have := Module.Finite.equiv (collarHomology (M := M) (k := j) k)
  rw [(collarHomology (M := M) (k := j) k).finrank_eq]
  exact one_le_of_join (E := EuclideanSpace ℝ (Fin (j + 1))) hk hn
    (finrank_euclideanSpace_fin.trans hj) ha

end TopComb.Heawood.VanKampen
