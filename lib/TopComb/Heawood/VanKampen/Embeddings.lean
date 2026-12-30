module

public import TopComb.EquivariantDiagonal.ForbiddenMinors
public import TopComb.Heawood.VanKampen.ContinuousMaps
public import TopComb.Heawood.VanKampen.JoinBoundary

/-!
# Continuous almost embeddings in manifolds

The results on homological embeddings in manifolds have the following consequences for continuous
maps from the polyhedron of a simplicial complex to a topological manifold `M` that map disjoint
faces to disjoint sets. This includes all embeddings.

* `TopComb.Heawood.VanKampen.join_bound_of_almostEmbedding`: if the join `[n]^{*(k+1)}` of `k + 1`
  copies of the discrete set with `n ≥ 4` elements has such a map to a manifold of dimension `2k`,
  then `dim H_k(M; ℤ/2) ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k`.
* `TopComb.Heawood.VanKampen.not_isAlmostEmbedding_triplesJoinSimplex`: the join `[3]^{*r} * Δ^s`
  has no such map to a manifold of dimension `2r + s - 1 ≥ 1`.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.InvolutionDegree TopComb.Nerve TopComb.EquivariantDiagonal

namespace TopComb.Heawood.VanKampen

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **Almost embeddings of joins in manifolds.** Let `k ≥ 1` and `n ≥ 4`, and let `M` be a manifold
of dimension `2k` for which `H_k(M; ℤ/2)` is finite. If the join of `k + 1` copies of the discrete
set with `n` elements has an almost embedding in `M`, then
`dim H_k(M; ℤ/2) ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k`. -/
theorem join_bound_of_almostEmbedding {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hE : Module.finrank ℝ E = 2 * k) [Module.Finite (ZMod 2) (H M k)]
    {g : C(Poly (discreteJoin (k + 1) n), M)} (hg : IsAlmostEmbedding g) :
    (2 : ℝ) ^ (1 - ((k : ℤ) + 1) ^ 2) * n ^ (k + 1) - (2 * k + 3) * n ^ k ≤
      Module.finrank (ZMod 2) (H M k) := by
  obtain ⟨a, ha, -⟩ := exists_isHomologicalAlmostEmbedding (fun _ ↦ card_le_of_mem) hg
  exact join_bound hk hn hE (ha.isHomologicalEmbedding k)

/-- The join `[3]^{*r} * Δ^s` has no almost embedding in a manifold of dimension
`2r + s - 1 = d ≥ 1`. -/
theorem not_isAlmostEmbedding_triplesJoinSimplex {r s d : ℕ} (hE : Module.finrank ℝ E = d)
    (hd : 1 ≤ d) (hrs : 2 * r + s = d + 1) (g : C(Poly (triplesJoinSimplex r s), M)) :
    ¬ IsAlmostEmbedding g := by
  intro hg
  obtain ⟨a, ha, -⟩ := exists_isHomologicalAlmostEmbedding
    (N := Fintype.card (Fin r × Fin 3 ⊕ Fin (s + 1))) (fun s _ ↦ (card_le_univ s).trans (by omega))
    hg
  exact not_isHomologicalAlmostEmbedding hE hd hrs a ha

end TopComb.Heawood.VanKampen
