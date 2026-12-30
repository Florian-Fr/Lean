module

public import TopComb.Heawood.ConicEmbedding
public import TopComb.Heawood.RandomConic
public import TopComb.Probability.RandomGraph.TorsionRandomModel
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex

/-!
# Random complexes in manifolds

Let `k ≥ 1`, let `p = p(n)` be a sequence of probabilities, and let `X` be one of the following
random complexes on `n` vertices:

* the `k`-skeleton of the clique complex of the random graph `G(n, p)`, where
  `n p^{4k+4} / log n → ∞`;
* the random complex `Y_k(n, p)` of Linial and Meshulam, where
  `n p^{binom(4k+4, k)} / log n → ∞`.

There is a constant `c > 0`, which depends only on `k`, such that with probability tending to one
every manifold `M` of dimension `2k` in which `X` has a homological `ℤ/2`-embedding satisfies
`β_k(M) ≥ c f_k(X)`.  Here `M` has no boundary and need not be compact or connected, and
`β_k(M)` is the dimension of `H_k(M; ℤ/2)`; it is assumed to be finite, since there is nothing to
prove otherwise.  The theorems are `TopComb.Heawood.random_clique_embedding_bound` and
`TopComb.Heawood.random_linialMeshulam_embedding_bound`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology TopComb.ExteriorRank TopComb
open TopComb.InvolutionDegree TopComb.EquivariantDiagonal TopComb.Expansion
open scoped SimpleGraph

namespace TopComb.Heawood

variable {k : ℕ}

/-- For every manifold `M` of dimension `2k` with finite `H_k(M; ℤ/2)` in which the complex `L` has
a homological `ℤ/2`-embedding, `β_k(M)` is at least `c` times the number of `k`-dimensional faces
of `L`. -/
def ManifoldBound {V : Type} [DecidableEq V] (L : PreAbstractSimplicialComplex V) (k : ℕ) (c : ℝ) :
    Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M]
    [Module.Finite (ZMod 2) (H M k)] (a : ∀ q, Finset V → InvolutionDegree.Chain M q),
    IsHomologicalEmbedding L k a →
      c * ({s | s ∈ L.faces ∧ #s = k + 1}.ncard : ℝ) ≤ Module.finrank (ZMod 2) (H M k)

/-- A complex with a conic completion satisfies the bound. -/
theorem HasConicCompletion.manifoldBound (hk : 1 ≤ k) {V : Type} [Fintype V] [DecidableEq V]
    {X : Set (Finset V)} (h : HasConicCompletion k X) {L : PreAbstractSimplicialComplex V}
    (hL : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ s ∈ X) :
    ManifoldBound L k (coeffA (k + 1) / 2) := by
  intro M _ _ _ _ a ha
  obtain ⟨⟨K, hK, hX, hc⟩, hf⟩ := h
  have hLK : IsSkeleton K k L := fun s => by rw [hL, hX]; rfl
  have hc' : RobustlyConic K (k + 1) := by convert hc
  have hcount : ∀ d ≤ k + 1, faceCount X d = faceCount K d := fun d hd =>
    faceCount_congr fun s hs => by
      rw [hX]
      exact ⟨fun h => h.1, fun h => ⟨h, hs.trans_le hd⟩⟩
  have hn : {s | s ∈ L.faces ∧ #s = k + 1}.ncard = faceCount X (k + 1) := by
    rw [faceCount_eq_card, ← Set.ncard_coe_finset]
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, coe_filter, mem_univ, true_and, hL]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨card_pos.1 (by omega), h.1⟩, h.2⟩⟩
  rw [hn]
  refine hf.trans ?_
  rw [hcount _ le_rfl, hcount _ k.le_succ]
  exact conic_embedding_bound hk hK hc' hLK ha

/-- **Random clique complexes in manifolds.** For every `k ≥ 1` there is a constant `c > 0` such
that the following holds.  If `n p^{4k+4} / log n → ∞`, then with probability tending to one every
manifold `M` of dimension `2k` in which the `k`-skeleton `X` of the clique complex of `G(n, p)` has
a homological `ℤ/2`-embedding satisfies `β_k(M) ≥ c f_k(X)`. -/
theorem random_clique_embedding_bound (hk : 1 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ → unitInterval,
    Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (4 * k + 4) / Real.log n) atTop atTop →
    Tendsto (fun n => G(Fin n, p n).real
      {G | ManifoldBound (G.cliqueComplex.toPreAbstractSimplicialComplex.skeleton k) k c})
      atTop (𝓝 1) := by
  refine ⟨coeffA (k + 1) / 2, half_pos (coeffA_pos _ k.succ_pos), fun p hp => ?_⟩
  refine tendsto_real_mono (fun n => G(Fin n, p n)) (random_clique_conic k p hp)
    (Eventually.of_forall fun n G hG => HasConicCompletion.manifoldBound hk hG fun s => ?_)
  change s ∈ G.cliqueComplex.toPreAbstractSimplicialComplex.skeleton k ↔ _
  rw [PreAbstractSimplicialComplex.mem_skeleton]
  change (s ∈ G.cliqueComplex ∧ _) ↔ _
  rw [SimpleGraph.mem_cliqueComplex_iff]
  exact and_assoc

/-- **Random complexes of Linial and Meshulam in manifolds.** For every `k ≥ 1` there is a constant
`c > 0` such that the following holds.  If `n p^{binom(4k+4, k)} / log n → ∞`, then with probability
tending to one every manifold `M` of dimension `2k` in which the random complex `X = Y_k(n, p)` has
a homological `ℤ/2`-embedding satisfies `β_k(M) ≥ c f_k(X)`. -/
theorem random_linialMeshulam_embedding_bound (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ → unitInterval,
    Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ) ^ (4 * k + 4).choose k / Real.log n) atTop atTop →
    Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
      {Y | ManifoldBound (LinialMeshulam.lmSimplicial k Y).toPreAbstractSimplicialComplex k c})
      atTop (𝓝 1) := by
  refine ⟨coeffA (k + 1) / 2, half_pos (coeffA_pos _ k.succ_pos), fun p hp => ?_⟩
  refine tendsto_real_mono (fun n => linialMeshulam (Fin n) k (p n))
    (random_linialMeshulam_conic k p hp)
    (Eventually.of_forall fun n Y hY => HasConicCompletion.manifoldBound hk hY fun s => ?_)
  exact LinialMeshulam.mem_lmSimplicial hk

end TopComb.Heawood
