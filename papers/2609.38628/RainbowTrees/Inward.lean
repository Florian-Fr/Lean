module

public import RainbowTrees.Defs

/-!
# Inward partitions, balanced splittings and common weights

Theorems 1.4 and 4.2 and Corollaries 3.1 and 3.2 of arXiv:2609.38628. The tree `Q` has `L + 1 ≥ 2`
vertices, so that `L` is the number `s - 1` of the orientations in the paper.

The partition of the indices `0, 1, …, L` into the sets `G_j` is given by the map `G` that sends an
index to the part `Z_j` of its group; `TopComb.TreePartitions.IsSplitting` states that the partition
`P` is connected and has at least two parts, and that every part `Z` receives `|Z|` indices. The
indices `1, …, L` are written `c.succ` for `c : Fin L`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {W : Type*} [Fintype W] {Q : SimpleGraph W} {L : ℕ}

/-- **Theorem 1.4** of arXiv:2609.38628, inward partitions of oriented trees: for orientations `ω
1, …, ω L` of a tree with `L + 1 ≥ 2` vertices there are a partition of the vertices into at least
two connected sets and a distribution `G` of the indices `0, 1, …, L` to these sets such that
every set `Z` receives `|Z|` indices and is inward for `ω c` for each index `c ≠ 0` that it
receives. -/
theorem theorem_1_4 (hQ : Q.IsTree) (hL : 1 ≤ L) (hcard : Fintype.card W = L + 1)
    (ω : Fin L → Orientation Q) :
    ∃ (P : Finpartition (univ : Finset W)) (G : Fin (L + 1) → Finset W), IsSplitting Q P G ∧
      ∀ c : Fin L, (ω c).IsInward (G c.succ) :=
  exists_inward_partition hQ hL hcard ω

/-- **Corollary 3.1** of arXiv:2609.38628, balanced splitting: for real functions `μ 1, …, μ L` with
sum zero on the vertices of a tree with `L + 1 ≥ 2` vertices there are a connected partition into at
least two sets and a distribution of the indices `0, …, L` with `|Z|` indices for every set `Z` such
that `μ c (Z) ≥ 0` for each index `c ≠ 0` that `Z` receives. -/
theorem corollary_3_1 (hQ : Q.IsTree) (hL : 1 ≤ L) (hcard : Fintype.card W = L + 1)
    (μ : Fin L → W → ℝ) (hμ : ∀ c, ∑ x, μ c x = 0) :
    ∃ (P : Finpartition (univ : Finset W)) (G : Fin (L + 1) → Finset W), IsSplitting Q P G ∧
      ∀ c : Fin L, 0 ≤ ∑ x ∈ G c.succ, μ c x :=
  exists_balanced_splitting hQ hL hcard μ hμ

/-- **Corollary 3.2** of arXiv:2609.38628, integer splitting: for functions `e 1, …, e L` with
nonnegative integer values and sum `L` on the vertices there are partitions as in Corollary 3.1 with
`e c (Z) ≤ |Z| - 1` for each index `c ≠ 0` that `Z` receives. -/
theorem corollary_3_2 (hQ : Q.IsTree) (hL : 1 ≤ L) (hcard : Fintype.card W = L + 1)
    (e : Fin L → W → ℕ) (he : ∀ c, ∑ x, e c x = L) :
    ∃ (P : Finpartition (univ : Finset W)) (G : Fin (L + 1) → Finset W), IsSplitting Q P G ∧
      ∀ c : Fin L, ((∑ x ∈ G c.succ, e c x : ℕ) : ℤ) ≤ #(G c.succ) - 1 := by
  have hs : (0 : ℝ) < (L + 1 : ℕ) := by positivity
  have hsum : ∀ (c : Fin L) (Z : Finset W), ∑ x ∈ Z, (1 - (e c x : ℝ) - 1 / (L + 1 : ℕ)) =
      #Z - (∑ x ∈ Z, e c x : ℕ) - #Z / (L + 1 : ℕ) := fun c Z => by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_one, nsmul_eq_mul,
      mul_one_div, Nat.cast_sum]
  obtain ⟨P, G, hG, h⟩ := corollary_3_1 hQ hL hcard (fun c x => 1 - e c x - 1 / (L + 1 : ℕ))
    fun c => by rw [hsum, he, card_univ, hcard, div_self hs.ne']; push_cast; ring
  refine ⟨P, G, hG, fun c => ?_⟩
  have h1 := h c
  rw [hsum] at h1
  have h2 : (0 : ℝ) < #(G c.succ) := by
    exact_mod_cast card_pos.2 (P.nonempty_of_mem_parts (hG.mem_parts c.succ))
  have h3 : (0 : ℝ) < #(G c.succ) / (L + 1 : ℕ) := div_pos h2 hs
  have h4 : ((∑ x ∈ G c.succ, e c x : ℕ) : ℝ) < #(G c.succ) := by linarith
  have h5 : (∑ x ∈ G c.succ, e c x : ℕ) < #(G c.succ) := by exact_mod_cast h4
  omega

/-- **Theorem 4.2** of arXiv:2609.38628, common weights: for orientations `ω 1, …, ω L` of a tree
with `L + 1 ≥ 2` vertices there are nonnegative weights of the edges with sum `1` and different
vertices `β 1, …, β L` such that `β c` minimizes the reversal cost of `ω c`, the total weight of
the edges that point away from a vertex. The weights are given by a function on all unordered
pairs of vertices, of which only the values on the edges are used. -/
theorem theorem_4_2 (hQ : Q.IsTree) (hL : 1 ≤ L) (hcard : Fintype.card W = L + 1)
    (ω : Fin L → Orientation Q) :
    ∃ w : Sym2 W → ℝ, (∀ f ∈ Q.edgeFinset, 0 ≤ w f) ∧ ∑ f ∈ Q.edgeFinset, w f = 1 ∧
      ∃ β : Fin L → W, Function.Injective β ∧
        ∀ c z, reversalCost Q w (ω c) (β c) ≤ reversalCost Q w (ω c) z := by
  obtain ⟨w, h1, h2⟩ := exists_common_weights_orientation hQ hL hcard ω
  exact ⟨w, fun f _ => h1 f, h2⟩

end RainbowTrees
