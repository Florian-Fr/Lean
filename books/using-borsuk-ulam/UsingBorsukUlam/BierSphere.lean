module

public import TopComb.Simplicial.BierBistellar

/-!
# Theorem 5.6.2: the Bier spheres are spheres

Theorem 5.6.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003; corrected 2nd
printing 2008). As in `Chapter5.lean`, a simplicial complex `K ⊆ 2^{[n]}` is a hereditary set
system on `[n] = Fin n` (`IsLowerSet K`), and the Bier sphere `Bier_n(K)` is
`TopComb.Bier.bierComplex K`, a set system on `[n] × [2] = Fin n ⊕ Fin n`. Its polyhedron is the
standard geometric realization `TopComb.Realization (Bier.bierComplex K)` in `ℝ^{[n] × [2]}`: the
nonnegative vectors with coordinate sum `1` whose support is a face. The sphere `S^{-1}` is empty.
-/

@[expose] public section

open TopComb Examples Finset

namespace UsingBorsukUlam

/-- **Theorem 5.6.2** (the Bier spheres are spheres), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 117. For every simplicial complex `K ⊂ 2^{[n]}` (`K ≠ 2^{[n]}`, and `K ≠ ∅`), the simplicial
complex `Bier_n(K)` is an `(n − 2)`-sphere with at most `2n` vertices: its polyhedron is
homeomorphic to `S^{n−2}` when `n ≥ 2` and empty (the sphere `S^{−1}`) when `n = 1`.

The proof is the book's: induction over `K`, where adding a minimal nonface `F` changes
`Bier_n(K)` by a bistellar operation, realized here as two stellar subdivisions with a common
result (`TopComb.Bier.isCombinatorialSphere_bierPre_insert`). -/
theorem theorem_5_6_2 {n : ℕ} (K : Set (Finset (Fin n))) (hK : IsLowerSet K) (hne : K.Nonempty)
    (hKn : K ≠ Set.univ) :
    (2 ≤ n → Nonempty (Realization (Bier.bierComplex K) ≃ₜ Sphere (n - 2))) ∧
      (n = 1 → Realization (Bier.bierComplex K) = ∅) ∧
      {v | {v} ∈ Bier.bierComplex K}.ncard ≤ 2 * n := by
  obtain ⟨G, hG⟩ := hne
  have hemp : ∅ ∈ K := hK (empty_subset G) hG
  refine ⟨fun h2 => ?_, fun h1 => ?_, ?_⟩
  · have h := Bier.nonempty_homeomorph_realization_bierComplex (by simpa using h2) hK hemp hKn
    rwa [Fintype.card_fin] at h
  · exact Bier.realization_bierComplex_eq_empty (by simpa using h1) hK hemp hKn
  · simpa using Bier.ncard_vertices_bierComplex_le K

end UsingBorsukUlam
