module

public import TopBounds.Attr
public import TopComb.Kneser.Hypergraph
public import TopComb.Kneser.AFL

@[expose] public section

/-!
# Kneser hypergraphs and Sarkaria's inequality

Chromatic numbers of hypergraphs from the absence of `r`-fold coincidences of continuous maps, for
`r` a prime power. A family `F` of finite sets has the `r`-uniform Kneser hypergraph whose edges are
the `r`-tuples of pairwise disjoint members of `F`; `TopComb.FamilyColorable r k F` says that it has
a proper coloring with `k` colors, and `TopComb.familyChromatic r F` is its chromatic number. For a
simplicial complex `K` on the vertex set of `Δ_N` (`TopComb.Cx N`), `K.minNonfaces (Cx.full N)` is
the family of its minimal nonfaces.

* `sarkaria.sym`: Sarkaria's inequality. If a continuous map `K → ℝ^d` identifies no points of `r`
  pairwise disjoint faces and `(r - 1)(d + 1) ≤ N`, the Kneser hypergraph of the minimal nonfaces
  of `K` has chromatic number at least `⌊N / (r - 1)⌋ - d`; and its cover form.
* `kneser-hypergraph.sym`: the chromatic number of the Kneser hypergraph `KG^r(N + 1, n)` of the
  `n`-subsets of `{0, …, N}` is `⌈(N + 1 - r(n - 1)) / (r - 1)⌉` for `r` a prime power and
  `rn ≤ N + 1` (the Alon–Frankl–Lovász theorem); and it is at least `⌊N / (r - 1)⌋ - d` when
  `r (n - 2) < (r - 1) d` and `(r - 1)(d + 1) ≤ N`, through Sarkaria's inequality.
-/

namespace TopBounds.Kneser

open TopComb Finset

variable {r d N : ℕ}

/-! ### Sarkaria's inequality -/

/-- **Sarkaria's inequality.** Let `r` be a prime power, `(r - 1)(d + 1) ≤ N`, `K` a simplicial
complex on the vertices of `Δ_N`, and `f : K → ℝ^d` continuous such that no `r` pairwise disjoint
faces of `K` have images with a common point. Then the Kneser hypergraph of the minimal nonfaces of
`K` has chromatic number at least `⌊N / (r - 1)⌋ - d`. Corollary 4.7 of F. Frick, *Intersection
patterns of finite sets and of convex sets*, arXiv:1607.01003; K. S. Sarkaria (1990). -/
@[topbounds "sarkaria.sym"]
theorem le_familyChromatic (hpp : IsPrimePow r) (hN : (r - 1) * (d + 1) ≤ N) (K : Cx N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space)
    (hno : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ) :
    N / (r - 1) - d ≤ familyChromatic r (K.minNonfaces (Cx.full N)) :=
  le_familyChromatic_of_noCoincidence hpp hN K f hf hno

/-- **Tverberg points from colorings of the minimal nonfaces.** Let `r` be a prime power,
`(r - 1)(d + k + 1) ≤ N`, and let the Kneser hypergraph of the minimal nonfaces of `K` be
`k`-colorable. Then every continuous map `K → ℝ^d` maps `r` pairwise disjoint faces of `K` to
sets with a common point. Corollary 4.6 of arXiv:1607.01003. -/
@[topbounds "sarkaria.sym"]
theorem exists_tverberg_of_kgColorable {k : ℕ} (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + k + 1) ≤ N) (K : Cx N) (hc : KGColorable r k K (Cx.full N))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  exists_tverberg_of_kgColorable_simplex hpp hN K hc f hf

/-- **Sarkaria's theorem in cover form.** Let `r` be a prime power and `(r - 1)(d + k + 1) ≤ N`.
If the forbidden sets `G` are covered by `k` families none of which has `r` pairwise disjoint
members, every continuous map from the complex `Cx.ofMissing G` of sets containing no member of
`G` to `ℝ^d` maps `r` pairwise disjoint faces to sets with a common point. A consequence of
Theorem 4.5 and Corollary 4.6 of arXiv:1607.01003. -/
@[topbounds "sarkaria.sym"]
theorem sarkaria {k : ℕ} (hpp : IsPrimePow r) (hN : (r - 1) * (d + k + 1) ≤ N)
    (G : Set (Finset (Fin (N + 1)))) (C : Fin k → Set (Finset (Fin (N + 1))))
    (hC : ∀ i, NoDisjointFamily r (C i)) (hcov : G ⊆ ⋃ i, C i)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.ofMissing G).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ (Cx.ofMissing G).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  TopComb.sarkaria hpp hN G C hC hcov f hf

/-! ### Kneser hypergraphs -/

/-- **The chromatic number of Kneser hypergraphs.** For `r` a prime power, `n ≥ 2`,
`r (n - 2) < (r - 1) d` and `(r - 1)(d + 1) ≤ N`, the Kneser hypergraph `KG^r(N + 1, n)` has
chromatic number at least `⌊N / (r - 1)⌋ - d`. For `r = 2` and the least such `d` this is Lovász's
theorem `χ(KG(N + 1, n)) ≥ N + 3 - 2n`; in general it is a form of the theorem of N. Alon,
P. Frankl and L. Lovász (Trans. Amer. Math. Soc. 298, 1986) for prime powers, from Corollary 4.7
of arXiv:1607.01003 applied to the `(n - 2)`-skeleton of the simplex. -/
@[topbounds "kneser-hypergraph.sym"]
theorem le_familyChromatic_kneser {n : ℕ} (hpp : IsPrimePow r) (hn : 2 ≤ n)
    (hd : r * (n - 2) < (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    N / (r - 1) - d ≤ familyChromatic r {σ : Finset (Fin (N + 1)) | #σ = n} :=
  le_familyChromatic_kneserHypergraph hpp hn hd hN

/-- **Kneser hypergraphs are not colorable with few colors**: under the hypotheses of
`le_familyChromatic_kneser`, the `n`-subsets of `{0, …, N}` have no coloring with
`⌊N / (r - 1)⌋ - d - 1` colors without `r` pairwise disjoint sets of one color. -/
@[topbounds "kneser-hypergraph.sym"]
theorem not_familyColorable_kneser {n : ℕ} (hpp : IsPrimePow r) (hn : 2 ≤ n)
    (hd : r * (n - 2) < (r - 1) * d) (hN : (r - 1) * (d + 1) ≤ N) :
    ¬ FamilyColorable r (N / (r - 1) - d - 1) {σ : Finset (Fin (N + 1)) | #σ = n} :=
  not_familyColorable_kneserHypergraph hpp hn hd hN

/-- **The Alon–Frankl–Lovász theorem for prime powers**: for `r` a prime power, `n ≥ 1` and
`rn ≤ N + 1`, the Kneser hypergraph `KG^r(N + 1, n)` has chromatic number
`⌈(N + 1 - r(n - 1)) / (r - 1)⌉`, written `(N + 1 - r(n - 1) + r - 2) / (r - 1)` with natural
division (`TopComb.familyChromatic_kSets_of_isPrimePow`). N. Alon, P. Frankl, L. Lovász, Trans.
Amer. Math. Soc. 298 (1986). -/
@[topbounds "kneser-hypergraph.sym"]
theorem familyChromatic_kneser {n : ℕ} (hpp : IsPrimePow r) (hn : 1 ≤ n) (hN : r * n ≤ N + 1) :
    familyChromatic r {σ : Finset (Fin (N + 1)) | #σ = n} =
      (N + 1 - r * (n - 1) + r - 2) / (r - 1) :=
  familyChromatic_kSets_of_isPrimePow hpp hn hN

end TopBounds.Kneser
