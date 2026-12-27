# Complexes of graphs with bounded independence number

Minki Kim, Alan Lew, *Complexes of graphs with bounded independence number*, Israel J. Math. 249
(2022).

Source: arXiv:1912.12605 — https://arxiv.org/abs/1912.12605

Formalized in this collection; the authors of the paper were not involved.

The complex I_n(G) consists of the sets of vertices of a graph G that contain no independent set of
size n. Bounds for its collapsibility number for several classes of graphs give rainbow independent
sets. Theorems 1.1, 1.5, 1.6, 1.7 and 1.9, Propositions 1.2, 3.5 and 3.7, and the results of Section
7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (Kalai, Meshulam) | `TopComb.Leray.IsCollapsible.exists_isRainbow_notMem` | proved | For a d-collapsible complex every family of d + 1 sets that are not faces has a rainbow set that is not a face. |
| Proposition 1.2 | `TopComb.BoundedIndependence.rainbowIndepNumber_le_collapsibilityNumber_add_one` | proved | The number f_G(n) is at most the collapsibility number of I_n(G) plus one. |
| Theorem 1.5 | `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isChordal` | proved | For a chordal graph G the complex I_n(G) is (n - 1)-collapsible. |
| Theorem 1.6 | `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_degree_le` | proved | For a graph with maximum degree at most Δ, where Δ ≥ 1, the complex I_n(G) is Δ(n - 1)-collapsible. |
| Theorem 1.6, Δ = 0 | `TopComb.BoundedIndependence.not_isCollapsible_boundedIndepComplex_bot` | proved | For two isolated vertices, Δ = 0 and n = 2 the complex consists of two points and is not 0-collapsible, so the condition Δ ≥ 1 is needed. |
| Theorem 1.7 | `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_two_of_degree_le` | proved | For a graph with maximum degree at most Δ the collapsibility number of I_2(G) is at most ⌈(Δ + 1)/2⌉. |
| Theorem 1.9 | `TopComb.BoundedIndependence.IsClawFree.rainbowIndepNumber_le` | proved | In a claw-free graph with maximum degree at most Δ every family of ⌊(Δ/2 + 1)(n - 1)⌋ + 1 independent sets of size n has a rainbow independent set of size n. |
| Proposition 3.5, the bound | `TopComb.Leray.isCollapsible_of_isMissingFace_card_le` | proved | If all missing faces of a complex on V have dimension at most d, the collapsibility number is at most ⌊d\|V\|/(d + 1)⌋. |
| Proposition 3.5, equality | `TopComb.Leray.collapsibilityNumber_eq_iff_exists_finpartition` | proved | For d ≥ 1 the collapsibility number is d\|V\|/(d + 1) exactly for the joins of disjoint boundaries of d-dimensional simplices. |
| Proposition 3.7 (Khmelnitsky) | `TopComb.Leray.IsCollapsible.link` | proved | The links of a d-collapsible complex are d-collapsible. |
| Proposition 7.1 | `TopComb.BoundedIndependence.finrank_redHom_cyclePower` | proved | For the r-th power G of the cycle with (r + 1)n vertices, I_n(G) has the homology of a sphere of dimension (r + 1)(n - 1) - 1. |
| Section 7.1, rainbow sets | `TopComb.BoundedIndependence.rainbowIndepNumber_cyclePower` | proved | For this graph f_G(n) = (r + 1)(n - 1) + 1, so that Theorem 1.9 is best possible for even Δ. |
| Proposition 7.2 | `TopComb.BoundedIndependence.finrank_redHom_dodecahedralGraph` | proved | For the dodecahedral graph G the reduced homology of I_8(G) has dimension 4 in degree 15 and vanishes in all other degrees. |
| Section 7.2, rainbow sets | `TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralGraph` | proved | For the dodecahedral graph f_G(8) = 11. |
| Section 7.2, collapsibility | `TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralGraph` | proved | For the dodecahedral graph the collapsibility number of I_8(G) is at least 16. |
| Conjecture 1.4 | `TopComb.BoundedIndependence.not_forall_isCollapsible_boundedIndepComplex` | proved | The collapsibility number of I_n(G) is not at most ⌈(Δ + 1)/2⌉(n - 1) for all graphs with maximum degree at most Δ. |
| Theorem 7.3 | `TopComb.BoundedIndependence.lerayNumber_boundedIndepComplex_disjointUnion` | proved | A formula for the Leray number of the complex of a disjoint union of m graphs, where n is the independence number. |
| Proposition 7.4 | `TopComb.BoundedIndependence.acyc_boundedIndepComplex_disjointUnion_iff` | proved | The homology of the complex of a disjoint union vanishes in one degree exactly if for every choice of the degrees with the right sum one of the factors has no homology. |
| Corollary 7.5 | `TopComb.BoundedIndependence.le_lerayNumber_dodecahedralCopies` | proved | For the disjoint union of k ≥ 1 dodecahedral graphs the Leray number for n = 8k is at least 17k - 1. |
| Corollary 7.5, collapsibility | `TopComb.BoundedIndependence.lt_collapsibilityNumber_dodecahedralCopies` | proved | For k disjoint copies of the dodecahedral graph the collapsibility number for n = 8k is greater than 2(8k - 1). |
| Proposition 7.6 | `TopComb.BoundedIndependence.rainbowIndepNumber_sum_le` | proved | A bound for the number f of the disjoint union of two graphs. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.IsCollapsible.exists_isRainbow_notMem` | [Lean file](../../lib/TopComb/Leray/CollapsibilityNumberRainbow.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.rainbowIndepNumber_le_collapsibilityNumber_add_one` | [Lean file](../../lib/TopComb/BoundedIndependence/Basic.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_isChordal` | [Lean file](../../lib/TopComb/BoundedIndependence/Chordal.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_degree_le` | [Lean file](../../lib/TopComb/BoundedIndependence/BoundedDegree.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.not_isCollapsible_boundedIndepComplex_bot` | [Lean file](../../lib/TopComb/BoundedIndependence/BoundedDegree.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_two_of_degree_le` | [Lean file](../../lib/TopComb/BoundedIndependence/BoundedDegree.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.IsClawFree.rainbowIndepNumber_le` | [Lean file](../../lib/TopComb/BoundedIndependence/ClawFree.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.Leray.isCollapsible_of_isMissingFace_card_le` | [Lean file](../../lib/TopComb/Leray/CollapsibilityNumberMissingFaces.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.Leray.collapsibilityNumber_eq_iff_exists_finpartition` | [Lean file](../../lib/TopComb/Leray/CollapsibilityNumberMissingFaces.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.Leray.IsCollapsible.link` | [Lean file](../../lib/TopComb/Leray/CollapsibilityNumber.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.finrank_redHom_cyclePower` | [Lean file](../../lib/TopComb/BoundedIndependence/CyclePowersHomology.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.rainbowIndepNumber_cyclePower` | [Lean file](../../lib/TopComb/BoundedIndependence/CyclePowers.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.finrank_redHom_dodecahedralGraph` | [Lean file](../../lib/TopComb/BoundedIndependence/DodecahedralHomology.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralGraph` | [Lean file](../../lib/TopComb/BoundedIndependence/DodecahedralRainbow.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralGraph` | [Lean file](../../lib/TopComb/BoundedIndependence/Dodecahedral.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.not_forall_isCollapsible_boundedIndepComplex` | [Lean file](../../lib/TopComb/BoundedIndependence/Dodecahedral.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.lerayNumber_boundedIndepComplex_disjointUnion` | [Lean file](../../lib/TopComb/BoundedIndependence/DisjointUnion.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.acyc_boundedIndepComplex_disjointUnion_iff` | [Lean file](../../lib/TopComb/BoundedIndependence/DisjointUnion.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.le_lerayNumber_dodecahedralCopies` | [Lean file](../../lib/TopComb/BoundedIndependence/DodecahedralCopies.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.lt_collapsibilityNumber_dodecahedralCopies` | [Lean file](../../lib/TopComb/BoundedIndependence/DodecahedralCopies.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |
| `TopComb.BoundedIndependence.rainbowIndepNumber_sum_le` | [Lean file](../../lib/TopComb/BoundedIndependence/DisjointUnionRainbow.lean) | [Audit](../../lib/Audit/BoundedIndependence.lean) |

## Differences from the paper

Theorem 1.6 is stated for Δ ≥ 1. For two isolated vertices, Δ = 0 and n = 2 the complex consists of
two points and is not 0-collapsible.

In Proposition 7.4 the condition is that for every choice of the degrees one of the factors has no
homology. This is the form that the proof in the paper gives.

The case of equality in Proposition 3.5 is stated for d ≥ 1.

The proof of Theorem 1.6 uses critical sets of vertices in place of the theorem of Brooks.

Homology is taken with coefficients in an arbitrary field.


## Not formalized

- Theorem 1.8 on the complex I_3(G), with the propositions of Section 5 for its proof.
- Conjectures 1.3 and 8.1 and Problem 8.2.

## Sources consulted

- arXiv:1912.12605v1 (full text)
