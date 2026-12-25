# On the chromatic number of general Kneser hypergraphs

Meysam Alishahi, Hossein Hajiabolhassan, *On the chromatic number of general Kneser hypergraphs*,
Journal of Combinatorial Theory, Series B 115, 186–209 (2015).

Source: arXiv:1302.5394 — https://arxiv.org/abs/1302.5394

Formalized in this collection; the authors of the paper were not involved.

The Kneser hypergraph KG^r(F) of a family F of subsets of an n-set has chromatic number at least (n
− alt_r(F))/(r − 1), where alt_r(F) is the alternation number. This determines the chromatic number
of multiple Kneser graphs, among them the fractional multiples of complete graphs. The lower bound
of Section 3, the theorems on multiple Kneser hypergraphs of Section 4, the stable Kneser
hypergraphs of Section 5 and the results on colorful subgraphs and circular colorings of Section 6.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 3, bound with the i-th alternation number | `TopComb.not_familyColorable_of_orderAlternation` | proved | For r ≥ 2, any order of the n-element ground set and every m, a proper coloring of KG^r(F) with c colors satisfies n − alt_{r,σ}(F, m + 1) ≤ (r − 1)(c − m). The paper states this for a prime r. |
| Section 3, main theorem | `TopComb.card_le_mul_familyChromatic_add_alternationNumber` | proved | n ≤ (r − 1)(χ(KG^r(F)) − m) + alt_r(F, m + 1) for every r ≥ 2 and every family F of nonempty sets; m = 0 is the main theorem. |
| Section 3, comparison with the colorability defect | `TopComb.colorabilityDefect_le_card_sub_alternationNumber` | proved | cd_r(F) ≤ n − alt_r(F). |
| Section 4, upper bound | `TopComb.familyColorable_multipleKSets` | proved | For every r ≥ 2 the multiple Kneser hypergraph has a proper coloring with 1 + b colors if n ≤ (r − 1)b + M_{r,π}; the maximum M_{r,π} is given by a set of classes. |
| Section 4, theorem for r = 2 | `TopComb.familyChromatic_two_multipleKSets` | proved | χ(KG²(π; s; k)) = max(1, n − M_{2,π} + 1), written with subtraction of natural numbers. |
| Section 4, fractional multiples of complete graphs | `TopComb.chromaticNumber_multipleKSets_prod` | proved | χ(K_t^{k,m}) = t(m − k + 1) for 1 ≤ k ≤ m and t ≥ 2. |
| Section 4, theorem for \|Pᵢ\| ≤ 2sᵢ | `TopComb.familyChromatic_multipleKSets_of_card_le` | proved | χ(KG^r(π; s; k)) = ⌈(n − r(k − 1))/(r − 1)⌉ for r ≥ 2 and n ≥ rk. |
| Section 5, product lemma | `TopComb.stableKneserBound_mul` | proved | The bound for s-stable k-sets in uniformity q gives the bound in uniformity pq for every p ≥ 2; the paper has a prime p. |
| Section 5, corollary for powers of two | `TopComb.familyChromatic_stable_two_pow_of_dvd` | proved | If 2^a divides r, the 2^a-stable k-subsets of [n] have r-uniform Kneser chromatic number ⌈(n − r(k − 1))/(r − 1)⌉ for n ≥ rk. |
| Section 5, 2-stable sets | `TopComb.familyChromatic_two_stable_kSets` | proved | The 2-stable k-subsets of [n] have r-uniform Kneser chromatic number ⌈(n − r(k − 1))/(r − 1)⌉ for every r ≥ 2 and n ≥ rk; no condition on n modulo r − 1. |
| Section 6, colorful complete bipartite subgraphs | `TopComb.exists_alternating_colors_kneserGraph` | proved | Every proper coloring of KG(F) with ordered colors has a complete bipartite subgraph on t ≤ n − alt₂(F) vertices of different colors that alternate between the two sides. |
| Section 6, circular chromatic number | `TopComb.circularChromaticNumber_kneserGraph_eq` | proved | If χ(KG(F)) = n − alt₂(F) is even and positive, χ_c(KG(F)) = χ(KG(F)). |
| Section 6, multiple Kneser graphs | `TopComb.circularChromaticNumber_multipleKSets_eq` | proved | If χ(KG²(π; s; k)) is even and positive, it is equal to the circular chromatic number. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_familyColorable_of_orderAlternation` | [Lean file](../../lib/TopComb/Kneser/AlternationNumber.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.card_le_mul_familyChromatic_add_alternationNumber` | [Lean file](../../lib/TopComb/Kneser/AlternationNumber.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.colorabilityDefect_le_card_sub_alternationNumber` | [Lean file](../../lib/TopComb/Kneser/AlternationNumber.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.familyColorable_multipleKSets` | [Lean file](../../lib/TopComb/Kneser/MultipleKneser.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.familyChromatic_two_multipleKSets` | [Lean file](../../lib/TopComb/Kneser/MultipleKneser.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.chromaticNumber_multipleKSets_prod` | [Lean file](../../lib/TopComb/Kneser/MultipleKneser.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.familyChromatic_multipleKSets_of_card_le` | [Lean file](../../lib/TopComb/Kneser/MultipleKneser.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.stableKneserBound_mul` | [Lean file](../../lib/TopComb/Kneser/StableProduct.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.familyChromatic_stable_two_pow_of_dvd` | [Lean file](../../lib/TopComb/Kneser/StableTwoPowers.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.familyChromatic_two_stable_kSets` | [Lean file](../../lib/TopComb/Kneser/StableBounds.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.exists_alternating_colors_kneserGraph` | [Lean file](../../lib/TopComb/Index/AlternationCoindex.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.circularChromaticNumber_kneserGraph_eq` | [Lean file](../../lib/TopComb/Index/AlternationCoindex.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |
| `TopComb.circularChromaticNumber_multipleKSets_eq` | [Lean file](../../lib/TopComb/Index/AlternationCoindex.lean) | [Audit](../../lib/Audit/AlternationNumber.lean) |

## Differences from the paper

An alternating sign vector is given by its longest alternating subsequence: a tuple of disjoint sets
such that between two elements of one set there is an element of another one. The largest number of
elements of such a tuple without a member of F in a part is alt_{r,σ}(F).

The index of the alternation number starts at 0: the number of colors m corresponds to alt_r(F, m +
1).

The lower bound is proved with the stretched moment curve and the topological Tverberg theorem in
place of the ℤ_p-Tucker–Ky Fan lemma, and Section 6 with a map from the sphere to the box complex
given by the values of polynomials (TopComb.BoxComplex.coindexGE_kneserGraph_of_orderAlternation)
and the zig-zag theorem for box complexes in place of the lemma of Tucker and Ky Fan.

The sets Pᵢ may be empty and the numbers sᵢ may be 0; the condition k ≤ ∑ sᵢ is k ≤ ∑ min(sᵢ, |Pᵢ|),
which says that there is a vertex.

The theorem for |Pᵢ| ≤ 2sᵢ has the condition n ≥ rk, as in the theorem of Alon, Frankl and Lovász.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/1302.5394 (TeX e-print, all sections; read on 2026-12-24)
