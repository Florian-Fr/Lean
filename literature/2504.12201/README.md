# A combinatorial genesis of the right-angled relations in Artin's classical braid groups

Omar Alvarado-Garduño, Jesús González, Matthew Kahle, *A combinatorial genesis of the right-angled
relations in Artin's classical braid groups*, preprint (2025).

Source: arXiv:2504.12201 — https://arxiv.org/abs/2504.12201

Formalized in this collection; the authors of the paper were not involved.

The fundamental group B_n(p × q) of the space UC(n, p × q) of n unlabelled non-overlapping unit
squares in a p × q rectangle approximates the braid group B_n. The paper computes it in cases where
the space is known to be aspherical. With one vacant unit square it is free of rank (p − 1)(q − 1),
and the space is a wedge of circles. For height 2 and two vacancies it is the right-angled Artin
group of the graph 3 + B(p − 3). For height 2 and n ≤ p or n ≤ 2p − 5 it is the right-angled Artin
group with generators x_1, …, x_{n−1} and only the commutation relations of Artin’s presentation of
B_n. The proofs use a cubical model of the space and the gradient field of Farley and Sabalka for a
presentation of the fundamental group by discrete Morse theory. Theorem 1.2; the equivalences (2);
Propositions 3.3 and 4.1 and Remark 4.2; the reduction of the case of two vacancies to the graph
braid group of the grid; Theorem 1.5 for n = 2; and the computations with the presentations of §§5
to 7 that give the right-angled Artin groups of Theorems 1.3 and 1.5.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Vacancy.theorem12` | proved | For w, h ≥ 2, B_{wh−1}(w × h) is free of rank (w − 1)(h − 1), at every basepoint. |
| Theorem 1.2, the planar grid | `TopComb.Vacancy.equivalence` | proved | With one vacancy, UC(n, p × q) is homotopy equivalent to the planar grid of unit segments with (p − 1)(q − 1) unit squares, through the position of the vacancy. |
| Theorem 1.2, discrete model | `TopComb.SquareBraids.gridGroup` | proved | The one-vacancy discrete model is the grid graph, and the fundamental group of its realization is free of rank pq. |
| Equation (2), first equivalence | `TopComb.StripWidth.disks` | proved | If the width of the rectangle is at least n, then UC(n, p × q) is homotopy equivalent to the space of n unlabelled unit disks in the infinite strip of the same height. |
| Equation (2), second equivalence | `TopComb.StripWidth.infinite` | proved | If the height of the strip is at least n, then the space of n unlabelled unit disks in the strip is homotopy equivalent to the unordered configuration space of n points in the plane. |
| Proposition 3.3 | `TopComb.SquareBraids.Cell.flip_le` | proved | For a simple graph with m vertices and r + t = m, the map of the proof from the cubes of UDF(Γ, r) to the cubes of UDF(Γ, t) preserves and reflects the face relation. It is an involution, so the face posets are isomorphic; the levels 0 and m are included. |
| Proposition 4.1 | `TopComb.SquareSnap.unordered` | proved | The inclusion of the cubical model UX(n, p × q) into UC(n, p × q) is a homotopy equivalence, for all n, p and q. |
| Remark 4.2 | `TopComb.SquareBraids.crowdedIso` | proved | With at most two vacancies no cell of the cubical model has a square as an ingredient, so its cells are those of the discrete configuration space of the grid graph. |
| Two vacancies | `TopComb.GridVacancy.twoHoles` | proved | For w, h ≥ 2, UC(wh − 2, w × h) is homotopy equivalent to the unordered configuration space of two distinct points on the grid graph. |
| Two vacancies, fundamental groups | `TopComb.GridVacancy.group` | proved | So B_{wh−2}(w × h) is, at every basepoint, the braid group of index 2 of the grid graph Γ_{w,h}, as stated in the introduction. |
| Theorem 1.3, geometric half | `TopComb.GridVacancy.ladder` | proved | For p ≥ 3, B_{2p−2}(p × 2) is isomorphic to the braid group of index 2 of the ladder graph Γ_{p,2}. That this group is the right-angled Artin group of 3 + B(p − 3) is not formalized. |
| Theorem 1.3, algebraic half | `TopComb.LadderGroup.indexedBipartite` | proved | For p ≥ 3 the group presented by the generators and relations (7) and (10) of §5 for n = 2p − 2 and height 2 is the right-angled Artin group of 3 + B(p − 3). That this presented group is B_{2p−2}(p × 2) is not formalized. |
| Theorem 1.5 for n = 2 | `TopComb.TwoTileBraid.theorem15` | proved | For p ≥ 2, B_2(p × 2) is infinite cyclic, the right-angled Artin group with one generator and no relations, at every basepoint. |
| After Theorem 1.3 | `TopComb.TwoTileBraid.integer` | proved | For every rectangle with sides at least 2, B_2 is infinite cyclic at every basepoint; the proof shows that UC(2, 2 × 2) is homotopy equivalent to a circle. |
| Theorem 1.5, reduction to the strip | `TopComb.StripWidth.twoRows` | proved | For n ≤ p, B_n(p × 2) is isomorphic to the fundamental group of the space of n unlabelled unit disks in the infinite strip of height 2. That this group is the right-angled Artin group of the theorem is not formalized. |
| Theorem 1.5, algebraic half | `TopComb.LadderGroup.indexedArtin` | proved | For n ≥ 2 and n ≤ p or n ≤ 2p − 5, the group presented by the generators and relations (7) and (10) of §5 for height 2 is the right-angled Artin group with generators x_1, …, x_{n−1} and relations (1). That this presented group is B_n(p × 2) is not formalized for n ≥ 3. |
| Proposition 6.2, presented group | `TopComb.LadderGroup.indexed_minimality` | proved | For 2 ≤ n ≤ 2p − 3 the elements g_1, …, g_{n−1} generate the presented group of §5, and no fewer elements generate it. |
| Proposition 7.1 | `TopComb.SquareBraids.proposition71` | proved | The images of the relations (27) under the change of generators φ are equivalent to the relations (29). The paper assumes p ≤ n ≤ 2p − 5. |
| Proposition 7.1, isomorphism | `TopComb.SquareBraids.presentation` | proved | The change of generators φ induces an isomorphism from G_n to the right-angled Artin group H_n with relations (29). |
| Proposition 7.2, presented group | `TopComb.SquareBraids.projection` | proved | For p ≤ n ≤ 2p − 5 the relations (27) and the relations (24) of §6, written in the generators g_1, …, g_{n−1}, have the same normal closure, so the canonical map from G_n to the group with the relations (24) is an isomorphism. The paper states this for the projection from G_n to B_n(p × 2). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Vacancy.theorem12` | [Lean file](../../lib/TopComb/Vacancy/Continuous.lean) | [Audit](../../lib/Audit/Vacancy.lean) |
| `TopComb.Vacancy.equivalence` | [Lean file](../../lib/TopComb/Vacancy/Continuous.lean) | [Audit](../../lib/Audit/Vacancy.lean) |
| `TopComb.SquareBraids.gridGroup` | [Lean file](../../lib/TopComb/SquareBraids/GridGroup.lean) | [Audit](../../lib/Audit/SquareBraids.lean) |
| `TopComb.StripWidth.disks` | [Lean file](../../lib/TopComb/StripWidth/Main.lean) | [Audit](../../lib/Audit/StripWidth.lean) |
| `TopComb.StripWidth.infinite` | [Lean file](../../lib/TopComb/StripWidth/Infinite.lean) | [Audit](../../lib/Audit/StripWidth.lean) |
| `TopComb.SquareBraids.Cell.flip_le` | [Lean file](../../lib/TopComb/SquareBraids/Dual.lean) | [Audit](../../lib/Audit/SquareBraids.lean) |
| `TopComb.SquareSnap.unordered` | [Lean file](../../lib/TopComb/SquareSnap/Quotient.lean) | [Audit](../../lib/Audit/SquareSnap.lean) |
| `TopComb.SquareBraids.crowdedIso` | [Lean file](../../lib/TopComb/SquareBraids/Holes.lean) | [Audit](../../lib/Audit/SquareBraids.lean) |
| `TopComb.GridVacancy.twoHoles` | [Lean file](../../lib/TopComb/GridVacancy/Main.lean) | [Audit](../../lib/Audit/GridVacancy.lean) |
| `TopComb.GridVacancy.group` | [Lean file](../../lib/TopComb/GridVacancy/Main.lean) | [Audit](../../lib/Audit/GridVacancy.lean) |
| `TopComb.GridVacancy.ladder` | [Lean file](../../lib/TopComb/GridVacancy/Main.lean) | [Audit](../../lib/Audit/GridVacancy.lean) |
| `TopComb.LadderGroup.indexedBipartite` | [Lean file](../../lib/TopComb/LadderGroup/Specialize.lean) | [Audit](../../lib/Audit/LadderGroup.lean) |
| `TopComb.TwoTileBraid.theorem15` | [Lean file](../../lib/TopComb/TwoTileBraid/Main.lean) | [Audit](../../lib/Audit/TwoTileBraid.lean) |
| `TopComb.TwoTileBraid.integer` | [Lean file](../../lib/TopComb/TwoTileBraid/Main.lean) | [Audit](../../lib/Audit/TwoTileBraid.lean) |
| `TopComb.StripWidth.twoRows` | [Lean file](../../lib/TopComb/StripWidth/Main.lean) | [Audit](../../lib/Audit/StripWidth.lean) |
| `TopComb.LadderGroup.indexedArtin` | [Lean file](../../lib/TopComb/LadderGroup/Indexed.lean) | [Audit](../../lib/Audit/LadderGroup.lean) |
| `TopComb.LadderGroup.indexed_minimality` | [Lean file](../../lib/TopComb/LadderGroup/Preferred.lean) | [Audit](../../lib/Audit/LadderGroup.lean) |
| `TopComb.SquareBraids.proposition71` | [Lean file](../../lib/TopComb/SquareBraids/Basis.lean) | [Audit](../../lib/Audit/SquareBraids.lean) |
| `TopComb.SquareBraids.presentation` | [Lean file](../../lib/TopComb/SquareBraids/Change.lean) | [Audit](../../lib/Audit/SquareBraids.lean) |
| `TopComb.SquareBraids.projection` | [Lean file](../../lib/TopComb/SquareBraids/Reduced.lean) | [Audit](../../lib/Audit/SquareBraids.lean) |

## Differences from the paper

Theorem 1.3 and Theorem 1.5 for n ≥ 3 are not formalized. Both halves of the argument are proved.
The geometric halves identify the spaces of Theorem 1.3 with the configuration spaces of two points
on the ladder graph and, for n ≤ p, those of Theorem 1.5 with the space of disks in the strip of
height 2; the algebraic halves identify the groups presented by (7) and (10) with the right-angled
Artin groups of both theorems in the full printed ranges. The link between them, the presentation of
the fundamental group of the cubical model by the gradient field of Farley and Sabalka in §5, is
missing.

For Theorem 1.2 the vacancy of a configuration gives a homeomorphism of the cubical model onto the
planar grid, whose fundamental group is computed by edge paths. The homotopy equivalence with the
wedge of (w − 1)(h − 1) circles, the second assertion of Theorem 1.2, is proved as
GridBouquet.theorem12 by contracting a spanning tree of the planar grid; it is guarded in
lib/Audit/GridBouquet.lean. Both hold at every basepoint and for all w, h ≥ 2.

Theorem 1.5 for n = 2 is proved by a deformation of UC(2, 2 × 2) onto a circle of directions and the
comparison of rectangles with sides at least 2 with the plane, without discrete Morse theory.

The equivalences (2), which the paper cites, have direct proofs with equivariant homotopies, with
the inclusions as the maps. Proposition 3.3 is formalized for the face posets of the cells, and
also, in the form of a homeomorphism of the configuration spaces, for finite simplicial complexes.

The identification of the case of two vacancies with the graph braid group of index 2, stated in the
introduction, is proved for all w, h ≥ 2, also when both sides are at least 3, without subdivision
of the graph.

Proposition 6.2 is stated for B_n(p × 2) with n ≤ 2p − 5; the minimality is proved for the presented
group of §5, in the larger range n ≤ 2p − 3.

In the presentations the paper writes m = n − 1 and φ = n − p. The letters ε(a, b, c) have two
indices in the formal statements, since c = n − 1 − a − b. The rectangle UC(n, w, h) of the formal
statements has sides w + 1 and h + 1.


## Not formalized

- Corollary 2.2 on the Lusternik–Schnirelmann category and the sequential topological complexities,
  with Proposition 2.1.
- The presentation of B_n(p × q) by the gradient field of Farley and Sabalka (§3.3 and §5), with
  Lemma 5.1 and Corollary 5.2.
- Examples 1.6 with three or four vacancies, and the statement on conjugation-type isomorphisms
  induced by the inclusions UC(n, p × 2) → UC(n, (p + 1) × 2).

## Sources consulted

- arXiv:2504.12201v2 (full text)
