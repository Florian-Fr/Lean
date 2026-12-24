# Combinatorial Algebraic Topology

> D. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21,
> Springer, 2008, ISBN 978-3-540-71961-8.

The numbered results of the book, stated in its form and named by its numbering (`theorem_19_13` is
Theorem 19.13; `display_19_10` is the display (19.10)). The proofs are in the shared library.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CombinatorialAlgebraicTopology`. [`formalization.yaml`](formalization.yaml) records the same information
in machine-readable form.

## Results

Of the 524 numbered items of Chapters 2–20, 518 are formalized. The other six are 6.16, the conjectures 13.4,
13.8, 13.25 and 17.7, and the four-colour theorem 17.6. Conjecture 13.4 is proved for prime powers, and the
statements of 13.4 and 17.7 are included as definitions.

Chapter 2 (cell complexes): all 56 numbered items, with the displays (2.1)–(2.10) and (2.12)–(2.14): abstract
simplicial complexes with simplicial maps, deletions, links, stars, joins, face posets and subdivisions;
realizations with the topology of simplices and with the metric of (2.4); the realization of a join of finite
complexes and of the barycentric subdivision; geometric simplicial, polyhedral, cubical and prodsimplicial
complexes; generalized simplicial complexes and trisps, with the deletions, links and stars of simplices of a
trisp; attaching spaces, and CW complexes by the inductive construction and by characteristic maps, with the
examples of spheres, the torus and projective spaces. Open are the joins and the barycentric subdivision of
trisps in Subsection 2.3.2, and the remarks after 2.43, 2.50, 2.54 and 2.55 that the differences below name.

Chapter 3 (homology groups): all 42 numbered items, with the displays (3.1), (3.2), (3.4)–(3.6), (3.11),
(3.13) and (3.14)–(3.20): homology with coefficients in the field with two elements by families of simplices,
orientations, integral homology, the basis theorem for finitely generated abelian groups with uniqueness
(3.17), the Euler–Poincaré formula (3.19), reduced homology, cohomology, singular homology and its isomorphism
with simplicial homology for all trisps (3.26), chain complexes and chain homotopies, the maps induced by
simplicial maps and by trisp maps, the degree of a map, and cellular homology with the incidence numbers as
degrees (3.37–3.42). The tables for the real projective plane on pp. 47 and 49 are included.

Chapter 4 (category theory): all 36 numbered items: categories and functors with their examples, among them
the categories of graphs, simplicial complexes, trisps and chain complexes (4.11–4.15), initial and terminal
objects, products and coproducts, the products of graphs and of simplicial complexes (4.23–4.26), simplicial
cohomology as a contravariant functor (4.32), colimits and limits, orbit spaces as colimits, and comma
categories. The displays (4.1)–(4.4) of Subsection 4.4.2 are not included.

Chapter 5 (exact sequences): all 20 numbered items: the connecting homomorphism, short exact sequences and
splittings, the zig-zag lemma (5.7) with naturality, the long exact sequences of a pair of spaces in homology,
reduced homology and cohomology (5.10–5.14), the homology of a space with a cone added over a subcomplex, the
suspension isomorphism, and the Mayer–Vietoris sequences of two subcomplexes in homology, reduced homology and
cohomology, with naturality.

Chapter 6 (homotopy): 34 of 35 numbered items, 6.1–6.15 and 6.17–6.35, with the displays (6.1)–(6.3):
homotopies and the category **HTop**, the homotopy invariance of homology, the examples of 6.7, mapping
cylinders and mapping cones, deformation retractions, collapses and simple homotopy type, homotopy groups with
the values of 6.20 that are named below, van Kampen's theorem and connectivity for unions of subcomplexes, the
theorems of Hurewicz (6.28) and Whitehead (6.31) with their consequences, and highly connected complexes as
wedges of spheres (6.35). Open is 6.16, that every contractible complex can be reduced to a vertex by
collapses and expansions, which the book quotes; of 6.20 (3) the group `π₄(S²)` is included in part, and
`π₆(S²)` and `π₁₀(S⁴)` are not included.

Chapter 7 (cofibrations): all 16 numbered items: cofibrations are embeddings (7.2), cofibrations and retracts
of cylinders (7.3), NDR-pairs with examples and their equivalence with closed cofibrations (7.7), the quotient
by a contractible subspace (7.8), the mapping cone of the inclusion of an NDR-pair, CW pairs (7.10), attaching
spaces along homotopic maps (7.11, 7.12), homotopy equivalences relative to a subspace (7.14), and the
retraction of the mapping cylinder.

Chapter 8 (principal bundles and Stiefel–Whitney classes): all 26 numbered items, with the displays (8.1),
(8.2), (8.6) and (8.7): locally trivial fibre bundles with the examples of the Möbius band, the twisted line
bundle and tangent bundles, bundle maps, pullbacks of fibre bundles, principal bundles, Milnor's construction
of the universal space `𝐄Γ` of a discrete group (8.14), its universality (8.15–8.17), the classification of
the principal `Γ`-bundles over a CW complex by homotopy classes of maps to `𝐁Γ` (8.18), characteristic classes
(8.19, 8.20), the first Stiefel–Whitney class of a `ℤ₂`-space, the Borsuk–Ulam theorem (8.22), index, coindex
and height with their inequalities (8.23, 8.24), the extension of `ℤ₂`-maps over skeleta (8.25, 8.26), and the
powers of the first Stiefel–Whitney class as sums over multicoloured simplices ((8.6), (8.7)). The trisp model
of `𝐄Γ` on p. 117, the categories on p. 115 and the remarks on line bundles on p. 120 are not treated.

Chapter 9 (combinatorial complexes): all 30 numbered items, with the displays (9.1)–(9.4): flag complexes,
independence complexes and order complexes with their examples, the intersection lattices of subspace
arrangements, the formula of Goresky and MacPherson for the cohomology of their complements (9.6) with its
consequence for real arrangements (9.7), Orlik–Solomon algebras and complexes (9.29, 9.30), posets of
`p`-subgroups, complexes of graph properties, neighborhood and Lovász complexes, complexes of matroids by
independent sets and by circuits, Rips complexes, dual complexes of balls and alpha complexes, witness
complexes, the presentation by minimal nonsimplices, prodsimplicial flag complexes, complexes of complete
bipartite subgraphs, `Hom` complexes, complexes of morphisms, discrete configuration spaces and the complexes
`T_n` of phylogenetic trees. The trisp `Δ(Π̄_n)/S_n` of Section 9.3 (pp. 146–147) is included, with the
vertices and two of the edges of Figure 9.10. Not included are the example of Figures 9.3 and 9.4, Figure 9.8,
the other cells of Figure 9.10, rigid simplicial maps and general hypergraphs on p. 143, and the remark on
local systems on p. 148.

Chapter 10 (acyclic categories): all 30 numbered items: acyclic categories, their nerves as regular CW
complexes, stacks and joins, links and stars, face posets and barycentric subdivisions, intervals and
products, the subdivisions of the nerve given by intervals (10.19), by products (10.21) and by products
without initial and terminal objects (10.23), triangulations of the cube, and the Möbius function with Hall's
theorem (10.24, 10.26) and Möbius inversion (10.29), with the displays (10.1)–(10.16) and (10.19)–(10.27).

Chapter 11 (discrete Morse theory): all 24 numbered items. Among them are the characterizations of acyclic
matchings by linear extensions (11.2) and by poset maps with small fibres (11.4), the universal object (11.7),
the patchwork theorem (11.10), the main theorem of discrete Morse theory for CW complexes with the formula for
the incidence numbers (11.13), the independence complexes of paths and cycles (11.16, 11.17), the partition
lattice with explicit bases (11.18), the collapsibility of `Δ(Π̄_n)/S_n` with both forms of its proof (11.19),
the collapse of the complex `J(L)` of a lattice to its order complex (11.21), and algebraic Morse theory with
its main theorem (11.24).

Chapter 12 (lexicographic shellability): all 17 numbered items: nonpure shellings of generalized simplicial
complexes, abstract simplicial complexes and nerves of acyclic categories, spanning simplices, the wedge of
spheres (12.3), a basis of the reduced cohomology, induced subcomplexes and rank selections; EL-labelings and
LEX-labelings of posets and of acyclic categories, the equivalent forms of the LEX-condition (12.13), and the
theorems that the lexicographic order is a shelling order if and only if the labeling is a LEX-labeling, with
the mediocre chains as spanning simplices (12.15, 12.17). The open question on EL-labelings with integers (p.
219) is not treated.

Chapter 13 (evasiveness and closure operators): 27 of 30 numbered items, 13.1–13.3, 13.5–13.7, 13.9–13.24 and
13.26–13.30: evasive graph properties by decision trees, with scorpion graphs as a nonevasive property,
nonevasive complexes and NE-reductions, closure operators with their applications to complexes of disconnected
graphs, neighbourhood complexes and atom crosscut complexes, monotone poset maps with the reduction theorem
(13.22), NE-equivalence with the example of the house with two rooms, noncomplemented lattices (13.26), and
vertex-decomposable and constructible complexes. For 13.10 the case of prime powers is proved, and Illies'
system shows that the statement does not hold for `n = 12`. Oliver's theorem on fixed points of groups acting
on acyclic complexes (13.5) is proved, and with it the evasiveness conjecture for graphs whose number of
vertices is a prime power (pp. 228–229). The conjecture 13.4 itself is only stated, as a definition. Open are
the conjectures 13.4, 13.8 and 13.25, and the case `n = 6` of 13.4, which p. 228 mentions.

Chapter 14 (colimits and quotients): all 22 numbered items: quotients of simplicial complexes and of trisps by
group actions, with the Conditions (S1) and (S2) and the quotients of the order complexes of the Boolean
lattice, of an ordinal sum of antichains with two elements and of the partition lattice, the explicit
description of the quotient `C/G` of an acyclic category by a group action, its universal property, the
canonical map `Δ(C)/G → Δ(C/G)`, the conditions (R), (C), (St), (SR) and (SRP) under which this map is
injective or an isomorphism or `C/G` is a poset, the subcategory fixed by a functor (14.19), and quotients of
barycentric subdivisions.

Chapter 15 (homotopy colimits): all 28 numbered items: diagrams of spaces over trisps and arrow pictures,
their colimits and homotopy colimits with the examples of the text, the homotopy lemma (15.12) for trisps of
any dimension, the nerve diagram of a covering, partitions of unity, the projection lemma (15.19) with its
forms for subcomplexes and for cofibrations (15.20), the nerve lemma for open coverings and for subcomplexes,
the product and the categorical product of two complexes, the generalized nerve lemma in both directions, the
gluing lemma for two open sets (15.25), subcomplexes, cofibrations and finitely many spaces, and the Quillen
lemma. In 15.9 (6) the identification with the Borel construction is a homeomorphism for locally compact
spaces. The second statement of 15.20 is proved for finite coverings, and 15.25 for normal spaces.

Chapter 16 (spectral sequences): all 7 numbered items, with the displays (16.1)–(16.19), (16.22) and (16.23):
filtrations of cochain complexes and of cell complexes, the tableaux by cocycles and coboundaries from `E₀`
on, convergence, morphisms of spectral sequences, bounds for Betti numbers by the ranks of any tableau, and
the Euler characteristic of a tableau. Theorem 16.4 is proved for filtered CW complexes and cellular maps,
with the last statement in cellular and in singular cohomology, and also for simplicial sets and for filtered
cochain complexes. For nerves of finite acyclic categories there are the filtrations by a pivot function with
their first tableaux (16.11)–(16.16), Whitney cohomology groups, the Möbius function as the Euler
characteristic of any tableau (16.5), and the inequalities between the Betti numbers of a finite lattice and
those of its lower intervals (16.7). Open is the example of Section 16.2.4.

Chapter 17 (chromatic numbers and the Kneser conjecture): 32 of 34 numbered items, 17.1–17.5 and 17.8–17.34:
chromatic, fractional chromatic and circular chromatic numbers by homomorphisms to state graphs, Euler's
formula for graphs drawn in the plane with arbitrary continuous arcs (17.3), the five-colour theorem (17.5),
the theorems of Kneser–Lovász (17.21), Schrijver (17.31) and Alon–Frankl–Lovász (17.34), the involution on the
neighbourhood complex and the Lovász test (17.26), the homotopy type of `N(KG_{n,k})` (17.28) and the Kneser
cubical complexes with an acyclic matching (17.29). Open are 17.6 (the four-colour theorem) and 17.7 (the
conjecture of Hadwiger, only stated, as a definition).

Chapter 18 (structural theory of morphism complexes): all 25 numbered items, with the displays (18.2)–(18.8)
and the composition of Hom complexes: complexes `Hom_M` are determined by their 1-skeletons (18.1), every
finite complex with a free involution is `ℤ₂`-homotopy equivalent to some `Hom(K₂, G)` (18.2), the
neighbourhood complex and `Bip(G)` (18.3), functoriality and group actions, products and power graphs, folds
(18.22), and `Hom(T, K_n)` for trees and forests `T` (18.23). For finite graphs the order complex of the cells
of `Hom(T, G)` is homeomorphic to the space `Hom(T, G)`.

Chapter 19 (characteristic classes and chromatic numbers): all 19 numbered items. Among them are the
Babson–Kozlov conjecture (19.13) and Lovász's conjecture that `χ(G) ≥ k + 4` if `Hom(C_{2r+1}, G)` is
`k`-connected (19.15). The complex `Bip(K_{n+1})` is the boundary complex of `Δⁿ + (-Δⁿ)` (19.8), and
`Hom(K_m, K_n)` is a wedge of spheres of dimension `n - m` (19.10), whose number is given by recurrences,
generating functions and closed formulas (19.11). Examples 1–3 of Section 19.3.4 and Proposition 19.19 give
the homotopy types of the complexes, the chromatic numbers and the bounds of the homology tests with `K₂`,
`K₃` and `C₅`. Not formalized are the second proof of 19.13 by cochains, of which Lemma 19.14 is proved, the
remark `Hom(C₅, K₄) ≅ ℝP³` (p. 342), and the wedge decomposition of `Bip(G)` in the proof of 19.19 (p. 346),
which the formal proof does not use.

Chapter 20 (applications of spectral sequences to Hom complexes): all 27 numbered items: the complexes
`Hom₊(T, G)` with their descriptions as links and as independence complexes, the filtration of their cochains
by the support with the pages `E₀` and `E₁`, the first differential and the limit, the arc pictures for cycles
with the first and the second page for `Hom₊(C_m, K_n)` over `ℤ₂`, over `ℤ` (Table 20.1) and for all other
coefficients, the relations between the Euler characteristics of `Hom(T, G)` and `Hom₊(T, G)`, the isomorphism
of the cochains with full support with the cochains of `Hom(T, G)`, and the cubical complexes of torus fronts
with their collapse onto a garland of cubes (20.19, 20.20). The displays (20.2)–(20.24) are included. The
homotopy type of `Hom₊(C_m, K_n)` (20.8) is given for `m ≥ 2` and `n ≥ 1`, the cohomology of `Hom(C_m, K_n)`
with integer coefficients (20.27) for `m ≥ 3` and `n ≥ 4`, and its Euler characteristic (20.25) for `m ≥ 3`
and `n ≥ 1`. Open are some of the examples for `Φ_{m,n,g}` on p. 359, and the statement on p. 352 on the
preimage of the barycentre under the support map.

| Book | Lean | File |
| --- | --- | --- |
| 2.1 Definition, finite abstract simplicial complexes, p. 7 | `definition_2_1` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.2 Example, a complex with three vertices, p. 8 | `example_2_2` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.3 Remark, void and empty families of sets, p. 8 | `remark_2_3` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.4 Remark, dimension, p. 8 | `remark_2_4` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| Section 2.1, the skeleton of a complex, p. 8 | `section_2_1_skeleton` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.5 Remark, the complex of a simplex, p. 8 | `remark_2_5` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.6 Definition, simplicial maps, p. 9 | `definition_2_6`, `definition_2_6_vertices` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.7 Example, simplicial maps of the complex of 2.2, p. 9 | `example_2_7` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| Section 2.1, identities, compositions, maps to simplices and inclusions, p. 9 | `section_2_1_maps` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.8 Definition, isomorphisms, with the example after it, pp. 9–10 | `definition_2_8`, `definition_2_8_example` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.9 Definition, abstract simplicial complexes, p. 10 | `definition_2_9` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.10 Example, the complex of divisibility, p. 10 | `example_2_10` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.11 Remark, the laws of a category, p. 10 | `remark_2_11` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.12 Definition, deletions, with the case of a vertex, p. 10 | `definition_2_12`, `definition_2_12_vertex` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| (2.1), deletion of a set of simplices, p. 10 | `display_2_1` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.13 Definition, links, with the example after it, p. 11 | `definition_2_13`, `definition_2_13_example` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| (2.2), link of a set of simplices, p. 11 | `display_2_2` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.14 Definition, closed and open stars, p. 11 | `definition_2_14`, `definition_2_14_openStar` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| (2.3), closed star and deletion of a vertex, p. 11 | `display_2_3` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.15 Definition, the wedge of two complexes | `definition_2_15`, `definition_2_15_vertices`; symmetry `definition_2_15_comm`; polyhedra `definition_2_15_realization` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1.lean) |
| 2.16 Definition, joins, and the text after it: stars, cones and `n`-cones, p. 12 | `definition_2_16`, `definition_2_16_comm_assoc`, `definition_2_16_star`, `definition_2_16_cone`, `definition_2_16_nCone` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.17 Example, joins of simplices and joins with the empty complex, p. 12 | `example_2_17` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.18 Definition, partially ordered sets, pp. 12–13 | `definition_2_18` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.19 Definition, face posets, p. 13 | `definition_2_19` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.20 Definition, linear extensions, with the example after it, p. 13 | `definition_2_20`, `definition_2_20_example` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.21 Definition, barycentric subdivision, p. 13 | `definition_2_21` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.22 Definition, stellar subdivision, pp. 13–14 | `definition_2_22`, `definition_2_22_vertex` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.23 Proposition, the barycentric subdivision as an iterated stellar subdivision | `proposition_2_23`, `proposition_2_23_newVertices`; the list `proposition_2_23_exists_list`; the claim in the proof `proposition_2_23_claim` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1.lean) |
| 2.24 Definition, pushforward of a complex, p. 15 | `definition_2_24` | [`Section1Complexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1Complexes.lean) |
| 2.25 Definition, the pullback, and the properties after it | `definition_2_25`, `definition_2_25_universal`, `definition_2_25_galoisConnection`, `definition_2_25_bijective`, `definition_2_25_identities` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter2/Section1.lean) |
| 2.26 Definition, geometric and standard simplices, p. 16 | `definition_2_26`, `definition_2_26_finite`, `definition_2_26_standard` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.27 Definition, the realization of a finite complex, p. 16 | `definition_2_27` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.28 Definition, the realization of a complex, pp. 17–18 | `definition_2_28` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| (2.4), the metric on the realization, p. 18 | `display_2_4` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.29 Proposition, the map of realizations, with (2.5), p. 18 | `proposition_2_29` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| (2.6), realization of a composition, p. 19 | `display_2_6` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| (2.7), realization of an inverse, p. 19 | `display_2_7` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| Section 2.2, the decomposition by a star and a deletion, p. 20 | `section_2_2_star` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.30 Definition, wedges, p. 20 | `definition_2_30` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.31 Definition, joins of spaces, p. 20 | `definition_2_31` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| (2.9), realization of a join, p. 20 | `display_2_9` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.32 Example, cones, suspensions and joins of spheres, p. 21 | `example_2_32_cone`, `example_2_32_suspension`, `example_2_32_sphere` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.33 Proposition, realization of the barycentric subdivision, p. 22 | `proposition_2_33` | [`Section2Realization.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Realization.lean) |
| 2.34 Definition, geometric simplicial complexes, p. 23 | `definition_2_34` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.35 Example, a complex with the weak topology, p. 24 | `example_2_35` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.36 Definition, the topology of the space of a complex, p. 24 | `definition_2_36` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.37 Proposition, subcomplexes, p. 24 | `proposition_2_37` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| Section 2.2, convex polytopes, p. 25 | `section_2_2_polytope` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| Section 2.2, faces of polytopes, p. 25 | `section_2_2_face` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.38 Definition, geometric polyhedral complexes, p. 25 | `definition_2_38` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.39 Definition, polyhedral complexes, pp. 25–26 | `definition_2_39`, `definition_2_39_geometric` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.40 Definition, induced subcomplexes, p. 26 | `definition_2_40` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.41 Definition, generalized simplicial complexes, and the example after it | `definition_2_41`, `definition_2_41_space`, `definition_2_41_example` | [`Section2GeneralizedComplexes.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2GeneralizedComplexes.lean) |
| 2.42 Definition, cubical complexes, p. 27 | `definition_2_42` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| 2.43 Definition, prodsimplicial complexes, p. 28 | `definition_2_43` | [`Section2Polyhedral.lean`](CombinatorialAlgebraicTopology/Chapter2/Section2Polyhedral.lean) |
| Section 2.3, ordered abstract simplicial complexes (p. 28) | `section_2_3_ordered` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| 2.44 Definition, gluing data | `definition_2_44`, `definition_2_44_exists` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| 2.45 Definition, trisps | `definition_2_45`; as simplicial sets `definition_2_45_sSet`, `definition_2_45_realization`; the open simplices `definition_2_45_open_simplices` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| 2.46 Remark, the void trisp and the set `S₋₁` | `remark_2_46`, `remark_2_46_emptySimplex` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| 2.47 Definition, regular trisps | `definition_2_47`, `definition_2_47_nonsingular` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| The text after 2.47 (p. 30) | `definition_2_47_faces`, `definition_2_47_of_generalized`, `definition_2_47_forget`, `definition_2_47_roundtrip` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| 2.48 Definition, trisp maps, displays (2.12), (2.13) | `definition_2_48`, `display_2_12` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| The text after 2.48 (p. 32), composition, automorphisms, display (2.14) | `definition_2_48_comp`, `display_2_14` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3.lean) |
| Section 2.3, deletions, links and stars of simplices of a trisp, p. 31 | `section_2_3_deletion`, `section_2_3_link`, `section_2_3_star`, `section_2_3_star_contractible` | [`Section3Links.lean`](CombinatorialAlgebraicTopology/Chapter2/Section3Links.lean) |
| 2.49 Definition, attaching a space along a map, p. 33 | `definition_2_49` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| 2.50 Definition, CW complexes by attaching cells, p. 34 | `definition_2_50`, `definition_2_50_steps` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| 2.51 Definition, subcomplexes, p. 34 | `definition_2_51` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| 2.52 Proposition | `proposition_2_52`; for relative complexes `proposition_2_52_relative` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4.lean) |
| 2.53 Corollary, closures of cells, p. 34 | `corollary_2_53` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| 2.54 Definition, CW complexes by characteristic maps, p. 34 | `definition_2_54` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| Section 2.4, properties of CW complexes, p. 35 | `section_2_4_properties` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| 2.55 Definition, regular CW complexes, p. 35 | `definition_2_55` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| 2.56 Example, spheres, the torus and the projective spaces, p. 35 | `example_2_56_1_a`, `example_2_56_1_b`, `example_2_56_2`, `example_2_56_3`, `example_2_56_4` | [`Section4Definitions.lean`](CombinatorialAlgebraicTopology/Chapter2/Section4Definitions.lean) |
| Section 3.1, the boundary operator on families of sets, pp. 37–38 | `familyBoundary`, `simplexFamilies`, `mem_familyBoundary`, `section_3_1_boundary` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter3/Section1.lean) |
| 3.1 Lemma, families that are closed under the exclusive or, p. 38 | `lemma_3_1` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter3/Section1.lean) |
| 3.2 Remark, families as vectors over the field with two elements, p. 38 | `remark_3_2` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter3/Section1.lean) |
| 3.3 Definition, homology with coefficients in the field with two elements, p. 39 | `orderedVertices_face`, `definition_3_3` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter3/Section1.lean) |
| 3.4 Lemma, the boundary of a boundary, p. 39 | `lemma_3_4` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter3/Section1.lean) |
| (3.1), boundary in characteristic two, p. 39 | `display_3_1` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| (3.2), boundary for ordered vertices, p. 40 | `display_3_2` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.5 Lemma, the composition of two boundary maps, p. 40 | `lemma_3_5` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.6 Corollary, boundaries are cycles, p. 40 | `corollary_3_6` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.7 Definition, homology of trisps in characteristic two, p. 40 | `definition_3_7` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.8 Remark, homology with coefficients in a field, p. 40 | `remark_3_8` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.9 Definition, orientations of simplices, p. 41 | `orientationSetoid`, `OrientedSimplex`, `definition_3_9` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.10 Example, orientations of a triangle, p. 41 | `example_3_10` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.11 Definition, orientations of trisps, p. 41 | `TrispOrientation`, `orientedChain`, `definition_3_11` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| (3.4), the boundary of a simplex of a trisp, p. 42 | `display_3_4` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| (3.5), the boundary of an oriented simplex, p. 42 | `display_3_5`, `display_3_5_trisp` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| (3.6), the boundary map for an orientation, p. 42 | `display_3_6` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.12 Example, the boundary of a triangle, p. 42 | `example_3_12` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.13 Lemma, the composition of two boundary maps, p. 42 | `lemma_3_13` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.14 Definition, homology with integer coefficients, p. 43 | `definition_3_14` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.15(1), p. 43 (hollow triangle: chains, cycles, homology) | `example_3_15_1_chains`, `example_3_15_1` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Examples.lean) |
| 3.15(1), p. 43 (boundary of a simplex) | `example_3_15_1_boundary_reduced`, `example_3_15_1_boundary` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Examples.lean) |
| 3.15(2), p. 43 (torus) | `example_3_15_2` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Examples.lean) |
| 3.15, p. 43 (`H₀` and the components) | `example_3_15_components` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Examples.lean) |
| 3.16 Remark, independence of the triangulation, pp. 43–44 | `remark_3_16` | [`Section2Homology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section2Homology.lean) |
| 3.17 Theorem, finitely generated abelian groups, p. 44 | `theorem_3_17` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter3/Section3.lean) |
| Section 3.3, Betti numbers and torsion coefficients, p. 44 | `section_3_3_betti` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter3/Section3.lean) |
| 3.18 Definition, the Euler characteristic, p. 45 | `definition_3_18` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter3/Section3.lean) |
| 3.19 Theorem, the Euler–Poincaré formula, p. 45 | `theorem_3_19`, `theorem_3_19_ring` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter3/Section3.lean) |
| 3.20 Definition, reduced homology, p. 46 | `definition_3_20`, `definition_3_20_neg_one` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| Section 3.4, reduced and nonreduced homology, p. 46 | `section_3_4_reduced` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| Section 3.4, reduced Betti numbers, p. 46 | `section_3_4_reduced_betti` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| 3.21 Definition, homology with coefficients in a ring, p. 47 | `definition_3_21` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| Section 3.4, the homology of the projective plane, p. 47 | `section_3_4_projective_plane` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| 3.22, p. 48, with displays (3.11), (3.13) | `display_3_11`, `display_3_13`, `definition_3_22`, `definition_3_22_hom` | [`Section4Cohomology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Cohomology.lean) |
| 3.23 Example, the cohomology of the hollow triangle, pp. 48–49 | `dualCochain`, `example_3_23` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| Section 3.4, the cohomology of the projective plane, p. 49 | `section_3_4_projective_plane_cohomology` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| 3.24 Remark, reduced cohomology, p. 49 | `remark_3_24` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| 3.25 Definition, singular homology, p. 50 | `definition_3_25` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| Section 3.4, first properties of singular homology, p. 50 | `section_3_4_singular` | [`Section4Variations.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Variations.lean) |
| 3.26, p. 50 | `theorem_3_26`, `theorem_3_26_ring`, `theorem_3_26_reduced`, `theorem_3_26_sSet`, `theorem_3_26_cohomology` | [`Section4Cohomology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Cohomology.lean) |
| 3.26, p. 51 (text after the theorem: spheres) | `theorem_3_26_sphere`, `theorem_3_26_sphere_pos` | [`Section4Cohomology.lean`](CombinatorialAlgebraicTopology/Chapter3/Section4Cohomology.lean) |
| 3.27 Definition, chain complexes, p. 51 | `definition_3_27` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.28 Definition, homology of chain complexes, p. 51 | `definition_3_28` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| Section 3.5, cochain complexes, p. 51 | `section_3_5_cochain_complex` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.29 Definition, chain maps, p. 52 | `definition_3_29` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.30 Proposition, the map induced on homology, p. 52 | `proposition_3_30` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| Section 3.5, functoriality of homology, p. 53 | `section_3_5_functorial` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.31 Definition, chain homotopies, p. 53 | `definition_3_31` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| Section 3.5, chain homotopy as an equivalence relation, p. 53 | `section_3_5_equivalence` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.32 Proposition, chain homotopic maps on homology, p. 53 | `proposition_3_32` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| Section 3.5, simplicial chain complexes, p. 54 | `section_3_5_simplicial` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.33 Proposition, the chain map of a simplicial map, p. 54 | `proposition_3_33` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| Section 3.5, the convention for repeated vertices, p. 55 | `section_3_5_convention` | [`Section5ChainComplexes.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5ChainComplexes.lean) |
| 3.34, p. 55 | `remark_3_34`, `remark_3_34_trisp` | [`Section5Functoriality.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5Functoriality.lean) |
| 3.35, p. 56 | `remark_3_35`, `remark_3_35_functorial` | [`Section5Functoriality.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5Functoriality.lean) |
| 3.36, p. 56 | `remark_3_36`, `remark_3_36_functorial` | [`Section5Functoriality.lean`](CombinatorialAlgebraicTopology/Chapter3/Section5Functoriality.lean) |
| 3.37 Definition, winding numbers and degrees, p. 56 | `definition_3_37`, `normalizedCurve`, `definition_3_37_winding` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| (3.19), the cellular chain complex, (3.18)–(3.20), p. 57 | `display_3_19` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| Section 3.6, incidence numbers, p. 57 | `section_3_6_incidence` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| Section 3.6, incidence numbers as local degrees, p. 57 | `section_3_6_incidence_local` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| Section 3.6, incidence numbers of `1`-cells, p. 57 | `section_3_6_incidence_edge` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| 3.38 Definition, cellular homology, p. 57 | `definition_3_38` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| 3.39 Proposition, cellular and singular homology, p. 58 | `proposition_3_39` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| 3.40 Definition, cellular maps, p. 58 | `definition_3_40` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| 3.41 Theorem, the maps induced by cellular maps, p. 58 | `theorem_3_41` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| 3.42 Remark, the maps induced by continuous maps, p. 58 | `remark_3_42` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| Section 3.6, complexes without cells in adjacent dimensions, p. 58 | `section_3_6_free` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter3/Section6.lean) |
| 4.1 Definition, categories, pp. 59–60 | `definition_4_1` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| Section 4.1, opposite categories, p. 60 | `section_4_1_opposite` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| Section 4.1, full subcategories, p. 60 | `section_4_1_full_subcategory` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| Section 4.1, isomorphisms, p. 60 | `section_4_1_isomorphism` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.2 Example, **Sets**, p. 60 | `example_4_2` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.3 Example, **Top**, p. 61 | `example_4_3` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.4 Example, **Grp**, p. 61 | `example_4_4` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.5 Example, **Ab**, p. 61 | `example_4_5` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.6 Example, **R-Mod**, p. 61 | `example_4_6` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.7 Example, **Vect**, p. 61 | `example_4_7` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.8 Example, free categories, pp. 61–62 | `example_4_8` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.9 Example, partially ordered sets as categories, p. 62 | `example_4_9` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.10 Example, groups as categories, p. 62 | `example_4_10` | [`Section1Categories.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1Categories.lean) |
| 4.11 Example, **Graphs** | `example_4_11` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1.lean) |
| 4.12 Example, **ASC** | `example_4_12` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1.lean) |
| 4.13 Example, **TriSp** | `TriSp`, `example_4_13` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1.lean) |
| 4.14 Example, **RTS** | `RTS`, `example_4_14` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1.lean) |
| 4.15 Example, **R-CCom** | `example_4_15` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter4/Section1.lean) |
| 4.16 Definition, initial and terminal objects, with the examples after it, pp. 63–64 | `definition_4_16`, `definition_4_16_initial`, `definition_4_16_terminal` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.17 Proposition, uniqueness of initial and terminal objects, p. 64 | `proposition_4_17` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.18 Definition, coproducts, p. 64 | `definition_4_18` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.19 Example, coproducts of sets, graphs and complexes, p. 65 | `example_4_19` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.20 Definition, products, p. 65 | `definition_4_20` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.21 Example, products of sets and groups, p. 66 | `example_4_21` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.22 Definition, lattices, p. 66 | `definition_4_22` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.23 Definition, direct product of graphs | `definition_4_23`; the two examples after it `definition_4_23_edge`, `definition_4_23_loop` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2.lean) |
| 4.24 Proposition | `proposition_4_24`; in the category `proposition_4_24_category` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2.lean) |
| 4.25 Definition, product of simplicial complexes | `definition_4_25` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2.lean) |
| 4.26 Proposition | `proposition_4_26`; in the category `proposition_4_26_category`; the example after it `proposition_4_26_simplex` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2.lean) |
| 4.27 Proposition, uniqueness of coproducts and products, p. 67 | `proposition_4_27` | [`Section2Universal.lean`](CombinatorialAlgebraicTopology/Chapter4/Section2Universal.lean) |
| 4.28 Definition, functors, p. 68 | `definition_4_28` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| Section 4.3, the composition of functors, p. 68 | `section_4_3_composition` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| 4.29 Example, forgetful functors, universal functors, homomorphisms of groups, p. 68 | `graphsForget`, `complexesForget`, `example_4_29_1`, `groupAlgebra`, `example_4_29_2`, `example_4_29_3` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| 4.30 Definition, the category **Cat**, with the remarks (1)–(5) after it, p. 69 | `definition_4_30`, `definition_4_30_objects`, `definition_4_30_coproduct`, `definition_4_30_product` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| Section 4.3, contravariant functors, p. 69 | `section_4_3_contravariant` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| 4.31 Example, dual spaces and inverses, p. 70 | `dualSpace`, `example_4_31_1`, `example_4_31_2` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| Section 4.3, homology as a functor, p. 70 | `simplicialChainMap`, `simplicialChainMap_id`, `simplicialChainMap_comp`, `simplicialChains`, `simplicialChains_iso`, `simplicialHomologyFunctor`, `section_4_3_homology` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| 4.32 Proposition, cohomology as a contravariant functor, p. 70 | `simplicialCohomologyFunctor`, `proposition_4_32` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| Section 4.3, group actions as functors, p. 70 | `section_4_3_actions` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter4/Section3.lean) |
| Section 4.4, sinks, p. 71 | `section_4_4_sink` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter4/Section4.lean) |
| 4.33 Definition, colimits, with the first examples, p. 71 | `definition_4_33`, `definition_4_33_examples` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter4/Section4.lean) |
| Section 4.4, quotients of group actions as colimits, pp. 73–74 | `actionFunctor`, `continuousActionFunctor`, `orbitCocone`, `orbitSpaceCocone`, `section_4_4_quotients` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter4/Section4.lean) |
| Section 4.4, sources, p. 74 | `section_4_4_source` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter4/Section4.lean) |
| 4.34 Definition, limits, with the first examples, p. 74 | `definition_4_34`, `definition_4_34_examples` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter4/Section4.lean) |
| 4.35 Definition, the categories of objects below and above an object, p. 74 | `definition_4_35`, `definition_4_35_above` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter4/Section5.lean) |
| 4.36 Definition, comma categories, p. 75 | `definition_4_36`, `definition_4_36_special` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter4/Section5.lean) |
| 5.1 Definition, subcomplexes and relative homology, pp. 77–78 | `definition_5_1` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.2 Definition, the connecting homomorphism, p. 78 | `definition_5_2` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.3 Proposition, maps of subcomplexes, (5.1), p. 79 | `proposition_5_3` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| Section 5.1, an example with the integers, p. 79 | `section_5_1_example` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.4 Definition, exact sequences, p. 80 | `definition_5_4_1`, `definition_5_4_2`, `definition_5_4_3` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.5 Definition, short exact sequences, with (5.2), p. 80 | `definition_5_5` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| (5.3), submodules and quotients, p. 81 | `display_5_3` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.6 Definition, split sequences, p. 81 | `definition_5_6` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.7 Theorem, the zig-zag lemma, with (5.5), p. 81 | `theorem_5_7`, `theorem_5_7_connecting` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| Section 5.1, naturality of the long exact sequence, p. 82 | `section_5_1_naturality` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter5/Section1.lean) |
| 5.8 Definition, pairs of spaces, p. 82 | `definition_5_8` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.9 Definition, relative homology, p. 83 | `definition_5_9` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.10 Theorem, the long exact sequence of a pair, (5.6), p. 83 | `theorem_5_10` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.11 Remark, the reduced long exact sequence, (5.7), p. 83 | `remark_5_11` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.12 Remark, relative cohomology, (5.8), p. 83 | `remark_5_12` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.13 Definition, maps of pairs, p. 83 | `definition_5_13` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.14 Proposition, maps of the long exact sequences, p. 83 | `proposition_5_14` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| Section 5.2, the cellular chain groups in terms of pairs, p. 84 | `section_5_2_cellular` | [`Section2Pairs.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2Pairs.lean) |
| 5.15 Proposition | `proposition_5_15` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2.lean) |
| 5.16 Theorem, suspension | `theorem_5_16` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter5/Section2.lean) |
| 5.17 Theorem (Mayer–Vietoris), (5.10) | `theorem_5_17`; the maps `display_5_10_diag`, `display_5_10_diff`, `display_5_10_boundary` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter5/Section3.lean) |
| 5.18 Remark, reduced sequence (5.12) | `remark_5_18`; the maps `display_5_12_diag`, `display_5_12_diff`, `display_5_12_boundary` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter5/Section3.lean) |
| 5.19 Remark, cohomology sequence (5.13) | `remark_5_19`; the maps `display_5_13_diff`, `display_5_13_diag`, `display_5_13_boundary` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter5/Section3.lean) |
| 5.20 Proposition | `proposition_5_20`, with `restrictHom` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter5/Section3.lean) |
| 6.1 Definition, homotopies, p. 89 | `definition_6_1` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| Section 6.1, homotopy as an equivalence relation, p. 89 | `section_6_1_equivalence` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| 6.2 Example, maps from the circle, pp. 89–90 | `example_6_2_1`, `example_6_2_2` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| 6.3 Proposition, composition of homotopy classes, p. 90 | `proposition_6_3` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| 6.4 Theorem, homotopic maps on homology, p. 90 | `theorem_6_4`, `theorem_6_4_cellular` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| 6.5 Definition, homotopy equivalences, p. 90 | `definition_6_5` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| 6.6 Theorem, homotopy invariance of homology, p. 90 | `theorem_6_6` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| Section 6.2, the category **HTop**, p. 91 | `homotopyRel`, `HTop`, `section_6_2_homotopy_category` | [`Section1Homotopy.lean`](CombinatorialAlgebraicTopology/Chapter6/Section1Homotopy.lean) |
| 6.7 Example, homotopy equivalent spaces, p. 91 | `example_6_7_1`, `MoebiusRel`, `MoebiusBand`, `example_6_7_2`; `example_6_7_3`, `example_6_7_4` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter6/Section2Examples.lean), [`Section2Wedge.lean`](CombinatorialAlgebraicTopology/Chapter6/Section2Wedge.lean) |
| 6.8 Definition, mapping cylinders, pp. 91–92 | `definition_6_8` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter6/Section3.lean) |
| 6.9 Example, examples of mapping cylinders, p. 92 | `example_6_9_const`, `middleMap`, `example_6_9` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter6/Section3.lean) |
| 6.10 Definition, mapping cones, p. 92 | `definition_6_10` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter6/Section3.lean) |
| 6.11 Example, examples of mapping cones, p. 92 | `example_6_11_const`, `example_6_11` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter6/Section3.lean) |
| 6.12 Definition, retractions and deformation retractions, p. 93 | `IsRetraction`, `IsDeformationRetraction`, `IsStrongDeformationRetraction`, `definition_6_12` | [`Section4Retracts.lean`](CombinatorialAlgebraicTopology/Chapter6/Section4Retracts.lean) |
| 6.13 Definition, collapses | `definition_6_13`, `definition_6_13_remove`, `definition_6_13_elementary`, `definition_6_13_sequence` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter6/Section4.lean) |
| 6.14 Proposition | `proposition_6_14`, `proposition_6_14_homotopyEquiv` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter6/Section4.lean) |
| 6.15 Proposition, the mapping cylinder retracts to its end, p. 94 | `proposition_6_15` | [`Section4Retracts.lean`](CombinatorialAlgebraicTopology/Chapter6/Section4Retracts.lean) |
| 6.17 Definition, simple homotopy type, formal deformations | `definition_6_17_formalDeformation`, `definition_6_17`, `definition_6_17_copies`; homotopy equivalence `definition_6_17_homotopyEquiv` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter6/Section5.lean) |
| 6.18 Proposition | `proposition_6_18`; the step for one stellar subdivision `proposition_6_18_stellar` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter6/Section5.lean) |
| 6.19 Definition, homotopy groups, p. 96 | `definition_6_19`, `definition_6_19_zero`, `homotopyClass`, `definition_6_19_product` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| Section 6.6, the fundamental group, p. 96 | `section_6_6_fundamental_group` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| Section 6.6, the change of the base point, p. 96 | `section_6_6_base_point` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| Section 6.6, commutativity, p. 96 | `section_6_6_abelian` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| (6.2), homotopy groups of a product, p. 96 | `display_6_2` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| 6.20 Example, homotopy groups of the circle, the torus and spheres, p. 97 | `example_6_20_1`, `example_6_20_2`, `example_6_20_3`, `example_6_20_3_pi_four` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| 6.21 Proposition, the maps induced on homotopy groups, p. 97 | `proposition_6_21` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter6/Section6.lean) |
| 6.22 Theorem, van Kampen's theorem, with (6.3), pp. 97–98 | `theorem_6_22_1`, `theorem_6_22_2` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.23 Remark | `remark_6_23`; for two subcomplexes, diagram (6.3), `remark_6_23_two` | [`Section7.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7.lean) |
| 6.24 Definition, simply connected spaces, p. 98 | `definition_6_24` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.25 Corollary (1), (2) | `corollary_6_25_1`, `corollary_6_25_2` | [`Section7.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7.lean) |
| 6.26 Example, the fundamental group of the projective plane, pp. 98–99 | `example_6_26` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.27 Definition, connectivity, p. 99 | `definition_6_27`, `definition_6_27_small` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.28 Theorem, the Hurewicz theorem, p. 99 | `theorem_6_28_connected`, `theorem_6_28` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.29 Corollary | `corollary_6_29` | [`Section7.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7.lean) |
| 6.30 Corollary | `corollary_6_30` | [`Section7.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7.lean) |
| 6.31 Theorem, Whitehead's theorem, p. 100 | `theorem_6_31` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.32 Corollary, complexes with trivial homotopy groups, p. 100 | `corollary_6_32` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.33 Corollary, simply connected complexes with trivial homology, p. 100 | `corollary_6_33` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.34 Proposition, maps that induce isomorphisms on homology, p. 100 | `proposition_6_34` | [`Section7Hurewicz.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7Hurewicz.lean) |
| 6.35 Proposition | `proposition_6_35` | [`Section7.lean`](CombinatorialAlgebraicTopology/Chapter6/Section7.lean) |
| 7.1 Definition, cofibrations | `definition_7_1` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter7/Section1.lean) |
| 7.2 Proposition, and the remark after it | `proposition_7_2`, `proposition_7_2_isClosed` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter7/Section1.lean) |
| 7.3 Proposition, cofibrations and mapping cylinders, p. 103 | `cylinderInclusion`, `cylinderInclusion_apply`, `proposition_7_3`, `proposition_7_3_closed` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter7/Section2.lean) |
| 7.4 Definition, NDR-pairs, p. 103 | `definition_7_4` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter7/Section2.lean) |
| 7.5 Example, examples of NDR-pairs, p. 104 | `example_7_5_0`, `example_7_5_1`, `example_7_5_2` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter7/Section2.lean) |
| 7.6 Proposition, the pair `(X × I, A × I)`, p. 104 | `proposition_7_6` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter7/Section2.lean) |
| 7.7 Proposition, NDR-pairs and cofibrations, p. 104 | `proposition_7_7` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter7/Section2.lean) |
| 7.8 Proposition, the quotient by a contractible subspace, p. 105 | `proposition_7_8` | [`Section3Pairs.lean`](CombinatorialAlgebraicTopology/Chapter7/Section3Pairs.lean) |
| 7.9 Corollary | `corollary_7_9` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter7/Section3.lean) |
| 7.10 Proposition, the cylinder of a CW pair, p. 106 | `proposition_7_10` | [`Section3Pairs.lean`](CombinatorialAlgebraicTopology/Chapter7/Section3Pairs.lean) |
| 7.11 Proposition, attaching along homotopic maps, p. 106 | `proposition_7_11` | [`Section3Pairs.lean`](CombinatorialAlgebraicTopology/Chapter7/Section3Pairs.lean) |
| 7.12 Corollary, with the map (7.2) | `corollary_7_12`; one stage `corollary_7_12_stage` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter7/Section3.lean) |
| 7.13 Definition, homotopy equivalences relative to a subspace, p. 107 | `IsHomotopyEquivalenceRel`, `definition_7_13` | [`Section4Relative.lean`](CombinatorialAlgebraicTopology/Chapter7/Section4Relative.lean) |
| 7.14 Theorem, homotopy equivalences of NDR-pairs, p. 107 | `theorem_7_14` | [`Section4Relative.lean`](CombinatorialAlgebraicTopology/Chapter7/Section4Relative.lean) |
| 7.15 Corollary, subspace retraction, p. 110 | `corollary_7_15` | [`Section4Relative.lean`](CombinatorialAlgebraicTopology/Chapter7/Section4Relative.lean) |
| 7.16 Corollary | `corollary_7_16` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter7/Section4.lean) |
| 8.1 Definition, fibre bundles, with the trivial bundle, pp. 111–112 | `definition_8_1`, `definition_8_1_trivial` | [`Section1Bundles.lean`](CombinatorialAlgebraicTopology/Chapter8/Section1Bundles.lean) |
| 8.2 Example, the double cover of the circle and the Möbius band, p. 112 | `example_8_2_1`, `example_8_2_2` | [`Section1Bundles.lean`](CombinatorialAlgebraicTopology/Chapter8/Section1Bundles.lean) |
| 8.3 Example, the twisted line bundle and the tangent bundle, pp. 112–113 | `example_8_3_1`, `example_8_3_2` | [`Section1Bundles.lean`](CombinatorialAlgebraicTopology/Chapter8/Section1Bundles.lean) |
| 8.4 Definition, pullbacks, p. 113 | `definition_8_4` | [`Section1Bundles.lean`](CombinatorialAlgebraicTopology/Chapter8/Section1Bundles.lean) |
| 8.5 Definition, bundle maps, p. 113 | `IsBundleMap`, `definition_8_5` | [`Section1Bundles.lean`](CombinatorialAlgebraicTopology/Chapter8/Section1Bundles.lean) |
| 8.6 Definition, bundle isomorphisms, p. 113 | `definition_8_6` | [`Section1Bundles.lean`](CombinatorialAlgebraicTopology/Chapter8/Section1Bundles.lean) |
| 8.7, p. 114 | `proposition_8_7`, `proposition_8_7_principal` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.8, p. 114 | `theorem_8_8`, `theorem_8_8_paracompact`, `theorem_8_8_principal`, `theorem_8_8_discrete` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.9, p. 114 | `theorem_8_9`, `theorem_8_9_discrete` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.10, p. 114 | `definition_8_10`, `definition_8_10_covering` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.11, p. 114 | `definition_8_11` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.12, p. 115 | `definition_8_12`, `definition_8_12_map`, `definition_8_12_finite`, `definition_8_12_cellular` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.13, p. 116, with the universal bundle and the remark on `K(Γ, 1)` | `definition_8_13`, `section_8_2_2_universal_bundle`, `section_8_2_2_eilenberg_maclane` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.14, pp. 116–117, with Milnor's construction and display (8.1) | `display_8_1`, `display_8_1_maps`, `proposition_8_14`, `proposition_8_14_connectivity` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.15, p. 117 | `theorem_8_15`, `theorem_8_15_numerable`, `theorem_8_15_orbit_spaces`, `theorem_8_15_condition` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.16, pp. 117–118 | `proposition_8_16`, `proposition_8_16_dimension`, `proposition_8_16_cells` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.17, pp. 118–119 | `theorem_8_17`, `theorem_8_17_orbit_spaces` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.18, p. 119 | `theorem_8_18`, `theorem_8_18_classes`, `theorem_8_18_maps`, `theorem_8_18_naturality` | [`PrincipalBundles.lean`](CombinatorialAlgebraicTopology/Chapter8/PrincipalBundles.lean) |
| 8.19, p. 119, with the map `w/Γ` and the independence of `w` | `quotientMap`, `quotientMap_mk`, `section_8_2_3_independence`, `definition_8_19`, `definition_8_19_eq`, `definition_8_19_exists`, `definition_8_19_cellular`, `definition_8_19_bundle` | [`CharacteristicClasses.lean`](CombinatorialAlgebraicTopology/Chapter8/CharacteristicClasses.lean) |
| 8.19 for the group `ℤ₂`, pp. 120–121 | `section_8_2_4_generator`, `section_8_2_4_w₁` | [`CharacteristicClasses.lean`](CombinatorialAlgebraicTopology/Chapter8/CharacteristicClasses.lean) |
| 8.20 with display (8.2), pp. 119–120 | `proposition_8_20` | [`CharacteristicClasses.lean`](CombinatorialAlgebraicTopology/Chapter8/CharacteristicClasses.lean) |
| 8.21 Definition, the Stiefel–Whitney class, p. 121 | `definition_8_21` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.2.4, functoriality of the Stiefel–Whitney class, p. 121 | `section_8_2_4_functoriality` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.2.4, the classes of the spheres, p. 121 | `section_8_2_4_spheres` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.2.4, the class of a sphere as a generator, p. 121 | `sphereCover`, `section_8_2_4_generator_sphere` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| 8.22 Theorem, the Borsuk–Ulam theorem, p. 122 | `theorem_8_22` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| 8.23 Definition, index and coindex, p. 122 | `definition_8_23_index`, `definition_8_23_coindex` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.3.1, the inequality for index and coindex, p. 122 | `section_8_3_1_coind_le_ind` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| 8.24 Definition, the Stiefel–Whitney height, p. 123 | `definition_8_24` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.3.2, the height of a sphere, p. 123 | `section_8_3_2_sphere` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.3.2, inequalities for the height, p. 123 | `section_8_3_2_inequalities` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.3.2, spaces with trivial class, p. 123 | `section_8_3_2_components` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| 8.25 Proposition, extension of equivariant maps, p. 123 | `proposition_8_25` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| 8.26 Corollary, connected spaces and the index, p. 124 | `corollary_8_26` | [`Section3Index.lean`](CombinatorialAlgebraicTopology/Chapter8/Section3Index.lean) |
| Section 8.3.4, pp. 124–125: the sets `A` and `B`, multicoloured simplices, the generators `τ_δ` | `section_8_3_4_order`, `section_8_3_4_division`, `section_8_3_4_cover`, `section_8_3_4_multicoloured`, `section_8_3_4_generators` | [`SimplicialFormula.lean`](CombinatorialAlgebraicTopology/Chapter8/SimplicialFormula.lean) |
| Section 8.3.4, (8.6), p. 125 | `display_8_6` | [`SimplicialFormula.lean`](CombinatorialAlgebraicTopology/Chapter8/SimplicialFormula.lean) |
| Section 8.3.4, (8.7), p. 125 | `display_8_7`, `display_8_7_trisp`, `display_8_7_values` | [`SimplicialFormula.lean`](CombinatorialAlgebraicTopology/Chapter8/SimplicialFormula.lean) |
| 9.1 Definition, flag complexes, and the text after it, p. 129 | `definition_9_1`, `definition_9_1_loops`, `definition_9_1_flag` | [`Section1Graphs.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Graphs.lean) |
| 9.2 Definition, independence complexes, with the complement of a graph, pp. 129–130 | `definition_9_2`, `definition_9_2_complement`, `definition_9_2_clique` | [`Section1Graphs.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Graphs.lean) |
| 9.3 Definition, order complexes, p. 130 | `definition_9_3` | [`Section1Posets.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Posets.lean) |
| 9.4 Example, totally ordered sets, the posets `O_n` and `B̄_n`, p. 130 | `example_9_4_1`; `example_9_4_2`, `example_9_4_2_order`, `example_9_4_2_join`, `crossPosetEquivSigma`; `example_9_4_3`, `example_9_4_3_subdivision` | [`Section1Posets.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Posets.lean) |
| 9.4 Example, the partition lattice, and the text after it, p. 131 | `example_9_4_4`, `example_9_4_4_lattice`; `example_9_4_flag` | [`Section1Posets.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Posets.lean) |
| 9.5 Definition, subspace arrangements and intersection lattices, pp. 131–132 | `definition_9_5_arrangement`, `definition_9_5_elements`, `definition_9_5`, `definition_9_5_lattice` | [`Section1Posets.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Posets.lean) |
| 9.5, text after it: the braid arrangement and complexification, p. 132 | `definition_9_5_braid`, `definition_9_5_braidLattice`, `definition_9_5_complexification`, `definition_9_5_braidPieces` | [`Section1Posets.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Posets.lean) |
| 9.6 Theorem, display (9.1), the formula of Goresky and MacPherson, p. 132 | `theorem_9_6`; the groups of the display `theorem_9_6_reducedCohomology`, `theorem_9_6_reducedHomology`, `theorem_9_6_codim`; the forms for singular cohomology and for integral homology `theorem_9_6_singular`, `theorem_9_6_homology`; special arrangements `theorem_9_6_whole`, `theorem_9_6_empty`, `theorem_9_6_origin` | [`Section1Arrangements.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Arrangements.lean) |
| 9.7 Proposition, sums of Betti numbers of a real arrangement and of its complexification, p. 132 | `proposition_9_7`, `proposition_9_7_sum` | [`Section1Arrangements.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Arrangements.lean) |
| 9.7, text after it: the pieces of a real hyperplane arrangement, and the braid arrangement, p. 132 | `proposition_9_7_pieces`, `proposition_9_7_hyperplanes`, `proposition_9_7_braid` | [`Section1Arrangements.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Arrangements.lean) |
| 9.8 Definition, posets of `p`-subgroups, and the text after it, pp. 132–133 | `definition_9_8`, `definition_9_8_homotopyEquiv` | [`Section1Posets.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Posets.lean) |
| Section 9.1.3, Complexes of combinatorial properties, p. 133 | `classComplex`, `mem_classComplex`, `mk_mem_classes_iff`; graphs `graphSetoid`, `classComplex_graphProperty`, `classComplex_monotone`, `classComplex_disconnected`, `classComplex_disconnected_homotopyEquiv`; directed graphs `DirectedGraph`, `directedGraphSetoid`, `classComplex_directedForests` | [`Section1Graphs.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Graphs.lean) |
| 9.9 Definition, neighborhood complexes, and the text after it, pp. 133–134 | `definition_9_9`, `neighborSet`, `definition_9_9_commonNeighbors`, `definition_9_9_maximal`, `definition_9_9_operator` | [`Section1Graphs.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Graphs.lean) |
| 9.10 Definition, Lovász complexes, and the text after it, p. 134 | `definition_9_10`, `definition_9_10_collapse` | [`Section1Graphs.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Graphs.lean) |
| 9.11 Definition, matroids by independent sets, and the text after it, p. 134 | `IsIndependenceFamily`, `definition_9_11`, `definition_9_11_complex`, `definition_9_11_bases`, `definition_9_11_wedge`, `definition_9_11_rankZero` | [`Section1Matroids.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Matroids.lean) |
| 9.12 Definition, Rips complexes, and the text after it, p. 135 | `definition_9_12`, `definition_9_12_flag`, `definition_9_12_filtration`; the variation `closedBallComplex`, `definition_9_12_variation` | [`Section1Metric.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Metric.lean) |
| 9.13, text before it: weighted Voronoi regions and dual complexes, p. 135 | `definition_9_13_regions`, `definition_9_13_dualComplex`, `definition_9_13_delaunay`, `definition_9_13_euclidean` | [`Section1Metric.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Metric.lean) |
| 9.13 Definition, alpha complexes, and the text after it, pp. 135–136 | `definition_9_13`, `definition_9_13_filtration`, `definition_9_13_weighted`, `definition_9_13_homotopyEquiv` | [`Section1Metric.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Metric.lean) |
| 9.14 Definition, witness complexes, and the text after it, p. 136 | `definition_9_14`, `definition_9_14_path`, `definition_9_14_greatest` | [`Section1Metric.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Metric.lean) |
| Section 9.1.7, Presentation by minimal nonsimplices, pp. 136–138 | `minimalNonsimplex_presentation`, `minimalNonsimplex_equiv`, `minimalNonsimplex_flag`, `minimalNonsimplex_orderComplex`, `minimalNonsimplex_disconnected`, `minimalNonsimplex_directedForests`, `minimalNonsimplex_rips` | [`Section1Nonsimplices.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Nonsimplices.lean) |
| 9.15 Definition, matroids by circuits, with the text before it, pp. 137–138 | `IsCircuitCollection`, `isCircuitCollection_iff`, `definition_9_15`, `isCircuit_iff_minimal_notIndep`, `definition_9_15_equiv`, `definition_9_15_minimalNonsimplices` | [`Section1Matroids.lean`](CombinatorialAlgebraicTopology/Chapter9/Section1Matroids.lean) |
| 9.16 Definition, `PF(G)` | `definition_9_16`, `definition_9_16_skeleton`, `definition_9_16_faces`; the remark on the hollow square `definition_9_16_square` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.17 Definition, complete bipartite subgraphs | `definition_9_17`, `definition_9_17_loops` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.18 Definition, `Bip(G)` | `definition_9_18`; `Bip(G) ≅ Hom(K₂, G)` `bip_iso_hom` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.19 Example (1)–(3) | `example_9_19_1`, `example_9_19_2`, `example_9_19_3` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.19 Example (4), p. 139 | `example_9_19_4`, `example_9_19_4_homeomorph` | [`Section2Bipartite.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2Bipartite.lean) |
| 9.20 Definition, graph homomorphisms | `definition_9_20` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.21 Example (1)–(3) | `example_9_21_1`, `example_9_21_2`, `example_9_21_3` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.22 Proposition | `proposition_9_22` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.23 Definition, `Hom(T, G)`, with observations (2)–(5), p. 141 | `definition_9_23`, `definition_9_23_points`, `definition_9_23_vertices`, `definition_9_23_lists` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.24 Definition, `Hom_M(A, B)`, with the example of Figure 9.7 and item (1), p. 142 | `definition_9_24`, `definition_9_24_example`, `definition_9_24_hom`, `definition_9_24_hom_loop` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.25 Definition, directed graphs, with the remark after it and items (3), (5), (6), p. 143 | `definition_9_25`, `definition_9_25_undirected`, `definition_9_25_simplicial`, `definition_9_25_posets` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.26 Definition, `DC_n(Δ)` | `definition_9_26`, `definition_9_26_abstract` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.27 Definition, display (9.3), `Ω(Δ, T, G)` | `definition_9_27`, `definition_9_27_trisp`; the case `DC_n(Δ)` `definition_9_27_configuration` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| (9.2) | `display_9_2` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| (9.4) | `display_9_4` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2.lean) |
| 9.28 Definition, the complex `T_n` of phylogenetic trees, with the text before it, p. 145 | `definition_9_28_internalEdges`, `definition_9_28_isomorphismClasses`, `definition_9_28_points`, `definition_9_28_contraction`, `definition_9_28_cubes`, `definition_9_28` | [`Section2Trees.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2Trees.lean) |
| 9.28, Figure 9.9: `T_3`, and the link of the origin in `T_4`, p. 146 | `figure_9_9_three`, `figure_9_9_link`, `figure_9_9_four` | [`Section2Trees.lean`](CombinatorialAlgebraicTopology/Chapter9/Section2Trees.lean) |
| Section 9.3, pp. 146–147: `Δ(Π̄_n)/S_n` is a regular trisp, the quotient of the realization, contractible and collapsible | `section9_3_regular`, `section9_3_realization`, `section9_3_contractible` | [`Section3PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter9/Section3PartitionQuotient.lean) |
| Section 9.3, p. 147: the vertices are the number partitions of `n` except `(n)` and `(1ⁿ)` | `section9_3_vertices` | [`Section3PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter9/Section3PartitionQuotient.lean) |
| Section 9.3, Figure 9.10, p. 147: five vertices, two edges between `(2,1,1,1)` and `(3,2)` | `section9_3_five` | [`Section3PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter9/Section3PartitionQuotient.lean) |
| 9.29, text before it: the exterior algebra on the flats of rank one, the operator `∂` and the ideal `I_OS`, p. 147 | `definition_9_29_boundary`, `definition_9_29_mul_boundary`, `definition_9_29_generators`, `definition_9_29_ideal`, `definition_9_29_dependent`, `definition_9_29_flats` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter9/Section4.lean) |
| 9.29 Definition, Orlik–Solomon algebras of matroids, and the grading, p. 147 | `definition_9_29`, `definition_9_29_grading` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter9/Section4.lean) |
| 9.30 Definition, Orlik–Solomon cochain complexes, pp. 147–148 | `definition_9_30`, `definition_9_30_square` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter9/Section4.lean) |
| 9.30, text after it: the matroid of a hyperplane arrangement, p. 148 | `definition_9_30_matroid` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter9/Section4.lean) |
| 10.1 Definition, acyclic categories | `definition_10_1`; posets `definition_10_1_poset`; the criterion on p. 152 `definition_10_1_criterion` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter10/Section1.lean) |
| Section 10.1.1, the poset `R(C)` | `definition_10_1_order`, `definition_10_1_order_least`, `definition_10_1_thin` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter10/Section1.lean) |
| Section 10.1.1, indecomposable morphisms, graded categories | `indecomposable_def`, `graded_def` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter10/Section1.lean) |
| 10.2 Definition, linear extensions, and the text after it | `definition_10_2`, `definition_10_2_order`, `definition_10_2_exists`, `definition_10_2_converse` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter10/Section1.lean) |
| 10.3 Definition, order-preserving maps; the categories `AC` and `Posets` | `definition_10_3`, `definition_10_3_functor`, `definition_10_3_AC`, `definition_10_3_posets` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter10/Section1.lean) |
| 10.4 Definition, the nerve | `definition_10_4_simplices`, `definition_10_4_vertices`, `definition_10_4_face_obj`, `definition_10_4_face_inner`, `definition_10_4_face_first`, `definition_10_4_face_last`; it is regular `definition_10_4_regular` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter10/Section2.lean) |
| 10.5 Example, the categories of Figure 10.1; nerves of posets | `example_10_5_first`, `example_10_5_second`, `example_10_5_third`, `example_10_5_posets`, `example_10_5_orderComplex` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter10/Section2.lean) |
| 10.6 Proposition, the nerve as a functor | `proposition_10_6`, `proposition_10_6_apply` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter10/Section2.lean) |
| Section 10.3.1, disjoint unions | `section_10_3_1`, `section_10_3_1_coproduct`, `section_10_3_1_nerve` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| 10.7 Definition, stacks | `definition_10_7_objects`, `definition_10_7_morphisms`, `definition_10_7`, `definition_10_7_cones` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| 10.8 Definition, stacks of posets | `definition_10_8`, `definition_10_8_stack` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| (10.1), p. 157, the nerve of a stack is the join of the nerves | `display_10_1`; the example of the posets Oₙ (p. 158) `display_10_1_sphere` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| Section 10.3.3, deletions; `C_{≤ x}`, `C_{< x}`, `C_{≥ x}`, `C_{> x}` | `section_10_3_3_deletion`, `section_10_3_3_acyclic`, `section_10_3_3_ne`, `section_10_3_3_posets` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| Displays (10.2) and (10.3), links and stars, for the posets of simplices | `display_10_2_simplices`, `display_10_3_simplices` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| (10.2), p. 158, second equation | `display_10_2` (first equation, for simplices: `display_10_2_simplices` in `Section3.lean`) | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| (10.3), p. 158, last equation | `display_10_3` (the simplices of the star: `display_10_3_simplices` in `Section3.lean`) | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| (10.2), p. 158 (the link as a trisp) | `display_10_2_link`, `display_10_2_link_join` | [`Section3Links.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3Links.lean) |
| (10.3), p. 158 (the star as the cone over the link) | `display_10_3_star`, `display_10_3_star_join` | [`Section3Links.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3Links.lean) |
| 10.9 Proposition | `proposition_10_9`, `proposition_10_9_coproducts` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| 10.10 Definition, the barycentric subdivision | `definition_10_10_elements`, `definition_10_10_minimal`, `definition_10_10_covBy`, `definition_10_10_order` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3.lean) |
| 10.11 Definition, the face poset of a regular CW complex | `definition_10_11`, `definition_10_11_cells`; functoriality `definition_10_11_map`, `definition_10_11_functor` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| (10.4), p. 160, `Bd K = Δ(F(K))` | `display_10_4` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| (10.5), p. 161, `\|Δ(F(K))\| ≅ \|K\|` | `display_10_5`; the corollary `display_10_5_poset` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| (10.6), p. 161, `Bd C = F(Δ(C))` | `display_10_6`; nerves as regular CW complexes `display_10_6_regular`, functors `display_10_6_functor` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| (10.7), p. 161, `Δ(Bd C) = Bd(Δ(C))` | `display_10_7`; the realizations `display_10_7_realization` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| 10.12 Example, totally ordered sets | `example_10_12`, `example_10_12_simplex`, `example_10_12_boundary`, `example_10_12_sphere` | [`Section3CWComplexes.lean`](CombinatorialAlgebraicTopology/Chapter10/Section3CWComplexes.lean) |
| 10.13 Definition, intervals, display (10.8) | `definition_10_13_objects`, `definition_10_13_morphisms`, `display_10_8`, `definition_10_13_bounds`, `definition_10_13_posets` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| 10.14 Proposition | `proposition_10_14` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| Display (10.9), opposite categories | `display_10_9` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| 10.15 Proposition | `proposition_10_15`, `proposition_10_15_initial` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| 10.16 Definition, the category of intervals | `definition_10_16_objects`, `definition_10_16_morphisms`, `definition_10_16_composition`, `definition_10_16_posets` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| 10.17 Proposition | `proposition_10_17` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| 10.18 Definition, the functor `Int`, displays (10.10) and (10.11) | `definition_10_18`, `display_10_10`, `display_10_11` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4.lean) |
| 10.19 Theorem, (10.12), for posets | `theorem_10_19_posets`, `theorem_10_19_posets_nerve` | [`Section4Topology.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4Topology.lean) |
| 10.19 Theorem, (10.12) | `theorem_10_19` | [`Section4Subdivision.lean`](CombinatorialAlgebraicTopology/Chapter10/Section4Subdivision.lean) |
| 10.20 Definition, direct products | `definition_10_20`, `definition_10_20_acyclic`, `definition_10_20_posets`, `definition_10_20_objects` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter10/Section5.lean) |
| 10.21 Theorem, (10.13), for posets | `theorem_10_21_posets`, `theorem_10_21_posets_finite`, `theorem_10_21_posets_nerve` | [`Section5Topology.lean`](CombinatorialAlgebraicTopology/Chapter10/Section5Topology.lean) |
| 10.21 Theorem, (10.13) | `theorem_10_21`, `theorem_10_21_locallyCompact`, `theorem_10_21_finite` | [`Section5Products.lean`](CombinatorialAlgebraicTopology/Chapter10/Section5Products.lean) |
| 10.22 Example, triangulations of the cube and of the product of two simplices, pp. 170–171 | `example_10_22_1_product`, `example_10_22_1_cube`, `example_10_22_1_nerve`, `example_10_22_1_permutations`, `example_10_22_2` | [`Section5Products.lean`](CombinatorialAlgebraicTopology/Chapter10/Section5Products.lean) |
| 10.23 Theorem, (10.14), (10.15) | `theorem_10_23_1`, `theorem_10_23_2`; in terms of the stack `theorem_10_23_1_stack`, `theorem_10_23_2_stack`; one object `theorem_10_23_2_one_object` | [`Section5Products.lean`](CombinatorialAlgebraicTopology/Chapter10/Section5Products.lean) |
| 10.24, Section 10.6.1, p. 173, the Möbius function and the incidence algebra of a poset | `section_10_6_1_recursion`, `section_10_6_1_convolution`, `section_10_6_1_equation` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.24 Theorem, (10.16), Hall's theorem | `theorem_10_24`, `theorem_10_24_intervals`, `theorem_10_24_one_element` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.25 Definition, (10.19), (10.20), the Möbius function on the objects | `definition_10_25`, `definition_10_25_recursion`, `definition_10_25_posets`, `display_10_20` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.26 Theorem, (10.21), (10.22), Hall's theorem for acyclic categories | `theorem_10_26`, `theorem_10_26_morphisms`, `display_10_22` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.27 Definition, the incidence algebra, with the text on associativity and on `ξ`, `e` | `definition_10_27`, `definition_10_27_functions`, `definition_10_27_associative`, `definition_10_27_unit` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.28 Proposition, (10.23), the Möbius function on the morphisms | `proposition_10_28`, `display_10_23`, `proposition_10_28_objects` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.28, displays (10.24)–(10.26), pp. 176–177, the representation of the incidence algebra | `displays_10_24_to_10_26` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.29 Theorem, Möbius inversion | `theorem_10_29` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 10.30 Proposition, (10.27) | `proposition_10_30` | [`Section6.lean`](CombinatorialAlgebraicTopology/Chapter10/Section6.lean) |
| 11.1 Definition (1), partial matchings | `definition_11_1_1` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.1 Definition (2), acyclic matchings, display (11.1) | `definition_11_1_2`; with coverings for graded posets `definition_11_1_2_graded`; the oriented Hasse diagram `definition_11_1_2_hasse` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.2 Theorem | `theorem_11_2`; an example for the reading `theorem_11_2_covBy_example` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.3 Definition, the matching `M(φ)` | `definition_11_3`, `definition_11_3_matching` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.4 Theorem | `theorem_11_4`, `theorem_11_4_converse` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.5 Definition, collapsing orders | `definition_11_5`, `definition_11_5_for` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.6 Definition, the universal object | `definition_11_6` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.7 Theorem | `theorem_11_7_1`, `theorem_11_7_2`, `theorem_11_7_3` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.8 Definition, poset fibrations | `definition_11_8` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.9 Theorem (decomposition theorem) | `theorem_11_9` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.10 Theorem (patchwork theorem) | `theorem_11_10` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| Figures 11.1 and 11.2 | `figure_11_1`, `figure_11_2` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter11/Section1.lean) |
| 11.11 Theorem | `theorem_11_11`; the two cases of the proof `theorem_11_11_case_1`, `theorem_11_11_case_2` (with display (11.3)) | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2.lean) |
| 11.12 Definition | `definition_11_12`, `definition_11_12_cellular`; the remarks before and after it `definition_11_12_deformsOnto`, `definition_11_12_simplicial` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2.lean) |
| 11.13 Theorem (a) | `theorem_11_13_a`; for CW complexes with regular matched pairs `theorem_11_13_a_regular`; for simplicial complexes `theorem_11_13_a_simplicial` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2.lean) |
| 11.13 Theorem (b) | `theorem_11_13_b`; for CW complexes with regular matched pairs `theorem_11_13_b_regular`; for simplicial complexes `theorem_11_13_b_simplicial`; one critical vertex and critical cells of one other dimension `theorem_11_13_b_spheres`, `theorem_11_13_b_simplicial_spheres` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2.lean) |
| 11.13 Theorem (c), with (11.4), pp. 189–190 | `theorem_11_13_c`; for CW complexes with regular matched pairs, all commutative rings and the chain complex of Δ_c `theorem_11_13_c_regular`; with integral incidence numbers `theorem_11_13_c_int`; for simplicial complexes `theorem_11_13_c_simplicial`; relation to (b) `theorem_11_13_c_cells`; relation to 11.24 `theorem_11_13_c_homology` | [`Section2Incidence.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Incidence.lean) |
| 11.13, display (11.4), the incidence numbers and the alternating paths, pp. 189–190 | `display_11_4_incidence`, `display_11_4_incidence_eq_zero`, `alternatingPaths`, `mem_alternatingPaths_zero`, `mem_alternatingPaths_succ`, `alternatingPaths_injective_iff` | [`Section2Incidence.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Incidence.lean) |
| 11.13, display (11.5), the weights, p. 190 | `display_11_5`, `display_11_5_zero`, `display_11_5_succ`, `display_11_5_int`, `display_11_5_inverse`, `display_11_5_simplicial` | [`Section2Incidence.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Incidence.lean) |
| 11.14 Remark, collapses and acyclic matchings, p. 190 | `remark_11_14`, `remark_11_14_iff`, `remark_11_14_sequence`, `remark_11_14_collapsible`, `remark_11_14_complete`, `remark_11_14_simplicial` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Applications.lean) |
| 11.15 Theorem | `theorem_11_15` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2.lean) |
| Example 0 of Section 11.2.3, the boundary of a simplex | `example_0`; the complex `example_0_complex`, `mem_example_0_complex`; the matching `example_0_matching`, `example_0_isAcyclic`, `example_0_critical` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2.lean) |
| 11.16 Proposition, independence complexes of paths, with the text after it, pp. 193–194 | `proposition_11_16`, `proposition_11_16_collapsible`, `proposition_11_16_collapsesTo` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Applications.lean) |
| 11.17 Proposition, independence complexes of cycles, with the remark after it, pp. 194–195 | `proposition_11_17`, `remark_after_11_17` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Applications.lean) |
| 11.18 Theorem, the partition lattice, p. 195 | `theorem_11_18`, `theorem_11_18_three`, `theorem_11_18_small`, `theorem_11_18_moebius` | [`Section2PartitionLattice.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionLattice.lean) |
| 11.18, the critical chains, p. 196 | `permChain`, `mem_permChain`, `theorem_11_18_criticalChains` | [`Section2PartitionLattice.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionLattice.lean) |
| 11.18, bases of the cohomology and of the homology, pp. 196–197 | `theorem_11_18_cohomologyBasis`, `theorem_11_18_singularCohomologyBasis`, `theorem_11_18_homologyBasis`, `theorem_11_18_singularHomologyBasis` | [`Section2PartitionLattice.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionLattice.lean) |
| 11.19, p. 198 | `theorem_11_19`, `collapsible_iff_realization`, `theorem_11_19_contractible`, `theorem_11_19_matching`, `theorem_11_19_three`, `theorem_11_19_small` | [`Section2PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionQuotient.lean) |
| Section 11.2, Example 3, pp. 197–198: simplices as forests labeled with cardinalities, faces | `section11_2_forests`, `section11_2_faces` | [`Section2PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionQuotient.lean) |
| 11.19, proof, pp. 198–199: the matching with `μ₂(λ)`, its critical simplices, the simplex `X_n^C` | `special_iff_type`, `theorem_11_19_firstMatching`, `theorem_11_19_criticalSimplex` | [`Section2PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionQuotient.lean) |
| 11.19, second form of the proof, p. 199: the map `φ` and the matching with one critical vertex | `theorem_11_19_map`, `theorem_11_19_mapMatching` | [`Section2PartitionQuotient.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2PartitionQuotient.lean) |
| 11.20 Definition, the complex `J(L)`, p. 199 | `definition_11_20`, `definition_11_20_mem` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Applications.lean) |
| 11.21 Theorem, p. 199 | `theorem_11_21`, `theorem_11_21_matching`, `theorem_11_21_subcomplex` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter11/Section2Applications.lean) |
| 11.22, p. 201, weights and `P(C, Ω)` | `boundaryCoeff`, `boundaryCoeff_dim`, `boundary_eq_sum`, `fst_lt_of_boundaryCoeff_ne_zero`, `boundaryCoeff_covBy`, `BasisPoset`, `basisDim`, `basisWeight`, `dim_of_basisWeight_ne_zero`, `basisPoset_covBy` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.22 Definition, partial matchings with units | `definition_11_22`, `definition_11_22_iff` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.22, p. 202, acyclic matchings | `isAcyclic_iff_weights` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.22, p. 202, connection with the library | `basisOfDim`, `totalBoundary`, `isDifferential_boundary`, `weight_boundary`, `weight_boundary_eq`, `isMorse_basisPoset` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.22, p. 202, displays (11.6), (11.7), alternating paths and weights | `display_11_6`, `display_11_7` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.23 Definition, the Morse complex | `definition_11_23`, `definition_11_23_X`, `definition_11_23_finite`, `definition_11_23_d`, `definition_11_23_d_apply` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.23, display (11.8) and pp. 202–203 | `display_11_8`, `display_11_8_coeff`, `display_11_8_weights` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.24, p. 203, atom chain complexes | `atomComplex`, `rel_down_sub_one` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.24 Theorem | `theorem_11_24`, `theorem_11_24_homotopyEquiv`, `theorem_11_24_homology` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 11.24 and 11.22, 11.23 for cochain complexes | `coboundaryCoeff`, `coboundaryCoeff_dim`, `fst_lt_of_coboundaryCoeff_ne_zero`, `coboundaryCoeff_covBy`, `CobasisPoset`, `cobasisDim`, `cobasisWeight`, `cobasisPoset_covBy`, `cobasisOfDim`, `totalCoboundary`, `isDifferential_coboundary`, `weight_coboundary`, `isCoMorse_cobasisPoset`, `definition_11_23_cochain`, `definition_11_23_cochain_X`, `definition_11_23_cochain_d_apply`, `theorem_11_24_cochain`, `theorem_11_24_cochain_homotopyEquiv` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| Section 11.3.3, an example, pp. 205–208 | in the namespace ProjectivePlane: `Cell`, `facets`, `cellDim`, `pairs`, `matching`, `sumMap`, `sumMap_single`, `weight_sumMap`, `weight_sumMap_comp`, `isDifferential_facets`, `isMorse_matching`, `reduced`, `mem_critical_iff`, `comp_reduced_eq_zero`, `morseDifferential_eq_zero`, `chainComplex`, `example_11_3_3` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter11/Section3.lean) |
| 12.1 Definition, shellable complexes, pp. 211–212 | `definition_12_1`, `definition_12_1_shellable`, `definition_12_1_abstract`, `definition_12_1_pure`, `definition_12_1_spanning` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.2 Proposition, with the text after it, p. 212 | `proposition_12_2`, `proposition_12_2_opposite_face`, `proposition_12_2_abstract`, `proposition_12_2_rearrangement`, `proposition_12_2_spanning_last` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.3 Theorem (1), p. 213 | `theorem_12_3_1`, `theorem_12_3_1_contractible`, `theorem_12_3_1_abstract`, `theorem_12_3_1_cones` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.3 Theorem (2), (12.1), p. 213 | `theorem_12_3_2`, `theorem_12_3_2_abstract` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.3 Theorem (3), p. 213 | `theorem_12_3_3`, `theorem_12_3_3_free`, `theorem_12_3_3_singular`, `theorem_12_3_3_nerve` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.3, text after it: the pure case, the Euler characteristic and the Möbius function, p. 213 | `theorem_12_3_pure`, `theorem_12_3_eulerChar`, `theorem_12_3_moebius` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.4 Remark, p. 213 | `remark_12_4`, `remark_12_4_interval`, `remark_12_4_patch` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.5 Theorem, induced subcomplexes, p. 214 | `theorem_12_5`, `theorem_12_5_abstract`, `theorem_12_5_exchange` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.6 Proposition, rank selections, p. 215 | `proposition_12_6`, `proposition_12_6_order`, `proposition_12_6_poset`, `proposition_12_6_boolean`, `TwoChainPoset`, `proposition_12_6_example` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter12/Section1.lean) |
| 12.7, pp. 216–217, with the text before it on labels and maximal chains | `Hat`, `hatEmbedding`, `MaximalChain`, `simplexOfChain`, `section_12_2_maximal_chains`, `FollowsLexOrder`, `section_12_2_exists_list`, `section_12_2_prefix`, `remark_12_7` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.7, p. 217, Figure 12.1 | `remark_12_7_figure` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Examples.lean) |
| 12.8, p. 217, with the text after it | `definition_12_8_precedes`, `definition_12_8`, `IsELShellable`, `exists_edgeLabeling_eq`, `definition_12_8_isELShellable`, `definition_12_8_bounded`, `definition_12_8_weaklyDecreasing` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.9, p. 218 | `proposition_12_9`, `proposition_12_9_shellable`, `proposition_12_9_spheres`, `proposition_12_9_moebius` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.10(1), p. 218 | `example_12_10_1`, `example_12_10_1_isELShellable`, `example_12_10_1_sphere`, `example_12_10_1_homeomorph` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Examples.lean) |
| 12.10(2), pp. 218–219 | `example_12_10_2_shellable`, `example_12_10_2_labels`, `example_12_10_2`, `example_12_10_2_isELShellable`, `example_12_10_2_decreasing`, `example_12_10_2_inequalities`, `example_12_10_2_count`, `example_12_10_2_small`, `example_12_10_2_spheres`, `example_12_10_2_ties` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Examples.lean) |
| 12.11, p. 219, with the text after it | `definition_12_11_least`, `definition_12_11`, `definition_12_11_comparable`, `IsLexshellable`, `definition_12_11_EL`, `definition_12_11_EL_lexshellable` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.12, p. 219 | `remark_12_12`, `remark_12_12_extension`, `remark_12_12_isLexshellable` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.12, p. 219, example | `remark_12_12_example` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Examples.lean) |
| 12.13, p. 220 | `proposition_12_13`, `proposition_12_13_slex`, `proposition_12_13_sbs` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.14, p. 221, with the text after it | `definition_12_14`, `definition_12_14_EL` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.15(1), p. 221 | `theorem_12_15_1`, `theorem_12_15_1_exists` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.15(2), p. 221 | `theorem_12_15_2`, `theorem_12_15_2_cohomology`, `theorem_12_15_2_spheres`, `theorem_12_15_2_moebius` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2.lean) |
| 12.15, remarks after it, pp. 222–223 | `section_12_2_lex_example`, `section_12_2_lex_example_exists`, `section_12_2_same_vertex`, `section_12_2_rank_selection` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Examples.lean) |
| 12.16, p. 224, with the text on pp. 223–224 | `definition_12_16_least`, `definition_12_16_lexCondition`, `definition_12_16_prefix`, `definition_12_16_mediocre`, `IsLexshellableCat`, `definition_12_16_int` | [`Section2Categories.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Categories.lean) |
| 12.17, p. 224 | `MaximalSequence`, `FollowsLexOrderCat`, `simplexOfSequence`, `theorem_12_17_simplices`, `theorem_12_17_conditions`, `theorem_12_17_1`, `theorem_12_17_1_exists`, `theorem_12_17_2`, `theorem_12_17_2_cohomology`, `theorem_12_17_2_spheres`, `theorem_12_17_2_moebius` | [`Section2Categories.lean`](CombinatorialAlgebraicTopology/Chapter12/Section2Categories.lean) |
| 13.1 Definition, monotone graph properties, p. 225 | `IsMonotoneGraphProperty`, `definition_13_1`, `definition_13_1_perm`, `IsMonotoneGraphProperty.isLowerSet`; disconnected graphs `definition_13_1_disconnected` | [`Section1GraphProperties.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1GraphProperties.lean) |
| 13.2 Definition, the complex of a monotone graph property, pp. 225–226 | `monotoneComplex`, `definition_13_2`, `definition_13_2_card`, `definition_13_2_vertices`; trivial properties `definition_13_2_void`, `definition_13_2_full` | [`Section1GraphProperties.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1GraphProperties.lean) |
| 13.3 Definition, evasive graph properties, and the text around it, p. 226 | `definition_13_3`, `definition_13_3_nonevasive`, `definition_13_3_bound`; `definition_13_3_trivial`, `definition_13_3_complete`, `definition_13_3_collapsible` | [`Section1GraphProperties.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1GraphProperties.lean) |
| 13.3, text after it: scorpion graphs, pp. 226–228 | `section_13_1_1_scorpion`, `section_13_1_1_scorpion_property`, `section_13_1_1_scorpion_unique`, `section_13_1_1_scorpion_example`; the strategy `section_13_1_1_scorpion_strategy`, `section_13_1_1_scorpion_queries`, `section_13_1_1_scorpion_linear`; `section_13_1_1_scorpion_nonevasive`, `section_13_1_1_scorpion_not_monotone` | [`Section1ScorpionGraphs.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1ScorpionGraphs.lean) |
| 13.4 Conjecture, the Evasiveness Conjecture (only its statement, as a definition), p. 228 | `EvasivenessStatement`, `conjecture_13_4`; the case `n ≤ 1` `conjecture_13_4_le_one`, the case `n = 2` `conjecture_13_4_two` | [`Section1PrimePowers.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1PrimePowers.lean) |
| 13.4 Conjecture, the case of prime powers, pp. 228–229 | `conjecture_13_4_prime_power`, `conjecture_13_4_prime_power_iff`; steps of the proof `section_13_1_1_affine`, `section_13_1_1_slope`, `section_13_1_1_translations`, `section_13_1_1_quotient`, `section_13_1_1_transitive`, `section_13_1_1_acyclic`, `section_13_1_1_full` | [`Section1PrimePowers.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1PrimePowers.lean) |
| 13.5 Theorem (Oliver), fixed point sets of group actions on acyclic complexes, p. 228 | `theorem_13_5`, `theorem_13_5_nonempty`, `theorem_13_5_cw`; in terms of simplices `theorem_13_5_euler`, `theorem_13_5_simplices`; transitive actions `theorem_13_5_barycentre` | [`Section1PrimePowers.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1PrimePowers.lean) |
| 13.6 Definition, nonevasive complexes and NE-reduction | `definition_13_6_1`, `definition_13_6_1_finite`, `definition_13_6_1_evasive`; `definition_13_6_2` | [`Section1Nonevasive.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1Nonevasive.lean) |
| 13.6 (1) Definition, the algorithmic form, p. 230 | `definition_13_6_1_algorithm`, `definition_13_6_1_algorithm_nonevasive`; examples `definition_13_6_1_simplex`, `definition_13_6_1_boundary` | [`Section1SetSystems.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1SetSystems.lean) |
| 13.7 Proposition, joins and cones, collapses, Euler characteristic | (1) `proposition_13_7_1`, `proposition_13_7_1_cone`, `proposition_13_7_1_isCone`; (2) `proposition_13_7_2`, `proposition_13_7_2_retraction`, `proposition_13_7_2_collapsible`; (3) `proposition_13_7_3`, `proposition_13_7_3_nonevasive` | [`Section1Nonevasive.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1Nonevasive.lean) |
| 13.9 Proposition, graph properties and their complexes, pp. 230–231 | `proposition_13_9`, `proposition_13_9_nonevasive`, `proposition_13_9_no_edges` | [`Section1GraphProperties.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1GraphProperties.lean) |
| 13.10 Conjecture, the case of prime powers, p. 231 | `section_13_1_2_evasive`, `section_13_1_2_euler`, `conjecture_13_10_prime_power`; the invariance `conjecture_13_10_invariance` | [`Section1SetSystems.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1SetSystems.lean) |
| 13.10 Conjecture, Illies' system for `n = 12`, pp. 231–233, Figures 13.2, 13.3 | `section_13_1_2_illies`, `section_13_1_2_illies_card`, `section_13_1_2_illies_hypotheses`, `section_13_1_2_illies_nonevasive`, `conjecture_13_10_twelve` | [`Section1SetSystems.lean`](CombinatorialAlgebraicTopology/Chapter13/Section1SetSystems.lean) |
| 13.11 Definition, closure operators, and the statement after it | `IsDescendingClosureOperator`, `IsAscendingClosureOperator`, `definition_13_11_ascending`, `definition_13_11_descending`; strong deformation retraction `definition_13_11_retraction` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2.lean) |
| 13.12 Theorem | `theorem_13_12`, `theorem_13_12_ascending` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2.lean) |
| 13.13 Remark, the acyclic matching for a closure operator, p. 234 | `remark_13_13`, `remark_13_13_erase`; the collapse `remark_13_13_collapse` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.14 Definition, the complex of disconnected graphs, p. 234 | `DG`, `definition_13_14`, `definition_13_14_vertices` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.15 Proposition, p. 234 | `properPart`, `proposition_13_15`, `proposition_13_15_operator`, `proposition_13_15_neReducesTo`, `proposition_13_15_homotopyEquiv`, `proposition_13_15_sphereBouquet` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.16 Proposition, the neighbourhood complex and the Lovász complex, p. 235 | `Lo`, `proposition_13_16`, `proposition_13_16_neReducesTo`, `proposition_13_16_simpleGraph`; the text before it `proposition_13_16_operator` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.17 Definition, atom crosscut complexes, and atomic lattices, p. 235 | `definition_13_17`, `definition_13_17_vertices`, `definition_13_17_atomic` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.18 Theorem, pp. 235–236 | `theorem_13_18`; the summary for arbitrary finite lattices on p. 236 `atomicPart`, `theorem_13_18_summary_crosscut`, `theorem_13_18_summary_lattice` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.19 Remark and the text after it, p. 236 | `remark_13_19`, `remark_13_19_operator` | [`Section2Applications.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2Applications.lean) |
| 13.20 Definition, monotone maps, and the text after it | `IsMonotoneMap`, `IsDecreasingMap`, `IsIncreasingMap`; compositions and powers `definition_13_20_comp_decreasing`, `definition_13_20_comp_increasing`, `definition_13_20_example`, `definition_13_20_pow` | [`Section2MonotoneMaps.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2MonotoneMaps.lean) |
| 13.21 Proposition, factorization of a monotone map | `proposition_13_21`, `proposition_13_21_formula`; the condition for uniqueness `proposition_13_21_example` | [`Section2MonotoneMaps.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2MonotoneMaps.lean) |
| 13.22 Theorem, the reduction theorem | (a) `theorem_13_22_a`, `theorem_13_22_a_link`; (b) `theorem_13_22_b`, `theorem_13_22_b_collapse`; an example for the proof `theorem_13_22_b_example` | [`Section2MonotoneMaps.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2MonotoneMaps.lean) |
| 13.23 Remark | `remark_13_23_1`, `remark_13_23_2_closure`, `remark_13_23_2`, `remark_13_23_2_finite`, `remark_13_23_3`, `remark_13_23_4`, `remark_13_23_4_finite` | [`Section2MonotoneMaps.lean`](CombinatorialAlgebraicTopology/Chapter13/Section2MonotoneMaps.lean) |
| 13.24 Definition, NE-equivalence, and the text after it | `definition_13_24`, `definition_13_24_least`, `definition_13_24_copies`, `definition_13_24_iff`, `definition_13_24_nonevasive`, `definition_13_24_simple`; the remark on pp. 239–240 `section_13_3_1_roof`, `section_13_3_1_roof_infinite`, `section_13_3_1_same_vertices` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter13/Section3.lean) |
| 13.24, text after it: the house with two rooms, pp. 238–239, Figure 13.5 | `houseSubdivision`, `section_13_3_1_house`, `section_13_3_1_house_subdivision`, `section_13_3_1_house_neReducesTo`, `section_13_3_1_house_neEquivalent` | [`Section3House.lean`](CombinatorialAlgebraicTopology/Chapter13/Section3House.lean) |
| 13.26 Theorem, noncomplemented lattices | `complements`, `upperSemicomplements`, `theorem_13_26`, `theorem_13_26_collapsible` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter13/Section3.lean) |
| 13.27 Remark, parts (1) and (2) | `remark_13_27_1`; `lowerSemicomplements`, `remark_13_27_2` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter13/Section3.lean) |
| 13.27 Remark, part (3), p. 240 | `remark_13_27_3` | [`Section3ChainStrategy.lean`](CombinatorialAlgebraicTopology/Chapter13/Section3ChainStrategy.lean) |
| 13.28 Definition, vertex-decomposable complexes, and the examples after it, p. 242 | `definition_13_28`, `definition_13_28_vertex`, `definition_13_28_simplex` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter13/Section4.lean) |
| 13.29 Definition, constructible complexes, p. 242 | `Constructible`, `definition_13_29`, `definition_13_29_pure`; the dimension `dimAddOne`, `dimAddOne_eq`, `dimAddOne_eq_of_isConstructible` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter13/Section4.lean) |
| 13.30 Proposition, p. 243 | `proposition_13_30_shellable`, `proposition_13_30_constructible`; nonevasive complexes `proposition_13_30_nonevasive`; strictness `proposition_13_30_strict_shellable`, `proposition_13_30_strict_constructible` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter13/Section4.lean) |
| 14.1, p. 246, with Conditions (S1) and (S2) and the reflection of an interval | `condition_S1`, `condition_S2`, `condition_S2_implies_S1`, `section_14_1_2_interval`, `example_14_1` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1.lean) |
| 14.2, pp. 246–247 (two parts) | `proposition_14_2_1`, `proposition_14_2_2` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1.lean) |
| 14.3, p. 247 (two parts), with the formula (14.1) | `proposition_14_3_1`, `proposition_14_3_1_S1`, `display_14_1`, `condition_S2_trisp`, `proposition_14_3_2`, `proposition_14_3_2_iff` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1.lean) |
| 14.4, pp. 247–248 | `proposition_14_4`, `proposition_14_4_fixed`, `proposition_14_4_iff`, `proposition_14_4_integers` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1.lean) |
| 14.5, p. 248 | `example_14_5_orbits`, `example_14_5`, `example_14_5_space` | [`Section1Examples.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1Examples.lean) |
| 14.6, p. 248 | `example_14_6`, `example_14_6_quotient` | [`Section1Examples.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1Examples.lean) |
| 14.7, p. 248 (action and quotient) | `example_14_7_action`, `example_14_7` | [`Section1Examples.lean`](CombinatorialAlgebraicTopology/Chapter14/Section1Examples.lean) |
| 14.8, p. 248 (actions, quotient, universal property) | `definition_14_8_action`, `definition_14_8`, `definition_14_8_universal` | [`Section2Quotient.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Quotient.lean) |
| Section 14.2.2, p. 249 (explicit description of `C/G`) | `section_14_2_2`, `section_14_2_2_objects`, `section_14_2_2_morphisms`, `section_14_2_2_reflexive_symmetric`, `section_14_2_2_least`, `section_14_2_2_category` | [`Section2Quotient.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Quotient.lean) |
| 14.9, p. 249 | `example_14_9`, `example_14_9_nerve`, `example_14_9_poset`, `example_14_9_poset_nerve` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Examples.lean) |
| 14.10, pp. 249–250 | `example_14_10`, `example_14_10_simplices`, `example_14_10_map` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Examples.lean) |
| Section 14.3.1, pp. 250–251 (the canonical map `λ`) | `section_14_3_1`, `section_14_3_1_vertices`, `section_14_3_1_unique` | [`Section2CanonicalMap.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2CanonicalMap.lean) |
| 14.11, p. 251 | `proposition_14_11`, `proposition_14_11_trisp` | [`Section2CanonicalMap.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2CanonicalMap.lean) |
| 14.12, p. 251, with Condition (R) | `condition_R`, `section_14_2_2_orbits`, `definition_14_12` | [`Section2CanonicalMap.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2CanonicalMap.lean) |
| 14.13, p. 252 | `proposition_14_13`, `proposition_14_13_orbits` | [`Section2CanonicalMap.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2CanonicalMap.lean) |
| 14.14, pp. 252–253, with Conditions (C1), (C2) and (C) | `condition_C1`, `condition_C2`, `theorem_14_14`, `theorem_14_14_trisp`, `condition_C`, `condition_C_homeomorph` | [`Section2CanonicalMap.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2CanonicalMap.lean) |
| 14.15, p. 254 | `example_14_15_group`, `example_14_15`, `example_14_15_objects`, `example_14_15_map` | [`Section2Examples.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Examples.lean) |
| 14.16, p. 254, with Condition (St) and the strong Condition (St) | `condition_St`, `proposition_14_16`, `strong_condition_St`, `strong_condition_St_implies` | [`Section2Conditions.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Conditions.lean) |
| 14.17, p. 254 | `example_14_17_stabilizer`, `example_14_17`, `example_14_17_strong`, `example_14_17_inclusion` | [`Section3FixedPoints.lean`](CombinatorialAlgebraicTopology/Chapter14/Section3FixedPoints.lean) |
| 14.18, pp. 254–255 (three parts) | `proposition_14_18_1`, `proposition_14_18_1_full`, `proposition_14_18_2`, `proposition_14_18_3` | [`Section2Conditions.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Conditions.lean) |
| 14.19, pp. 255–256, with the sentence before it | `section_14_3_4`, `section_14_3_4_constant`, `proposition_14_19`, `proposition_14_19_space` | [`Section3FixedPoints.lean`](CombinatorialAlgebraicTopology/Chapter14/Section3FixedPoints.lean) |
| 14.20, p. 256 | `proposition_14_20`, `proposition_14_20_poset`, `proposition_14_20_iff`, `proposition_14_20_integers` | [`Section2Quotient.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Quotient.lean) |
| 14.21, p. 256, with Condition (SR) | `condition_SR`, `proposition_14_21`, `proposition_14_21_iso` | [`Section2Conditions.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Conditions.lean) |
| 14.22, p. 257, with Condition (SRP) | `condition_SRP`, `condition_SRP_iff_SR`, `proposition_14_22_action`, `proposition_14_22_poset`, `proposition_14_22`, `proposition_14_22_conditions`, `proposition_14_22_acyclic` | [`Section2Conditions.lean`](CombinatorialAlgebraicTopology/Chapter14/Section2Conditions.lean) |
| 15.1 Definition, diagrams of spaces over a trisp, p. 259 | `definition_15_1`, `definition_15_1_exists` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.1, text after it, p. 259 | `definition_15_1_simplices`, `definition_15_1_functor` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.2 (1) Example, a map `X → X`, pp. 259–260 | `example_15_2_1`, `example_15_2_1_colimit` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.2 (2) Example, a map `X → Y`, pp. 259–260 | `example_15_2_2`, `example_15_2_2_colimit` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.2 (3) Example, a map and a point, pp. 259–260 | `example_15_2_3`, `example_15_2_3_colimit` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.2 (4) Example, a union of two spaces, p. 260 | `example_15_2_4`, `example_15_2_4_colimit` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.3 Definition, colimits, p. 260 | `definition_15_3`, `definition_15_3_desc` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.3, text after it, p. 260 | `definition_15_3_functor` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.4 Definition, arrow pictures, and composable sequences, pp. 260–261 | `definition_15_4` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.4, examples after it, p. 261 | `definition_15_4_category`, `definition_15_4_poset` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.5 Definition, the nerve of an arrow picture, p. 261 | `definition_15_5`, `definition_15_5_faces` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.5, categories and posets, pp. 261–262 | `definition_15_5_category`, `definition_15_5_poset` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.5, Figure 15.2, p. 261 | `figure_15_2`, `FigureOb`, `FigureHom`, `figurePicture`, `figureTriangleObj`, `figureTriangle` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.6 Definition, diagrams over an arrow picture, p. 261 | `definition_15_6` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.6, text after it, p. 262 | `definition_15_6_functor`, `definition_15_6_covers`, `definition_15_6_nerve` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.7 Example, group actions, p. 262 | `example_15_7` | [`Section1Diagrams.lean`](CombinatorialAlgebraicTopology/Chapter15/Section1Diagrams.lean) |
| 15.8 Definition, homotopy colimits, pp. 262–263 | `definition_15_8`, `definition_15_8_face`, `definition_15_8_face_zero`, `definition_15_8_desc` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (0) Example, a point diagram, p. 263 | `example_15_9_0` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (1) Example, a map `X → X`, p. 263 | `example_15_9_1` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (2) Example, the mapping cylinder, p. 263 | `example_15_9_2` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (3) Example, the mapping cone, p. 263 | `example_15_9_3` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (4) Example, a union of two spaces, p. 263 | `example_15_9_4` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (5) Example, the join, p. 263 | `example_15_9_5` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.9 (6) Example, the Borel construction, p. 263 | `example_15_9_6`, `example_15_9_6_universal`, `example_15_9_6_bijective`, `example_15_9_6_point` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.10 Definition, diagram maps, and (15.1), pp. 263–264 | `definition_15_10`, `display_15_1` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.10, text after it: the map of homotopy colimits, the base and the fiber projection, p. 264 | `definition_15_10_category`, `definition_15_10_hocolim`, `definition_15_10_baseProjection`, `definition_15_10_fiberProjection` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (0) Example, the projections for 15.9 (0), p. 264 | `example_15_11_0` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (1) Example, the projections for 15.9 (1), p. 264 | `example_15_11_1` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (2) Example, the projections for 15.9 (2), p. 264 | `example_15_11_2` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (3) Example, the projections for 15.9 (3), p. 265 | `example_15_11_3`, `example_15_11_span` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (4) Example, the projections for 15.9 (4), p. 265 | `example_15_11_4`, `example_15_11_span` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (5) Example, the projections for 15.9 (5), p. 265 | `example_15_11_5`, `example_15_11_span` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.11 (6) Example, the projections for 15.9 (6), p. 265 | `example_15_11_6` | [`Section2HomotopyColimits.lean`](CombinatorialAlgebraicTopology/Chapter15/Section2HomotopyColimits.lean) |
| 15.12 Theorem (homotopy lemma), p. 265 | `theorem_15_12` | [`Section3HomotopyLemma.lean`](CombinatorialAlgebraicTopology/Chapter15/Section3HomotopyLemma.lean) |
| 15.13 Remark, contractible spaces, p. 266 | `remark_15_13` | [`Section3HomotopyLemma.lean`](CombinatorialAlgebraicTopology/Chapter15/Section3HomotopyLemma.lean) |
| 15.14 Definition, the nerve of a covering | `definition_15_14` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.15 Definition, the nerve diagram | `coveringDiagram`, `coveringBaseHomeomorph`, `definition_15_15`, `definition_15_15_map` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.15, text after it: the colimit of the nerve diagram, p. 267 | `definition_15_15_colimit`, `definition_15_15_colimit_iff`, `definition_15_15_colimit_open`, `definition_15_15_colimit_closed`, `definition_15_15_colimit_example` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.16 Definition, partitions of unity | `IsPartitionOfUnityFor`, `IsPartitionOfUnitySubordinateTo`, `definition_15_16`, `definition_15_16_subordinate` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.16, text after it: the normalization, p. 267 | `definition_15_16_normalization` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.17 Definition, paracompact spaces | `IsParacompact`, `definition_15_17` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4.lean) |
| 15.18 Theorem (partitions of unity) | `theorem_15_18`, `theorem_15_18_locallyFinite` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4.lean) |
| 15.19 Theorem (projection lemma) | `theorem_15_19`, `theorem_15_19_space`, `theorem_15_19_normal` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.19, proof: points of the homotopy colimit and the Segal map, p. 268 | `theorem_15_19_points`, `theorem_15_19_segal` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.20 Remark, projection lemma for subcomplexes and for cofibrations | `remark_15_20`, `remark_15_20_cofibrations` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.21 Theorem (nerve lemma) | `theorem_15_21`; finite coverings of normal spaces `theorem_15_21_normal`; an example `theorem_15_21_example` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4.lean) |
| 15.22 Remark, covers by subcomplexes | `remark_15_22` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4.lean) |
| 15.23 Proposition | `proposition_15_23`; with the map `proposition_15_23_map` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4.lean) |
| 15.24 Theorem (generalized nerve lemma) | `theorem_15_24` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4.lean) |
| 15.25 Theorem (gluing lemma) | `theorem_15_25`, `theorem_15_25_example`, `theorem_15_25_coverings`, `theorem_15_25_subcomplexes` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.25, proof: maps of nerve diagrams, p. 272 | `theorem_15_25_nerve`, `theorem_15_25_hocolim`, `theorem_15_25_composition` | [`Section4NerveDiagram.lean`](CombinatorialAlgebraicTopology/Chapter15/Section4NerveDiagram.lean) |
| 15.26 Remark, subcomplexes and cofibrations | `remark_15_26`, `remark_15_26_cofibrations` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter15/Section5.lean) |
| 15.27 Remark, finitely many spaces | `remark_15_27` (open), `remark_15_27_subcomplexes`, `remark_15_27_cofibrations`; the formula `remark_15_27_formula` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter15/Section5.lean) |
| 15.28 Theorem (Quillen lemma) | `theorem_15_28` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter15/Section5.lean) |
| 16.1 Definition, with the convention for the other indices | `definition_16_1`, `definition_16_1_convention` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter16/Section1.lean) |
| 16.1, the standard skeleton filtration, p. 276 | `skeletonFiltration`, `skeletonFiltration_sub_of_le`, `skeletonFiltration_sub_of_lt`, `skeletonFiltration_isFinite`, `skeletonFiltration_page` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter16/Section1.lean) |
| 16.1, filtrations of cell complexes, p. 276 | `relative_cochains`, `cell_filtration`, `skeleta_filtration` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter16/Section1.lean) |
| 16.1, cochains relative to a subcomplex, for CW complexes, p. 276 | `relative_cochains_cw` | [`Section3CW.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3CW.lean) |
| 16.1, cell filtrations of CW complexes, p. 276 | `cell_filtration_cw`, `skeleta_filtration_cw` | [`Section3CW.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3CW.lean) |
| 16.2 Definition, with the Leray–Serre filtration | `definition_16_2`, `leraySerreFiltration`, `leraySerreFiltration_isFinite` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter16/Section1.lean) |
| 16.2, display (16.1), over a field | `display_16_1` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter16/Section2.lean) |
| 16.2, displays (16.2)–(16.5), with the convention for `n = -1`, `Z_∞`, `B_∞` and the chain of inclusions | `display_16_2`, `display_16_3`, `convention_neg_one`, `limit_cocycles`, `inclusions`, `display_16_4`, `display_16_5` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter16/Section2.lean) |
| 16.2, displays (16.6), (16.7), with the bidegree of `d_n` | `display_16_6`, `display_16_7`, `bidegree` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter16/Section2.lean) |
| 16.2, displays (16.8), (16.9), also for cell filtrations | `display_16_8`, `display_16_9`, `display_16_8_cells` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter16/Section2.lean) |
| 16.2, the case `t = 1`, pp. 279–280 | `two_step_filtration` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter16/Section2.lean) |
| 16.2, stabilization, (16.10) and the extension problems, p. 280 | `stabilization`, `display_16_10`, `extension_problem` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter16/Section2.lean) |
| 16.2 Definition, for CW complexes and cell maps, with the Leray–Serre filtration, p. 276 | `definition_16_2_cw`, `leraySerreFiltrationCW`, `leraySerreFiltrationCW_isFinite` | [`Section3CW.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3CW.lean) |
| 16.2, when the preimage of a subcomplex is a subcomplex | `preimage_subcomplex_iff`, `cellular_preimage_not_subcomplex` | [`Section3CW.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3CW.lean) |
| 16.2, displays (16.8), (16.9), for cell filtrations of CW complexes, p. 279 | `display_16_8_cw` | [`Section3CW.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3CW.lean) |
| 16.3 Definition | `definition_16_3` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3.lean) |
| 16.4 Theorem, for simplicial sets and for cochain complexes | `theorem_16_4_1`, `theorem_16_4_2`; for filtered cochain complexes `theorem_16_4_1_cochains`, `theorem_16_4_2_cochains` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3.lean) |
| 16.4 Theorem, for CW complexes and cellular maps, p. 283 | `theorem_16_4_1_cw`, `theorem_16_4_2_cw` | [`Section3CW.lean`](CombinatorialAlgebraicTopology/Chapter16/Section3CW.lean) |
| Section 16.4.1, data of a pivot filtration, pivot and weight, p. 284 | `pivot_function_of_data`, `pivot_unique` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, the filtration `Δ₋₁ ⊆ Δ₀ ⊆ ⋯ ⊆ Δₜ`, p. 284 | `pivot_filtration` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, (16.11), fact on relative cochains, p. 284 | `display_16_11`, `display_16_11_cohomology`; finite products as direct sums `nonempty_directSum_equiv` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, (16.12), p. 284 | `display_16_12` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, (16.13), p. 285 | `display_16_13` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, (16.14), p. 285 | `display_16_14` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, (16.15), Weisner's theorem, p. 285 | `display_16_15` | [`Section4Lattice.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Lattice.lean) |
| Section 16.4.1, (16.16), p. 285 | `display_16_16` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| Section 16.4.1, Whitney cohomology groups, p. 285 | `whitney_first_tableau`, `whitney_cohomology`, `whitney_cohomology_orderBot` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| 16.5 Proposition, with (16.17), p. 286 | `proposition_16_5`, `proposition_16_5_cell_filtration` | [`Section4Pivot.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Pivot.lean) |
| 16.5, proof, the Euler characteristic of a tableau, p. 286 (used in the proof of 16.5) | `rank_sums`, `euler_characteristic_tableau` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4.lean) |
| 16.6, fact on ranks, p. 286 | `rank_fact` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4.lean) |
| 16.6 Proposition, with (16.18) and (16.19) | `proposition_16_6_vanishing`, `proposition_16_6_homology`, `proposition_16_6_ranks`, `display_16_18`, `display_16_19`; the spectral sequences of cell filtrations `cell_filtration_converges` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4.lean) |
| 16.7 Theorem, with (16.22) and (16.23), pp. 287–288 | `theorem_16_7`; the first tableau of the proof `theorem_16_7_first_tableau`; the Betti numbers `interval_betti_numbers`, `interval_betti_homology`; the summand `y = 1̂` `display_16_23_summand_top` | [`Section4Lattice.lean`](CombinatorialAlgebraicTopology/Chapter16/Section4Lattice.lean) |
| 17.1 Definition, and the text on loops after it | `definition_17_1`, `definition_17_1_loops` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter17/Section1.lean) |
| 17.2 Definition, chromatic number, and the convention for loops | `definition_17_2`, `definition_17_2_finite`, `definition_17_2_loops` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter17/Section1.lean) |
| 17.3 Theorem, Euler's formula (17.1), p. 295 | `theorem_17_3`; drawings and regions `definition_17_3_drawing`, `definition_17_3_regions`; graphs with several components `theorem_17_3_components`; trees `theorem_17_3_tree`; examples `definition_17_3_examples` | [`Section1Planar.lean`](CombinatorialAlgebraicTopology/Chapter17/Section1Planar.lean) |
| 17.4 Lemma, a vertex of valency at most 5, pp. 295–296 | `lemma_17_4`; the inequality `lemma_17_4_edges`; the double counting `lemma_17_4_double_counting` | [`Section1Planar.lean`](CombinatorialAlgebraicTopology/Chapter17/Section1Planar.lean) |
| 17.5 Theorem, the five-colour theorem, pp. 296–297 | `theorem_17_5`; for simple graphs `theorem_17_5_simple` | [`Section1Planar.lean`](CombinatorialAlgebraicTopology/Chapter17/Section1Planar.lean) |
| 17.7 Conjecture of Hadwiger, p. 297, statement only | `conjecture_17_7`; the second form of the statement `conjecture_17_7_iff`; `χ(G) = 1` and `χ(G) = 2` `conjecture_17_7_one_two` | [`Section1Planar.lean`](CombinatorialAlgebraicTopology/Chapter17/Section1Planar.lean) |
| 17.8 Definition | `definition_17_8` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.9 Corollary | `corollary_17_9` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.10 Definition, Kneser graphs | `definition_17_10` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.11 Example | `example_17_11_matching`, `example_17_11_complete`, `example_17_11_petersen`, `petersenGraph` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.12 Definition, fractional chromatic number | `definition_17_12`, `definition_17_12_all` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.13 Definition, and the text after it | `coverChromaticNumber`, `definition_17_13_exact` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.14 Definition, fractional colourings, and the bound by `χ(G)` | `definition_17_14`, `definition_17_14_weight`, `weightChromaticNumber`, `definition_17_14_le` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.15 Proposition, and the rational minimum | `proposition_17_15`, `proposition_17_15_rational` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.16 Proposition, and the bijection of its proof | `proposition_17_16`, `proposition_17_16_bijection` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.17 Definition, the graphs `R_r` | `definition_17_17` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.18 Definition, circular chromatic number | `definition_17_18` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.19 Definition, the graphs `R_{n,k}`, and the four examples | `definition_17_19`, `definition_17_19_matching`, `definition_17_19_cycle`, `definition_17_19_complete`, `definition_17_19_complement` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.20 Proposition, and `χ(G) - 1 < χ_c(G) ≤ χ(G)` | `proposition_17_20`, `proposition_17_20_remark` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter17/Section2.lean) |
| 17.21 Theorem (Kneser–Lovász) | `theorem_17_21` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.22 Example, and the text before it | `neighbors_antitone`, `mem_neighborhood_complete`, `example_17_22_complete`, `example_17_22_antipodal`, `example_17_22_hexagon`, `example_17_22_path` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.23 Proposition | `proposition_17_23` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.24 Example | `loopEdge`, `example_17_24`, `example_17_24_image`, `example_17_24_not_free` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.25 Proposition | `proposition_17_25` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.26 Theorem (Lovász) | `theorem_17_26` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.27 Lemma | `lemma_17_27` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.28 Proposition, neighbourhood complexes of Kneser graphs, p. 304 | `proposition_17_28`, `proposition_17_28_two_mul`, `proposition_17_28_closure`, `mem_proposition_17_28_closure`, `proposition_17_28_collapsesTo` | [`Section3Kneser.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3Kneser.lean) |
| 17.29 Definition, Kneser cubical complexes, with the text before it, p. 305 | `definition_17_29`, `definition_17_29_iso`, `definition_17_29_le`, `definition_17_29_interval`, `definition_17_29_dim`, `definition_17_29_cells`, `definition_17_29_closure`, `mem_definition_17_29_closure`, `definition_17_29_collapsesTo`, `definition_17_29_homotopyEquiv` | [`Section3Kneser.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3Kneser.lean) |
| 17.29, the acyclic matching after it, p. 306 | `matching_17_29`, `matching_17_29_critical`, `matching_17_29_homotopyEquiv` | [`Section3Kneser.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3Kneser.lean) |
| 17.30 Definition, stable Kneser graphs | `definition_17_30_vertices`, `definition_17_30_edges`, `definition_17_30_induced` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.31 Theorem (Schrijver) | `theorem_17_31` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.32 Definition, chromatic number of a hypergraph | `definition_17_32` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.33 Definition, Kneser hypergraphs | `definition_17_33` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 17.34 Theorem (Alon–Frankl–Lovász) | `theorem_17_34` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter17/Section3.lean) |
| 18.1 Proposition | `proposition_18_1`, `proposition_18_1_iso`, for complexes of graph homomorphisms `proposition_18_1_hom`; the hypothesis on loops `proposition_18_1_loops` | [`Section1Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section1Structure.lean) |
| the pentagon, p. 310 | `proposition_18_1_pentagon`, `proposition_18_1_pentagon_not_hom` | [`Section1Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section1Structure.lean) |
| 18.2 Theorem, with the action | `theorem_18_2`; without the action `theorem_18_2_homotopyEquiv` | [`Section1Universality.lean`](CombinatorialAlgebraicTopology/Chapter18/Section1Universality.lean) |
| 18.2, Section 18.1.2, free actions and `Bip(G)` as a `ℤ₂`-space, p. 311 | `section_18_1_2_free`, `section_18_1_2_bip` | [`Section1Universality.lean`](CombinatorialAlgebraicTopology/Chapter18/Section1Universality.lean) |
| 18.3 Theorem | `theorem_18_3`, `theorem_18_3_hom`, `theorem_18_3_projection` | [`Section2Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section2Structure.lean) |
| Section 18.3, the space `Hom(T, G)` and `Bd Hom(T, G)` | `section_18_3_realization` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| Section 18.3.1, the map `φ^T`, p. 315 | `section_18_3_1`, `section_18_3_1_realization` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.4 Example | `example_18_4` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.5 Proposition, functor `Hom(T, −)` | `proposition_18_5`; in categories `proposition_18_5_functor` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.6 Proposition, action of `Aut(G)` | `proposition_18_6` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.7 Example (1), (2) | `completeIso`, `completeIso_apply`, `example_18_7_1`, `example_18_7_2` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| Section 18.3.3, the map `ψ_K`, pp. 316–317 | `section_18_3_3` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.8 Example | `example_18_8` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.9 Proposition | `proposition_18_9` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.10 Proposition, functor `Hom(−, K)` | `proposition_18_10`; in categories `proposition_18_10_functor` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.11 Proposition, action of `Aut(T)` | `proposition_18_11` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.12 Proposition, and the `ℤ₂`-spaces after it, p. 318 | `proposition_18_12`, `section_18_3_4`, `section_18_3_4_reflections`, `section_18_3_4_realization` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.13 Proposition, (18.2), and the remarks after it, p. 319 | `proposition_18_13`, `section_18_3_5_equivariant`, `section_18_3_5_z2_map` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.14 Example, and the remark on `Γ` after it | `example_18_14`, `section_18_3_5_group` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| (18.3), (18.4) | `display_18_3_18_4` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.15 Example | `example_18_15` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| 18.16 Remark | `remark_18_16`, `remark_18_16_automorphisms`, `remark_18_16_not_injective` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter18/Section3.lean) |
| (18.5) and the second formula of Section 18.4.1, p. 320 | `display_18_5`, `display_18_5_right`, `display_18_5_right_condition`, `display_18_5_right_K1` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4.lean) |
| (18.6) | `display_18_6` | [`Section4Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4Structure.lean) |
| 18.17 Proposition | `proposition_18_17`; the closure operator of the proof `proposition_18_17_closure` | [`Section4Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4Structure.lean) |
| 18.18 Definition, power graphs | `definition_18_18` | [`Section4Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4Structure.lean) |
| (18.7), (18.8) | `display_18_7`, `display_18_8` | [`Section4Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4Structure.lean) |
| 18.19 Proposition | `proposition_18_19`; the closure operator of the proof `proposition_18_19_closure` | [`Section4Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4Structure.lean) |
| the case `G = K₁°` of (18.8), p. 322 | `display_18_8_loop`, `display_18_8_loops_pow`, `display_18_8_clique` | [`Section4Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4Structure.lean) |
| Section 18.4.3, composition, pp. 322–323 | `section_18_4_3`, `section_18_4_3_spaces` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter18/Section4.lean) |
| 18.20 Definition, folds | `definition_18_20`, the folding homomorphism `definition_18_20_folding`, the alternative definition `definition_18_20_hom`, `definition_18_20_loops`; sequences of folds `definition_18_20_sequences` | [`Section5Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Structure.lean) |
| 18.21 Example | `example_18_21_tree`, `example_18_21_cycle`, `example_18_21_forest` | [`Section5Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Structure.lean) |
| 18.22 Theorem | `theorem_18_22_1`, `theorem_18_22_2`, the strong deformation retractions `theorem_18_22_retraction_1`, `theorem_18_22_retraction_2`; infinite graphs `theorem_18_22_infinite` | [`Section5Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Structure.lean) |
| 18.23 Corollary (1) | `corollary_18_23_1`, `corollary_18_23_1_general`, `corollary_18_23_1_sphere` | [`Section5Forests.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Forests.lean) |
| 18.23 Corollary (2) | `corollary_18_23_2` | [`Section5Forests.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Forests.lean) |
| 18.24 Proposition | `proposition_18_24`, `proposition_18_24_simple` | [`Section5Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Structure.lean) |
| 18.25 Remark | `remark_18_25`, `remark_18_25_operators` | [`Section5Structure.lean`](CombinatorialAlgebraicTopology/Chapter18/Section5Structure.lean) |
| 19.1 Theorem | `theorem_19_1` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.2 Remark | `remark_19_2` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.3 Definition, Stiefel–Whitney (`n`-)test graphs | `definition_19_3_n`, `definition_19_3` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.4 Corollary, display (19.1) | `corollary_19_4` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.5 Definition, homotopy test graphs, display (19.2), and the statement after it | `definition_19_5`, `definition_19_5_of_stiefelWhitney` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.6 Proposition | `proposition_19_6` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.7 Corollary | `corollary_19_7` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter19/Section1.lean) |
| 19.7 Corollary, even cycles | `corollary_19_7_evenCycle` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2.lean) |
| 19.8 Proposition, p. 329 | `proposition_19_8`, `proposition_19_8_homeomorph`, `proposition_19_8_card`, `proposition_19_8_not_selfDual` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.9 Definition and the statement after it, p. 331 | `definition_19_9`, `definition_19_9_mem`, `definition_19_9_complete` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.10 Theorem, pp. 331–332 | `theorem_19_10`, `theorem_19_10_count`, `theorem_19_10_one`, `theorem_19_10_self` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.11 Proposition, display (19.3) and boundary values, pp. 332–333 | `display_19_3`, `proposition_19_11_boundary` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.11 Proposition, generating functions and display (19.4), pp. 332–333 | `stirlingGenerating`, `sphereGenerating`, `map_stirlingSeries`, `map_homCompleteSeries`, `stirlingGenerating_eq`, `sphereGenerating_one_two`, `display_19_4` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.11 Proposition, displays (19.5) and (19.6), p. 333 | `display_19_5`, `display_19_6` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.11 Proposition, display (19.7) and the Euler characteristic, p. 333 | `display_19_7`, `proposition_19_11_eulerChar` | [`Section2Complete.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Complete.lean) |
| 19.12 Theorem | `theorem_19_12` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2.lean) |
| 19.13 Theorem (Babson–Kozlov), display (19.8) | `theorem_19_13` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2.lean) |
| 19.13, the height `h(Hom(C_{2r+1}, K_n)) = n - 3`; odd cycles are test graphs | `theorem_19_13_height`, `theorem_19_13_testGraph` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2.lean) |
| 19.14 Notation before the lemma, p. 335 | `coboundary_19_2`, `coboundary_19_2_eq`, `coboundary_19_2_cochains`, `cochain_A`, `cochain_B` | [`Section2Cochains.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Cochains.lean) |
| 19.14 Lemma, p. 336 | `lemma_19_14` | [`Section2Cochains.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2Cochains.lean) |
| 19.15 Theorem (Lovász conjecture for odd cycles) | `theorem_19_15` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter19/Section2.lean) |
| 19.16 Theorem | `theorem_19_16` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3.lean) |
| 19.17 Corollary | `corollary_19_17` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3.lean) |
| 19.18 Theorem | `theorem_19_18` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3.lean) |
| Section 19.3.4, the bound given by a homology test, pp. 340–341 | `homologyTestBound_eq_of_largest`, `homologyTestBound_le_chromaticNumber`, `exists_largest_degree` | [`Section3Bound.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Bound.lean) |
| Section 19.3.4, Example 1, p. 341 | `example_19_3_4_1`, `example_19_3_4_1_complexes`, `example_19_3_4_1_homology` | [`Section3Examples.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Examples.lean) |
| Section 19.3.4, Example 2, pp. 341–342 | `example_19_3_4_2`, `example_19_3_4_2_maximal_cells`, `example_19_3_4_2_bip`, `example_19_3_4_2_homology`, `example_19_3_4_2_complexes`, `example_19_3_4_2_connected` | [`Section3Examples.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Examples.lean) |
| Section 19.3.4, Example 3, pp. 342–345 | `example_19_3_4_3`, `example_19_3_4_3_chromaticNumber`, `example_19_3_4_3_star`, `example_19_3_4_3_bip_subgraph`, `example_19_3_4_3_bip`, `example_19_3_4_3_pentagon`, `example_19_3_4_3_path`, `example_19_3_4_3_connected` | [`Section3Examples.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Examples.lean) |
| 19.19 Proposition, p. 345 | `proposition_19_19`, `proposition_19_19_triangle`, `proposition_19_19_edge` | [`Section3Gluing.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Gluing.lean) |
| 19.19 Proposition, statements of the proof, pp. 345–346 | `proposition_19_19_hom_triangle`, `proposition_19_19_homology` | [`Section3Gluing.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Gluing.lean) |
| 19.19 Proposition, the construction for `t = 0`, p. 345 | `proposition_19_19_disjoint` | [`Section3Gluing.lean`](CombinatorialAlgebraicTopology/Chapter19/Section3Gluing.lean) |
| 20.1 Definition, the complex `Hom₊(T, G)`, with the text on its cells, pp. 349–350 | `definition_20_1`, `definition_20_1_pairs`, `definition_20_1_indexing`, `definition_20_1_hom` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| 20.2 Definition, the graph `G₊` | `definition_20_2` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| 20.3 Definition, `Hom₊(T, G)` as a link | `definition_20_3`, `definition_20_3_bijection` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| Section 20.1, functoriality, pp. 350–351 | `homPlus_covariant`, `homPlus_contravariant` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| 20.4 Definition, the strong complement | `definition_20_4` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| 20.5 Proposition, `Hom₊(T, G)` as an independence complex | `proposition_20_5` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| 20.6 Corollary, `Hom₊(T, K_n)` as a join | `corollary_20_6`, `indepComplex_disjoint_union` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| 20.7 Proposition, the dimension, with the example of cycles | `proposition_20_7`, `proposition_20_7_empty`, `dimension_indepComplex_cycle`, `proposition_20_7_example` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| Subsection 20.1.3, the support map, pp. 352–353 | `support_map`, `support_map_loop` | [`Section1.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1.lean) |
| (20.2), the filtration by the support, p. 354 | `display_20_2`, `display_20_2_chain`, `homPlus_cohomology` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter20/Section2.lean) |
| 20.8 Corollary, the homotopy type of `Hom₊(C_m, K_n)`, p. 353 | `corollary_20_8` | [`Section1Cycles.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1Cycles.lean) |
| 20.9 Proposition, the reduced cohomology of `Hom₊(C_m, K_n)` in low degrees, p. 353 | `proposition_20_9`; the group in the exceptional case `proposition_20_9_exception`; all degrees `proposition_20_9_all_degrees` | [`Section1Cycles.lean`](CombinatorialAlgebraicTopology/Chapter20/Section1Cycles.lean) |
| 20.10 Proposition with (20.3)–(20.5), the pages `E₀` and `E₁`, and the limit, p. 355 | `proposition_20_10`, `display_20_4`, `display_20_5`, `spectralSequence_convergence`, `spectralSequence_limit` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter20/Section2.lean) |
| (20.6), the first differential, p. 356 | `display_20_6`, `display_20_6_signs` | [`Section2.lean`](CombinatorialAlgebraicTopology/Chapter20/Section2.lean) |
| (20.10), Euler characteristics, p. 367 | `display_20_10` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter20/Section5.lean) |
| 20.11 Definition, arcs and `t`-arc pictures, with the text on first vertices and on `Â`, p. 356 | `IsArc`, `definition_20_11`, `definition_20_11_equiv`, `definition_20_11_equiv_apply`, `first_vertices`, `marked_hull` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter20/Section3.lean) |
| (20.7), the cochains `σ_V^S` and the generators of `E₁^{p,q}`, pp. 356–357 | `display_20_7`, `display_20_7_cocycle`, `display_20_7_representatives`, `display_20_7_basis`, `first_page_generators` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter20/Section3.lean) |
| (20.8), the first differential on the generators, p. 357 | `display_20_8`, `display_20_8_cochains`, `display_20_8_united` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter20/Section3.lean) |
| 20.12 Proposition with (20.9), the first reduction, p. 357 | `reducedComplex`, `proposition_20_12`, `display_20_9` | [`Section3.lean`](CombinatorialAlgebraicTopology/Chapter20/Section3.lean) |
| 20.13 Definition, the cubical complexes `Φ_{m,n,g}`, pp. 358–359 | `definition_20_13`, `definition_20_13_distances`, `definition_20_13_vertices`, `definition_20_13_facets`, `definition_20_13_zero` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4.lean) |
| 20.13 Definition, comparison of the two descriptions of `Φ_{m,n,g}`, p. 358 | `definition_20_13_cells` | [`Section4Cubes.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4Cubes.lean) |
| 20.14 Proposition, arc pictures and the chain complex of `Φ_{t,m,3}`, p. 359 | `proposition_20_14` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4.lean) |
| 20.15 Definition, torus fronts, with the text on grid paths and on representatives, p. 360 | `definition_20_15`, `gridPath`, `definition_20_15_orbits`, `definition_20_15_representative`, `torusFront_northbound` | [`Section4TorusFronts.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFronts.lean) |
| Subsection 20.4.2, sharp corners, elementary flips and flips, pp. 360–362 | `sharp_corners`, `elementary_flips`, `flip_of_front`, `members_of_flip` | [`Section4TorusFronts.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFronts.lean) |
| 20.16 Definition, the cubical complex `TF_{m,n,g}`, p. 361 | `definition_20_16`, `definition_20_16_eq`, `definition_20_16_vertices`, `definition_20_16_cubes`, `definition_20_16_one`, `horizontal_legs` | [`Section4TorusFronts.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFronts.lean) |
| 20.17 Proposition, `Φ_{m,n,g} ≅ TF_{m,n-m,g}`, pp. 361–362 | `proposition_20_17`, `proposition_20_17_explicit`, `proposition_20_17_one` | [`Section4TorusFronts.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFronts.lean) |
| Subsection 20.4.2, the case `g = 1` and the case `n = gm`, pp. 360 and 362 | `symmetry_one`, `equidistant_selections` | [`Section4TorusFronts.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFronts.lean) |
| Subsection 20.4.3, the example `TF_{3,3,1}` with Figure 20.6, pp. 362–363 | `example_3_3_1` | [`Section4TorusFronts.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFronts.lean) |
| Subsection 20.4.3, grinding: millstones, width, extreme corners and their flips, pp. 363–364 | `millstones`, `width_eq_dist`, `smallest_width`, `extreme_corners`, `extreme_corner_flip`, `extreme_corners_noninterfering`, `extreme_corners_adjacent`, `grinding_step` | [`Section4TorusFrontsThin.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFrontsThin.lean) |
| 20.18 Definition, thin and very thin fronts, with the text on legs, on very thin fronts and on flips, pp. 364–365 | `definition_20_18`, `definition_20_18_flips`, `thin_front_legs`, `very_thin_fronts` | [`Section4TorusFrontsThin.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFrontsThin.lean) |
| 20.19 Theorem, the collapse onto the thin flips, p. 365 | `theorem_20_19`, `theorem_20_19_homotopyEquiv`, `thin_subcomplex`, `FlipSpace` | [`Section4TorusFrontsThin.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFrontsThin.lean) |
| 20.20 Proposition, the garland, with the remark on the collapse onto a cycle, p. 366 | `proposition_20_20`, `proposition_20_20_maximal`, `proposition_20_20_circle`, `collapse_onto_cycle` | [`Section4TorusFrontsThin.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFrontsThin.lean) |
| Subsection 20.4.5, the cohomology of `Thin_{m,n,g}` and `Φ_{m,n,g}`, p. 366 | `cohomology_thin`, `cohomology_selections` | [`Section4TorusFrontsThin.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4TorusFrontsThin.lean) |
| 20.21 Proposition, the second tableau with coefficients in `ℤ₂`, p. 367 | `secondTableau`, `proposition_20_21`; the entry `E₂^{m-2,n-2}` `proposition_20_21_last`; the zero entries for all coefficients `second_tableau_zero` | [`Section4.lean`](CombinatorialAlgebraicTopology/Chapter20/Section4.lean) |
| 20.22 Theorem with (20.11), p. 367 | `theorem_20_22` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter20/Section5.lean) |
| 20.23 Theorem with (20.12), p. 368 | `theorem_20_23`, `theorem_20_23_homPlus`, `theorem_20_23_join` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter20/Section5.lean) |
| 20.24 Corollary with (20.13), p. 368 | `corollary_20_24` | [`Section5.lean`](CombinatorialAlgebraicTopology/Chapter20/Section5.lean) |
| (20.15), incidence numbers, p. 369 | `display_20_15`, `display_20_15_dim`, `incidence_ne_zero` | [`Section6Orientation.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Orientation.lean) |
| Section 20.6, the complex `C^*(Hom(T, G))` | `cochains_coboundary`, `cohomology_cochains` | [`Section6Orientation.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Orientation.lean) |
| Section 20.6, change of orientations | `orientation_permutation`, `orientation_swap` | [`Section6Orientation.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Orientation.lean) |
| (20.16), the complex `X^*(T, G)`, p. 369 | `display_20_16`, `homPlus_coboundary`, `fullCochains_eq_suppFiltration` | [`Section6Shift.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Shift.lean) |
| 20.25 Corollary with (20.14), the Euler characteristic of `Hom(C_m, K_n)`, p. 368 | `corollary_20_25`; for all `n ≥ 1` `corollary_20_25_all` | [`Section5Cycles.lean`](CombinatorialAlgebraicTopology/Chapter20/Section5Cycles.lean) |
| 20.26 Proposition, pp. 369–370 | `proposition_20_26`, `proposition_20_26_cohomology`, `evenCard_fin` | [`Section6Shift.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Shift.lean) |
| (20.17), (20.18), the change of the vertex representatives, p. 371 | `display_20_17`, `display_20_18` | [`Section6Signs.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Signs.lean) |
| (20.19), (20.20), the first differential with signs, p. 371 | `display_20_19`, `display_20_19_cochains`, `display_20_19_united`, `display_20_20` | [`Section6Signs.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Signs.lean) |
| Table 20.1, the second tableau with integer coefficients, p. 373 | `table_20_1`, `table_20_1_parity`; for all coefficients `table_20_1_coefficients`; for the simplices without full support `table_20_1_proper` | [`Section6Signs.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Signs.lean) |
| (20.22), the groups `A_{t,m,n}` and the notation `Γ(d)`, p. 374 | `group_in_degree`, `groupA`, `display_20_22` | [`Section6Summary.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Summary.lean) |
| (20.23), the groups `B_{m,n}`, p. 374 | `groupB`, `display_20_23` | [`Section6Summary.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Summary.lean) |
| 20.27 Theorem with (20.21), the cohomology of `Hom(C_m, K_n)`, p. 374 | `theorem_20_27`; cohomology that is not reduced `theorem_20_27_unreduced`; coefficients in a principal ideal domain `theorem_20_27_domain` | [`Section6Summary.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Summary.lean) |
| 20.27 (examples), `Hom(C_6, K_4)` and `Hom(C_8, K_6)`, p. 374 | `example_hom_C6_K4`, `example_hom_C8_K6`, with `nonempty_directSum_one_equiv`, `nonempty_directSum_two_equiv` | [`Section6Summary.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Summary.lean) |
| (20.24), the exact sequence in the proof of 20.27, p. 375 | `display_20_24`; the splitting for `m = 3k + 1` `display_20_24_splits`, `restriction_to_path`; the case `m = 3k` `surjective_restriction` | [`Section6Summary.lean`](CombinatorialAlgebraicTopology/Chapter20/Section6Summary.lean) |

## Differences from the book

**Chapters 2, 6 and 13, abstract simplicial complexes (encoding).** An abstract simplicial complex is given by
its nonempty faces (Mathlib's `PreAbstractSimplicialComplex`). The empty complex is `⊥`; the void complex does
not occur. This reading is confirmed by the maintainer.

**2.1–2.24, pp. 7–15 (encoding).** An abstract simplicial complex is a `PreAbstractSimplicialComplex α`: a set
of nonempty finite subsets of the type `α`, closed under nonempty subsets. The empty simplex is not listed;
the empty complex, whose only simplex is the empty one, is `⊥`. The void complex, which has no simplices at
all, has no counterpart. Hence the deletion of the empty simplex (2.12) and the part of 2.17 on the void
complex are not stated, and 2.3 states the void complex only for collections of sets.
`AbstractSimplicialComplex` is used where every element of `α` is a vertex.

**2.2, 2.7, pp. 7–9 (labels).** The vertices of the examples have the labels 0, 1, 2 instead of 1, 2, 3.

**2.4, p. 8 (convention).** The dimension takes values in `WithBot ℕ∞`; the value `⊥` stands for the dimension
−1 of the empty complex. The value −∞ of the void complex does not occur.

**2.6, 2.8, p. 9 (encoding).** A simplicial map is given by a map on the whole vertex type.
`definition_2_6_vertices` and `definition_2_8` compare it with maps on the vertices of the complex; they
assume that the target type is not empty.

**2.6, p. 9 (not stated).** The remarks on the unique maps from the void and from the empty complex are not
stated.

**2.11, p. 10 (reference).** The laws of a category are stated; the category of abstract simplicial complexes
is in `example_4_12`.

**(2.1), (2.2), pp. 10–11 (reading).** The unions and intersections of stars and links are intersected with
the complex. This matters only for the empty index set.

**2.14, p. 11 (more general).** The star is stated for every finite set τ, not only for simplices.

**2.15, pp. 11-12 (encoding).** The wedge is a complex on the disjoint union `α ⊕ β` of the vertex types, and
the common vertex `v` is `Sum.inl v₁`.

**2.15, p. 12 (reading).** In the condition for simplices of `Δ₁` the common vertex is replaced with `v₁`, in
that for simplices of `Δ₂` with `v₂`. This reading is confirmed by the maintainer.

**2.15, p. 12 (addition).** The wedge does not depend on the order of the two complexes, up to isomorphism,
and its polyhedron is the union of closed copies of the two polyhedra that have one point in common. The
latter is the content of display (2.8), stated with closed embeddings and not as a homeomorphism with a
quotient space.

**2.16, pp. 12–13 (encoding).** The join is a complex on the disjoint union `α ⊕ β` of the vertex types.

**2.16, p. 13 (reading).** In the n-coning the n cones are all cones over the original complex, attached one
after another, for n ≥ 1.

**2.18, pp. 12–13 (reading).** The property (1), called idempotency, is the reflexivity of the relation, x ≥
x. This reading is confirmed by the maintainer.

**2.22, pp. 13–14 (encoding).** The new vertex `v` of a stellar subdivision is given together with the
assumption that it is not a vertex of the complex. For a vertex `x` the convention `stellarSubdivision K {x} x
= K` is stated in addition.

**2.23, p. 14 (encoding).** The linear extension is a linear order on the faces with `σ ⊆ τ → σ ≤ τ`, and the
sequence is a list of all faces in decreasing order; `proposition_2_23_exists_list` gives this list for a
finite complex. The isomorphism with `Bd Δ` is the renaming of the vertices by an injective map.
`proposition_2_23` follows the convention of the book that a subdivision at a vertex introduces no new vertex;
`proposition_2_23_newVertices` has a new vertex for every face.

**2.26, p. 16 (encoding).** A geometric simplex is `Affine.Simplex.closedInterior` of affinely independent
points.

**2.27, pp. 16–17 (restricted).** The realization in the simplex spanned by the vertices is stated for a
finite vertex set, all elements of which are vertices. The constructive definition by gluing on p. 17 is not
stated separately.

**(2.4), p. 18 (reading).** The metric (2.4) defines a topology that is coarser than the topology of the
realization in general. The two topologies are proved equal when every vertex lies in finitely many simplices.
This reading is confirmed by the maintainer.

**2.29, p. 18 (addition).** The statement includes the formula (2.5).

**2.30, p. 20 (encoding).** The gluing is stated for a family of two spaces, as a quotient map with given
fibres.

**2.31, p. 20 (encoding).** In `QuotientJoin` the parameter is the last coordinate and runs in the opposite
direction: the class of (t, x, y) is `mk (x, y, 1 − t)`. The formula (2.8) was already in the package
(`definition_2_15_realization`).

**(2.9), p. 20 (restricted).** The homeomorphism between the realization of the join and the join of the
realizations is stated for finite complexes with at least one vertex each. For infinite complexes the two
topologies can be different.

**2.32, pp. 20–21 (reading).** For X = ∅ the join with a point in the quotient form is empty; the statement
(1) is for nonempty X. The statement (2) is proved by an explicit homeomorphism; the associativity of the
topological join is not stated.

**2.33, p. 22 (addition).** The formula of the map g is stated, and f is its inverse. The formula (2.11) of f
is not stated separately.

**2.34–2.43, pp. 23–28 (encoding).** The empty simplex and the empty polytope are not listed as cells.
Subdivisions, polyhedral, cubical and prodsimplicial complexes are stated as intrinsic structures on the
space, not by the inductive gluing procedure; each cell has a polytope in some ℝᵐ, and the homeomorphisms
preserve faces and dimensions. Cubes are injective affine images of [0,1]ⁿ, and products of simplices are
affine images of products.

**2.34, p. 23 (not stated).** The `d`-skeleton is not stated again.

**2.40, p. 26 (more general).** The set S is any set of points.

**2.41, p. 27 (encoding).** A generalized simplicial complex is given by its set of cells with the face
relation and the vertex sets of the cells, such that every nonempty set of vertices of a cell spans exactly
one face of the cell. Its space is glued from the simplices of the cells along the affine maps that respect
the vertices; `definition_2_41_space` describes it. The attaching maps of the book are homeomorphisms that
preserve the cell structure of the boundary; the comparison with this more general form of the gluing is not
formalized. This form of the definition is confirmed by the maintainer.

**2.41, p. 27 (more general).** The complex may have infinitely many cells and may have cells of every
dimension.

**2.43, p. 28 (not stated).** The closure under products, the embeddability in ℝᴺ and the links are not
stated.

**2.44, p. 28 (encoding).** The ordered set `[n + 1]` of the book is `⦋n⦌` or `Fin (n + 1)`, and gluing data
is a functor on `SemiSimplexCategoryᵒᵖ`; `definition_2_44_exists` obtains one from sets and maps as in the
book.

**2.45, p. 29 (encoding).** The glued space is TauCeti's fat realization of the gluing data with discrete sets
of simplices. The trisp is also described as a simplicial set, with the degenerate simplices added;
`definition_2_45_sSet` characterizes these simplicial sets, and `definition_2_45_realization` compares the
realizations.

**2.45, p. 29 (addition).** Every point lies in the interior of exactly one simplex
(`definition_2_45_open_simplices`).

**2.46, p. 29 (reading).** The injections into the ordered sets of the simplices start at `[0] = ∅` and end at
`[n + 1]`, since the elements of `S_n` have `n + 1` vertices. This reading is confirmed by the maintainer.

**2.47, p. 30 (addition).** The library shows that the passage from generalized simplicial complexes to
regular trisps and back gives an isomorphic complex, and that the spaces are homeomorphic for every linear
order of the vertices.

**2.47, p. 30 (restricted).** The order on the vertices of a generalized simplicial complex is a linear order.
This reading is confirmed by the maintainer.

**2.48, p. 32 (encoding).** The condition `n(σ) ≤ n` follows from the surjection `p(σ)`. `definition_2_48`
identifies trisp maps with the maps of the simplicial sets, which may send nondegenerate simplices to
degenerate ones.

**CW complexes (encoding).** In 2.52, 5.15, 5.17–5.20, 6.23–6.35 and 7.12 a CW complex is a Hausdorff space
with a structure `CWComplex (Set.univ : Set X)` of Mathlib; subcomplexes are
`Topology.RelCWComplex.Subcomplex`. Its characteristic maps are defined on the unit ball of the sup norm.

**Section 2.3, p. 31 (encoding).** The simplices of the link are defined by numberings of vertices.
`section_2_3_link` gives the bijection with the pairs `(f, τ)` of the page and the formula for the faces. The
star is the cone over the link; as the vertices of a simplex are ordered, the place of the apex has to be
chosen, and it is directly before the vertices that come after all vertices of `σ`. For a vertex `x` of `Δ(C)`
this is the place in (10.3).

**2.49, p. 33 (more general).** The space A is any subspace; that A is closed is not needed. The spaces X and
Y are in one universe. The description as a pushout is stated in addition.

**2.50–2.56, pp. 33–35 (encoding).** The balls are the balls of the maximum norm. The set `skeletonLT n` is
the skeleton of dimension n − 1.

**2.50, p. 34 (not stated).** The remark that X⁽ⁿ⁾/X⁽ⁿ⁻¹⁾ is a wedge of spheres is not stated; the library
contains `TopComb.exists_collapse_sphereWedge`.

**2.52, p. 34 (addition).** `proposition_2_52_relative` is the statement for complexes relative to a closed
subspace.

**2.54, p. 34 (encoding).** The index set of the cells is in the universe of the space.

**2.54, p. 35 (partly stated).** That a CW complex is normal, and that connected and path-connected CW
complexes agree, is stated. Local contractibility is not stated.

**2.55, p. 35 (not stated).** The remark that all spaces glued from cells considered earlier are regular CW
complexes is not stated.

**2.56, p. 35 (encoding).** (1)(a) is for n ≥ 1; the cells in (1)(b) are the open hemispheres; the torus in
(2) is the product of two circles in ℝ² × ℝ²; the cells of ℝPⁿ in (3) are described by their preimages in the
sphere; in (4) the coordinates are in reverse order, and the characteristic map is not described on the rays.

**3.1, 3.4, pp. 37–39 (encoding).** The sets of the families are finite subsets of a finite type S; the family
of the subsets with n + 1 elements is a finite set of finite sets, and the sum is the symmetric difference.

**3.3, p. 39 (encoding).** The vertex set V of the complex is finite and linearly ordered; the order is used
only for the comparison with the homology of the associated trisp. The empty set is not a simplex, so that the
boundary of a vertex is the empty family.

**3.5–3.8, p. 40 (more general).** The statements are for commutative rings with 2 = 0; the field with two
elements is one of them.

**3.9, p. 41 (reading).** The orientations are the classes of the orderings of the vertices of a simplex under
even permutations. A vertex has only one ordering and hence one orientation, not two. This reading is
confirmed by the maintainer.

**(3.4)–(3.6), pp. 41–42 (reading).** The parity ε of a permutation, an element of ℤ₂, is used as the sign
(−1)^ε. The faces are numbered from 0.

**3.11, pp. 41–42 (not stated).** The presentation of the chain group by all orientations of all simplices
modulo the relations is not stated.

**3.14, p. 43 (reading).** The sentence on vanishing homology is stated for the degrees in which the trisp has
no simplices.

**3.15, p. 43, and the text after 3.26, p. 51 (reading).** The page gives `H_i = 0` for `i ≠ n - 1` for the
boundary of the `n`-simplex, and `H_i(Sⁿ) = 0` for `i ≠ n`. This is stated for reduced homology. The
statements for unreduced homology, with `H₀ = ℤ` in addition, are given for spheres of positive dimension.
This reading is confirmed by the maintainer.

**3.15(2), p. 43 (reading).** The torus is the product of two circles, and the hypothesis is a homeomorphism
of the space of the trisp with it. No particular triangulation is constructed. This reading is confirmed by
the maintainer.

**3.15, p. 43 (more general).** `H₀` is the free module on the set of components, for every commutative ring
of coefficients and also for infinitely many components.

**3.16, pp. 43–44 (partly stated).** Part (1) is stated with the help of Theorem 3.26. Part (2) is a comment
without a statement.

**3.17, p. 44 (reading).** The exponents are different from 0. The uniqueness is stated as a bijection between
the two index sets that preserves the primes and the exponents.

**3.18, 3.19, p. 45 (encoding).** The Betti number is `Module.finrank`. The alternating sums over all degrees
are finite sums written as `finsum`, for trisps with finitely many simplices. Infinite Betti numbers and the
extension of the Euler characteristic to infinite trisps are not stated.

**3.20, p. 46 (reading).** The comparison H₀ ≅ H̃₀ ⊕ R holds for trisps with at least one vertex. For the
empty complex H₀ and H̃₀ vanish, and the reduced homology in degree −1 is R. The void complex has no
counterpart. The coefficients are in any commutative ring.

**3.21, p. 47 (not stated).** The remark that all fields of characteristic 0 give the same Betti numbers is
not stated.

**3.21, 3.23, pp. 47, 49 (more general).** The tables for the real projective plane are stated for every trisp
whose space is homeomorphic to `RealProjectiveSpace 2`.

**3.22, pp. 47–48 (more general).** The page writes a cochain as a formal sum of dual simplices `σ*`, which
describes all cochains if there are finitely many `n`-simplices. Here a cochain is a function on the
`n`-simplices, with values in a module, so no finiteness is needed.

**3.24, p. 49 (addition).** The remark is stated with an explicit description of the reduced cohomology and
its comparison with the unreduced one, with coefficients in a module over a commutative ring.

**3.25, p. 50 (misprint).** The sign of the i-th term in the singular boundary is (−1)^i. The printed formula
has the exponent n. This classification is confirmed by the maintainer.

**3.26, p. 50 (more general).** The page quotes the theorem without proof; here it is proved. The coefficients
are an object of an abelian category with exact coproducts and exact sequential colimits; the isomorphism is
natural for trisp maps. The theorem also holds for all simplicial sets with the normalized chain complex.

**3.26, p. 50 (encoding).** The chain complex of a trisp is the normalized chain complex of its simplicial
set. `theorem_3_26_ring` states the result for the complex of the free modules on the simplices with the
alternating sums of the faces. For the statements over a ring the ring lies in the universe of the simplices.

**3.27–3.32, pp. 51–53 (encoding).** Chain complexes are indexed by ℤ and consist of modules over a
commutative ring. The identity (3.17) is stated in degree n + 1. Cochain complexes are treated in
`section_3_5_cochain_complex`; the statements on cochain maps are not repeated.

**Section 3.5, p. 54 (encoding).** The degrees of the augmented simplicial chain complex are shifted by one. For its
module in degree −1 see 3.35 below.

**3.33, p. 54 (encoding).** The vertex types are linearly ordered, the orders are used only for the choice of
a basis of the chain groups, and every element of the vertex type is a vertex.

**3.34, p. 55 (encoding).** The statement for simplicial maps is for complexes with linearly ordered vertex
sets. The order is used only to orient the simplices; the maps need not preserve it. `remark_3_34_trisp` is
the same statement for trisp maps.

**3.35, p. 56 (encoding).** The augmented complex is indexed from `0`, so that degree `n + 1` contains the
`n`-chains and degree `0` is the coefficient object.

**3.35, p. 54 and p. 56 (misprint).** The display of the augmented complex on p. 54 has `ℤ` as its last term;
with coefficients in `R` the last term here is `R`. The page writes `f^*` and `H̃^*` for the map on reduced
homology; it goes in the direction of `f` and is stated in this way. This classification is confirmed by the
maintainer.

**3.37, p. 56 (reading).** The degree is defined for n ≥ 1, since H₀(𝕊⁰) is not isomorphic to ℤ. The unit
circle that is the domain of the curve and the circle X centred at the origin are the same space, with the
same generator of the first homology group. This reading is confirmed by the maintainer.

**(3.19), p. 57 (reading).** The formula [τ : σ] = deg(p_τ ∘ f_∂σ) is stated in relative homology for every
map p from the skeleton that sends the complement of the open cell τ to a point; the class of p composed with
the characteristic map of τ takes the place of the generator. In addition the incidence number is described as
a local degree, where the generator property is proved. For 1-cells the incidence number is the difference of
the contributions of the two end points.

**3.38, pp. 57–58 (not stated).** The cellular cochain complex is not stated.

**3.39, 3.41, p. 58 (addition).** The naturality is stated for cellular maps. The consequence for complexes
without cells in the two adjacent dimensions is `section_3_6_free`; the homology groups of spheres and of the
complex projective spaces are not derived from it.

**3.41, p. 58 (addition).** The statement contains the functoriality and the value on the class of a cycle.
The proof does not use Chapter 5.

**4.1, pp. 59–60 (encoding).** The morphisms are given as sets M(a, b) for all pairs of objects, as in
Mathlib. Composites are written in the order of the arrows. Subcategories are stated only in the full case.

**4.8, p. 61 (encoding).** A directed graph is a quiver: loops and several edges between two vertices are
allowed.

**4.9, p. 62 (reading).** The category of a partially ordered set P has a morphism x → y for x ≥ y; it is the
category of the dual order in Mathlib. The composite printed as (x → y) ∘ (y → z) is the composite of the two
arrows. This reading is confirmed by the maintainer.

**4.11, 4.23, 9.16–9.27, pp. 62, 66, 138–144 (encoding).** A graph is a symmetric relation on its vertices
(`LoopGraph`), so loops are allowed and there are no multiple edges. A directed graph is a relation.

**4.12, 4.25, 4.26, pp. 62, 67 (encoding).** An abstract simplicial complex is the set of its nonempty
simplices, and all elements of the vertex type are vertices.

**4.13, 4.14, pp. 62–63 (encoding).** Trisps are the simplicial sets in which faces of nondegenerate simplices
are nondegenerate, regular trisps the nonsingular simplicial sets. `example_4_13` identifies the morphisms
between trisps given by gluing data with the trisp maps of the book.

**4.15, p. 63 (encoding).** Chain complexes are graded by the natural numbers.

**4.16, pp. 63–64 (reading).** The initial object of **ASC** is the complex without vertices. The book names
the void complex, which has no counterpart, because a complex is given by its nonempty faces. The maximal and
minimal elements of a partially ordered set in the examples are the largest and the least element.

**4.16, pp. 63–64 (addition).** For sets, groups and partially ordered sets the examples describe all initial
and terminal objects.

**4.17, 4.27, pp. 64, 67 (addition).** The isomorphisms of 4.27 commute with the structure morphisms.

**4.22, p. 66 (addition).** With the direction of the arrows in 4.9 the product of two elements is their least
upper bound and the coproduct their greatest lower bound; this is part of the statement. This reading is
confirmed by the maintainer.

**4.29, p. 68 (partly stated).** The examples of functors that are named in the text are stated. The group
algebra functor is not compared with a right adjoint.

**4.31 (2), p. 70 (encoding).** The contravariant functor is a functor from the opposite category of CG to CG.

**4.32, p. 70 (encoding).** The simplicial chain groups are written with a linear order of the vertices of
each complex; the functor is stated for every choice of orders, and different choices give isomorphic
functors. The complexes and the ring are in the same universe.

**4.33, 4.34, pp. 71, 74 (encoding).** Sinks and sources are cocones and cones. In print the colimit and the
limit of F are written colim X and lim X.

**Subsection 4.4.2, pp. 72–73 (not stated).** The spaces ℝ^∞ and S^∞ and the group S_∞ as colimits,
(4.1)–(4.4), are not stated.

**Subsection 4.4.3, pp. 73–74 (partly stated).** Quotients as colimits are stated for sets and for topological
spaces.

**4.36, p. 75 (partly stated).** The special cases (x ↓ C), (x ↑ C) and the category of arrows are stated; the
variant with a contravariant functor is not.

**5.1, pp. 77–78 (encoding).** A subcomplex is a family of submodules `A n` that is compatible with the
differentials. The complexes are indexed by the integers and consist of modules over a commutative ring.

**5.4, p. 80 (encoding).** An exact sequence of modules is a complex that is exact in every degree. Exactness
of a sequence of chain complexes at a term is stated for a short complex, that is for two consecutive maps
with composite zero, and compared with exactness in every degree. The remark on sequences with only two terms
different from zero is not stated.

**5.5, p. 80 (encoding).** The zero modules at the ends of a short exact sequence are not written; exactness
there is the injectivity of the first map and the surjectivity of the second one.

**5.8, p. 82 (encoding).** The realization of a simplicial pair is given by the closed embedding of the
polyhedra.

**5.9, p. 83 (encoding).** The singular chain complex of A is identified with its image in the singular chain
complex of X.

**5.10, p. 83 (more general).** The coefficients are an object of an abelian category with coproducts. The
exactness at the end, in degree 0, is part of the statement.

**5.11, p. 83 (reading).** The end of the reduced sequence, H̃₀(X) → H₀(X, A) → 0, needs a nonempty A. For the
empty A the reduced homology in degree −1 would continue the sequence; it is not part of the statement. The
other terms are exact for every A. This reading is confirmed by the maintainer.

**5.12, p. 83 (misprint).** The sequence (5.8) is stated for the ordinary, not reduced, cohomology, and the
connecting homomorphism goes from Hⁿ⁻¹(A) to Hⁿ(X, A). In print the groups of X and A in (5.8) have the sign
of reduced cohomology. The cochains take values in an object M; on the singular simplices they are functions
with values in M. This classification is confirmed by the maintainer.

**5.14, p. 83 (encoding).** The map of the long exact sequences is stated by the three commuting squares.

**Section 5.2, p. 84 (partly stated).** The description of the cellular boundary operators by pairs of skeleta
is stated; the basis of the relative homology groups by the cells is part of `display_3_19`.

**5.15–5.20, pp. 85–86 (encoding, more general).** Homology and cohomology are singular, with coefficients in
an object `R` of an abelian category with coproducts (projective `R` for cohomology); the book uses cellular
chains. A long exact sequence is given by its maps and exactness at each term; the end in degree 0 is stated
separately.

**5.15, p. 85 (encoding).** `Q` is the mapping cone of the inclusion of `A`; for empty `A` it is `X` with one
more point. The isomorphism is stated with its value on classes from `X`. The cell structure of `Q` described
on p. 84 is not formalized.

**5.16, p. 85 (misprint, more general).** The indices in the display (5.9), `H̃ₙ(susp X) = H̃ₙ₊₁(X)`, are
interchanged in print. The statement here is `H̃ₙ₊₁(susp X) ≅ H̃ₙ(X)`, which is what the proof in the book
gives. The classification as a misprint is confirmed by the maintainer. The suspension `susp X` is the join of
`X` with two points, `X` is an arbitrary space, and the statement is the existence of an isomorphism.

**5.18, p. 86 (addition).** The epimorphism onto `H̃₀(A ∪ B)` at the end of the sequence is stated for
nonempty `A ∩ B`.

**5.20, p. 86 (more general).** `φ` is continuous and need not be cellular. The statement gives the three
commuting squares of the sequence (5.10).

**6.1, p. 89 (encoding).** Homotopies in the library have the time as first coordinate; the statement of 6.1
has the order of the book, X × [0, 1].

**6.2 (2), pp. 89–90 (reading).** The torus is S¹ × S¹ with S¹ the unit circle of ℂ. The coordinate printed 0
is the base point 1 of S¹.

**6.4, 6.6, p. 90 (more general).** The theorems are stated for all topological spaces, all continuous maps
and singular homology with coefficients in any ring. A second form is for cellular maps of CW complexes and
cellular homology.

**Section 6.2, p. 91, the category HTop (encoding).** The category is the quotient of Top by the congruence of
homotopy.

**6.7 (2), p. 91 (addition).** Both maps of the homotopy equivalence are given by formulas.

**6.7 (3), p. 91 (more general).** The interval may be attached to two arbitrary points of S², also to one
point twice. The library theorem holds for every path connected space in place of S².

**6.7 (4), p. 91 (encoding).** The generating circle is S¹ × {1} in S¹ × S¹.

**6.8, 6.10, pp. 91–92 (encoding).** The relation ∼ is the equivalence relation that is generated by the
printed identifications. In 6.10 the space X is nonempty, because the cone in the library has an apex also for
empty X.

**6.9, 6.11, p. 92 (more general).** The pieces are described as closed subspaces that meet in one point. The
same description is given for constant maps on every nonempty space.

**6.12, p. 93 (reading).** A deformation retraction is a retraction f of X onto A for which the composite with
the inclusion of A is homotopic to the identity of X. In print the condition that f is a retraction is not
repeated. This reading is confirmed by the maintainer.

**Sections 6.3, 6.4, pp. 92–94 (not stated).** The facts on CW structures on products, quotients, mapping
cylinders and mapping cones, and the comb space, are not stated.

**6.13, 6.14, 6.17, 6.18, pp. 94-95 (restricted).** The statements are for abstract simplicial complexes; the
book has generalized simplicial complexes in 6.13, 6.14 and 6.17. The library has the collapse of cells in any
poset (`TopComb.CellCollapsesTo`) and, for complexes whose cells are products of simplices, the resulting
collapse of order complexes (`TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_pi`,
`TopComb.Nerve.collapsesTo_fullSub_of_isFreeCellPair_of_orderIso`). This restriction is confirmed by the
maintainer.

**6.13, p. 94 (reading).** The simplex `τ` is nonempty. The condition on `σ` is used in the form that every
simplex that contains `τ` is a face of `σ`. For finite complexes this is the condition of the book
(`definition_6_13`); for infinite complexes it also covers simplices that lie in no maximal simplex. Sequences
of collapses are finite. This reading is confirmed by the maintainer.

**6.13, p. 94 (addition).** A sequence of collapses can be replaced with a sequence of elementary collapses
(`definition_6_13_sequence`).

**6.17, 6.18, p. 95 (reading).** The complexes are finite, since a formal deformation is a finite sequence.
This reading is confirmed by the maintainer.

**6.17, p. 95 (encoding).** The steps of a formal deformation are complexes on one vertex set. Complexes on
different vertex sets are compared after injective relabellings of their vertices by natural numbers
(`definition_6_17_copies`); on an infinite vertex set no relabelling is needed (`definition_6_17`).

**6.19, p. 96 (encoding).** The elements of π_n(X, x₀) are given by maps of the cube that send the boundary to
x₀. The bijection with the homotopy classes of maps of Sⁿ relative to the north pole is part of the statement,
for n ≥ 1 and separately for n = 0. The product is given by cutting the cube along any coordinate; in print it
is given by the collapse of an equator of the sphere. The order of the two factors is the one of Mathlib.

**Section 6.6, p. 96 (restricted).** The statement H₁(X) = π₁(X) made abelian is for spaces in the lowest
universe. The long exact sequence of a fibration is not stated.

**6.20 (3), p. 97 (partly stated).** π_n(Sⁿ) = ℤ for n ≥ 2, π_m(Sⁿ) = 0 for m < n and π₃(S²) = ℤ are stated.
For π₄(S²) it is stated that the group is generated by one element whose square is the identity; that this
element is not the identity is not stated. The values of π₆(S²) and π₁₀(S⁴) are not stated.

**6.21, p. 97 (encoding).** The induced maps are between the groups at x and at f(x).

**6.22 (2), pp. 97–98 (more general).** The cover need not be finite, and path-connectedness is required only
for intersections of at most three members.

**6.23, p. 98 (more general).** The family of subcomplexes may be infinite, and only the intersections of at
most three of them are assumed to be path-connected.

**6.25, 6.29, 6.30, pp. 98–99 (reading).** `A` and `B` are subcomplexes of a CW complex with union `X`. In
6.25 the path-connected set `A ∩ B` is nonempty. This reading is confirmed by the maintainer.

**6.25 (1), 6.29, 6.30, 6.35 (restricted).** The spaces lie in the lowest universe `Type`.

**6.26, pp. 98–99 (other proof).** The group is stated for the projective plane as the quotient of S² by the
antipodal map. The computation in the library uses the covering by the sphere.

**6.27, p. 99 (reading).** In the definition of k-connected for k ≥ 1 the space is path-connected; with this
1-connected is the same as simply connected, as the text says.

**6.28, p. 99 (more general, restricted).** The theorem holds for all spaces, not only for CW complexes. It is
stated for spaces in the lowest universe. "= π_k(X)" is an isomorphism of groups.

**6.31, p. 100 (more general).** The map φ need not be cellular, and it is enough that it induces isomorphisms
at one base point. Connected is read as path-connected. This reading is confirmed by the maintainer.

**6.32, p. 100 (reading).** The complex is path-connected and nonempty: in print the triviality of all
homotopy groups includes π₀.

**6.33, 6.34, p. 100 (restricted).** The complexes are in the lowest universe. In 6.33 the homology is
reduced, as in print.

**6.35, p. 100 (reading).** The dimension is at most `k`. For `k = 0` a wedge of 0-spheres is a nonempty
discrete space, and the wedge over the empty set is a point. This reading is confirmed by the maintainer.

**7.1, 7.2, p. 101 (encoding).** The test spaces of a cofibration `A ⟶ X` range over the universe of its
mapping cylinder. Homotopies have the time as first coordinate.

**7.1–7.16, pp. 101–110 (encoding).** Homotopies in the library have the time as first coordinate. The
definitions 7.4 and 7.13 are also stated with the order of the book, X × I.

**7.3, p. 103 (reading).** M(i) is the mapping cylinder with its quotient topology. The map j reverses the
interval, because M(i) is glued to X at the time 1 and a homotopy starts at the time 0. The statement holds
for all subspaces A. For closed A the statement with the subspace X × {0} ∪ A × I of the cylinder is given in
addition.

**7.4, p. 103 (encoding).** An NDR-pair is a structure that consists of the maps u and h.

**7.5 (1), (2), p. 104 (addition).** It is also stated that the inclusions are not cofibrations, which the
book leaves as an exercise. In (2) the numbers n are positive.

**7.6, p. 104 (more general, reading).** The interval may be replaced by any space. The homotopy printed as
h(x, p) is the map (x, t, p) ↦ (h(x, p), t), with values in X × I.

**7.8, p. 105 (encoding).** The quotient X/A is given by a quotient map whose only identification is that of
the points of A. A contractible space is nonempty.

**7.9, p. 106 (reading).** `A` is nonempty. The quotient `X/A` is given by a quotient map whose only
nontrivial fibre is `A`. This reading is confirmed by the maintainer.

**7.10, 7.11, p. 106 (encoding).** A CW pair is a CW complex on the whole space X with a subcomplex. In 7.11
the glued spaces are pushouts, and the spaces are in one universe. The homotopy equivalence is the identity on
Y.

**7.12, p. 107 (reading).** The attaching map of a cell of dimension `n` of the new complex `Y` lies in the
`(n - 1)`-skeleton of `Y`, which has already been changed. It is compared with the old attaching map through
the map `ϕ` built so far. `corollary_7_12` takes `X`, `Y`, the bijection of the cells, the homotopies and a
map `ϕ` that is given on every cell by the formula (7.2), and shows that `ϕ` is a homotopy equivalence, in any
dimension. `corollary_7_12_stage` gives the existence of the equivalence for one stage of the construction,
for any homotopy equivalence of the spaces to which the cells are attached. The existence of a map `ϕ` through
all stages at once is not a separate statement. This reading is confirmed by the maintainer.

**7.13, 7.14, p. 107 (encoding).** The common subspace A of X and Y is given by a subspace of X, a subspace of
Y and a homeomorphism between them, which takes the place of id_A.

**7.16, p. 110 (encoding).** `X` is embedded in the mapping cylinder at its free end, and the deformation is
constant on `X`.

**8.1, p. 111 (more general).** The spaces need not have CW structures, and the projection need not be
cellular. The theorem identifies the condition of the book with the existence of local trivializations in the
sense of Mathlib, which is the form used for 8.7–8.20.

**8.2 (1), p. 112 (encoding).** S⁰ is the unit sphere of ℝ¹.

**8.2 (2), p. 112 (encoding).** The Möbius band is the quotient of the square of Example 6.7 (2), and the
projection is [t, x] ↦ exp(2πit). The middle circle is given by an embedding m of S¹ with p ∘ m = id.

**8.3 (1), p. 112 (addition).** It is also proved that the twisted bundle is not isomorphic to the trivial
bundle: there is no homeomorphism of the total spaces over any map of the circle.

**8.3 (2), p. 113 (reading).** The manifold M ⊆ ℝᵗ is given by a smooth embedding f : M → ℝᵗ of a smooth
manifold without boundary. The tangent space at x is the image of the differential of f. The bundle is
identified with the intrinsic tangent bundle.

**8.4, p. 113 (more general).** The map φ is a continuous map between arbitrary spaces.

**8.5, p. 113 (encoding).** A bundle map is a structure for a pair of maps; the projections of the two bundles
are arbitrary maps.

**8.6, p. 113 (addition).** It is also stated that the bundle isomorphisms are the invertible bundle maps.

**8.7, p. 114 (restricted).** For bundles with an arbitrary fibre, the fibre of the first bundle is a locally
compact, locally connected Hausdorff space. This includes all locally finite CW complexes. The page has no
condition on the fibre beyond the convention on p. 111 that the spaces allow CW structures. For principal
bundles (`proposition_8_7_principal`) the topological group and all spaces are arbitrary. This restriction is
confirmed by the maintainer.

**8.8, p. 114 (restricted).** The space `B̃` is a paracompact Hausdorff space, for instance a CW complex; the
convention on p. 111 asks for CW structures. The fibre and the space `B` are arbitrary. For principal bundles
of discrete groups there is no condition on the spaces (`theorem_8_8_discrete`). This restriction is confirmed
by the maintainer.

**8.9, p. 114 (restricted).** The base space is a paracompact Hausdorff space, for instance a CW complex. For
principal bundles of discrete groups there is no condition on the base (`theorem_8_9_discrete`). This
restriction is confirmed by the maintainer.

**8.10, p. 114 (encoding).** The library's notion `HasEquivariantCharts` is used, and `definition_8_10` proves
that it is equivalent to continuity of `p` with the conditions (1) and (2) of the page. For a discrete group
it is also equivalent to Mathlib's `IsQuotientCoveringMap`.

**8.11, p. 114 (reading).** "`Γ`-invariant" is read as "`Γ`-equivariant", here and in 8.15–8.17. The condition
that the map restricts to homeomorphisms between the fibres is a consequence, and it is proved. This reading
is confirmed by the maintainer.

**8.12, p. 115 (reading).** A `Γ`-space is a space with a free action. For a finite group and a Hausdorff
space, the orbit map is then a principal bundle. For an infinite discrete group this needs a condition on the
action. It holds for cellular actions on CW complexes, where "cellular" means that each group element maps
each skeleton to itself.

**8.13, p. 116 (restricted).** The page names the space `𝐄Γ` for each topological group. Here the group is
discrete. This restriction is confirmed by the maintainer.

**8.14, p. 116 (reading).** The topology of the infinite join is the colimit topology of display (8.1), not
the coarse topology which is defined by the coordinate functions. The finite joins have the topology of the
geometric realization of the join of the discrete sets `Γ`.

**8.15, p. 117 (restricted).** The page has two contractible `Γ`-spaces and gives no proof. Here the spaces
are CW complexes with free cellular actions, or more generally spaces whose orbit maps are numerable principal
bundles. Some condition of this kind is needed: the additive group of the rational numbers acts freely on the
real line by translations, and there is no equivariant map from the line to `𝐄Γ` (`theorem_8_15_condition`).
The statement on `E₁/Γ` and `E₂/Γ` holds for every `Γ`-homotopy equivalence. This restriction is confirmed by
the maintainer.

**8.16, p. 117 (addition).** One map `w` maps the `n`-skeleton to the first `n + 1` factors for all `n`; this
includes complexes of infinite dimension. The proof on p. 118 uses that the group permutes the cells freely,
and this is `proposition_8_16_cells`.

**8.17, p. 118 (more general).** The action on `X` is arbitrary. (The existence of a `Γ`-map to `𝐄Γ` implies
that it is free.)

**8.18, p. 119 (encoding).** The classes are classes of numerable principal bundles. Over a paracompact
Hausdorff space, for instance a CW complex, each principal bundle in the sense of Definition 8.10 is numerable
(`theorem_8_18_classes`). The spaces and the group are in the lowest universe, so that the classes form a set;
`theorem_8_18_maps` has no such condition on the spaces. Naturality in `X` is an addition.

**8.19, p. 119 (more general).** The space `X` is a space whose orbit map is a numerable principal bundle.
This holds for free cellular actions on CW complexes, and it is equivalent to the existence of a map `w`. The
coefficients are those of singular cohomology with values in an abelian category which is linear over a ring,
in particular all modules over a ring.

**8.20, pp. 119–120 (more general).** The page has regular CW complexes `X` and `Y`; here the condition is the
same as in 8.19.

**8.21, p. 121 (encoding).** ℤ₂ is the group of units of ℤ. A ℤ₂-space is a Hausdorff space in the lowest
universe with a free continuous action, without a CW structure. In the formula with the map w the action is
numerable, as in 8.19; this holds for CW complexes with a free cellular action. For ϖ₁(Sⁿ_a) = β the quotient
is the real projective space, and β is characterized as the only nonzero element of the first cohomology
group. This reading is confirmed by the maintainer.

**8.22, p. 122 (encoding).** The theorem is stated for n, m ≥ 0.

**8.23, 8.24, pp. 122–123 (addition).** Index, coindex and height take values in ℕ ∪ {∞} together with a
smallest value ⊥, which stands for −1 and is the value of the empty space.

**8.24, p. 123 (reading).** The remark on ϖ₁(X) = 0 is stated with path components, which are the connected
components for CW complexes: no point x is joined to −x by a path. This reading is confirmed by the
maintainer.

**8.25, p. 123 (more general).** The CW complex X need not be regular, and Y may be any (k − 1)-connected
space with a continuous action of ℤ₂, which need not be free. That the action on X is cellular means that the
involution maps each skeleton to itself. The map ψ is given on the union of the cells of dimension less than
m, where m = d + 1, so that d = −1 is the case m = 0. A space is (−1)-connected if it is nonempty. This
version is confirmed by the maintainer.

**8.26, p. 124 (encoding).** Here X is a Hausdorff space with a free continuous action, without a CW
structure.

**Section 8.3.4, (8.6), p. 125 (reading).** `X` is the realization of a simplicial complex on which the
involution is simplicial. The existence of such a structure on a regular CW complex is not part of the
statement. The generator `τ_e` is a cochain of the quotient trisp, because the quotient of a simplicial
complex by the involution is not a simplicial complex in general. The sum is over a finite set of
representatives. This reading is confirmed by the maintainer.

**Section 8.3.4, (8.7), p. 125 (reading).** The "ordered set of vertices" of a simplex needs an order on each
simplex which is preserved by the involution. Such an order comes from a partial order of the vertices, and
its existence is `section_8_3_4_order`. "Alternating" means that for each two consecutive vertices exactly one
is in `A`. The formula is for the powers with exponent at least one. This reading is confirmed by the
maintainer.

**Section 8.3.4, (8.7), p. 125 (more general).** For infinite complexes, and for trisps in place of simplicial
complexes, the sum is replaced by the cochain with the value `1` on the orbits of multicoloured simplices and
`0` on the other orbits (`display_8_7_trisp`).

**9.1, 9.2, 9.3 and the other complexes of the chapter, p. 129 (encoding).** A complex is given by its
nonempty simplices; the empty simplex or the empty chain of the book is not listed.

**9.1, p. 129 (reading).** Graphs are simple graphs. For a graph with loops, a set of vertices is a simplex of
`Cl(G)` if any two different elements are adjacent; the loops have no influence (`definition_9_1_loops`).

**9.1, 9.2, 9.3, pp. 129–130 (more general).** The graph and the poset may be infinite; simplices are finite
sets.

**9.2, p. 129 (reading).** By the definition of independent sets on p. 129 with `v = w`, a vertex with a loop
is not in any independent set. So the vertices of `Ind(G)` are the vertices without a loop, which are all
vertices if `G` has no loops. The comparison of `Ind(G)` with `Cl` of the complement is stated for graphs
without loops. This reading is confirmed by the maintainer.

**9.4, second item, p. 130 (encoding).** The element `a^p_i` is a pair of an index and one of two values. The
homeomorphism of `Δ(O_n)` with `S^{n-1}` is written for `n + 1`; the case `n = 0` is the empty complex. In the
third item, `Δ(B̄_n) ≅ S^{n-2}` is written for `n + 2`; for `n ≤ 1` the poset `B̄_n` is empty.

**9.4, second item, p. 130 (reading).** The cross-polytope is given by its boundary complex: a nonempty set of
the `2n` vertices is a simplex if it contains no two opposite vertices.

**9.4, fourth item, p. 131 (misprint).** The page has the dimension `n - 2` for the spheres of `Δ(Π̄_n)`.
Theorem 11.18 has the dimension `n - 3`, which is the dimension of `Δ(Π̄_n)`, since the maximal chains of
`Π̄_n` have `n - 2` elements. The statement here has the dimension `n - 3`, for `n ≥ 3`, with `(n - 1)!`
spheres (`example_9_4_4`). For `n = 3` it is the set of the three partitions with two blocks. This
classification is confirmed by the maintainer.

**9.4, fourth item, p. 131 (encoding).** Set partitions of `[n]` are equivalence relations on `Fin n`;
`example_9_4_4_lattice` contains the comparison with families of blocks and refinement.

**9.5, p. 131 (more general).** The members are linear subspaces of `k^d` for an arbitrary field `k`; the book
takes `ℝ` or `ℂ`. The intersection lattice and its properties need no condition on inclusions between the
members; the condition `A_i ⊉ A_j` is a separate predicate (`definition_9_5_arrangement`).

**9.5, p. 131 (reading).** The empty set of indices gives the intersection `k^d`, so the set `{k^d}` in the
union is already included; `definition_9_5_elements` keeps the form of the book.

**9.5, text after it, p. 132 (proof).** The book states without proof that the intersection lattice of the
braid arrangement is `Π_d` over every field, that it does not change under complexification, and that the real
braid arrangement cuts `ℝ^d` into `d!` pieces. The three statements are proved. The pieces are the connected
components of the complement; each is an open convex set given by an ordering of the coordinates.
For all real hyperplane arrangements see `proposition_9_7_pieces`.

**9.6, p. 132 (encoding).** The reduced cohomology of the complement is the cohomology of the augmented
cochain complex of its singular simplices, and the reduced homology of `Δ(0̂, x)` is the homology of the
augmented chain complex of the order complex of the open interval. `theorem_9_6_reducedCohomology` and
`theorem_9_6_reducedHomology` compare them with singular cohomology and homology. For the empty interval the
reduced homology is the module of the coefficients in degree `-1` and zero in the other degrees; this is the
case of the atoms `x`.

**9.6, p. 132 (reading).** The formula is stated for `i ≥ 0`. The complement is empty only if the arrangement
has `k^d` as its only member; then both sides are zero for `i ≥ 0` (`theorem_9_6_whole`), and the degree `-1`
is not part of the statement. The empty arrangement, `d = 0` and an arrangement with the origin as a member
are included (`theorem_9_6_empty`, `theorem_9_6_origin`). This reading is confirmed by the maintainer.

**9.6, p. 132 (reading).** The codimension is taken over `ℝ` also for a complex arrangement, as in the
display: it is the real dimension of `k^d / x`, that is, twice the complex codimension for `k = ℂ`
(`theorem_9_6_codim`). The statement has one form for `k = ℝ` and `k = ℂ`. This reading is confirmed by the
maintainer.

**9.6, p. 132 (more general).** The book does not name the coefficients. The isomorphism is one of modules
over a ring `R`, with coefficients in every `R`-module `N`, so `ℤ` and all fields are included. For the
integral homology of the complement there is a form with the reduced cohomology of the intervals
(`theorem_9_6_homology`). The library has the formula for every finite family of proper subspaces, without the
condition on inclusions, in a finite-dimensional normed space. This is confirmed by the maintainer.

**9.6, p. 132 (proof).** The union of the subspaces, with a point at infinity, is compared with a compact
model that is filtered over the intersection lattice. The strata of the model are products of a subspace `x`,
the cone over `Δ(0̂, x)` and a line. Čech cohomology with compact supports and Alexander–Lefschetz duality
give the integral homology of the complement. A homotopy equivalence of complexes of free abelian groups with
isomorphic homology then gives cohomology with all coefficients.

**9.7, p. 132 (reading).** Betti numbers are the nonreduced ones: the dimensions of the singular homology over
an arbitrary field, or the ranks of the integral homology groups. Both forms are proved. The sum over all
degrees is a finite sum (`proposition_9_7_sum`). The reduced sums are smaller by one for both complements, if
the complements are not empty. This reading is confirmed by the maintainer.

**9.7, p. 132 (more general).** The condition on inclusions between the members is not needed. The whole space
may be a member; then both complements are empty and both sums are zero.

**9.7, text after it, p. 132 (reading).** A hyperplane is a linear hyperplane, as the members of arrangements
are linear subspaces in this section. The pieces are the connected components of the complement. They are
finite in number, and each is convex and open in `ℝ^d`, so it is contractible. This reading is confirmed by
the maintainer.

**9.7, text after it, p. 132 (proof).** The complement of a real hyperplane arrangement is homotopy equivalent
to the finite set of its pieces, so the sum of its Betti numbers is the number of the pieces. With Proposition
9.7 this gives the number for the complexification, and `d!` for the complex braid arrangement.

**9.8, p. 132 (reading).** A `p`-subgroup is a subgroup whose order is a power of `p`, as in the text, so it
is finite also in an infinite group. An elementary abelian `p`-subgroup is a commutative one with `x ^ p = 1`
for all elements.

**9.8, text after it, p. 133 (proof).** The homotopy equivalence of `Δ(A_p(G))` and `Δ(S_p(G))` is stated in
the book without proof. It is proved for every group `G`, finite or infinite, and is induced by the inclusion
(Quillen).

**Section 9.1.3, p. 133 (encoding).** The edges of graphs are unordered pairs instead of pairs `(i, j)` with
`i < j`. Oriented graphs are relations on `[n]` without loops; both `(i, j)` and `(j, i)` may be edges, as `V`
contains all pairs with `i ≠ j`.

**Section 9.1.3, p. 133 (reading).** The complex of disconnected graphs is compared with the order complex of
`Π_n` without its least and largest element, as in Proposition 13.15. The order complex of the whole lattice
is contractible. This reading is confirmed by the maintainer.

**9.9, p. 133 (reading).** Loops are allowed, and a vertex with a loop is its own neighbor. "Nonisolated"
means that the vertex has a neighbor. The maximal elements `N(v)` are the maximal ones among the nonempty sets
`N(v)`, which matters only for a graph without edges (`definition_9_9_maximal`). The graph is finite for the
statements after the definition.

**9.10, p. 134 (encoding).** `Lo(G)` is the complex of the chains of `F(N(G))` in the image of the map `N`, as
in Chapter 13.

**9.11, p. 134 (reading).** Loops of the matroid are not vertices of the complex. The spheres have the
dimension `d` for a matroid of rank `d + 1`. The number of spheres can be `0`; then the complex is
contractible, for example if there is a coloop. For rank `0` the complex has no nonempty simplex
(`definition_9_11_rankZero`). This reading is confirmed by the maintainer.

**9.11, p. 134 (addition).** The book gives no proof for the wedge of spheres. The complex is
vertex-decomposable, and so shellable; the shellability is part of `definition_9_11_wedge`.

**9.12, p. 135 (reading).** The inequality is weak, `d(x, y) ≤ t`, as in the text. In the variation with
closed balls, the centre of the ball is any point of `M`, not only a point of `S`.

**9.12, p. 135 (addition).** The variation contains `R_t(S)` and is contained in `R_{2t}(S)`.

**9.13, p. 135 (encoding).** A ball is given by its centre and its squared radius, a real number that can be
negative; then the ball is empty. This is needed for `r_i² + α` with `α < 0`. An empty region is not a vertex
of the dual complex.

**9.13, text before it, p. 135 (reading).** "Large and equal radii" means: for all sufficiently large `r`, the
dual complex of the balls with radius `r` is the nerve of the Voronoi regions of the centres
(`definition_9_13_delaunay`). In special position this nerve can have simplices of a larger dimension than the
space.

**9.13, text after it, pp. 135–136 (reading).** For large `α` the alpha complex is the nerve of the regions
`{x | sd(x, B_i) ≤ sd(x, B_j) for all j}`, the weighted Delaunay complex. If the radii are equal, this is the
Delaunay triangulation of the centres. For different radii the two complexes can differ:
`definition_9_13_weighted` has an example with the centres `0, 1, 2` on the line. This reading is confirmed by
the maintainer.

**9.14, p. 136 (reading).** The condition on `τ = ∅` says only that `A` is not empty. The condition that all
distances are different is not needed for the definition; it is an assumption, for one data point, in
`definition_9_14_path`.

**9.14, p. 136 (encoding).** "The face poset is contained in the union of the paths" means that every simplex
is a subset of `B` with a witness in `A`; `W(A, B)` is the largest complex with this property
(`definition_9_14_greatest`).

**Section 9.1.7, p. 137 (reading).** For the complex of disconnected graphs the statement on spanning trees is
for `n ≥ 2`. For `n = 1` the only graph is connected and has no edges. The directed cycles have a length of at
least `2`.

**Section 9.1.7, p. 136 (addition).** Complexes correspond to the families of nonempty finite sets none of
which contains another one (`minimalNonsimplex_equiv`); a complex is a flag complex if and only if all its
minimal nonsimplices have two elements.

**9.15, p. 138 (addition).** The two definitions of a matroid are compared with the matroids of Mathlib and
with each other (`definition_9_15_equiv`): the circuits are the minimal sets that are not independent, and the
axioms correspond to each other.

**9.16, p. 138 (reading).** The subgraph on the vertices of a cell of `PF(G)` is the *induced* subgraph. This
reading is confirmed by the maintainer.

**9.16, 9.18, 9.23, 9.24, pp. 138–142 (encoding).** A complex of products of simplices is the poset of its
cells: a cell of `∏_{x ∈ A} Δ^B` is a function from `A` to the nonempty finite subsets of `B`. The points of
`Hom(T, G)` as a space are described in `definition_9_23_points`, for finite `V(G)`.

**9.16, 9.24, pp. 138, 142 (addition).** The library has the statement announced on p. 142 that the complexes
`Hom_M(A, B)`, for finite `A`, are prodsimplicial flag complexes (`TopComb.morphismComplexIso`).

**9.17–9.27, pp. 138–144 (more general).** The sets of vertices may be infinite; the cells are products of
finite simplices. For infinite `V(T)` a cell can have infinitely many factors of positive dimension.

**9.19 (4), p. 139 (misprint).** The Minkowski sum for `Bip(K_n)` is `Δ^{n-1} + (-Δ^{n-1})`, for the simplex
with `n` vertices, as in Proposition 19.8 and in Figure 9.6, where `Bip(K_4)` is the boundary of a polytope of
dimension `3`; the text has `Δⁿ + (-Δⁿ)`. This classification is confirmed by the maintainer.

**9.23(5), 9.24, 9.25, pp. 141–143 (reading).** The description of the cells by their sections, and the
statement that `Hom_M(A, B)` is `Hom(T, G)` for the set `M` of graph homomorphisms, are stated for graphs `T`
without loops. `definition_9_24_hom_loop` is an example with a loop: for `T = K₁°` and two vertices of `G`
with loops and no edge between them, `Hom(T, G)` is two points and `Hom_M` a segment. This reading is
confirmed by the maintainer.

**9.25, p. 143 (more general).** For directed graphs the remark on `u(G)` is proved for both complexes,
`Hom_M` and the complex of Definition 9.23, as an equality of complexes on the same vertices.

**9.26, 9.27, p. 144 (encoding).** `DC_n(Δ)` and `Ω(Δ, T, G)` are stated for trisps, in place of generalized
simplicial complexes, and for abstract simplicial complexes. In the first case the factors are nondegenerate
simplices, and two of them are disjoint if the subcomplexes generated by them are disjoint.

**(9.2), 9.27 and the case after it, p. 144 (reading).** The factors of a cell are indexed by the vertices of
the first graph, as in Definition 9.23. So (9.2) is `DC_n(Δ) = Δ^n ∩ Hom(K_n, K_t)`, the special case is `Ω(Δ,
K_n, K_t) = DC_n(Δ)`, and in (9.4) `Δ` is the full simplex on `V(G)`. This reading is confirmed by the
maintainer.

**9.28, p. 145 (encoding).** The points of `T_n` are functions on the possible clusters (sets of labels from
`1, …, n` with at least `2` and at most `n - 1` elements) with values in `[0, ∞]`. The point of a metric tree
has the length of an internal edge at the cluster of the edge and `0` elsewhere, so the gluing along edges of
length `0` becomes an equality of points (`definition_9_28_contraction`). That this describes the quotient of
the book is `definition_9_28_points`: the points correspond to the isomorphism classes of trees with lengths
in `(0, ∞]`. The topology is that of the product of the intervals `[0, ∞]`.

**9.28, p. 145 (reading).** The lengths of the edges at the leaves are fixed, so they do not appear. The
number `n` is at least `2`. The faces of the closed cubes are described by the sets of the coordinates `0` and
`∞`.

**9.28, Figure 9.9, p. 146 (reading).** The link of the origin in `T_n` is the complex of the nonempty laminar
families of clusters; its realization is homeomorphic to the space of the points of `T_n` with coordinate sum
`1`. For `n = 4` it is a graph isomorphic to the Petersen graph, given as the graph of disjoint pairs in a set
with five elements.

**Section 9.3, p. 147 (reading).** The number partitions `(n)` and `(1ⁿ)`, the types of `1̂` and `0̂`, are
excluded, as on p. 198.

**9.29, text before it, p. 147 (reading).** The generators of the exterior algebra are the flats of rank one,
and the circuits are sets of elements of the matroid. An element `x` that is not a loop acts as the generator
of its flat, the closure of `{x}`. A circuit with one element is a loop and gives no relation; a circuit of
two parallel elements gives the relation `0`. If every circuit has at least three elements, the generators are
the elements of the matroid (`definition_9_29_generators`). The same ideal is given in terms of the flats
alone in `definition_9_29_flats`. This reading is confirmed by the maintainer.

**9.29, p. 147 (encoding).** The element `e_S` of a set `S` is the product of the generators over a list of
the elements of `S`; another order changes it at most by the sign. The ideal is generated as a left ideal and
is proved to be two-sided and graded.

**9.29, p. 147 (more general).** The coefficients are an arbitrary commutative ring, and the matroid may be
infinite.

**9.30, p. 148 (more general).** For a finite matroid and real weights the definition has the form of the
book. The coboundary operators are also defined over every commutative ring, for weights with finitely many
nonzero values (`definition_9_30_square`).

**9.30, text after it, p. 148 (proof).** The matroid `M(A)` of a hyperplane arrangement is constructed over
every field, with the correspondence between its closed sets and the elements of the intersection lattice.

**10.1–10.20, pp. 151–169 (encoding).** The book writes `x ≥ y` if there is a morphism `x → y`. Here `x ≤ y`
means that there is a morphism `x ⟶ y`, as in Mathlib. So `R(C)` is the opposite of `Objects C`; the linear
extensions of 10.2 are written in the opposite direction; a grading `r` of the book is `-r` here; `C_{≤ x}` of
the book is the category `Under x` of the morphisms from `x`, `C_{≥ x}` is `Over x`, and in the same way `C_{<
x}` is `Above x` and `C_{> x}` is `Below x`. In the Lean files the symbols `C_{< x}` and `C_{> x}` follow the
order used there. This convention is confirmed by the maintainer.

**10.1–10.20, pp. 151–169 (more general).** The categories may have infinitely many objects and morphisms, in
any universes. Definitions 10.13 and 10.16 are made for all categories.

**10.1, p. 152 (reading).** The partial order of `R(C)` is characterized by the equivalence of `x ≤ y` with
the existence of a morphism `x ⟶ y` (`definition_10_1_order`), or as the least partial order that contains the
pairs with a morphism (`definition_10_1_order_least`); a linear extension of `C` contains them as well. This
reading is confirmed by the maintainer.

**(10.1)–(10.3), pp. 157–158 (encoding).** The join of the nerves is the join of simplicial sets. The
isomorphism of (10.1) is compatible with the inclusions of `C` and `D`. The categories need not be acyclic.

**(10.1), p. 158 (reading).** For the poset `O_n` the space is identified directly: `Δ(O_n)` is homeomorphic
to the sphere of dimension `n - 1`, because `O_n` is the face poset of the sphere with two cells in every
dimension. The intermediate terms, iterated joins of `Δ(2)` and of `S⁰`, are not stated. The poset is
described by its elements `a i p` and its order, and the theorem has `n + 1` in the place of `n`, so `n ≥ 1`
in the book.

**(10.2), (10.3), p. 158 (encoding).** The link and the star of an object are stated as trisps, for the
constructions of Section 2.3, and also for the posets of simplices.

**(10.3), p. 158 (reading).** The star is the cone over the link, with its own simplices, and maps to `Δ(C)`.
This map is injective on the simplices with the vertex `x`. If `C` has several morphisms from `y` to `x`, the
star has a vertex for each of them. This reading is confirmed by the maintainer.

**10.4, p. 153 (encoding).** The nerve is Mathlib's simplicial set. The simplices of the regular trisp are its
nondegenerate simplices, and a trisp is regular if the simplicial set is nonsingular, that is, if the
characteristic maps of the nondegenerate simplices are injective.

**10.4, 10.5, 10.7, pp. 153–156 (addition).** A category with a regular nerve is acyclic. An acyclic category
is a poset if the simplices of its nerve are determined by their vertices. A stack `C ⊕ D` is acyclic only if
`C` and `D` are.

**10.5, p. 154 (encoding).** The first and the third category of Figure 10.1 are given by labels `±1` of the
relations of a poset. The statement that a nerve is not a simplicial complex is that it has two edges with the
same two vertices.

**10.7, 10.8, pp. 156–157 (reading).** In 10.7 the morphisms go from `C` to `D`, and in 10.8 the elements of
`P` lie below those of `Q`. In the order used here both definitions agree for posets
(`definition_10_8_stack`). This reading is confirmed by the maintainer.

**(10.3), p. 158 (restricted).** The last equation, with joins of nerves, is stated for small categories, in
which objects and morphisms lie in one universe. The other equations have no such condition.

**10.10, p. 160 (encoding).** `Bd C` is the poset of the nondegenerate simplices of the nerve. The book's
description is proved: the elements are the chains, the minimal elements are the objects, the covering
relations are the faces of codimension one, and they generate the order.

**10.11, p. 160 (encoding).** A regular CW complex is a Hausdorff space with Mathlib's structure `CWComplex`
on the whole space, whose characteristic maps are injective on the closed balls. The face poset consists of
the closed cells, as sets. In Mathlib every cell is nonempty, and the empty set is not a cell.

**10.11, p. 160 (reading).** The functor `F` is stated for maps that send every closed cell onto a closed
cell; the induced map is `S ↦ f(S)`. For a general cellular map the image of a closed cell can be a union of
several closed cells, as for an edge that is mapped onto a path of two edges, and then the text leaves open
which element of the face poset is meant. The realizations of the maps of nerves induced by functors satisfy
the condition (`display_10_6_functor`). This reading is confirmed by the maintainer.

**(10.4), p. 160 (encoding).** The text recalls that the simplices of `Bd K` are the sets of points `{b_{F₁},
…, b_{Fₜ}}` for `F₁ ⊂ ⋯ ⊂ Fₜ`. Here `Bd K` is the order complex of the face poset, and `display_10_4` proves
that its simplices are these chains and that the centres `b_F` of the cells are pairwise different, so that
the simplices are determined by the sets of points.

**(10.4), (10.5), pp. 160–161 (more general).** The complex may be infinite. The homeomorphism of (10.5) sends
the vertex `F` to the centre of the cell `F`, and the subcomplex of the chains below `F` onto the closed cell
`F`. In (10.4) regularity is not used.

**(10.6), (10.7), p. 161 (encoding).** `Bd C` is the poset of the nondegenerate simplices of the nerve, as in
10.10, and the equations are isomorphisms of posets and of order complexes. That the realization of the nerve
of an acyclic category is a regular CW complex is a theorem (`display_10_6_regular`).

**(10.7), p. 161 (addition).** The realizations of the nerve of `Bd C`, of the order complex of `Bd C` and of
the nerve of `C` are homeomorphic.

**10.12, p. 161 (encoding).** `Bₙ` is the poset of the subsets of the totally ordered set `P`, and the
boundary of the simplex is the simplicial complex of the proper nonempty subsets of `Fin (n + 2)`. The
statement about the sphere has `n + 1` in the place of `n`: for a set with `n + 1` elements the order complex
is the unit sphere of `ℝⁿ`. The case of one element, where both sides are empty, is included.

**10.13, p. 162 (encoding).** The interval of `m` is Mathlib's category `Factorisation m`. The object `y` is
read as the target of `m`.

**10.15, p. 164 (reading).** The second morphism `m₂` of the pair is determined by the condition that `m₁`
followed by `m₂` is `m`, the order of composition of Definition 10.13. The equality with `C_{≤ x}` is an
isomorphism of categories, here `Under x`. This reading is confirmed by the maintainer.

**10.16, p. 165 (encoding).** For posets the closed intervals are ordered by inclusion, because the order of
the poset is the opposite one.

**10.19, pp. 167–168 (encoding).** The homeomorphism is the map `g` of the book: a chain of intervals `γᵢ : aᵢ
⟶ bᵢ` gives the chain `aₖ ⟶ ⋯ ⟶ a₀ ⟶ b₀ ⟶ ⋯ ⟶ bₖ`, and half of the weight of `γᵢ` goes to `aᵢ` and half of it
to `bᵢ`. The recursive map `f` is not written out; `g` is shown to be bijective. No finiteness is needed.

**10.19, p. 167 (misprint).** In the recursion for `f` the morphisms of the chain are `m₁, …, mₖ`. So the
connecting morphisms printed as `(m₀, id)` and `(m₀, mₖ)` are read as `(m₁, id)` and `(m₁, mₖ)`, as in the
example on the same page. The Lean statement does not depend on this. This classification is confirmed by the
maintainer.

**10.19, 10.21 and 10.23, pp. 167–172 (encoding).** "Is a subdivision of", the symbol `⇝`, is stated for
regular trisps as: there is a homeomorphism of the realizations that maps every closed simplex into a closed
simplex by a linear map (`TopComb.IsSubdivision`). It follows that every closed simplex of the target is the
union of the images of finitely many closed simplices (`TopComb.IsSubdivision.exists_finite_iUnion_eq`, part
of `theorem_10_19`).

**10.19 and 10.21, pp. 167–169 (addition).** The statements for posets are kept: there the maps are given in
barycentric coordinates of the order complexes. `theorem_10_19_posets_nerve` and `theorem_10_21_posets_nerve`
state the homeomorphisms for the realizations of the nerves.

**10.21, p. 169 (reading).** The topology of the product matters if both spaces are not locally compact. For
arbitrary categories `theorem_10_21` gives a continuous bijection from `Δ(C × D)` to `Δ(C) × Δ(D)`, and the
topology of `Δ(C × D)` corresponds to the one that is coherent with the products of closed simplices, the
topology of a cell complex. For the product topology the bijection is a homeomorphism if one of the two spaces
is locally compact (`theorem_10_21_locallyCompact`), for example if one of the categories is finite and
acyclic (`theorem_10_21_finite`). This reading is confirmed by the maintainer.

**10.21, p. 169 (encoding).** The product `Δ(C) × Δ(D)` is not a trisp. So the display (10.13) is stated as:
on the simplex of a chain the map is linear in both coordinates, with the same weights, and the preimage of a
product of two closed simplices is a union of closed simplices of `Δ(C × D)`.

**10.21, p. 169 (more general).** The categories are arbitrary in `theorem_10_21` and
`theorem_10_21_locallyCompact`; in `theorem_10_21_finite` only the finite category is acyclic.

**10.22 (1), p. 170 (misprint).** The factor printed as `B₂`, which "consists of two ordered elements", is the
poset of the subsets of a set with one element, so with the notation `Bₙ` for the subsets of `[n]` it is `B₁`.
In Lean it is the poset `Bool`, and `Bₙ` is `Finset (Fin n)`. This classification is confirmed by the
maintainer.

**10.22 (1), p. 170 (addition).** The homeomorphism to the cube is given by a formula: the coordinate `i` is
the sum of the weights of the sets that contain `i`. The closed simplex of a permutation is described by the
order of the coordinates of its points.

**10.22 (2), pp. 170–171 (misprint).** The simplex `Δ^{[m]}` is the simplex with vertex set `[m]`, so it has
`m` vertices, as in the text, where the chains have `m` and `n` elements. The right part of Figure 10.16 is
labelled `Δ^{[2]} × Δ^{[1]}` and shows chains with three and two elements; with the convention of the text the
label is `Δ^{[3]} × Δ^{[2]}`. This classification is confirmed by the maintainer.

**10.23, p. 171 (encoding).** In a poset `x ≤ y` means that there is a morphism `x ⟶ y`. So the category `C_{>
t}` of the book is `Below t`, the category of the arrows into `t` other than the identity. For a terminal
object `t` it is equivalent to the category `C` without `t`.

**10.23, p. 171 (encoding).** The join of trisps is the join of simplicial sets. The suspension is the join
with the nerve `twoPoints` of the discrete category with two objects, as `susp X = X * S⁰` in Chapter 2. For
these statements `C` and `D` lie in the same universe, and in part (2) they are small categories. The
statements in terms of the stacks `(C ∖ t) ⋆ (D ∖ t')` and `(C₀ ⋆ D₀) ⋆ S⁰` have no restriction on the
universes and give the homeomorphisms by a formula.

**10.23 (2), p. 171 (reading).** The left side of (10.15) has an overline: it is `Δ` of the category `C × D`
without its initial and its terminal object. The hypotheses `s ≠ t` and `s' ≠ t'` are added. If both
categories have only one object, then the left side is empty and the right side is not
(`theorem_10_23_2_one_object`). This reading is confirmed by the maintainer.

**10.23, pp. 171–172 (encoding).** The proof differs from the one in the book, which cuts the join and the
suspension into two parts and uses 10.21 for each part. Here the homeomorphism is given on the vertices: the
pair `(c, d)` goes to the midpoint of `c` and `d`, where terminal objects are omitted. In part (2) the initial
objects `s` and `s'` stand for the two poles; in the proof in the book the poles are the terminal objects. No
finiteness is needed.

**10.23 (2), p. 172 (misprint).** In the second of the three displayed subdivisions of the proof the factor
printed as `Δ(D_{<s_C})` is read as `Δ(D_{<s_D})`. The Lean proof does not use it. This classification is
confirmed by the maintainer.

**10.24 and 10.26, pp. 173–175 (reading).** The objects `0̂` and `1̂`, and `s` and `t`, are different. If the
poset has one element, then `μ(0̂, 1̂) = 1`, and the reduced Euler characteristic of the empty complex is `-1`
(`theorem_10_24_one_element`). "A maximal and minimal element" means a greatest and a least element. In the
last step of the proof of 10.26 the initial object is `s` and the terminal object is `t`, as in the statement.
This reading is confirmed by the maintainer.

**10.24 and 10.26, pp. 173–175 (encoding).** The number `χ̃` is the combinatorial reduced Euler
characteristic: the sum of `(-1) ^ dim σ` over the nonempty simplices minus `1`. For the nerve of a category
the simplices are the nondegenerate ones (`reducedTrispEulerChar`), and for posets this is `reducedEulerChar`
of the order complex (`reducedTrispEulerChar_nerve`). The comparison with homology is not part of these
statements.

**10.24, 10.27–10.30, pp. 173–178 (more general).** The coefficients are in any ring for 10.24 and in any
commutative ring for 10.27–10.30; the book uses `ℂ`.

**10.24 and 10.26, pp. 173–175 (addition).** Both theorems are also proved for intervals:
`theorem_10_24_intervals` for `x < y` in a locally finite poset, and `theorem_10_26_morphisms` for a
nonidentity morphism of an acyclic category with finite intervals.

**10.24–10.30, with 10.19 and 10.21, pp. 167–178 (encoding).** As in the other sections of Chapter 10, `x ≤ y`
in a poset means that there is a morphism `x ⟶ y`, and compositions are written in the order of the arrows:
`α(m₁) β(m₂)` is summed over `m₁ ≫ m₂ = m`. Intervals of a poset are ordered by inclusion.

**10.25, p. 174 (reading).** The sum in (10.19) is taken over all nonidentity morphisms with source `x`, so
every object is assumed to be the source of finitely many morphisms. The function is defined as the value of
the Möbius function of 10.28 at the morphism `x ⟶ t`, and `definition_10_25_recursion` shows that it is the
only function that satisfies the two conditions of the book. This reading is confirmed by the maintainer.

**10.27 and 10.28, pp. 175–176 (more general).** The category does not need to be finite: it is enough that
every morphism has finitely many decompositions `m = m₂ ∘ m₁` (`IsIntervalFinite`). For (10.24)–(10.26) and
10.29 every object is the source of finitely many morphisms.

**10.30, p. 178 (reading).** The proposition is stated in the book for arbitrary acyclic categories. It is
proved for acyclic categories in which every morphism has finitely many decompositions, so that the Möbius
functions are defined. This reading is confirmed by the maintainer.

**11.1(2), display (11.1), 11.2, 11.4, 11.7, pp. 180–185 (reading).** In the cycles of display (11.1), `bᵢ₊₁`
is required to be greater than `d(bᵢ)`; the book requires that it covers `d(bᵢ)`. For graded posets, in
particular for face posets, both conditions define the same acyclic matchings (`definition_11_1_2_graded`;
`PosetMatching.isAcyclic_iff_covBy_face` in the library). For other posets the theorems use the strict order:
`theorem_11_2_covBy_example` has a poset with five elements and a matching without cycles of coverings for
which no linear extension has both pairs next to each other. This reading is confirmed by the maintainer.

**11.1(2), p. 180 (restricted).** The reformulation with the oriented Hasse diagram is stated for graded
posets. For all posets the library has it for the graph of the strict order
(`PosetMatching.isAcyclic_iff_edge`). This restriction is confirmed by the maintainer.

**11.1–11.10, pp. 180–186 (more general).** The posets may be infinite.

**11.1, p. 180 (encoding).** A partial matching is a set of lower elements with a map to their partners;
`definition_11_1_1` shows that these are the sets of pairs of the book.

**11.2, 11.4, 11.7, pp. 181–185 (encoding).** The proofs are in another order than in the book: first the
universal object, whose order is shown to be antisymmetric, then 11.2 and 11.4 with a linear extension of it
(Szpilrajn). So no induction over a finite poset is needed.

**11.6, p. 183 (encoding).** The universal object is a quotient of the poset; `definition_11_6` identifies it
with the set of matched pairs and critical elements, with the order of the book.

**11.7(3), p. 184 (encoding).** A linear extension of `U(P, M)` is a bijective poset map to a chain `Q`, and
the correspondence with the collapsing orders `P → Q` is stated for each chain `Q`.

**11.8, p. 185 (encoding).** The total space of a poset fibration is Mathlib's lexicographic sum `Σₗ x, F x`.

**11.10, p. 186 (addition).** The library also has the converse (the union is acyclic only if all parts are),
the critical elements of the union, and a form for one given matching (`PosetMatching.isAcyclic_patch_iff`,
`mem_critical_patch`, `isAcyclic_iff_restrict_fibers`).

**11.11, p. 187 (encoding).** The spaces `X₁ ∪ σ` and `X₂ ∪ σ` are arbitrary pushouts in the category of
topological spaces along the inclusion of the boundary of the `n`-ball. The conclusion contains that the
homotopy equivalence is equal to `h` on `X₁`, as in the proof in the book. In the library the theorem is
proved for all embeddings with the homotopy extension property in place of the inclusion of the sphere.

**11.12, p. 189 (reading).** The ball is the closed unit ball of `ℝⁿ⁺¹` with `n ≥ 0`, the hemisphere `B₋` is
the set of the points of the sphere with `x₀ ≤ 0`, and `X = Y ∪_φ B` says that the square of `φ`, the two
inclusions and the map of the ball is a pushout. A collapse of subcomplexes is cellular if there are exactly
two more cells `a` and `b`, of dimensions `n` and `n + 1`, and the map of the ball takes the open ball to `b`
and the open hemisphere `x₀ > 0` to `a`.

**11.12, p. 189 (addition).** It is proved that the smaller space of an elementary collapse is a strong
deformation retract, and that the elementary simplicial collapses of Section 6.4 are cellular collapses.

**11.13, p. 189 (reading).** The complexes are finite. The real line with the vertices at the integers and the
acyclic matching `n ↦ [n, n + 1]` has no critical cells, so finiteness is needed; the proof in the book is by
induction on the number of cells. The matching is on the poset of nonempty cells, `F(Δ) \ {0̂}`. This reading
is confirmed by the maintainer.

**11.13, p. 189 (encoding).** The number of cells of `Δc` is stated by bijections between the cells of
dimension `i` of `Δc` and the critical cells of dimension `i`, for every `i`. Cells of a CW complex `C` are
the elements of `CellPoset C`. Its order is generated by the relation that the open cell of `a` meets the
closed cell of `b`; its lower sets are the subcomplexes of `C`. For regular CW complexes this is the inclusion
of closed cells, and `CellPoset C` is isomorphic to the face poset `CW.FacePoset`.

**11.13(a), p. 189 (encoding).** A polyhedral complex is given as a regular CW complex such that for all cells
`a ⋖ b` the closed cell of `b` is a copy of a convex body, with the open cell of `b` as its interior and the
open cell of `a` as the interior of a facet. A convex body with a facet is homeomorphic to a ball with a
closed hemisphere. The realizations of simplicial complexes have this property; for these the theorem is also
stated without it, as `theorem_11_13_a_simplicial`. This reading is confirmed by the maintainer.

**11.13, p. 189 (more general).** Part (b) holds for all finite regular CW complexes, and for all finite CW
complexes in which the matched pairs are regular: the characteristic maps of both cells are injective on the
closed ball, and the smaller cell lies in the boundary of the larger one. Nothing is assumed of the critical
cells. In this generality part (a) is stated with the removal of free pairs of cells, and `Δc` is a strong
deformation retract; whether each step is a collapse along a hemisphere is not decided there. The library also
has a relative form for a subcomplex that is a union of matched pairs and critical cells.

**11.13(b), p. 189 (addition).** If there is one critical vertex and all other critical cells have the same
dimension `d`, the complex is homotopy equivalent to a wedge of spheres of dimension `d`, one for each of
these cells. This includes `d = 0`.

**11.13(c), p. 189 (reading).** The sum contains the path `σ ≻ τ` without matched pairs, `t = 0`, with the
weight `[τ : σ]`. The elements `a₁, …, aₜ` are distinct. Both are part of the definition of an alternating
path in (11.6) on p. 202. For an acyclic matching the elements are distinct as soon as `aᵢ₊₁ ≠ aᵢ` for all
`i`; this is proved. The relations `σ ≻ a₁`, `u(aᵢ) ≻ aᵢ₊₁` and `u(aₜ) ≻ τ` are covering relations in the
poset of nonempty cells. This reading is confirmed by the maintainer.

**11.13(c), p. 189 (encoding).** There is one statement for all pairs of critical cells: a CW complex `Δc`, a
homotopy equivalence `h` and a bijection of the critical cells with the cells of `Δc` that preserves the
dimension. The orientations of the cells of `Δc` are given by their characteristic maps, and `h` carries the
characteristic map of a critical cell to that of the corresponding cell. The incidence number `[a : b]` is the
coefficient of `a` in the cellular boundary of `b`, for the orientations of the cells by their characteristic
maps. It is zero if `dim b ≠ dim a + 1`, and the formula holds without a condition on the dimensions of `σ`
and `τ`.

**11.13(c), p. 189 (more general).** The theorem holds for all finite regular CW complexes, and for all finite
CW complexes in which the matched pairs are regular. Nothing is assumed of the critical cells. It holds over
every commutative ring if the product of the incidence numbers `[aᵢ : u(aᵢ)]` is replaced by its inverse, as
in (11.7). The form (11.5) without inverses is stated for rings whose units have square one, such as `ℤ`.

**11.13(c), p. 191 (encoding).** The proof is not the geometric one of pp. 191–192. The homotopy equivalence
is constructed such that it is cellular, carries the characteristic maps of the critical cells to those of
`Δc`, and maps the upper cell of each matched pair to a skeleton of smaller dimension. The induced map of
cellular chain complexes is then the projection that determines the boundary of the Morse complex.

**11.13(c), p. 189 (addition).** The cellular chain complex of `Δc` is isomorphic to the Morse complex of the
cellular chain complex of the given complex, over every commutative ring, and the homology of this Morse
complex is the singular homology of the given complex. This is the relation to 11.23 and 11.24.

**11.13(c), p. 189 (addition).** For a finite simplicial complex with ordered vertices the weights can be
computed with the simplicial incidence numbers `(-1)ⁱ`. The path sum is an integer that does not depend on the
ring. The incidence number in `Δc` is this integer times a unit that depends only on the dimension; the unit
compares the two kinds of orientations of simplices.

**11.14, p. 190 (reading).** The matching is on the poset of nonempty cells. A collapsible complex then has an
acyclic matching with exactly one critical cell, which is a vertex. The complete matching of the last sentence
is on the poset of all cells with the empty cell included; both forms are stated. This reading is confirmed by
the maintainer.

**11.14, p. 190 (more general).** The first statement holds for all CW complexes, with the removal of free
pairs of cells whose characteristic maps are injective on the closed ball. The statements on collapsible
complexes are for finite regular CW complexes, which include the finite polyhedral complexes.

**11.15, p. 192 (reading).** The vertex `F₀(X)` is among the cells that are counted. This reading is confirmed
by the maintainer.

**11.15, p. 192 (more general).** For the steps that are not single cells it is enough that `Fᵢ₋₁(X)` and
`Fᵢ(X)` are homotopy equivalent; the equivalence need not be the inclusion. The complex `X` need not be
finite.

**Example 0 of Section 11.2.3, p. 192 (encoding).** The vertices are `0, …, n + 1`, the vertex `0` has the
role of the vertex `1` of the book, and the result is the sphere of dimension `n`, for all `n ≥ 0`.

**11.16, 11.17, pp. 193–194 (encoding).** The path and the cycle are Mathlib's `SimpleGraph.pathGraph n` and
`SimpleGraph.cycleGraph n`; the cycle with two vertices is one edge. `S^{k-1}` is the unit sphere of `ℝᵏ`, and
the wedge of two spheres is `TopCat.sphereBouquet 2 (k - 1)`. The case `k = 1` with `S⁰` is included.

**11.16, p. 194 (misprint).** At the end of the proof, in the case `n = 3k + 2`, the sphere is the join of
`k + 1` copies of `S⁰`, where the text has the `k`-fold join; the dimension `k + 1` of the cross-polytope and the
dimension `k` of the sphere are as printed. This classification is confirmed by the maintainer. In Lean the
two cases are `n = 3k` and `n = 3k - 1`, each with the `k`-fold join, which is the boundary of the
cross-polytope of dimension `k`.

**11.17, p. 195 (addition).** The inclusion of `Ind(L_{3k})` in `Ind(C_{3k+1})` is a homotopy equivalence, and
`Ind(C_{3k+1})` collapses to its image. The isomorphism of homology groups is stated for singular homology
with coefficients in every commutative ring.

**11.18, p. 195 (reading).** The statement includes the number `(n - 1)!` of the spheres, which the book has
in the heading of the example and in the proof. This reading is confirmed by the maintainer.

**11.18, p. 131 (misprint).** The dimension of the spheres is `n - 3`, as in the theorem on p. 195; the
announcement on p. 131 has `n - 2`. This classification is confirmed by the maintainer.

**11.18, p. 195 (encoding).** `Π_n` is Mathlib's `Setoid (Fin n)` with the order by refinement, isomorphic to
`Finpartition Finset.univ` (`finpartitionOrderIso`). `Π̄_n` is the subtype of the elements different from `⊥`
and `⊤`. The wedge is `TopCat.sphereBouquet (n - 1)! (n - 3)`; for `n = 3` it consists of three points. The
points `1, …, n` are `0, …, n - 1`.

**11.18, p. 195 (addition).** For `n ≤ 2` the poset `Π̄_n` is empty, and so is the realization of its order
complex. The value `μ(0̂, 1̂) = (-1)ⁿ⁻¹ (n - 1)!` of the Möbius function follows with Hall's theorem.

**11.18, pp. 195–196 (another proof).** The matching is given at once for all chains, without induction and
without the patchwork theorem. The map `φ` of the book is replaced by the pivot of a chain, which is `π ∧ {S,
Sᶜ}` for the largest set `S` reached from the first point by chain elements with a single nontrivial block,
and the smallest element `π` of the chain that does not refine `{S, Sᶜ}`. This is the recursion of the proof
written out, as p. 196 suggests. The critical chains are those of the book.

**11.18, p. 196 (reading).** In Case 2 of the proof the chain that consists of `π` alone belongs to the fiber
of `π` only for `π = (1)(2, …, n)`. This is the critical vertex. This reading is confirmed by the maintainer.

**11.18, pp. 196–197 (more general).** The basis of the cohomology is proved over `ℤ` and over every ring, for
the reduced cohomology of the cochains of the nerve of `Π̄_n`, for all `n ≥ 3`. For `n ≥ 4` it is also stated
for the singular cohomology of the realization of `Δ(Π̄_n)`, over every commutative ring.

**11.18, p. 196 (addition).** The book lists the critical simplices and their dual cochains. In Lean there is
also the dual basis of the homology over every commutative ring: the cycle of a word `(1, i₁, …, iₙ₋₁)` is the
fundamental cycle of the sphere formed by the partitions into intervals of the word. Its coefficient at the
simplex of the same word is `1`, and at the simplices of the other words that begin with `1` it is `0`.

**11.19, p. 198 (reading).** A finite regular trisp is called collapsible if elementary collapses, each of
which removes two cells `τ ⋖ σ` such that `σ` is the only further cell above `τ`, lead from the set of all its
cells to one vertex. This is equivalent to the collapsibility of the realization as a regular CW complex
(`collapsible_iff_realization`) and to the existence of an acyclic matching with one critical simplex, a
vertex. This reading is confirmed by the maintainer.

**11.19, p. 198 (addition).** The theorem is stated for `n ≥ 3`. For `n = 3` the quotient is a point. For `n ≤
2` the poset `Π̄_n` is empty, and the quotient has no simplices.

**11.19, pp. 198–199 (encoding).** The matching with the type `μ₂(λ)` has the pairs described on p. 198, and
the chains of special partitions are critical. Acyclicity is shown with a number that decreases strictly along
the steps of alternating paths, the number of vertices plus the number of vertices that are not special.

**11.19, p. 199 (reading).** The map `φ` takes the largest `k` such that a vertex of type `(2ᵏ, 1ⁿ⁻²ᵏ)`
belongs to the simplex or can be added to it, and it reverses the order. For this largest `k` the result of
adding the vertex is unique up to the action of `S_n`. For smaller `k` it can depend on the choice: in Figure
9.10 there are two edges between `(3, 2)` and `(2, 1, 1, 1)`. This reading is confirmed by the maintainer.

**Section 11.2, p. 197 (encoding).** The forests are given by the blocks on all levels, with the cardinalities
as labels. An isomorphism is a family of bijections of the blocks on every level that preserves cardinalities
and inclusions.

**11.20, p. 199 (encoding).** The simplices are the nonempty finite sets with meet different from `0̂`. For
the definition the lattice need not be finite.

**11.21, p. 199 (reading).** The element `a(S)` is the meet of the elements of `S` that are not comparable to
all elements of `S`. It is equal to the meet of all elements of `S` above the initial chain, as in the book.

**11.21, p. 199 (more general).** The matching is given for every finite subcomplex of `J(L)` that contains `S
∪ {a(S)}` with every simplex `S` that is not a chain; the subcomplex collapses to the complex of its chains.

**11.22, p. 201 (encoding).** A chain complex of `R`-modules is indexed by `ℤ`, and its basis is a family `Ω n
: Basis (ι n) R (C.X n)` with finite index types `ι n`, in the universe of `R`. The poset `P(C, Ω)` is the set
of pairs `(n, x)` with `x : ι n`, ordered by the relation generated by `w(b ≻ a) ≠ 0`; `basisPoset_covBy`
proves that `b` covers `a` exactly when `w(b ≻ a) ≠ 0`. Matchings are the matchings on posets of Section 11.1
(`PosetMatching`).

**11.22–11.24, p. 201 (more general).** The chain complexes need not be bounded on the right. The theorems of
the library hold for complexes of any shape and for infinite bases if each degree has only finitely many lower
elements of matched pairs.

**11.22, (11.6), (11.7), p. 202 (encoding).** An alternating path is given by its starting element, the list
of the elements `d(b₁), …, d(bₙ)` and its end; the condition that the `bᵢ` are distinct is the condition that
the `d(bᵢ)` are distinct. The quotient of (11.7) is the product with `Ring.inverse` of the denominator, which
is a unit.

**11.23, p. 202 (encoding).** The sum over all alternating paths is a sum over a set (`∑ᶠ`) that is finite by
`definition_11_23_finite`. That the boundary operator satisfies `∂ ∘ ∂ = 0` is part of the definition of the
complex and is proved in the library. Also `definition_11_23_d_apply` gives each coefficient of `∂` as the sum
of the weights of the paths with given ends.

**11.23, (11.8), p. 202 (more general).** The basis elements are multiplied by arbitrary units;
`display_11_8_weights` has the choice of the book. That the Morse complex does not change is stated for the
alternating paths and their weights, which determine the Morse complex.

**11.24, p. 203 (more general).** The decomposition is an isomorphism of `C` with the direct sum of the Morse
complex and a coproduct of atom chain complexes, without the condition that `C` is bounded. The proof applies
the basic perturbation lemma to the matched part of the boundary operator, instead of the changes of the basis
one pair at a time. The isomorphism `H_*(C) ≅ H_*(C^M)` of p. 205 comes from a homotopy equivalence.

**11.24, with 11.22 and 11.23 (addition).** The definitions and the theorem are also given for cochain
complexes, which Chapter 20 uses. The basis is a basis of the cochain groups, `b` covers `a` if `b` occurs in
`δa`, and the coefficient of `t` in `δs` is the sum of the weights of the alternating paths from `t` to `s`.

**Section 11.3.3, pp. 205–208 (restricted).** The example has the chain complex over `ZMod 2` of the
triangulation of Figure 11.14 with the matching of the figure. The Lean statements are that the matching is
acyclic, that the critical cells are `0`, `04` and `023`, that the Morse differential is zero, and that the
homology has the critical cells as basis. The intermediate bases `Ω⁰, …, Ω⁵` of Figures 11.16–11.21 are not
formalized.

**12.1, p. 211 (reading).** The empty simplex counts as a simplex of the intersection. So the intersection of
`F_k` with the earlier simplices is `{∅}`, of dimension `-1`, only if `F_k` is a vertex; otherwise it contains
a nonempty simplex. A complex is pure if all its maximal simplices have the same dimension. This reading is
confirmed by the maintainer.

**12.1, p. 211 (encoding).** Generalized simplicial complexes, abstract simplicial complexes and nonsingular
simplicial sets are treated together, as posets of nonempty simplices with sets of vertices
(`TopComb.FaceLabeling`). The index set of a shelling is `Fin t`, beginning with `0`, or any finite linear
order. `definition_12_1_abstract` and `definition_12_1_pure` compare the notion with the ones for families of
finite sets, not necessarily pure and pure.

**12.1, p. 212 (reading).** A spanning simplex is a simplex, other than the first one, that is glued along its
entire boundary. This reading is confirmed by the maintainer.

**12.2, p. 212 (reading).** The criterion is stated for the given order of the maximal simplices. The
condition for `σ = ∅` is written as a separate clause. This reading is confirmed by the maintainer.

**12.2, p. 212 (more general).** The remark that spanning simplices can be glued at any later point is proved
for all rearrangements in which no simplex that is not spanning is moved behind a later one.

**12.3, p. 213 (reading).** The complex is assumed to be nonempty. This reading is confirmed by the
maintainer.

**12.3(1), p. 213 (encoding).** Collapsibility of a generalized simplicial complex is stated for the CW
complex `|X|`, where `X` is the simplicial set of the complex for a linear order of the vertices. For abstract
simplicial complexes it is stated with elementary simplicial collapses. The description as a union that is
built from a simplex by gluing over cones is `theorem_12_3_1_cones`.

**12.3(3), p. 213 (reading).** The elementary cochains of the spanning simplices are a basis of the reduced
cohomology, which differs from the cohomology in degree `0` only. The cohomology itself is free in all
degrees. This reading is confirmed by the maintainer.

**12.3(3), p. 213 (more general).** The coefficients are in an arbitrary ring; for singular cohomology, in a
commutative ring, of the universe of the complex.

**12.3, remarks, p. 213 (more general).** The formulas for the reduced Euler characteristic and for `μ_P(0̂,
1̂)` are proved for nonpure shellings, as alternating sums over the spanning simplices.

**12.4, p. 213 (more general).** Matchings on the Boolean intervals of all simplices of the shelling form a
matching on the face poset, which is acyclic if and only if all of them are.

**12.5, p. 214 (reading).** The list consists of the simplices `F_j[S]` in the given order, where a simplex
that occurs before is omitted. If a maximal simplex has no vertex in `S`, the hypothesis says that the induced
subcomplex has no nonempty simplices. This reading is confirmed by the maintainer.

**12.5, p. 214 (more general).** Shellability of the induced subcomplex is also proved under a weaker exchange
condition (`theorem_12_5_exchange`).

**12.6, p. 215 (reading).** The proof in the text uses that each maximal chain meets the rank selection in a
maximal chain. This holds if all maximal chains have the same set of ranks, and the statement on the explicit
order, `proposition_12_6_order`, is proved under this condition. The first sentence, that the nerve of the
rank selection is shellable, is proved without it (`proposition_12_6`), with the exchange condition.
`proposition_12_6_example` is a graded poset with maximal chains of different lengths in which a maximal chain
does not meet a rank selection in a maximal chain. This reading is confirmed by the maintainer.

**12.6, p. 215 (encoding).** The rank function increases by `1` along indecomposable morphisms, and a rank
selection is given by an arbitrary set of integers.

**12.6, p. 215 (addition).** Rank selections of Boolean lattices, as an example.

**12.7, p. 216 (reading).** The prefix condition is part of the hypotheses only where it is named. In the
example of Figure 12.1 the relation `c|_[x,y] ≻ d|_[x,y]` holds in the dictionary order, in which a prefix
comes first; for the relation `≺` of p. 217 the two sequences are not comparable.

**12.8, p. 217 (encoding).** A labeling is a function `ℓ x y` of two elements of `P̂`, of which only the
values for covering relations are used. EL-shellability is defined with labels in a poset in the lowest
universe; `definition_12_8_isELShellable` shows that any poset of labels may be used.

**12.9, p. 218 (more general).** In an EL-labeling several maximal chains may have the same labels, or may be
incomparable; `example_12_10_2_ties` is an example. The statement is proved for every list of the maximal
chains in which a chain that lexicographically precedes another one comes first.

**12.9, p. 218 (addition).** The homotopy type, a wedge of spheres indexed by the weakly decreasing maximal
chains, and the value of the Möbius function of `P̂` as their signed number.

**12.9, p. 218 (reading).** `P` is assumed to be finite and nonempty. The same holds for 12.15 and 12.17. This
reading is confirmed by the maintainer.

**12.10(2), p. 218 (restricted).** The labels `max S` and `min([n] ∖ S)` are defined for `1 ≤ k` and `m < n`,
so the EL-labeling is stated for `1 ≤ k ≤ m < n`. That the order complex is shellable is proved for all `k,
m`, including `m = n`. This restriction is confirmed by the maintainer.

**12.10(2), p. 219 (misprint).** The increasing chain of `[0̂, 1̂]` ends with the step from `{1, …, m}` to
`1̂`; on the page this set is `{1, …, n−m}`. This classification is confirmed by the maintainer.

**12.10(2), p. 219 (reading).** The inequalities `max S > max([n] ∖ (S ∪ T))` and `min T < min([n] ∖ (S ∪ T))`
are the condition for `k < m`. For `k = m` the set `[n] ∖ (S ∪ T)` is empty, and the condition is `max S > min
T`; it holds for all sets with `k` elements except `{1, …, k}`. This reading is confirmed by the maintainer.

**12.10(2), p. 219 (addition).** The number of weakly decreasing chains is the sum of `C(j, k−1) · C(j−k,
m−k)` over `m ≤ j < n`; for `k = m` it is `C(n, k) − 1`.

**12.11, p. 219 (reading).** A LEX-labeling satisfies the LEX-condition, and any two maximal chains of an
interval are lexicographically comparable. For labels in a linear order the second condition is the prefix
condition of p. 216. For labels in a partially ordered set it is an additional condition;
`remark_12_12_example` has a labeling that satisfies the LEX-condition and the prefix condition for a poset
whose order complex is not shellable. This reading is confirmed by the maintainer.

**12.11, p. 219 (reading).** An EL-labeling satisfies the LEX-condition (`definition_12_11_EL`). Since its
chains may have equal labels, it is not always a LEX-labeling in the sense above; an EL-shellable poset is
lexshellable by another labeling (`definition_12_11_EL_lexshellable`).

**12.12, p. 219 (reading).** The statement on integers is proved for LEX-labelings in the sense of the reading
for 12.11. Without the comparability of the chains the poset in `remark_12_12_example` has no labeling with
integers that satisfies the LEX-condition and the prefix condition. The remark on EL-labelings with integers
is an open question in the book and is not treated. This reading is confirmed by the maintainer.

**12.13, p. 220 (reading).** The labeling satisfies the prefix condition, which is required in the whole
section; the labels may be in a partially ordered set. This reading is confirmed by the maintainer.

**12.15(1), p. 221 (more general).** For every labeling in which the maximal chains of each interval are
comparable, the lexicographic order is a shelling order if and only if the labeling is a LEX-labeling. The
statement in the book, on the existence of labelings, is `theorem_12_15_1_exists`; there statement (a)
includes the comparability.

**12.15(2), p. 221 (encoding).** The basis is one of the reduced simplicial cohomology of the nerve of `P`,
whose nondegenerate simplices are the simplices of the order complex. The coefficients are in an arbitrary
ring.

**12.15(2), p. 221 (addition).** The homotopy type and the Möbius function, by the mediocre chains.

**12.15, p. 222 (more general).** For the second labeling of the rank selection only labels of covering
relations with the same lower element are compared, as described on p. 223. The lexicographic order of the
sets is: `S` comes before `T` if the least element in which they differ belongs to `S`.

**12.15, p. 223 (encoding).** The labels of a rank selection are the label sequences themselves, in the
dictionary order. The maximal chains of the poset may have different lengths.

**12.16, p. 224 (reading).** As in 12.11, the labeling satisfies the LEX-condition, and any two composable
sequences of indecomposable morphisms with the same composition are comparable. For labels in a linear order
this is the prefix condition. This reading is confirmed by the maintainer.

**12.16, p. 224 (reading).** In the definition of mediocre sequences "each subsequence" is read as each pair
of successive morphisms, as in Definition 12.14; a single indecomposable morphism is always lexicographically
least in its composition. This reading is confirmed by the maintainer.

**12.17, p. 224 (reading).** `C` has finitely many objects and morphisms. This reading is confirmed by the
maintainer.

**12.17, p. 224 (addition).** The homotopy type and the Möbius function of `Ĉ`.

**13.1, 13.2 and 13.3, pp. 225–226 (encoding).** A graph with `n` vertices is a `SimpleGraph (Fin n)`, and a
graph property is a set of such graphs that is invariant under isomorphism. The potential edges are the
unordered pairs of different vertices instead of the pairs `(i, j)` with `i < j`.

**13.2, p. 226 (misprint).** For the trivial property that all graphs have, `Δ(𝒢)` is the full simplex on all
`n.choose 2` potential edges, so its dimension is `n.choose 2 - 1`; `n - 1` is printed. The classification as
a misprint is confirmed by the maintainer.

**13.2, pp. 225–226 (encoding).** A complex is given by its nonempty simplices. The void complex and the
complex whose only simplex is empty are both `⊥`. All potential edges are vertices of `Δ(𝒢)` if some graph
with the property has an edge (`definition_13_2_vertices`); otherwise `Δ(𝒢)` has no vertices.

**13.3, p. 226 (encoding).** A strategy is a binary decision tree. A property is evasive if each tree that
decides it asks at least `n.choose 2` questions for some graph. For `n ≤ 1` there are no questions, and every
property is evasive in this sense; the statements on nonevasive properties assume `n ≥ 2`. The assumption `n ≥
2` is confirmed by the maintainer.

**13.3, scorpion graphs, p. 226 (reading).** The special vertices are determined uniquely if there are at
least five vertices. A path with four vertices is a scorpion graph in two ways
(`section_13_1_1_scorpion_example`). This reading is confirmed by the maintainer.

**13.3, scorpion graphs, pp. 226–228 (addition).** The strategy is that of the text, with an explicit bound:
it asks at most `7 (n - 1)` questions, is correct for `n ≥ 5`, and the property is nonevasive for `n ≥ 15`. If
the first vertex has at most two neighbours, it is tested as a possible sting and its neighbours as possible
bodies, which covers all cases. Nothing is claimed about evasiveness for `n < 15`.

**13.4, p. 228 (reading).** A graph property is nontrivial if some graph, but not every graph, has it, as in
the text before 13.3. For `n ≤ 1` there is only one graph and hence no nontrivial property, so the statement
is vacuous (`conjecture_13_4_le_one`). For `n = 2` the only nontrivial monotone property is that of having no
edges (`conjecture_13_4_two`). This reading is confirmed by the maintainer.

**13.5, p. 228 (reading).** The complex `Δ` is finite, and `Γ` acts on it by simplicial maps. `ℤ_p`-acyclic
means that the singular homology of the realization with coefficients in `ℤ_p` is that of a point; in
particular `Δ` is not empty. This reading is confirmed by the maintainer.

**13.5, p. 228 (reading).** `Δ_Γ` is the set of all fixed points in the geometric realization. No regularity
of the action is assumed, so `Δ_Γ` need not be the realization of a subcomplex. It has the homotopy type of a
finite CW complex, and `χ` is the Euler characteristic of that type. It is also the signed number of the
simplices that `Γ` maps to themselves, where the union of `m` orbits of vertices has the sign `(-1)^(m-1)`
(`theorem_13_5_euler`). This reading is confirmed by the maintainer.

**13.5, p. 228 (addition).** The book quotes the theorem; here it is proved, by Smith theory for the `p`-group
`H` and the Lefschetz number of a generator of `Γ/H` on the fixed point set of `H`. The form for finite `Γ`-CW
complexes is `theorem_13_5_cw`.

**13.5, p. 228 (encoding).** The set of vertices and the group are types in the lowest universe `Type`.

**13.4, case of prime powers, p. 228 (addition).** The case `n = p^t` includes `t = 0`, where the statement is
vacuous. For `n ≥ 2` it is an equivalence: a monotone property is evasive if and only if it is nontrivial
(`conjecture_13_4_prime_power_iff`).

**13.4, case of prime powers, p. 229 (proof).** The last step uses an invariant simplex instead of the
barycentre: `Δ(𝒢)` has a simplex that `Γ` maps to itself, and since `Γ` is transitive on the potential edges
this is the set of all of them. The statement on the barycentre is `theorem_13_5_barycentre`.

**13.6, p. 229 (encoding).** A complex is given by its nonempty faces, and the complex without nonempty faces
is `⊥`. It is neither nonevasive nor evasive, since the book requires nonempty complexes. NE-reduction is also
defined for `⊥`, which reduces only to itself. Nonevasive complexes are defined by an inductive predicate
(`TopComb.IsNonevasive`); `definition_13_6_1` is the recursion of the book.

**13.6 (2), p. 229 (more general).** The complexes in an NE-reduction need not be finite; only the links of
the removed vertices are finite.

**13.6 (1), p. 230 (more general).** In the algorithmic form the elements of the finite set `ι` need not be
vertices of the complex. The question that is decided is whether a set is a simplex or empty.

**13.7 (1), p. 229 (reading).** The complex `Y`, and the base of the cone, are finite. Nonevasive complexes
are finite by definition, so the join of a nonempty link with an infinite complex is not nonevasive. This
reading is confirmed by the maintainer.

**13.7 (2), p. 229 (addition).** `proposition_13_7_2_retraction` states the strong deformation retraction
inside the realization of any larger complex.

**13.7 (3), p. 229 (reading).** The Euler characteristic is the alternating sum of the numbers of faces, set
to `0` for an infinite complex. This reading is confirmed by the maintainer.

**13.9, p. 230 (reading).** Some graph with at least one edge has the property. The two other cases are
separate. If no graph has the property, it is nonevasive and `Δ(𝒢)` is void. If only the graph without edges
has it, the property is evasive for `n ≥ 2`, while `Δ(𝒢)` has no nonempty simplices and is neither evasive nor
nonevasive in the convention of 13.6 (`proposition_13_9_no_edges`). This reading is confirmed by the
maintainer.

**13.10, p. 231 (reading).** The system is invariant under the group `Γ`. The book uses this in the proof,
where the system is a union of orbits, and mentions it for Illies' system. Without invariance the statement
does not hold: `{∅, {0}}` for `n = 2` is not evasive (`conjecture_13_10_invariance`). This reading is
confirmed by the maintainer.

**13.10, p. 231 (addition).** The case `n = p ^ t` includes `t = 0`.

**13.10, p. 231 (proof).** The double counting is applied to all members of one size instead of one orbit.

**13.10, pp. 231–233 (encoding).** Illies' example shows that the statement does not hold for `n = 12`. The
elements `1, …, 12` of the book are written `0, …, 11`. The strategy is that of Figure 13.3; its leaves name
the element that need not be asked for.

**13.12, p. 232 (reading).** The poset is finite; the proof in the book is by induction on `|P| - |φ(P)|`. The
statement after 13.11 on strong deformation retractions is also stated for finite posets. This reading is
confirmed by the maintainer.

**13.12, p. 232 (encoding).** `Δ(φ(P))` is the subcomplex of `Δ(P)` of the chains in the image of `φ`.

**13.13, p. 234 (more general).** The acyclic matching is stated for the chains of any poset, finite or not.
The collapse needs only that finitely many chains are not contained in `φ(P)` (`remark_13_13_collapse`).

**13.13, p. 234 (encoding).** For a chain `x` that is not contained in `φ(P)` let `m` be its smallest element
outside `φ(P)`, which is `x_i` in the book. The two cases of the matching are `φ(m) ∈ x` and `φ(m) ∉ x`; in
the first one `φ(m)` is the element just before `m`, that is, `φ(x_i) = x_{i-1}` (`remark_13_13_erase`).

**13.14, p. 234 (encoding).** The vertices of `DG_n` are the unordered pairs of different elements of `Fin n`
instead of the pairs `(i, j)` with `i < j`; `definition_13_14` contains the comparison. A complex is given by
its nonempty simplices.

**13.14, p. 234 (reading).** Every pair is a vertex of `DG_n` if `n ≥ 3` (`definition_13_14_vertices`). For `n
= 2` the graph with one edge is connected, so `DG_2` has no vertices.

**13.15, p. 234 (more general).** The collapse holds for all `n`; the book assumes `n ≥ 3`, which matters for
the wedge of spheres.

**13.15, p. 234 (encoding).** `Π̄_n` is the poset of the equivalence relations on `Fin n` different from the
least and the largest one. The subcomplex onto which `Bd(DG_n)` collapses is the image of `Δ(Π̄_n)` under the
embedding that sends a partition to the graph whose components are the complete graphs on the blocks. The
statements in 13.18 and on p. 236 also name the embedding.

**13.15, p. 234 (addition).** The number of the spheres is `(n - 1)!` (`proposition_13_15_sphereBouquet`), by
Theorem 11.18.

**13.15, 13.16, 13.18 and the summary on p. 236 (addition).** The collapses are NE-reductions
(`proposition_13_15_neReducesTo`, `proposition_13_16_neReducesTo`, and the two parts of the summary; 13.18 is
the case of an atomic lattice).

**13.16, p. 235 (reading).** The graph is finite, and loops are allowed: a graph is a symmetric relation on a
finite set. Simple graphs are the case `proposition_13_16_simpleGraph`. `Lo(G)` is the complex of Definition
9.10, p. 134: the chains of `F(N(G))` in the image of the map `N`. This reading is confirmed by the
maintainer.

**13.17, p. 235 (reading).** If `1̂` is an atom, which happens only for a lattice with two elements, it is not
a vertex of `Γ(L)` (`definition_13_17_vertices`). This reading is confirmed by the maintainer.

**13.18, p. 235 (reading).** The lattice is finite, as in 13.12. Atomic lattices in the sense of the book are
called atomistic in Mathlib; there, atomic means that there is an atom below every element different from
`0̂`. This reading is confirmed by the maintainer.

**13.19, text after it, p. 236 (reading).** The set `L_a` of the joins of atoms is closed under joins and
contains `0̂` (`remark_13_19_operator`); it is a lattice, but its meets can differ from those of `L`. `L̄_a`
is `L_a` without the least and the largest element of `L`. The largest element of `L` need not be in `L_a`.

**13.21, p. 236 (reading).** The conditions for uniqueness include `β ∘ α = φ`, which the maps of the book
satisfy. Without it the factorization is not unique: `proposition_13_21_example` has two factorizations of a
constant map of the chain with two points. This reading is confirmed by the maintainer.

**13.22, p. 237 (addition).** Part (a) is also stated for the link of `x` in `Δ(P)`, which is the join up to
the names of the vertices.

**13.22, p. 238 (proof).** The proof in the book replaces `φ` with the power `φ^N` for `N = |P ∖ Q|` in order
to have `φ^N(P) ⊆ Q`. The chain with four points and `|P ∖ Q| = 2` in `theorem_13_22_b_example` shows that a
larger exponent can be needed. The proof here uses the two factors of `φ` from 13.21 instead: first the points
of `P ∖ Q` that are moved down are removed, from the largest to the smallest, then the points that are moved
up, from the smallest to the largest. The statement is that of the book.

**13.23 (2), p. 237 (reading).** The simple homotopy type is defined for finite complexes, so its equality is
stated for finite `P`; in general `remark_13_23_2` gives a formal deformation from `Δ(P)` to `Δ(Q)`. This
reading is confirmed by the maintainer.

**13.24, p. 238 (encoding).** `TopComb.NEEquivalent` is the relation for complexes with vertices in one type.
For finite complexes on arbitrary sets of vertices, `TopComb.SameNEType` compares copies with vertices in `ℕ`,
as for the simple homotopy type in 6.17. The two agree for finite complexes on an infinite set of vertices
(`definition_13_24_iff`), so isomorphic finite complexes are NE-equivalent.

**13.24, p. 238 (addition).** The two printed alternatives, `X ↘ Y` and `Y ↗ X`, have the same meaning. The
relation they generate with the last clause is symmetric (`definition_13_24_least`), so it is also the one
with `X ↗ Y` as the second alternative, which is the form of `definition_13_24`.

**13.24, house with two rooms, pp. 238–239 (restricted).** The text states that no triangulation of the house
is collapsible. This is proved for two triangulations: the complex `TauCeti.bingsHouse` with eleven vertices,
and its barycentric subdivision. In both no edge is in only one triangle, so there is no first elementary
collapse.

**13.24, house with two rooms, p. 239 (restricted).** The complex `C` that NE-reduces to the house is the
barycentric subdivision of a complex with 23 tetrahedra which collapses to `TauCeti.bingsHouse`. That `C`
triangulates the filled cylinder is not stated. The conclusion of the example, that a complex can be
NE-equivalent to a point without being nonevasive, is `section_13_3_1_house_neEquivalent`.

**13.24, house with two rooms, p. 239 (addition).** The construction of `C` uses that a collapse from `K` to
`L` gives an NE-reduction from `Bd(K)` to `Bd(L)` (`TopComb.neReducesTo_barycentricSubdivision`), so
barycentric subdivisions of collapsible complexes are nonevasive.

**13.25, text after it, pp. 239–240 (reading).** The complex `Z` that NE-reduces to `X` and to `Y` exists for
finite complexes and up to renaming the vertices of one of them. Without renaming, `X` and `Y` would be full
subcomplexes of `Z`, so that NE-equivalent complexes with the same vertices would be equal
(`section_13_3_1_same_vertices`). This reading is confirmed by the maintainer.

**13.26, p. 240 (encoding).** `Δ(P̄)` is the order complex of the poset of all `y ∈ L` with `y ≠ 0̂`, `y ≠ 1̂`
and `y ∉ B`.

**13.26, pp. 240–242 (proof).** The proof in the book is by induction over lattices. Here the elements `y`
with `x ∨ y = 1̂` are removed first, from the smallest to the largest: the remaining elements below such a `y`
are mapped to themselves by `z ↦ z ∨ (x ∧ y)`, so their order complex is nonevasive. What remains is mapped to
itself by `z ↦ z ∨ x`, so its order complex is nonevasive as well.

**13.27 (3), p. 240 (encoding).** `P̄` is the poset of all `y ∈ L` with `y ≠ 0̂`, `y ≠ 1̂` and `y ∉ B`, as in
13.26.

**13.28 and 13.29, p. 242 (encoding).** The empty complex is `⊥`. Its dimension is `-1`, and it is pure. The
classes are inductive predicates; `definition_13_28` and `definition_13_29` are the recursions of the book. In
13.29 dimensions are expressed by `dimAddOne`, the dimension plus one.

**13.30, p. 243 (reading).** The chain of implications is read as "vertex-decomposable implies shellable
implies constructible". The printed chain begins with "nonevasive implies vertex-decomposable". Two triangles
with a common vertex form a pure nonevasive complex that is neither vertex-decomposable nor shellable, and two
points form a vertex-decomposable complex that is not nonevasive (`proposition_13_30_nonevasive`), so neither
of the two classes contains the other. This reading is confirmed by the maintainer.

**13.30, p. 243 (proof).** The book gives no proof. The implications are proved in general, and both are
strict: there are a shellable complex with 6 vertices and 10 triangles that is not vertex-decomposable, and a
constructible complex with 10 vertices and 21 triangles that is not shellable. The certificates are checked by
the kernel.

**14.2(1), p. 246 (more general).** The page has a finite simplicial complex. The complex can be infinite; the
group is finite. The open and the closed cells are given as the images of the open and the closed simplices.

**14.2(2), p. 246 (more general).** The complex and the group can be infinite. The page assumes (S1) and (S2);
(S2) implies (S1). The space of the generalized simplicial complex is homeomorphic to the topological
quotient.

**14.3, p. 247 (more general).** The trisp and the group can be infinite.

**14.3(2), p. 247 (addition).** For a regular trisp, the quotient is regular if and only if Condition (S2)
holds (`proposition_14_3_2_iff`).

**14.3, p. 247 (encoding).** Condition (S2) for a trisp is stated for the vertices: `g` fixes every common
vertex of `g(σ)` and `σ`.

**14.4, p. 247 (more general).** The page has a finite acyclic category and a finite group. It is sufficient
that the group is finite or that the category has finitely many objects. In general the quotient is regular if
and only if there is no morphism between two different objects of an orbit; for the translations of the
integers it is not regular (`proposition_14_4_integers`).

**14.5, p. 248 (encoding).** `Δ(B_n)` is the nerve as a simplicial set. The quotient is isomorphic to the
standard simplex `Δ[n]`, and its realization is homeomorphic to the geometric simplex.

**14.6, p. 248 (encoding).** The homeomorphism of `Δ(P)` with the sphere is equivariant for the antipodal map,
and the homeomorphism of the quotient with the real projective space is induced by it.

**14.7, p. 248 (encoding).** The proper part of the partition lattice consists of the partitions of `[n]`
different from the smallest and the largest one. The example has no assertion besides the action and the
quotient; that the quotient is a regular trisp whose simplices are the orbits is 14.4.

**14.8, p. 248 (encoding).** An action is a homomorphism from `G` to the endomorphisms of `C`;
`definition_14_8_action` compares it with homomorphisms to the automorphism group. The group acts from the
left, `(gh)(x) = g(h(x))`.

**14.8, p. 248 (more general).** The page has a finite group and a finite acyclic category. `C/G` is
constructed for every group and every category, and it has the universal property for functors to all
categories. It is the quotient in the category of acyclic categories if the group is finite or the category
has finitely many objects. The two statements with the word colimit are for categories whose morphisms lie in
a universe that contains the universe of the objects.

**Section 14.2.2, p. 249 (misprint).** The page describes `∼` as closed under composition with the words: if
`x ∼ x'` and `y ∼ y'`, and `x ∘ x'` and `y ∘ y'` are defined, then `x ∘ x' ∼ y ∘ y'`. It is read as: if `x ∼
x'` and `y ∼ y'`, and `x ∘ y` and `x' ∘ y'` are defined, then `x ∘ y ∼ x' ∘ y'`. With this reading `∼` is the
transitive closure of `↔`, as on the page, and `[x] ∘ [y] = [x ∘ y]`. This classification is confirmed by the
maintainer.

**14.9, p. 249 (addition).** The action, the number of morphisms and the isomorphism `λ` are proved in the
library for every number of levels. That the quotient in posets does not commute with `Δ` is stated for the
map `Δ(P)/ℤ₂ → Δ(P/ℤ₂)` given by the levels, which is not injective on edges.

**14.10, p. 250 (encoding).** Simplices of dimension two are the nondegenerate ones. The identification of two
edges by `λ` is stated as: `λ` is not injective on edges.

**14.11, p. 251 (misprint).** The page has "`C` a category and `G` a finite acyclic group". It is read as a
finite acyclic category `C` and a finite group `G`, as in 14.12–14.14. The statement is proved for every
category and every group. This classification is confirmed by the maintainer.

**14.11, 14.13 and 14.14, pp. 251–253 (encoding).** `Δ(C)` is the nerve as a simplicial set, whose simplices
include the chains with identities. For the trisps, whose simplices are the chains without identities,
surjectivity and the equivalence of (C1) with injectivity are stated in `proposition_14_11_trisp` and
`theorem_14_14_trisp`; there `C` and `C/G` are acyclic.

**14.13, p. 252 (encoding).** Injectivity on the 1-skeletons is injectivity on the simplices of dimension at
most one.

**14.13, 14.14, 14.16, 14.18 and 14.21, pp. 252–256 (more general).** The page has finite acyclic categories
and finite groups. The statements hold for all categories and all groups; only `proposition_14_21_iso` assumes
that `C/G` is acyclic.

**14.14, p. 253 (addition).** The homeomorphism of the orbit space of the realization of `Δ(C)` with the
realization of `Δ(C/G)` is given with its formula.

**14.15, p. 254 (reading).** With `n` antichains, for `n ≥ 3`, Condition (C1) holds for chains of `t`
morphisms if and only if `t ≤ n - 2`. In Condition (C1) on p. 252, `t` is the number of morphisms; with this
meaning the property "for `t = 1, …, k`, but not for `t = k + 1`" holds for `k + 2` antichains
(`example_14_15`, for `k ≥ 1`). For `P_{k+1}` with `k + 1` antichains, as printed, it holds if `t` is the
number of objects of the chain (`example_14_15_objects`, for `k ≥ 2`). The chains can contain identities. This
reading is confirmed by the maintainer.

**14.16, p. 254 (reading).** In part (3) of Condition (St) the set `S` is not assumed to be a group. "Acts
transitively" is read as: any two elements of the set `{g(m) | g ∈ Stab(∂^• m)}` are related by an element of
`S`. This is equivalent to the condition that every element of the set is the image of `m` under an element of
`S`. This reading is confirmed by the maintainer.

**14.17, p. 254 (encoding).** In the book the Boolean lattice has an arrow from `A` to `B` for `A > B`; here
it is given by the opposite order on the subsets, `(Finset (Fin n))ᵒᵈ`, in which there is an arrow from `A` to
`B` for `B ⊆ A`. For an arrow from `A` to `B` the set of Condition (St) is `S_B`; for an object `A` it is
`S_A`. The library has both statements for the order by inclusion as well.

**14.17, p. 254 (reading).** The strong Condition (St) holds if and only if `n ≤ 1`, so the example is read
for `n ≥ 2`. For `B ⊆ A`, the stabilizer of `B` is contained in the stabilizer of `A` if and only if `A = B`
or `A = [n]`. This reading is confirmed by the maintainer.

**14.18(1), p. 254 (reading).** The subcategory is mapped into itself by the group. It is given by an
equivariant functor that is injective on morphisms; `proposition_14_18_1_full` is the case of a full
subcategory. This reading is confirmed by the maintainer.

**14.18(2), p. 255 (encoding).** `C_{≤ x}`, the category of the morphisms with source `x`, is Mathlib's `Under
x`.

**14.19, p. 255 (more general).** The page has a finite acyclic category. The statement holds for every
category and every functor `T` from `C` to itself; `T` does not have to be invertible. It is given for the
nerves and for the realizations, where the image of `Δ(C_T)` is the set of the points fixed by `Δ(T)`.

**Section 14.3.4, p. 255 (reading).** The sentence before 14.19, that there are no morphisms between `x` and
`T(x)` for `x ≠ T(x)`, is stated for functors that are injective on objects, as for the elements of a group
that acts on `C`. For the constant functor on a chain with two elements there is a morphism between `T(x)` and
`x ≠ T(x)` (`section_14_3_4_constant`). Proposition 14.19 does not use this sentence here. This reading is
confirmed by the maintainer.

**14.20, p. 256 (more general).** The group can be infinite. In general `C/G` is acyclic if and only if there
is no morphism between two different objects of an orbit; `proposition_14_20_integers` is an example in which
`C/G` is not acyclic.

**14.21, p. 256 (reading).** "`C/G` is a poset" means that there is at most one morphism between any two
objects of `C/G`; if `C/G` is acyclic, this is equivalent to the statement that `C/G` is isomorphic to the
poset of its objects.

**14.22, p. 257, and the examples 14.9, 14.10 and 14.15 (encoding).** In the book a poset has an arrow from
`a` to `b` for `a > b`; here it has an arrow from `x` to `y` for `x ≤ y`. So the strong Condition (St) for
`(Bd P)^op` on p. 257 is the strong Condition (St) for the category given by the poset `Bd P` here.

**14.22, p. 257 (reading).** In the text after Condition (SRP) the stabilizer of `a` acts transitively on
`Gb`. It is read, as in the condition, for the elements of `Gb` that lie below `a`; an element that fixes `a`
maps this set into itself. This reading is confirmed by the maintainer.

**14.22, p. 257 (more general).** The isomorphism of nerves needs no finiteness. For the statement that `(Bd
P)/G` is a poset, `P` or `G` is finite. Both statements are also given for an action on an acyclic category.

**Chapter 15, coverings, pp. 266–273 (encoding).** A covering is a family of nonempty sets with union `X`, as
in the book. The nerve of the covering `U` is `nerve U hU`, where `hU` states that the members are nonempty. A
map `f` "restricts to a homotopy equivalence `S → T`" is `IsHomotopyEquivOn f S T`: some homotopy equivalence
`S → T` has the values of `f`.

**15.1, p. 259 (encoding).** A trisp is given by its gluing data, a functor on the category of the finite
ordinals and injective monotone maps, as in 2.44–2.48; a diagram has a map for every edge, so that several
edges between two vertices may have different maps. The trisp and the spaces lie in one universe.

**15.2(4), p. 260 (misprint).** The spaces `D(a)`, `D(b)`, `D(c)` are given at the three vertices of the trisp
of (3), which is used here; the text prints a reference to (2). The classification as a misprint is confirmed
by the maintainer.

**15.2(3), p. 260 (reading).** The colimit is `Y/f(X)` with the points of `f(X)` identified, for a nonempty
space `X`. If `X` is empty, then the colimit is the disjoint union of `Y` and a point. This reading is
confirmed by the maintainer.

**15.2(4), p. 260 (reading).** The colimit is `X ∪ Y` with the topology in which a set is open if its
intersections with `X` and `Y` are open in them. The statement is made for two closed or two open subsets, for
which this is the topology of `X ∪ Y`; the library has it for all pairs with this property (`IsCoherentWith`).
This reading is confirmed by the maintainer.

**15.4, p. 260 (reading).** In the text the arrows form a subset of `O × O`. Categories and Figure 15.2 have
several arrows between two objects, and arrow pictures are allowed to have them. A sequence is composable if
any two adjacent subsequences can be composed whenever they have been composed, and all results with the same
ends agree; this is equivalent to the existence of a compatible family of arrows `aᵢ → aⱼ`, `i < j`. This
reading is confirmed by the maintainer.

**15.5, p. 261 (reading).** For a category all sequences of arrows are composable, those with identity arrows
too, and all of them are simplices of the nerve. The nerve therefore has the nondegenerate and the degenerate
simplices of the simplicial nerve (`definition_15_5_category`), and its space is the fat realization, which is
not homeomorphic to the classifying space in general. The homotopy equivalence between the two is not
formalized. For a poset, in which only the arrows `x → y` with `x > y` are used, the space is the realization
of the order complex.

**15.5, Figure 15.2 (addition).** The nerve of the arrow picture has 3 vertices, 4 edges, one triangle and no
other simplices.

**15.6, p. 262 (reading).** Diagrams over a category as an arrow picture need not preserve identities; the
functors are the diagrams that do. The statement on the pairs in which `x` covers `y` is made for locally
finite posets; without such a condition there may be no covering pairs. It says that the maps of the covering
pairs determine the diagram; they have to satisfy the commutativity condition. This reading is confirmed by
the maintainer.

**15.7, p. 262 (encoding).** The composition of the arrows `g : o → o` and `h : o → o` is `h g`, so that the
diagram of a left action is compatible with it. The group has the discrete topology.

**15.8, pp. 262–263 (reading).** In the second item `x` lies in `D(v₀)` and `α` in `τ₀`; the identification is
`(f₀(α), x) ∼ (α, D(v₀ → v₁)(x))`. The faces of codimension one generate the relation. The product `σ × D(v₀)`
is written with the standard simplex for `σ`, and the homotopy colimit is the fat realization of a
semisimplicial space.

**15.9(5), p. 263 (restricted).** `X` and `Y` are nonempty, as the join of 2.31 is used in the form of a
quotient of `X × Y × [0, 1]`. The parameter of the join is `1` on `X`. This restriction is confirmed by the
maintainer.

**15.9(6), p. 263 (restricted).** The letters `Γ` and `G` denote the same group. The quotient `(X × EG)/G` has
the topology of the product; the homeomorphism is proved for locally compact `X`. For all `X` there is a
continuous bijection from the homotopy colimit to the quotient. The space `EG` is the realization of the trisp
with the simplices `(e₀, …, eₙ)`, `eᵢ ∈ G`, with the action `h (e₀, …, eₙ) = (e₀ h⁻¹, …, eₙ h⁻¹)`. This
restriction is confirmed by the maintainer.

**15.11(0), p. 264 (reading).** The colimit of the point diagram has one point for each component of the
trisp; it is a point if the trisp is connected. This reading is confirmed by the maintainer.

**15.11(3), p. 265 (reading).** The fiber projection is described for a nonempty space `X`. The point of the
cone has the coordinate `0`. This reading is confirmed by the maintainer.

**15.11(5), p. 265 (restricted).** `X` and `Y` are nonempty. This restriction is confirmed by the maintainer.

**15.12, p. 265 (more general).** The text argues by induction on the dimension of the trisp, with mapping
cylinders. Here the trisp may have any dimension. The proof compares the skeleta of the two fat realizations:
each skeleton is a pushout along a cofibration, the gluing lemma gives the induction, and the passage to the
union uses that the skeleta are cofibrations. The homeomorphism of the mapping cylinder of `hocolim F` with
the homotopy colimit of the mapping cylinders is not used and not formalized.

**15.14, p. 267 (encoding).** The members of a covering are nonempty, as on p. 266. The nerve is
`AbstractSimplicialComplex.nerve`, whose simplices are nonempty.

**15.15, p. 267 (encoding).** The barycentric subdivision of the nerve is the nerve of the arrow picture of
its face poset, with an arrow `S₁ → S₂` for `S₂ ⊂ S₁`; its space is homeomorphic to the realization of the
nerve of the covering (`coveringBaseHomeomorph`). The space `X` and the index set lie in one universe.

**15.15, text after it, p. 267 (reading).** The text states `colim D = X` for all coverings. The inclusions
induce a continuous bijection of the colimit with `X` for every covering. It is a homeomorphism if and only if
a subset of `X` is open whenever its intersections with the members of the covering are open in them. This
holds for open coverings and for locally finite closed coverings; for the covering of the real line by its
points it does not hold (`definition_15_15_colimit_example`). This reading is confirmed by the maintainer.

**15.16, p. 267 (reading).** The support of a function is its closed support. A partition of unity subordinate
to `U` belongs to a locally finite open refinement, whose members may be empty. The normalization is stated
for locally finite coverings, for which the sum is continuous. This reading is confirmed by the maintainer.

**15.17, p. 267 (reading).** The locally finite refinement is an open covering; the book writes "refinement".
`definition_15_17` shows that the definition agrees with "Hausdorff and `ParacompactSpace`". This reading is
confirmed by the maintainer.

**15.18, p. 268 (encoding).** A partition of unity is Mathlib's `PartitionOfUnity`, and the support of a
function is its closed support. The locally finite refinement for a partition subordinate to `U` has the same
index set as `U`, so members of it may be empty.

**15.19, p. 268 (more general).** The covering is not assumed to be locally finite. The statement also holds
for locally finite open coverings of normal spaces (`theorem_15_19_normal`), and for every open covering that
has a partition of unity `φ i` with closed supports in the members, without a condition on the space
(`theorem_15_19_segal`).

**15.20, p. 268 (restricted).** The text states the condition that `(X, X_i)` is an NDR-pair for the members
of the covering. Here it is stated for the intersections of all nonempty finite sets of members, and the
covering is finite. The condition is written as the homotopy extension property of a closed subset. This
restriction is confirmed by the maintainer.

**15.20, p. 268 (more general).** The coverings of CW complexes by subcomplexes need not be finite or locally
finite. The proof constructs a homotopy section of the projection over the skeleta.

**15.21, p. 269 (reading, more general).** `X` is assumed to be paracompact and Hausdorff, as in the
projection lemma 15.19 on which the proof rests, or, for finite coverings, normal. The covering may be
infinite in the first case. `theorem_15_21_example` is a space with six points and a covering by three open
sets with contractible intersections that is not homotopy equivalent to the nerve, the boundary of a triangle.
This reading is confirmed by the maintainer.

**15.22, p. 269 (reading).** The covering by subcomplexes is finite, as in 15.21. A CW complex is a Hausdorff
space with a structure `CWComplex (Set.univ : Set X)`. This reading is confirmed by the maintainer.

**15.23, p. 269 (more general).** Only one of the complexes has to be finite. The homotopy equivalence is
given by the two projections, and the proof uses a straight-line homotopy in place of the nerve lemma.

**15.24, p. 270 (more general, encoding).** The complex may be infinite; the covering is by finitely many
nonempty subcomplexes. The condition is stated for nonempty sets of indices and for every integer `k`. The
vertices are the elements of a type in the lowest universe.

**15.25, p. 271 (restricted).** The spaces `X = A ∪ B` and `Y = C ∪ D` are assumed to be normal. The text has
no condition on the spaces; its proof uses the projection lemma, which is stated for paracompact spaces. A map
from the circle to a space with finitely many points satisfies the other assumptions and is not a homotopy
equivalence (`theorem_15_25_example`), so that a condition on `Y` is needed. This restriction is confirmed by
the maintainer.

**15.25, p. 271 (addition).** The statement is also proved for coverings with an arbitrary index set, for
paracompact Hausdorff spaces and for CW complexes with coverings by subcomplexes.

**15.25, p. 272 (encoding).** The two nerve diagrams are written over the nerve of the first covering, which
is the nerve of the second one (`theorem_15_25_nerve`). The composition is stated for coverings with an
arbitrary index set; the case of two sets is that of an index set with two elements.

**15.26, p. 271 (reading).** "It holds for cofibrations" is read as follows: `A`, `B` are closed in `A ∪ B`,
`C`, `D` are closed in `C ∪ D`, and the inclusions `A ∩ B → A` and `C ∩ D → C` are cofibrations. This reading
is confirmed by the maintainer.

**15.27, p. 271 (reading).** The map is assumed to restrict to homotopy equivalences on all intersections of
at least one member. For open coverings the spaces are assumed to be normal, which holds for paracompact
Hausdorff spaces. For closed coverings all intersections of at least one member are assumed to be
cofibrations. The open case is proved by a comparison with the closed case instead of the induction of the
book. This reading is confirmed by the maintainer.

**15.28, p. 272 (reading, more general).** `Q` is finite, as in the proof, which is by induction on `|Q|`; `P`
may be infinite. The finiteness of `Q` is confirmed by the maintainer. In the proof of the fact, `A_{≤x}` and
`Q_{≤x}` are read as `A_{≥x}` and `Q_{≥x}`.

**16.1, p. 275 (reading).** The book sets `𝒞₋₁ = 0` in addition to `𝒞ₜ₊₁ = 0`. Here `𝒞ⱼ = 𝒞` for `j < 0` and
`𝒞ⱼ = 0` for `j > t`, as the formulas (16.3), (16.6) and (16.7) require for small `p`. This reading is
confirmed by the maintainer.

**16.1, p. 275 (more general).** Cochain complexes have degrees in `ℤ` and consist of modules over an
arbitrary ring. A filtration has an index in `ℤ`, and a finite one runs between any two integers. The library
also has the forms for degrees in `ℕ`, for chain complexes, and for increasing filtrations of chain complexes,
with the homological indexing `E^r_{p,q}`.

**Section 16.1, cell complexes, p. 276 (encoding).** The statements on cell complexes have two forms. In one
of them a cell complex is a CW complex; in the other one it is a simplicial set, with its nondegenerate
simplices as cells, as for triangulated spaces and nerves of acyclic categories. For a simplicial set `C*(X,
A)` consists of the functions on the simplices that are zero on the degenerate simplices and on `A`;
`cellCochainsHomologyEquiv` in the library identifies its cohomology with that of `X`. The spectral sequence
of a simplicial set is not compared with that of the CW complex given by its realization.

**16.1, p. 276 (encoding, CW complexes).** A CW complex is a closed subset of a Hausdorff space with a CW
structure (`CWComplex` of Mathlib). The cellular chains are the groups `Hₙ(Xⁿ, Xⁿ⁻¹; R)` with the `n`-cells as
basis, and the cochains are the homomorphisms to an `R`-module `M`. They correspond to the functions on the
`n`-cells (`cwCochainsEquiv`), and `C*(X, A)` consists of the functions that take the value `0` on all cells
of `A`, as in the book. The coefficient ring is commutative, and the spaces, the ring and the module are in
one universe. A filtration is a family of subcomplexes `Xᵢ`, `i ∈ ℤ`, increasing in `i`, with `X₋₁ = ∅` and
`Xₜ = X`. It need not be strict.

**16.2, p. 276 (encoding, simplicial sets).** In the form for simplicial sets the map is a map of simplicial
sets. Then the preimages of subcomplexes are subcomplexes.

**Section 16.2, (16.2)–(16.7), pp. 278–279 (encoding).** `Z_n^{p,q}` and `B_n^{p,q}` are indexed by `p` and
the total degree `p + q`. The conventions of the book for `n = -1` follow from the formulas (16.2) and (16.3).
The tableaux are the pages of the spectral sequence of TauCeti, with the page `E_0` added; `display_16_6`
states that they have the description of the book.

**Section 16.2, `E_∞`, p. 280 (encoding).** The stable tableau is given by the tableaux `E_n` with `n > t`;
`stabilization` identifies their entries with `Z_∞^{p,q} / (Z_∞^{p+1,q-1} + B_∞^{p,q})`.

**Section 16.2, extension problems, p. 280 (reading).** The short exact sequences are stated as `0 → F^{p+1}
H^d → F^p H^d → E_∞^{p,q} → 0`, in agreement with (16.10). In the sequence printed for `F^{t-1} H^d` this
makes `E_∞^{t,*}` the submodule and `E_∞^{t-1,*}` the quotient. This reading is confirmed by the maintainer.

**Section 16.2, the case `t = 1`, p. 280 (encoding).** The differential `d_1` is described on representatives,
`[x] ↦ [∂* x]`, which is the rule for the connecting homomorphism. The identification with the connecting
homomorphism of a long exact sequence as a morphism is not stated.

**16.2, p. 276 (reading, CW complexes).** A "cell map" is read as a continuous map that maps every open cell
into an open cell (`IsCellMap`); the dimension of the cell can change. For such a map the sets `Xᵢ = φ⁻¹(Yᵢ)`
are subcomplexes. For a cellular map, in the sense that skeleta are mapped into skeleta, the preimage of a
subcomplex need not be a subcomplex: `cellular_preimage_not_subcomplex` gives a cellular map of the circle to
itself for which the preimage of the vertex consists of two points, one of them inside the edge. This reading
is confirmed by the maintainer.

**16.2, p. 276 (addition, CW complexes).** `preimage_subcomplex_iff`: the preimage of a subcomplex `A` is a
subcomplex if and only if every open cell is mapped into `A` or into the complement of `A`. The library form
`cwPullback` of the pullback needs this condition only for the subcomplexes `Yᵢ` of the filtration.

**16.2, (16.8), (16.9), p. 279 (addition, CW complexes).** The tableau `E₁` is given in two forms: the
cellular cohomology of the relative CW complex `(X_p, X_{p-1})`, and the singular cohomology of the pair.

**16.4, p. 283 (addition).** The theorem is also proved for filtered cochain complexes, and for simplicial
sets with filtrations by subcomplexes and maps of simplicial sets.

**16.4, p. 283 (reading).** Cochains are contravariant, so a map `φ : X → X̃` gives a morphism from the
spectral sequence of `X̃` to that of `X`, and isomorphisms `H^d(X̃) → H^d(X)`. The morphism is characterized
by its values on the classes of cochains. This reading is confirmed by the maintainer.

**16.4, p. 283 (reading, CW complexes).** A map `φ : X → X̃` induces a morphism from the spectral sequence of
`X̃` to that of `X`, and `H*(X̃) → H*(X)`, as in the version for simplicial sets. In (1) the morphism is
characterized by its values on the classes of cochains. "Including `s = ∞`" is covered by all finite `s ≥ n`,
since for a finite filtration `E_∞` is `E_s` for large `s`. This reading is confirmed by the maintainer.

**16.4, p. 283 (addition, CW complexes).** The isomorphism of part (2) is proved for the cellular cohomology
groups and for the singular cohomology groups. The second form uses that the isomorphism between them is
natural for cellular maps, with coefficients in an arbitrary module
(`TopComb.cwAbsoluteCohomologyIso_hom_naturality`).

**Section 16.4.1, p. 284 (encoding).** The set `J` and the function `f` are given by one weight function `w :
PivotFunction K`, with `w = f` on `J` and `w = 0` outside `J`; `pivot_function_of_data` is the translation.
The values of `f` are at least `1`, so that the chains without an object in `J` are exactly the chains of
weight `0`; the formula (16.13) uses this.

**Section 16.4.1, p. 284 (reading).** "A morphism between `x` and `y`" is a morphism between different
objects.

**Section 16.4.1, (16.11), p. 284 (reading).** The cochain complexes of the links are the augmented ones, with
one term for the empty simplex: the vertex `vᵢ` itself is a cell of `X` outside `Y` and corresponds to the
empty simplex of its link. For example, for a point `X` and `Y = ∅` the link is empty. The subtrisp `Y`
contains every simplex whose vertices all belong to `Y`. The isomorphism is given by cochain maps with signs,
over every ring and for every module of coefficients. For infinitely many vertices the direct sum is a
product. This reading is confirmed by the maintainer.

**Section 16.4.1, (16.12), p. 284 (reading).** The cohomology of the links is reduced cohomology, as in the
formula for the Whitney cohomology groups on p. 285, and `lk a` is the link in `Δ(S_a ∪ {a})`, since `a` is
not an object of `S_a`. The same holds for (16.16). This reading is confirmed by the maintainer.

**Section 16.4.1, (16.13), p. 285 (addition).** The entries `E₁^{0,q}` with `q < 0` vanish.

**Section 16.4.1, (16.14), p. 285 (reading).** The Möbius functions of the summands are those of `S_a ∪ {a}`,
and `s` and `t` do not belong to `J`. This reading is confirmed by the maintainer.

**Section 16.4.1, (16.14), p. 285 (misprint).** The initial object is `s` and the terminal object is `t`, as
in Proposition 16.5, so the two factors are the values at the morphisms `s → a` and `a → t`; the page has them
from `a` to `s` and from `t` to `a`. This classification is confirmed by the maintainer.

**Section 16.4.1, (16.14), p. 285 (proof).** The formula is proved directly, by dividing the chains from `s`
to `t` according to their pivots. The book obtains it from Proposition 16.5.

**Section 16.4.1, (16.15), p. 285 (reading, more general).** The sum is over the elements `a ≠ 1̂`. The
formula holds for every `x ≠ 0̂` and for values in any ring.

**Section 16.4.1, (16.15), p. 285 (proof).** The formula follows from the form of Weisner's theorem in the
library TauCeti. The book obtains it from (16.14).

**Section 16.4.1, (16.16), p. 285 (reading).** "Order-preserving" is strictly order-preserving, as the
condition on `f` requires.

**Section 16.4.1, Whitney cohomology, p. 285 (reading, more general).** The formula is proved for every finite
poset `P` and every strictly order-preserving function with values in `{1, 2, …}`; the filtration is that of
`Δ(P)` with `J = P`. If `P` has a least element `0̂`, the groups of interest are those of the open intervals
`(0̂, a)`; for this case the statement is given for the poset `P ∖ {0̂}` (`whitney_cohomology_orderBot`). A
summand for `a = 0̂` would be one copy of the coefficients in degree `0`.

**16.5, p. 286 (reading).** The objects `s` and `t` are different, as in Theorem 10.26. The entries of the
tableau `E_n` are finitely generated and only finitely many of them have positive rank, so that the sum in
(16.17) is defined. For the spectral sequence of a finite filtration by subcomplexes these conditions are not
needed as hypotheses (`proposition_16_5_cell_filtration`). This reading is confirmed by the maintainer.

**16.5, p. 286 (more general).** The coefficients are a Noetherian ring with the rank–nullity property, for
example a field or `ℤ`.

**16.6, p. 286 (reading).** The vanishing is stated for `H^d(Δ(C))` over every ring, and for `H_d(Δ(C))` over
a field. Over `ℤ`, `H^d = 0` does not imply `H_d = 0`; for the real projective plane and `d = 1`, `H^1 = 0`
and `H_1 = ℤ/2`. This reading is confirmed by the maintainer.

**16.6, p. 286 (encoding, more general).** Convergence is the data `SpectralSequence.Convergence`: a finite
filtration of the cohomology and isomorphisms of the stable entries with its graded pieces. The coefficients
are a Noetherian ring whose ranks are additive in short exact sequences, for example a field or `ℤ`, and the
entries of the tableau `E_n` are finitely generated. The proofs of (16.18), (16.19) and of the vanishing do
not use the finiteness of `C`. In the library (`Ranks.lean`, `FilteredRanks.lean`) the bounds hold for every
convergent spectral sequence and for every finite filtration of a cochain complex.

**16.7, p. 287 (reading).** The Betti numbers `β_k(0̂, y)` are the reduced Betti numbers of the open
intervals, with `β_{-1} = 1` for an empty interval. The sums over `y ∨ x = 1̂` do not contain `y = 1̂`, as in
the proof, where `y` is an element of `J ⊆ P̄`. For the Boolean lattice with two atoms and `k = 1` the
inequality (16.23) needs this condition (`display_16_23_summand_top`). This reading is confirmed by the
maintainer.

**16.7, p. 287 (more general).** The element `x` is any element different from `0̂` and `1̂`, and the
statements hold for all `k ∈ ℤ`. An atom `x = 1̂` occurs only in the lattice with two elements; this case is
not included.

**16.7, p. 288 (proof).** The proof is that of the book. The function on `J` is the number of the elements of
`P̄` less than or equal to `a`, in place of a linear extension. The Betti numbers are defined by cohomology,
as in the introduction to Section 16.4.2; for nonempty intervals `interval_betti_homology` compares them with
the homology.

**Chapter 17, pp. 293–307 (encoding).** Graphs are Mathlib's simple graphs, so they have no loops. The
statements about loops, 17.1, 17.2 and 17.22–17.25, are given for a relation on the vertices. The set `[n]` is
`{0, …, n - 1}`. The chromatic numbers of graphs and hypergraphs are in `ℕ∞`; `χ_f` and `χ_c` are real
numbers.

**17.3, p. 295 (reading).** "Drawn in a plane without self-intersections" is the following condition. The
vertices are different points of `ℝ²`. An edge is a continuous path on `[0,1]` that joins the points of its
ends and is injective on the open interval `(0,1)`; its values on `(0,1)` are neither points of vertices nor
values of other edges on `(0,1)`. The paths are arbitrary continuous arcs; nothing is assumed about polygonal
or smooth arcs. A graph is planar if it has such a drawing. The regions are the connected components of the
complement of all vertices and edges, the unbounded one included.

**17.3, p. 295 (encoding).** A graph with loops and multiple edges is a map `ends : E → Sym2 V` from the edges
to the unordered pairs of vertices. The proof in the text mentions loops, and the proof of 17.5 mentions
multiple edges. "Nonempty and connected" is the predicate `Connected` for the simple graph `edgeGraph ends`,
in which two different vertices are adjacent if they are the ends of an edge. The formula (17.1) is stated in
`ℤ`, together with the finiteness of the set of regions.

**17.3, p. 295 (another proof).** The proof in the text is by induction on the number of edges, with the
Jordan curve theorem. Here the number of regions is computed with Alexander duality: the complement of a
compact set `K` in the plane has `rank Ȟ¹(K) + 1` components if `Ȟ¹(K)` is finitely generated, and the Euler
characteristic of the Čech cohomology of the drawing is `|V| - |E|`. The Jordan curve theorem is not used.

**17.3, p. 295 (more general).** For a finite graph with `c` components the formula is `|V(G)| + |R(G)| -
|E(G)| = c + 1`.

**17.4, p. 295 (restricted).** The graph is finite and nonempty, as in 17.3. The proof in the text applies the
formula (17.1), which is stated for connected graphs; here the formula with `c` components is used, and the
lemma holds for all nonempty finite planar simple graphs.

**17.4, p. 296 (misprint).** A region is bounded by an edge if an interior point of the edge lies in the
closure of the region. An edge that lies in no cycle borders only one region. So the first equality in `2
|E(G)| = ∑ s(r) ≥ 3 |R(G)|` is used as the inequality `2 |E(G)| ≥ ∑ s(r)`. That every region is bordered by at
least three edges is proved if there are two regions or more, and `2 |E(G)| ≥ 3 |R(G)|` if there are two edges
or more. In the proof of the text, where all valencies are at least 6, both conditions hold. This
classification is confirmed by the maintainer.

**17.4, p. 296 (addition).** The inequality is given directly: `|E(G)| ≤ 3 |V(G)| - 6` for a finite planar
simple graph with at least three vertices. It holds for the minors of planar graphs as well. It follows that
`K₅` is not planar; the analogous bound `2 |V(G)| - 4` for graphs without triangles shows that `K_{3,3}` is
not planar.

**17.5, p. 296 (more general).** The graph may be infinite. The infinite case follows from the finite one by
the theorem of de Bruijn and Erdős.

**17.5, pp. 296–297 (another proof).** The text recolours the vertices along a path of alternating colours and
uses the Jordan curve theorem. Here, for a vertex `x` with five neighbours, two neighbours that are not
adjacent are chosen; they exist since `K₆` has more than `3 · 6 - 6` edges. The two edges from `x` to them are
contracted, the smaller graph is coloured, and `x` receives a colour that its neighbours do not have. The
induction runs over the minors of a fixed planar graph, for which the bound for the number of edges is proved
without a drawing of the contracted graph.

**17.7, p. 297 (encoding).** A minor of `G` is described by its branch sets: pairwise disjoint vertex sets
that induce nonempty connected subgraphs of `G`, one for each vertex of `H`, with an edge of `G` between two
of them for every edge of `H`. The conjecture is a definition `conjecture_17_7`, for finite simple graphs. It
is proved that its two forms are equivalent. The text after the conjecture is formalized for `χ(G) = 1` and
`χ(G) = 2`.

**17.7, p. 297 (misprint).** In "The Hadwiger conjecture is trivial for `H(G) = 1`" the condition is read as
`χ(G) = 1`, as in the next two sentences. This classification is confirmed by the maintainer.

**17.8, p. 298 (reading).** The graph is finite with at least one vertex: the minimum is over positive `n`,
and `χ = 0` for the graph without vertices. This reading is confirmed by the maintainer.

**17.12, p. 299 (reading).** With the condition `n ≥ 2k` the infimum is stated for graphs with an edge. The
definition used for all graphs is without this condition (`definition_17_12_all`). For a graph with an edge
the two agree, and without the condition 17.15 and 17.16 include graphs without edges. This reading is
confirmed by the maintainer.

**17.13 and 17.16, pp. 299–300 (more general).** The graph may be infinite. In 17.14 and 17.15 it is finite.
For an infinite graph without a colouring by finitely many colours both numbers are `0` in Lean, the infimum
of the empty set. The restriction of 17.14 and 17.15 to finite graphs is confirmed by the maintainer.

**17.15 and 17.18, pp. 300–301 (addition).** The rational minimum in 17.15 (p. 300) and the minimum in the
definition of `χ_c` for finite graphs with an edge are proved. The library also has `ω(G) ≤ χ_f(G)`, `|V| ≤
α(G) χ_f(G)` with equality for vertex-transitive graphs, `χ_f(KG_{n,k}) = n / k`, `χ_f(G) ≤ χ_c(G)`, and
`χ_f(R_{n,k}) = χ_c(R_{n,k}) = n / k`.

**17.18 and 17.20, pp. 300–301 (reading).** `G` has at least one edge; it may be infinite. The remark `χ(G) -
1 < χ_c(G) ≤ χ(G)` after 17.20 is for finite graphs with an edge. This reading is confirmed by the maintainer.

**17.22 (1), p. 302 (encoding).** That `Δ(N)` is an antipodal map for `K_n` is stated in three parts: `N(A)`
is the complement of `A`; `Δ(N)` is an involution without fixed points of the whole realization; and the
affine map `A ↦ 1_A - |A| / n` to the hyperplane of coordinate sum `0` in `ℝ^n` changes `Δ(N)` into `x ↦ -x`.
For `K_3` the subdivision is identified with the cycle on six vertices, and `Δ(N)` with `i ↦ i + 3`. That the
affine map is an embedding is not stated.

**17.23 and 17.25, pp. 302–303 (encoding).** `Im(Δ(N))` is the image of the map of the realization of the
barycentric subdivision, with the action of `ℤˣ` in which `-1` acts by `Δ(N)`. The set of vertices is finite.

**17.26, p. 303 (restricted).** `G` is a finite simple graph. For `k = -1` the assumption is that `N(G)` is
nonempty. The proof is by the library's box complex, not by `Bip(G)`. This restriction is confirmed by the
maintainer.

**17.27, p. 304 (more general).** `X` is any topological space with a continuous involution.

**17.28, p. 304 (reading).** The numbers satisfy `k ≥ 1` and `n ≥ 2k`. The closure operator maps a face `Σ` to
the set of all `k`-element subsets of `⋃ Σ`; its image is isomorphic to the poset of the sets `S` with `k ≤
|S| ≤ n - k`. This reading is confirmed by the maintainer.

**17.28, p. 304 (addition).** The number of the spheres is `∑ C(m, k - 1) · C(m - k, n - 2k)` over `k ≤ m <
n`. For `n = 2k` the complex consists of `C(2k, k)` points, and the number is `C(2k, k) - 1`.

**17.28, p. 304 (another proof).** The homotopy type is derived from the matching on the cubical Kneser
complex (p. 306) in place of the rank selection in the Boolean lattice. The collapse of the barycentric
subdivision to the order complex of the sets `S` with `k ≤ |S| ≤ n - k`, the first step of the proof in the
book, is also proved.

**17.29, p. 305 (encoding).** The cubical Kneser complex is given as a subcomplex of the cube `[0, 1]ⁿ`: a
pair `(S₁, S₂)` is the face with the coordinates in `S₁` equal to `1` and those in `S₂` equal to `0`. Its
poset of cells is isomorphic to `P_{n,k}`.

**17.29, pp. 305–306 (misprint).** The dimension of the complex, of the critical cells and of the spheres is
`n - 2k`, as in 17.28, where the text of Section 17.3.4 has `n - k`. It is attained by the pairs with `|S₁| =
|S₂| = k`. This classification is confirmed by the maintainer.

**17.29, p. 306 (reading).** The function `φ(S₁, S₂) = m`, the largest element not in `S₂`, has values in `{k,
…, n}`, so the chain `Q` is `n > n - 1 > ⋯ > k`. In Lean the ground set is `{0, …, n - 1}`, and the acyclicity
is proved with one order-preserving measure for all stages. This reading is confirmed by the maintainer.

**17.29, p. 306 (addition).** The critical cells are determined: one vertex `({1, …, k}, {k + 1, …, n})`, and
the pairs with `|S₁| = |S₂| = k`, `m ∈ S₁`, and the largest `t < m` not in `S₁` exists and belongs to `S₂`.
Their number is the sum given for 17.28, so the complex is a wedge of this number of spheres of dimension `n -
2k`.

**17.32 and 17.33, p. 307 (encoding).** Hypergraphs are Mathlib's `Hypergraph`. A hyperedge is not
monochromatic if it contains two vertices of different colours. The hyperedges of `KG^r_{n,k}` are sets of `r`
pairwise disjoint `k`-subsets, where the book has `r`-tuples.

**18.1, p. 309 (reading).** The set `A` in `Hom_M(A, B)` is finite. The complexes `Hom(T, G)` are of the form
`Hom_M` if `T` has no loops, and `proposition_18_1_hom` has this hypothesis; for `T = K₁°` and the 4-cycle
with loops at all vertices, `Hom(T, G)` is the hollow square, which is not a prodsimplicial flag complex
(`proposition_18_1_loops`). This reading is confirmed by the maintainer.

**18.1, p. 309 (encoding).** An isomorphism of polyhedral complexes is an isomorphism of the posets of cells.
It is given on the vertices of the cells by the isomorphism of the 1-skeletons, and it preserves dimensions.

**18.2, p. 311 (proof).** The text proves the statement without the action and refers to Csorba and to
Živaljević for the full one. Here the full statement is proved. The graph is the graph `G_{Bd X}` of the text.
In place of the nerve theorem for closed stars, the inclusion of `Bd X` in the neighbourhood complex has an
explicit homotopy inverse, which uses the cone points `∩ A_i` and `∪ A_i` of the text (in the form of an
intersection or a smallest comparable face). The map `c ↦ (c, γc)` from the chains of faces to `Bip(G)` is
equivariant and a homotopy equivalence, and the equivariant Whitehead theorem for free actions gives the
inverse.

**18.2, p. 311 (reading).** "Free" means that the action on the realization is free. This holds if and only if
the generator maps no simplex to itself (`section_18_1_2_free`); freeness on the vertices alone is not
sufficient. The empty complex is allowed. The graph has the vertex set `Fin n` and no loops. The space of
`Bip(G)` is `Hom(K₂, G)` with the exchange of the vertices of `K₂`; `section_18_1_2_bip` identifies this
action with `(A, B) ↦ (B, A)` on the subdivision of `Bip(G)`. This reading is confirmed by the maintainer.

**18.3, 18.17, 18.19, 18.22, pp. 313–325 (encoding).** The barycentric subdivision `Bd` of a complex is the
order complex of its poset of cells, and simple homotopy type is stated for these order complexes. For finite
graphs `section_18_3_realization` identifies the realizations of these order complexes with the spaces `Hom(T,
G)`. In 18.22 (2) the collapse is one of the complex of cells itself, by elementary collapses that remove two
cells `τ ⋖ σ`.

**18.3, 18.17, 18.19, 18.22, pp. 313–325 (reading).** The graphs are finite in the statements on collapses and
simple homotopy type. The homotopy equivalences in (18.8), 18.22 and 18.24 are proved also for infinite
graphs, in (18.8) for finite `H` and in 18.24 for a finite forest and any graph `G`. This reading is confirmed
by the maintainer.

**18.3, p. 313 (proof).** The library proves 18.3 with the projection `(A, B) ↦ A` from the cells of `Bip(G)`
to the simplices of `N(G)`, whose fibres are collapsible, in place of the crosscut argument.

**Section 18.3, pp. 315–319 (encoding).** `Hom(T, G)` is the poset of cells `HomCell`, and as a space the set
`HomSp` of families of convex combinations. For finite graphs `section_18_3_realization` identifies the space
with the realization of `Δ(ℱ(Hom(T, G)))`. The graph `G` is finite in all statements on spaces, `T` is finite
in the statements on `Δ(ℱ(Hom(T, G)))` as a homeomorphic space and on skeleta, and graphs on spaces have
vertices in `Type`.

**Section 18.3, pp. 315–318 (reading).** A map of Hom complexes is polyhedral if it sends every closed cell
onto a closed cell and is linear on it, and cellular if it preserves the skeleta.

**Section 18.3.1, p. 315 (reading).** `φ^T` is the polyhedral map, which pushes convex combinations forward.
For injective `φ` it equals the simplicial map `Δ(f)` of the subdivisions, and in general the two maps are
homotopic. No choice of maps from the subdivisions to the spaces makes them equal for all `φ`
(`HomSp.not_exists_natural_map` in the library).

**18.4, p. 316 (reading).** "Meridian": the image is the set of points at which the vertex 4 has the same
weight in both coordinates, and its complement consists of two nonempty open sets that the involution of `K₂`
exchanges.

**18.7 (1), p. 316 (reading).** The reflection is described by its order and its two fixed points, the
barycenters of two disjoint sides that the involution of `K₂` exchanges.

**18.11, p. 318 (reading).** `φ` acts as `(φ⁻¹)_G`, since `φ ↦ φ_G` reverses the order of compositions.

**18.12, p. 318 (more general).** `γ` can be any homomorphism `T → T`.

**After 18.12, p. 318 (reading).** For the action of `ℤ₂` the automorphism `γ` is an involution. The
reflection of `C_{2r+1}` has `r ≥ 1`, that of `C_{2r}` has `r ≥ 2`; the latter flips exactly the edges `{0,
1}` and `{r, r + 1}`.

**18.16, p. 319 (reading).** "The set maps compose accordingly" means `f ∘ φ ∈ M'` for all `φ ∈ M`, and `φ ∘ g
∈ M'` for all `φ ∈ M` with `g` injective. For `g` that is not injective the induced map of cells need not
exist (`remark_18_16_not_injective`). The remark is proved for the posets of cells: functor laws, exchange
law, isomorphisms and the statement on fixed cells. For the points see `ProductComplex.pointMap`,
`ProductComplex.pointComap` in the library. The condition that `g` is injective is confirmed by the
maintainer.

**(18.5), second formula, p. 320 (reading).** `G` is connected and has an edge or a loop. For connected graphs
without loops this means `G ≠ K₁`; the graph `K₁°` with one loop is allowed, and the empty graph is excluded.
This reading is confirmed by the maintainer.

**18.17, 18.19, pp. 320–322 (encoding).** `Hom(G, H) × Hom(G, K)` is given by the product of the two posets of
cells; `display_18_6` has the product of the two spaces.

**Section 18.4.3, p. 323 (addition).** The map of spaces given by `Δ(ξ)` is homotopic to the map `(x · y)_v(u)
= ∑_w x_v(w) y_w(u)`.

**18.20, p. 323 (reading).** The statement that the folding map is a homomorphism if and only if `G - v` is a
fold is proved for a vertex `v` without a loop. For a vertex with a loop it needs this condition: for the
graph with two vertices with loops and no other edge, the map to one vertex is a homomorphism, and `N(v) ⊄
N(u)` (`definition_18_20_loops`). This reading is confirmed by the maintainer.

**18.21, p. 323 (reading).** "Folds to" means a finite sequence of folds. The tree and the forest are finite
and have no loops, and the complement of a forest has no loops.

**18.22, p. 324 (reading).** The strong deformation retraction `i_H` is a retraction onto `Hom(G - v, H)`
embedded by the folding homomorphism, that is, the cells `η` with `η(v) = η(u)`.

**18.23, p. 324 (reading).** `n ≥ 1` in the statements on spheres, and `𝕊^{-1}` is empty. The sphere `𝕊^{n-2}`
is the unit sphere of `ℝ^{n-1}`. In (2) the components with one vertex contribute contractible factors, and a
forest without edges gives the empty product, a point. This reading is confirmed by the maintainer.

**18.23 (1), p. 324 (more general).** The map induced by an edge is a homotopy equivalence for every finite
graph `H` in place of `K_n`, also with loops, and for every `n ≥ 0`.

**Chapter 19, pp. 327–341 (restricted).** The graph `G` in the second argument of `Hom` is a finite simple
graph; the book has arbitrary graphs (without loops) in 19.1, 19.4, 19.5, 19.12, 19.15 and 19.18.
This restriction is confirmed by the maintainer.

**Chapter 19, pp. 327–341 (encoding).** `Hom(T, G)` is the space of families of probability vectors on the
vertices of `G`, indexed by the vertices of `T`, whose supports at adjacent vertices are completely joined
(`HomComplex.HomSp`), with the subspace topology of the product. The height of the empty space is `⊥`,
chromatic numbers are in `ℕ∞`, and `ϖ₁^k` is `Z2.w₁Power`, with `ϖ₁^0 = 1`.

**19.1, 19.2, pp. 327–328 (more general).** `T` is any relation on any set, so it may be infinite, have
loops or be directed; the assumption `m ≥ 1` is not needed. In 19.3–19.7 `T` is any simple graph.

**19.3, p. 328 (reading).** The equation `h(Hom(T, K_n)) = n - χ(T)` is stated as `h + χ(T) = n`, so it
includes that `Hom(T, K_n)` is nonempty, and `χ(T)` is required to be finite.
This reading is confirmed by the maintainer.

**19.4, p. 328 (reading).** For empty `Hom(T, G)`, where the book does not define the height, the left
side is `⊥`.

**19.5, p. 328 (reading).** The inequality is required for those `G` for which `Hom(T, G)` is nonempty:
with `conn ∅ = -2` it would otherwise not hold for `G` with `χ(G) ≤ χ(T) - 2`.
This reading is confirmed by the maintainer.

**19.6, p. 329 (reading).** An equivariant homomorphism `A → T` gives `h(Hom(T, K_n)) ≤ h(Hom(A, K_n))`;
the two inequalities are used in this direction. The statement is that of the book.

**19.8, p. 329 (encoding).** The boundary complex is given by the poset `polytopeProperFaces` of the nonempty
proper exposed faces, and its space is the relative boundary of the polytope in `ℝ^{n+1}`. The isomorphism of
polyhedral complexes is stated twice: as an isomorphism of posets, and as the homeomorphism `(x, y) ↦ x - y`,
which is the restriction of a linear map on every cell and maps closed cells onto faces.

**19.8, pp. 329–330 (reading).** The poset of the cells of `Bip(K_{n+1})` is isomorphic to the poset of the
proper faces of `Δⁿ + (-Δⁿ)` itself, with the same order: `(A, B)` corresponds to the face on which a linear
functional is maximal, where `A` is the set of the maxima and `B` the set of the minima of its coefficients.
For `n = 2` both are hexagons. For `n = 3` the poset has `12` minimal and `14` maximal elements, as the
cuboctahedron has `12` vertices and `14` facets, and it is not isomorphic to its dual
(`proposition_19_8_not_selfDual`). The proof in the book works with the zonotope `M_n` and the opposite poset
`F(Bip(K_{n+1}))^op ≅ F(M_n)`, which gives the boundary complex of the dual polytope `M_n^*`; the proof here
uses the linear functionals on `Δⁿ + (-Δⁿ)` directly. This reading is confirmed by the maintainer.

**19.8, p. 330 (misprint).** The cells of `Bip(K_{n+1})` in the proof are pairs of disjoint nonempty subsets
of `[n + 1]`, where the text has `Bip(K_2)` and subsets of `[n]`. This classification is confirmed by the
maintainer.

**19.8, p. 329 (addition).** The numbers of minimal and maximal cells, `(n + 1) n` and `2^{n+1} - 2`.

**19.9, p. 331 (encoding).** The complexes `X_1, …, X_t` have the same set of vertices, in place of isomorphic
sets of vertices.

**19.10, p. 331 (more general).** The statement includes `m = 0`, where the complex is a point. The empty
wedge, for `m ≤ 1`, is a point, and a wedge of `n! - 1` spheres of dimension `0` has `n!` points. The
connectivity of `Hom(K_m, K_n)` comes from the library theorem on deleted products of simplices.

**19.10, p. 331 (addition).** The number of spheres is determined by the homotopy type
(`theorem_19_10_count`).

**19.11, p. 332 (encoding).** `f(m, n)` is `homCompleteCount m n`, defined by (19.3) and the boundary values.
That it is the number of spheres is Theorem 19.10 together with `theorem_19_10_count`. The formulas (19.5) and
(19.6) are identities of integers.

**19.11, p. 332 (encoding).** The generating functions are formal power series over `ℚ`, and the quotients are
products with the inverse series; the library has the identities over `ℤ` with the denominators multiplied
out. The sum for `F_m` starts at `n = 0`, with `f(m, 0) = 0`; `SF_0 = 1`.

**19.11, p. 333 (more general).** The recurrence (19.7) is stated for all `m, n ≥ 1`; in the book it is stated
for `n > m ≥ 2`. The Euler characteristics are computed from a signed count of the cells.

**19.12, p. 334 (reading).** The exponent `k` is a natural number; the book allows `k = -1`, for which the
power `ϖ₁^k` is not defined.
This reading is confirmed by the maintainer.

**19.12, p. 334 (more general).** The involution of `K_n` is any one that flips an edge.

**19.13, p. 334 (more general).** The height is computed, `h(Hom(C_{2r+1}, K_n)) = n - 3`, and
`h(Hom(C_{2r+1}, G)) + 1 ≤ h(Hom(K₂, G))` holds for every finite graph `G`
(`HomComplex.ht_oddCycle_add_one_le` in the library). The library statement holds for every connected
graph with an involution that flips an edge and fixes a vertex (`HomComplex.ht_add_one_le_of_fixed`).

**19.13, p. 334 (encoding).** The proof is not that of the book: the map `Hom(C_{2r+1}, G) → Hom(K₂, G)`
given by the flipped edge is homotopic to a map that is invariant under the involution, and the transfer
sequence of the double cover lowers the power of `ϖ₁`.

**19.14, p. 336 (reading).** The lemma is stated for `r ≥ 1` and `n ≥ 3`, as in Theorem 19.13. For `n = d + 3`
the cells of dimension `n - 3` and `n - 2` are the cells of dimension `d` and `d + 1`. This reading is
confirmed by the maintainer.

**19.14, p. 335 (encoding).** The coboundary `∂S` is the set of the cells with an odd number of facets in `S`.
It agrees with the sum of the sets `{τ | τ ⊃ σ}` and with the coboundary modulo `2` of the cellular cochains
of `Hom(r, s)`.

**19.16, 19.17, pp. 338–340 (more general).** `X` is any nonempty Hausdorff space with a free continuous
involution and finite height; no cell structure is assumed.

**19.16, p. 338 (encoding).** Reduced cohomology is the quotient of `Hⁿ(X; ℤ₂)` by the classes pulled back
from a point; in 19.17 and 19.18 reduced homology is the kernel of the map to the homology of a point.

**19.18, pp. 340–341 (reading).** `d ≥ -1` is an integer and `Hom(T, G)` is assumed nonempty, which is the
vanishing of the reduced homology in degree `-1`.
This reading is confirmed by the maintainer.

**Section 19.3.4, p. 341 (reading).** The "best value of `d`" is the largest `d ≥ -1` with `H̃_i(Hom(T, G);
ℤ₂) = 0` for all `i ≤ d`, for nonempty `Hom(T, G)`, and the bound given by the test is `d + 1 + χ(T)`. The
library defines `homologyTestBound T G` with values in `ℕ∞` as the supremum of these numbers. It is `0` if
`Hom(T, G)` is empty, a case that the book does not discuss, and `⊤` if all reduced homology groups vanish.
The second case does not occur for Stiefel–Whitney test graphs `T` and finite `G` (`exists_largest_degree`).
This reading is confirmed by the maintainer.

**Section 19.3.4, Example 2, p. 341 (more general).** The attached path has length `l + 1` with `l ≥ 4`, as in
the book. In the library the statements on `χ(G)` hold for `l ≥ 1`, and those on `Hom(K₃, G)` for `l ≥ 3`.

**Section 19.3.4, Example 2, p. 342 (encoding).** `Bip(G) ≃ S² ∨ S¹ ∨ S¹` is proved by removing one maximal
cell for each sphere and contracting the remaining complex, without a distinction between odd and even `l`.
That `Hom(C₅, G)` is connected is proved with a criterion for the pentagon, and not from `Hom(C₅, K₄) ≅ ℝP³`.

**Section 19.3.4, Example 3, p. 343 (encoding).** The vertices `aᵢ`, `bᵢ`, `cᵢ`, `dᵢ` are the pairs `(0, i -
1)`, …, `(3, i - 1)`. The link of the vertex `v₁` is described by the cells of `Bip(G)` that contain `v₁`. The
step that `Bip(G)` arises from `Bip(G')` by attaching two cones is not a separate statement.

**Section 19.3.4, Example 3, p. 344 (more general).** The book states that `Bip(G)` is simply connected, with
the verification omitted, and that `H̃₂(Bip(G); ℤ₂) ≠ 0`. Here `Bip(G) ≃ S²` is proved, and `Bip(G') ≃ S¹`.

**Section 19.3.4, Example 3, p. 344 (encoding).** That `Hom(C₅, G)` is connected is proved after folding `G`
to a graph with seven vertices, and not by the two cases of the book. In Case 1 of the book the vertex `y` can
also be `dⱼ`, for example in `(a₁, d₁, d₂, d₃, d₁)`; this vertex is joined to `(a₁, d₁, c₂, d₃, d₁)` by an
edge. The path of Figure 19.9 is `example_19_3_4_3_path`.

**19.19, p. 345 (reading).** In the book `t` is arbitrary. The part on `K₂` is stated for `t ≥ 1`. For `t = 0`
the graph `G` is the disjoint union of `G₁` and `G₂`, and the test with `K₂` gives the bound `2`
(`proposition_19_19_disjoint`). The part on `K₃` holds for all `t`. This reading is confirmed by the
maintainer.

**19.19, p. 345 (reading).** The graphs `G₁` and `G₂` are finite. The condition that the shortest path between
two of the identified vertices has at least three edges refers to the distance in the glued graph `G`, as in
the book. It is stated with `SimpleGraph.dist`, which is `0` for vertices in different components; for
connected `G₁` and `G₂` this case does not occur. This reading is confirmed by the maintainer.

**19.19, p. 345 (more general).** The condition `χ(G₁) ≥ χ(G₂)` is not needed; `χ(G₁), χ(G₂) ≥ 3` is used only
for the part on `K₂`, and that `G₂` has no triangles only for the part on `K₃`, which also does not need
connected graphs.

**19.19, p. 346 (encoding).** The proof of the book shows that `Bip(G)` is homotopy equivalent to the wedge of
`Bip(G₁)`, `Bip(G₂)` and `2t - 1` circles. The formal proof shows only what the bound needs: `Bip(G)` is
path-connected, and `H̃₁(Bip(G); ℤ₂) ≠ 0` by the Mayer–Vietoris sequence of two open sets whose intersection
is not connected.

**20.1, pp. 349–350 (encoding).** Graphs are symmetric relations with loops allowed (`LoopGraph`); the library
has the definitions for arbitrary relations. The simplices of the join `J(T, G)` are the nonempty finite sets
of pairs `(x, y)`, and also the functions `η` from `V(T)` to the finite subsets of `V(G)`, not all empty;
`definition_20_1_indexing` gives the bijection. A pair `(x, y)` with a loop at `x` and no loop at `y` is not a
vertex of `Hom₊(T, G)`.

**20.3, p. 350 (reading).** `Hom(T, G₊)` is a complex of products of simplices. The link of a vertex `φ` is
the simplicial complex with the vertices `(x, y)`, `y ≠ φ(x)`, in which a set `σ` is a simplex if the product
of the simplices spanned by `φ(x)` and the `y` with `(x, y) ∈ σ` is a cell. The two definitions of `Hom₊(T,
G)` then agree up to the inclusion `V(G) → V(G₊)`. This reading is confirmed by the maintainer.

**20.3, pp. 350–351, functoriality (reading).** A homomorphism `T → T'` that is not surjective on the vertices
can send a simplex of `Hom₊(T', G)` to the function with empty values. The contravariant map is therefore a
map of all functions `η`, the empty one included, and it maps simplices to simplices if the homomorphism is
surjective on the vertices. This reading is confirmed by the maintainer.

**20.5, p. 351 (more general).** The isomorphism is an equality of simplicial complexes on `V(T) × V(G)`, for
all graphs, finite or not, with or without loops.

**20.6, p. 352 (encoding).** The `n`-fold join is the join of a family of complexes on the disjoint union of
the vertex sets. The graph `T` can have loops; a looped vertex is not a vertex of `Ind(T)`.

**20.7, p. 352 (reading).** `G` is finite. The formula is proved for `V(G) ≠ ∅` and `Ind(T) ≠ ∅`, where the
dimension of `Ind(T)` is a natural number; `T` can be infinite. If `Ind(T)` or `V(G)` is empty, then `Hom₊(T,
G)` is empty (`proposition_20_7_empty`). The example `dim Hom₊(C_{2r+1}, K_n) = nr − 1` is for `r ≥ 1`, `n ≥
1`. This reading is confirmed by the maintainer.

**20.8, p. 353 (more general).** The statement holds for `m ≥ 2` and `n ≥ 1`; the book has `n ≥ 3`. For `m =
2` the cycle is the graph with two vertices and one edge.

**20.8, p. 353 (encoding).** The wedge of spheres is `TopCat.sphereBouquet (2^n) (nk - 1)`, and for `m = 3k ±
1` the sphere is the unit sphere of the Euclidean space of dimension `nk`.

**20.9, p. 353 (more general).** The coefficients are any commutative ring. `proposition_20_9_all_degrees`
gives the reduced cohomology in all degrees for `m, n ≥ 2`. The exceptional group, for `(m, n, i) = (7, 4,
7)`, is the ring of coefficients (`proposition_20_9_exception`).

**20.9, p. 353 (reading).** The degree `i` is an integer, so negative degrees are included in `i ≤ m + n - 4`.

**20.10 and (20.2)–(20.5), pp. 354–355 (more general).** The coefficients are a module over a commutative ring
instead of `ℤ₂`. For this the isomorphism (20.3) contains the signs `(−1)^{c(η)}` of 20.26, for the induced
order on each set `S`. The direct sums over the finite sets of the subsets `S` are written as products.
Proposition (20.3) is stated in each degree, together with the compatibility with the coboundaries and the
vanishing below the degree `p`.

**20.10, p. 355 (addition).** The spectral sequence converges: for `k ≥ |V(T)|` the entries `E_k^{p,q}` are
the graded pieces of a filtration of the cohomology of `Hom₊(T, G)`, and the cochain complex computes the
singular cohomology of the realization if `T` has no loops.

**(20.6), p. 356 (more general).** The formula is proved for all rings of characteristic `2`. In place of the
image of a class `σ ∈ H^q(Hom(T[S], G))` the components of the image of an arbitrary element of `E₁` are
given.

**(20.6) with signs, p. 356 (addition).** Over a commutative ring the component of `d₁(ξ)` for the set `S` is
`∑_{v ∈ S} (−1)^{|{u ∈ S : u < v}| + p + q + 1} i_v^*(ξ_{S ∖ v})` (`display_20_6_signs`), for the
identification of `E₁` by the maps `ρ*`.

**(20.10), p. 367 (reading).** `T` and `G` are finite, and `T` has at least one vertex. For the graph without
vertices the left side is `−1` and the sum is `0`. This reading is confirmed by the maintainer.

**20.11, p. 356 (encoding).** The vertices `1, …, m` are the elements `0, …, m - 1` of `Fin m`. In the
computations an arc picture `(S, A)` is the pair `(S, A_•)` of `S` and the set of the first vertices of the
marked arcs; `definition_20_11_equiv` is the bijection with the pairs of the definition, for `t ≥ 1`.

**(20.7), p. 356 (more general).** The coefficients are a module over any commutative ring. Independence of
the representatives holds without a sign if `x + x = 0` for all coefficients `x`, and in general up to a sign.

**(20.8), p. 357 (reading).** The statement on the page `E₁` in terms of `A_•` is for `|S| ≤ m - 2`, so that
`S ∪ {w}` is again a proper subset and carries an arc picture. For `|S| = m - 1` there are the form for
cochains and (20.19). This reading is confirmed by the maintainer.

**20.12, p. 357 (reading).** The statement is for `t ≥ 1` and for the columns `p ≤ m - 2`, that is, for the
sets `S ≠ V(C_m)`, for which arc pictures are defined. For `t = 0` the complex `A_0^*` is zero, since `Â` is
empty, while `E₂^{0,0}` is not zero. Formula (20.9) thus describes the second page for the subcomplex of the
simplices without full support; it agrees with that for `Hom₊(C_m, K_n)` for `p ≤ m - 3`. This reading is
confirmed by the maintainer.

**20.12, p. 357 (more general).** The statement holds for all coefficients, with the signs of Section 20.6.

**20.13, p. 358 (reading).** The condition on the distances is stated for the gaps: the path from the last
point of a set to the next point of the collection has at least the length `g`. For at least two sets and `g ≥
1` this is equivalent to the condition of the text on the distances of the elements of different sets
(`definition_20_13_distances`). For one set the gap is the path once around the circle. This reading is
confirmed by the maintainer.

**20.13, p. 358 (encoding).** `Φ_{m,n,g}` is given by its cubes, their dimensions and the facet relation. Its
chain complex, with coefficients for which signs do not matter, is given by the boundary operator that sums
over the facets; no geometric realization is constructed. In 20.15–20.20 the same complex is
`TopComb.TorusFront.CircularCell m n g`, given by the first points of the sets; the two descriptions
are compared in `definition_20_13_cells`.

**20.13, p. 358 (addition).** `definition_20_13_cells` compares the two descriptions of `Φ_{m,n,g}` in the
package. For `n ≥ 2` and `g ≥ 1`, and `m ≥ 2` or `g < n`, they have the same cells, the same dimensions and
the same facets. The number of points is written as `n = k + 1`. For `m = 1` the first description also has a
condition on the path around the circle, which is the reason for the hypothesis `g < n`.

**20.14, p. 359 (reading).** The statement is for `t ≥ 1` and `m ≥ 3`. It is an isomorphism, compatible with
the differentials, between the chains of dimension `k` and the elements of `A_t^p` for `p = m - t - k - 1`;
the functions on the cubes are used both as chains and as cochains, since there are finitely many cubes. This
reading is confirmed by the maintainer.

**20.15, p. 360 (misprint).** In all items `m` is the number of northbound edges and `n` is the number of
eastbound edges. The paths lead from `(-x, x)` to `(n - x, m + x)`, the group acts by the translations by
`(-1, 1)` and `(n, m)`, and the line `L` passes through `(0, 0)` and `(n, m)`. The text before the definition
has the end point `(m - x, n + x)`, the vector `(m, n)`, and Figures 20.4 and 20.5 show the point `(5, 3)`.
The number of northbound edges is `m` in the proof of 20.17, where the path follows a northbound edge for each
of the `m` elements of `S`, and in the condition `n > m(g - 1)` with the slope `m/n` on p. 364. This
classification is confirmed by the maintainer.

**20.15, p. 360 (encoding).** `GridPath m n` is given by the `m + n + 1` vertices of the path, and torus
fronts are the quotient by the orbit relation of `ℤ × ℤ`. The later items use the set of the northbound edges,
a set of `m` residue classes modulo `m + n`; `torusFront_northbound` is the bijection.

**20.16, p. 361 (encoding).** A flip is given by its member in which all corners are northwestern, together
with the set of its corners. By `flip_of_front` this is the same as a front together with a set of sharp
corners, no two of them neighbours, where fronts that are members of the same flip are identified. The complex
is the set of these flips with the inclusion of cells, and `definition_20_16_cubes` proves that the faces of
each cell form the face poset of a cube. Its space is the polyhedron of the barycentric subdivision.

**20.17, p. 361 (restricted).** The hypotheses are `n ≥ 3`, `g ≥ 1`, and `m ≥ 2` or `g ≤ n`, where `n` is the
number of points on the circle; the page has all natural numbers. For `m = 1` and `g > n` there is no
condition on the selection of a single point, while the only horizontal leg of a front has length `n < g`; so
`Φ_{1,n,g}` has vertices and `TF_{1,n-1,g}` is empty (`proposition_20_17_one`). For `n = 2` the two points are
at distance `1` along both arcs and form one pair, whereas each front has two sharp corners. For `g = 0` the
sets of a collection need not be disjoint. The case `n > mg` with `m, g ≥ 1` and `n ≥ 3`, which is used later,
is included. This restriction is confirmed by the maintainer.

**20.17, p. 361 (reading).** The complex `Φ_{m,n,g}` is `CircularCell m n g`, which follows Definition 20.13:
the collections consist of `m` sets, the distance is the distance on the circle of length `n`, and the
condition applies to any two different sets of the collection. "The collection of sets contains the collection
of sets associated to the second cube" is read as a bijection between the two collections such that each set
is contained in the corresponding set.

**20.17, p. 362 (reading).** The statement in the text for `Φ_{m,n,1}` and `Φ_{n-m,n,1}` has the hypothesis `n
≥ 3`. That `Φ_{m,gm,g}` consists of `g` points (pp. 359–360) is proved for `m ≥ 2`; for `m = 1` and `g ≥ 2`
the complex of Definition 20.13 has edges. This reading is confirmed by the maintainer.

**20.18, pp. 363–364 (misprint).** The page states for `w(T) > √2/2` that the flips of northwestern and of
southeastern extreme corners do not interfere with each other. Here this is stated for `w(T) > √2`, the case
that is used on p. 364. For `m = 2` and `n = 1` the front with two northbound edges and one eastbound edge has
width `2√2/3`, and it has neighbouring extreme corners on different sides (`extreme_corners_adjacent`). This
classification is confirmed by the maintainer.

**20.18, pp. 363–365 (addition).** The width of a very thin front is `√2 (m + n - gcd(m, n)) / (m + n)`
(`very_thin_fronts`). The page states that it depends only on `m` and `n`.

**20.19, p. 365 (encoding).** A collapse removes all cells between `τ` and `σ` for a pair of cells `τ < σ`
such that every cell above `τ` lies in `σ`. The theorem has no condition besides `m, n ≥ 1`. The proof removes
the intervals that belong to the northwestern extreme corners, whereas the intervals on the page belong to all
extreme corners; for `n ≤ m(g - 1)` all flips of the complex are thin. This form is confirmed by the
maintainer.

**20.19, p. 365 (addition).** The barycentric subdivisions collapse as well, and the inclusion of the
subcomplex is a homotopy equivalence (`theorem_20_19_homotopyEquiv`).

**20.20, p. 366 (encoding).** The condition `n > m(g - 1)` is written as `mg < m + n`, with `m, n ≥ 1`.
"Connected by their diagonally opposite end vertices, like a garland, to form one cycle" is stated with a
numbering of the cubes by the residue classes modulo `(m + n) / gcd(m, n)`: consecutive cubes have one common
end vertex, and other cubes are disjoint. For two cubes both end vertices are common. The proof gives the
cyclic order directly; the page uses that the complex is connected.

**20.20, p. 366 (addition).** The complexes are homotopy equivalent to the circle
(`proposition_20_20_circle`), and the collapse onto a cycle of the remark is a collapse of barycentric
subdivisions (`collapse_onto_cycle`).

**20.20, p. 366, Subsection 20.4.5 (more general).** The cohomology is computed with coefficients in any
module over a commutative ring; the page has `ℤ₂`.

**20.21, p. 367 (reading).** The statement is for `m ≥ 4` and `n ≥ 3`, and "nonzero entries" is read as a
complete list: the listed entries are computed and all others with `p ≠ m - 1` are zero. This reading is
confirmed by the maintainer.

**20.21, p. 367 (more general).** The entry `E₂^{m-2,n-2}` is zero for all `m ≥ 4` and `n ≥ 3`, and `(m, n) =
(7, 4)` is included. The proof does not use 20.9: for `m = 5` it uses the connectivity of `Hom₊(C_5, K_n)`,
for the other odd `m` a homomorphism `C_m → C_5`, and for even `m` the retraction of `C_m` onto an edge.

**20.21, p. 367 (proof).** The second page is computed with one acyclic matching on the arc pictures, for all
coefficients at once, in place of the torus fronts and the collapses of Subsections 20.4.2–20.4.5. For `3 t <
m` two critical arc pictures with `t` arcs remain, and for `m = 3 t` three remain.

**20.22, p. 367 (reading).** `T` and `G` are finite; `T` can be the graph without vertices. The reduced Euler
characteristic of `Hom(T, G)` is `χ − 1` for the Euler characteristic `χ` of the space; it is `−1` for the
empty space. For the simplicial complexes it is the alternating sum of the numbers of simplices, minus `1`.
This applies to 20.23 and 20.24 also. This reading is confirmed by the maintainer.

**20.23, p. 368 (reading).** `T` is finite; `n = 0` is allowed.

**20.24, p. 368 (more general).** The formula holds for all `m ≥ 0` and `n ≥ 1`; the condition `n ≥ m` is not
used. This form is confirmed by the maintainer.

**(20.15), p. 369 (encoding).** The graphs `T` and `G` are relations on finite linearly ordered sets, so loops
are allowed. The facet is obtained from the larger cell by deleting a vertex. The dimension `d` is the sum of
the numbers `|η(j)| − 1` over the factors before `v`; `display_20_15_dim` gives the form `1 − t + ∑ |η(j)|` of
the book.

**Section 20.6, permutation of vertices and factors, p. 369 (encoding).** The change of the orientation is
stated for the maps of oriented chains: a permutation `σ` of the vertices that maps `η(i)` onto itself and
fixes the vertices of the other factors multiplies the oriented cell by the sign of its restriction to `η(i)`,
and the exchange of two adjacent factors gives `(−1)^{ab}` times the oriented cell with exchanged factors,
where `a` and `b` are the dimensions.

**Section 20.6, `C^*(Hom(T, G))`, p. 369 (addition).** `cohomology_cochains` compares the cohomology of the
complex with the singular cohomology of the space. The library contains the comparison for all commutative
rings and coefficient modules.

**(20.16), p. 369 (reading).** `V(T)` is not empty, so that the shift by `|V(T)| − 1` is defined. The shift
does not change the signs of the coboundaries, as in the convention of p. 355. This reading is confirmed by
the maintainer.

**20.25, p. 368 (more general).** The formula holds for `m ≥ 3` and `n ≥ 1`; the book has `m ≥ 5` and `n ≥ 4`.
In `corollary_20_25_all` the exponent is `nk + m` instead of `nk - m`, because `nk` can be smaller than `m`
for `n ≤ 3`.

**20.25, p. 368 (reading).** The reduced Euler characteristic is `χ - 1` for the Euler characteristic `χ` of
the space, as in 20.22.

**20.25, p. 368 (proof).** For `n ≥ 4` the number is computed from the ranks of the cohomology groups in
20.27. For `n ≤ 3` it follows from the fact that both sides, as functions of `n`, are combinations of powers.

**(20.22), (20.23), p. 374 (encoding).** The graded group `Γ(d)` is given by its parts: `InDegree Γ d i` is
`Γ` for `i = d` and zero for `i ≠ d`. `groupA t m n i` and `groupB m n i` are the parts of degree `i` of
`A_{t,m,n}` and `B_{m,n}`, and the isomorphisms in `display_20_22` and `display_20_23` are the formulas of the
book in each degree.

**20.26, pp. 369–370 (more general).** The coefficients are a module over a commutative ring instead of `ℤ`.
The cochains are functions on the simplices, and `ρ*` is given by `ρ*(f)(η) = (−1)^{c(η)} f(η₊)`; for finite
`V(G)` this is the map on the dual basis of the book.

**(20.17), (20.18), p. 371 (encoding).** The equalities of classes are stated as the relation of being
cohomologous on the simplices with support `S`. They hold for all sets `V` whose elements have a neighbour in
`S`, also for `S = V(C_m)`.

**(20.18), p. 371 (reading).** `b` counts the vertices of `S` strictly between `1` and `m`. This reading is
confirmed by the maintainer.

**(20.19), p. 371 (reading).** The sum is over the vertices `w ∉ S` such that the elements of `V` lie in
different arcs of `S ∪ {w}`. If `S ∪ {w} = V(C_m)`, there are no arcs, and the term for `w` belongs to the sum
for every `V`. This reading is confirmed by the maintainer.

**Table 20.1, p. 373 (proof).** The coboundary between the two critical arc pictures is `±(1 -
(-1)^{(m+t+1)(n+1)})`. The exponent has the parity of the number `α` on p. 373.

**Table 20.1, p. 373 (more general).** The table is proved for `m ≥ 4` and `n ≥ 3`, and
`table_20_1_coefficients` gives the entries for all coefficients as the kernel and the cokernel of `1 -
(-1)^{(m+t+1)(n+1)}`. For the subcomplex of the simplices without full support the entries `E₂^{m-2,0}` and
`E₂^{m-2,n-2}` are different from those of the table (`table_20_1_proper`).

**20.27, p. 374 (more general).** The theorem holds for `m ≥ 3` and `n ≥ 4`; the book has `m ≥ 5`. For `m = 3`
and `m = 4` the sum over `t` is empty. `theorem_20_27_domain` is the form for coefficients in a principal
ideal domain, with the kernel and the cokernel of the multiplication by `1 - (-1)^{(m+t+1)(n+1)}` in place of
the two cases of (20.22).

**20.27, p. 374 (encoding).** (20.21) is stated as an isomorphism of groups in each degree `i ≥ 0`, together
with the vanishing of the reduced cohomology in negative degrees. The cohomology is the singular cohomology of
the space of `Hom(C_m, K_n)`. This form is confirmed by the maintainer.

**20.27, pp. 374–376 (proof).** The proof follows the book: the second tableau for the subcomplex `X` of the
simplices without full support, and the long exact sequence of the pair. For `m = 3k` the surjectivity of the
restriction in the degree `nk - 1` is proved with explicit cocycles (`surjective_restriction`).

**(20.24), p. 375 (reading).** The relative group `H^j(X₊, X)` is replaced by the isomorphic group
`H^{j-m+1}(Hom(C_m, K_n))`. The sequence is stated as the exactness at the five places, for `m ≥ 2` and `n ≥
1` and any module of coefficients, under the condition that the group `H^{nk-2}(X)` has a positive degree.
This reading is confirmed by the maintainer.

**(20.24), p. 375 (reading).** For `m = 3k + 1` the subcomplex `Y` consists of the simplices whose support
does not contain the vertex `0`; the book has the vertex `1`. The left inverse of `f` exists in all degrees.
This reading is confirmed by the maintainer.

## Checking

```
scripts/verify.sh
```

builds the package, checks the axioms of all statements and replays the package's modules through Lean's
kernel.
