# Representation asymptotics in the homology of pure graph braid groups

Louis Hainaut, Ben Knudsen, Nicholas Wawrykow, *Representation asymptotics in the homology of pure
graph braid groups*, preprint (2025).

Source: arXiv:2510.00201 — https://arxiv.org/abs/2510.00201

Formalized in this collection; the authors of the paper were not involved.

The paper determines how fast the homology of the space of k ordered points on a finite graph grows
with k. For every connected graph that is not a circle, the leading term of the i-th Betti number is
an explicit constant times a power of k times k!. The constant and the exponent are read off from
the graphs that arise when i vertices of degree at least three are replaced by leaves. In
characteristic zero the paper also determines the leading term of the multiplicities of many
irreducible representations of the symmetric group. Theorems 1.1, 1.2 and 1.3 in all degrees, on
Betti numbers over every field and on multiplicities in characteristic zero, with the statements on
dimensions in Sections 3 to 6 that lead to them, and Corollary 1.8 for the elements of order
dividing p. Corollary 1.10 is not included.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Multigraph.isEquivalent_bettiConf` | proved | For a connected graph that is not a circle and a degree i with Λ^i > 0, the i-th Betti number of the space of k ordered points is asymptotically equivalent to the printed multiple of k^(Λ^i - 1) k!. |
| Theorem 1.1, Betti numbers | `TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode` | proved | Up to o(k^(Λ^i - 1) k!), the i-th Betti number is the sum over the sets S of i vertices of degree at least three of the product of the numbers d(w) - 2 times the number of components of the space of k ordered points on the graph exploded at S. |
| Theorem 1.1, multiplicities | `TopComb.Multigraph.isLittleO_multConf_sub_sum_explode` | proved | In characteristic zero, for a connected graph and a degree i with Δ^i > 1, the multiplicity of the irreducible representation of the partition λ[k] is, up to o(k^(\|λ\| + Δ^i - 1)), the sum over the sets S of i vertices of degree at least three of the product of the numbers d(w) - 2 times the multiplicity for the graph exploded at S in degree 0. |
| Theorem 1.3, first case | `TopComb.Multigraph.isLittleO_multConf_sub_choose` | proved | The printed leading term of the multiplicity of λ[k], if λ is empty or if Λ^S > 0 for all S with Δ^S = Δ^i. |
| Theorem 1.3, second case | `TopComb.Multigraph.isLittleO_multConf_sub_of_maxEssential_le` | proved | The same formula if \|λ\| is at least E^i, with the sum over the sets S with Δ^S = Δ^i and Λ^S > 0. |
| Theorem 1.3, common form | `TopComb.Multigraph.isLittleO_multConf_sub` | proved | A leading term for every partition λ, with the number of multisets of \|λ\| elements of a set with Λ^S elements in place of the binomial coefficient. Both cases of the theorem follow from it. |
| Theorem 1.3, equivalence | `TopComb.Multigraph.isEquivalent_multConf` | proved | In the first case the multiplicity is asymptotically equivalent to the printed leading term. |
| Theorem 1.3 for λ = ∅ | `TopComb.Multigraph.isEquivalent_finrank_unordered` | proved | The leading term of the Betti numbers of the spaces of k unordered points in characteristic zero. |
| Corollary 1.8, order p | `TopComb.Multigraph.exists_isLittleO_natCard_torsion` | proved-weaker | For a connected graph that is not a circle and Λ^i > 0, the number of the elements x of the i-th integral homology with p x = 0 is p^t(k) with t(k) in o(k^(Λ^i - 1) k!). |
| Theorem 5.1, multiplicities | `TopComb.GraphAsymptotics.isLittleO_partCount_sub` | proved-weaker | The leading term of the number of ways to distribute a multiset of letters to m sets and n words, if all letters except a fixed number are equal. These numbers determine the multiplicities. |
| Theorem 1.2, top degree | `TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices` | proved | If i is the number of all vertices of degree at least three, the leading term has a single summand and Λ^i > 0 holds automatically. |
| Theorem 1.1, top degree | `TopComb.Multigraph.isLittleO_bettiConf_sub_explode` | proved | The first half of Theorem 1.1 in the top degree, with a second and shorter proof. |
| Lemma 3.4 for Λ | `TopComb.Multigraph.maxInessential_explode_le` | proved | The number Λ^i of a graph exploded at a set T of vertices of degree at least three is at most Λ^(i + \|T\|) of the graph. |
| Lemma 3.4 for Δ | `TopComb.Multigraph.maxComponents_explode_le` | proved | The same inequality for the maximal number of all components. |
| Lemma 3.5 for Λ | `TopComb.Multigraph.maxInessential_lt` | proved | For a connected graph the numbers Λ^i are strictly increasing for i between 1 and the number of vertices of degree at least three. |
| Lemma 3.5 for Δ | `TopComb.Multigraph.maxComponents_lt` | proved | The same for the maximal number of all components. |
| Proposition 3.8, dimensions | `TopComb.Multigraph.bettiConf_starGraph_one_add` | proved-weaker | An exact formula for the first Betti number of the space of k ordered points on a star with at least three legs. |
| Proposition 3.10, dimensions | `TopComb.Multigraph.bettiConf_zero_eq_mapWordCount` | proved-weaker | For a graph without isolated vertices and circles, the number of components is the number of ways to distribute k letters to m sets and n words, for m components with a vertex of degree at least three and n intervals. |
| Proposition 3.10, exploded graphs | `TopComb.Multigraph.bettiConf_explode_zero_eq_mapWordCount` | proved-weaker | The same number for the graph exploded at a set S, with m = E^S and n = Λ^S. |
| Theorem 3.14, vector spaces | `TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone` | proved-weaker | The homology of the space of k ordered points is isomorphic to the homology of the iterated cone that corresponds to the reduced ordered Świątkowski complex, as a vector space. |
| Proposition 3.9, dimensions | `TopComb.GraphAsymptotics.abs_letterDim_homology_iteratedCone_sub_le` | proved-weaker | The dimension of the homology of an iterated cone differs from the dimension of the Tor term in the column p = 0 by at most a sum of dimensions of other Tor terms. |
| Lemma 4.1, second formula | `TopComb.GraphAsymptotics.isEquivalent_pointShift_growthScale` | proved | The shift of k^d k! by one point is asymptotically equivalent to k^d k!. |
| Corollary 4.3 | `TopComb.GraphAsymptotics.isLittleO_pointShift` | proved | The shift by one point preserves the class o(k^d k!). |
| Theorem 5.1, dimensions, n > 0 | `TopComb.GraphAsymptotics.isLittleO_mapWordCount_sub` | proved | The number of ways to distribute k letters to m sets and n words is e^m / (n - 1)! k^(n - 1) k! up to o(k^(n - 1) k!). |
| Theorem 5.1, dimensions, n = 0 | `TopComb.GraphAsymptotics.mapWordCount_zero_right` | proved | Without words the number is m^k. |
| Theorem 5.6, dimensions | `TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub` | proved-weaker | For connected graphs without vertices of degree two and with a vertex of degree at least three, the dimension of the homology of the iterated cone is the sum in the second formula of the theorem, up to o(k^(Λ^i - 1) k!). |
| Lemma 6.2 | `TopComb.GraphAsymptotics.exists_shortExact_auxFunctor` | proved-weaker | The two short exact sequences of the auxiliary modules at a vertex, if the vertices before it in a fixed order have one of two of the four types. |
| Lemma 6.4 | `TopComb.Multigraph.nonempty_homology_iteratedCone_edgeWordModule_iso` | proved | The homology of the graph cut at the midpoints of its edges is the direct sum of auxiliary modules over the sets of q vertices of degree at least three. |
| Lemma 6.7, dimensions | `TopComb.Multigraph.hasSmallDim_coneTor_star` | proved | The dimensions of the Tor terms of the auxiliary modules without homology classes of degree one lie in o(k^Λ k!), also after an explosion at a set Q of vertices, with Λ = Λ^Q. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Multigraph.isEquivalent_bettiConf` | [Lean file](../../lib/TopComb/GraphAsymptotics/BettiGrowth.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode` | [Lean file](../../lib/TopComb/GraphAsymptotics/BettiGrowth.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isLittleO_multConf_sub_sum_explode` | [Lean file](../../lib/TopComb/GraphAsymptotics/MultiplicityAsymptotics.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isLittleO_multConf_sub_choose` | [Lean file](../../lib/TopComb/GraphAsymptotics/MultiplicityAsymptotics.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isLittleO_multConf_sub_of_maxEssential_le` | [Lean file](../../lib/TopComb/GraphAsymptotics/MultiplicityAsymptotics.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isLittleO_multConf_sub` | [Lean file](../../lib/TopComb/GraphAsymptotics/MultiplicityAsymptotics.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isEquivalent_multConf` | [Lean file](../../lib/TopComb/GraphAsymptotics/MultiplicityAsymptotics.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isEquivalent_finrank_unordered` | [Lean file](../../lib/TopComb/GraphAsymptotics/MultiplicityAsymptotics.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.exists_isLittleO_natCard_torsion` | [Lean file](../../lib/TopComb/GraphAsymptotics/Torsion.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.isLittleO_partCount_sub` | [Lean file](../../lib/TopComb/GraphAsymptotics/ContentCount.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isEquivalent_bettiConf_card_essentialVertices` | [Lean file](../../lib/TopComb/GraphAsymptotics/TopDegree.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.isLittleO_bettiConf_sub_explode` | [Lean file](../../lib/TopComb/GraphAsymptotics/ExplodedGraph.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.maxInessential_explode_le` | [Lean file](../../lib/TopComb/GraphBraid/ExplodeMonotone.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.maxComponents_explode_le` | [Lean file](../../lib/TopComb/GraphBraid/ExplodeMonotone.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.maxInessential_lt` | [Lean file](../../lib/TopComb/GraphBraid/ExplodeMonotone.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.maxComponents_lt` | [Lean file](../../lib/TopComb/GraphBraid/ExplodeMonotone.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.bettiConf_starGraph_one_add` | [Lean file](../../lib/TopComb/GraphAsymptotics/Star.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.bettiConf_zero_eq_mapWordCount` | [Lean file](../../lib/TopComb/GraphAsymptotics/ExplodedComponents.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.bettiConf_explode_zero_eq_mapWordCount` | [Lean file](../../lib/TopComb/GraphAsymptotics/ExplodedComponents.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.nonempty_orderedHomologyEquiv_iteratedCone` | [Lean file](../../lib/TopComb/GraphAsymptotics/SwiatkowskiComplex.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.abs_letterDim_homology_iteratedCone_sub_le` | [Lean file](../../lib/TopComb/GraphAsymptotics/Truncation.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.isEquivalent_pointShift_growthScale` | [Lean file](../../lib/TopComb/GraphAsymptotics/Growth.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.isLittleO_pointShift` | [Lean file](../../lib/TopComb/GraphAsymptotics/Growth.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.isLittleO_mapWordCount_sub` | [Lean file](../../lib/TopComb/GraphAsymptotics/Growth.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.mapWordCount_zero_right` | [Lean file](../../lib/TopComb/GraphAsymptotics/Growth.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.exists_isLittleO_letterDim_iteratedCone_sub` | [Lean file](../../lib/TopComb/GraphAsymptotics/IteratedConeEstimate.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.GraphAsymptotics.exists_shortExact_auxFunctor` | [Lean file](../../lib/TopComb/GraphAsymptotics/AuxiliaryModules.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.nonempty_homology_iteratedCone_edgeWordModule_iso` | [Lean file](../../lib/TopComb/GraphAsymptotics/AuxiliaryWords.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |
| `TopComb.Multigraph.hasSmallDim_coneTor_star` | [Lean file](../../lib/TopComb/GraphAsymptotics/BaseEstimate.lean) | [Audit](../../lib/Audit/GraphAsymptotics.lean) |

## Differences from the paper

In Theorem 1.2 the circle is excluded, as in Theorem 1.1. It matters only for i = 0, where the space
of k ordered points on the circle has (k - 1)! components and the formula gives k!. Remark 1.6 of
the paper attributes the exclusion of the circle to the definitions of the invariants of the graph.

The approximate equality of Theorem 1.2 is stated as an asymptotic equivalence. The leading
coefficient is positive, so this is the same statement.

Symmetric sequences and modules over twisted algebras are replaced by functors on a category of
finite multisets of labels, and dimensions are compared. The multiplicities are found from the
dimensions of the invariants of Young subgroups by the inverse of the matrix of Kostka numbers,
which does not depend on k for large k. The Pieri rule and the hook length formula in Section 4 are
not used.

In the theorems on multiplicities the field and the sets of vertices and edges are in the lowest
universe. The multiplicity is the dimension of the space of homomorphisms from the Specht module,
and it is proved that this is the number of summands.

Corollary 1.8 is stated for connected graphs that are not a circle, and for the elements x with p x
= 0.

Lemma 6.7 for multiplicities is proved without Lemma 6.10. Links between two multisets are removed
by a linear change of coordinates, and the bounds hold over every field.

Theorem 3.14, which the paper takes from the literature, is proved. The proof compares the chains of
posets of configurations with iterated mapping cones, one vertex at a time.

The vertex explosion spectral sequence is replaced by an inequality between dimensions, which is
proved by induction on the degree. The auxiliary modules, the order of the inductions and the choice
of two edges at a vertex in Lemma 6.8 are those of the paper.

The graph is cut at the midpoints of all edges. The paper allows any set of vertices of degree two
that separates the vertices of degree at least three.

Theorem 6.6, Lemma 6.8 and Corollary 6.9 are formalized for dimensions in an abstract form, for
families of modules with the two exact sequences of Lemma 6.2. The bounds of Lemma 6.7 are
hypotheses there and are proved for graphs separately. Lemma 6.8 is treated only for p = 0.

The top degree has a second proof with the exact sequence of a vertex expansion of posets, without
the auxiliary modules.


## Not formalized

- Corollary 1.10 on classes from disjoint unions of stars.
- Corollary 1.8 for elements whose order is a higher power of p, and for graphs that are not
  connected.
- The calculus of multiplicities in Section 4, among it Lemma 4.4 and Corollary 4.6, and Lemma 6.10.
- The algebra of Section 2 and the module structures in Propositions 3.7 to 3.10 and Theorem 3.14.

## Sources consulted

- arXiv:2510.00201v1 (full text)
