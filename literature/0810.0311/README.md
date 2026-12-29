# Vertex decomposable graphs and obstructions to shellability

Russ Woodroofe, *Vertex decomposable graphs and obstructions to shellability*, Proc. Amer. Math.
Soc. 137 (2009), no. 10, 3235–3246.

Source: arXiv:0810.0311 — https://arxiv.org/abs/0810.0311

Formalized in this collection; the authors of the paper were not involved.

The independent sets of vertices of a graph form a simplicial complex. If the graph has no chordless
cycles of length other than 3 or 5, this complex is vertex decomposable, hence shellable and
sequentially Cohen–Macaulay. It follows that the obstructions to shellability in flag complexes are
exactly the independence complexes of the cycles of length 4 and of length at least 6. Theorems 1,
10 and 18, Corollaries 7 and 19, and Propositions 22, 23 and 24.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.FlagObstructions.Allowed.conclusions` | proved | If every chordless cycle of a finite graph has length 3 or 5, the independence complex is vertex decomposable, shellable, and sequentially Cohen–Macaulay over every commutative ring. |
| Theorem 1, vertex decomposability | `TopComb.FlagObstructions.Allowed.decomposable` | proved | If every chordless cycle of a finite graph has length 3 or 5, the graph has a vertex decomposition. |
| Corollary 7 (2) | `TopComb.FlagObstructions.chordal_conclusions` | proved | The independence complex of a finite chordal graph is vertex decomposable, shellable and sequentially Cohen–Macaulay. |
| Theorem 10 | `TopComb.FlagObstructions.cycle_iff` | proved | For n ≥ 3, the independence complex of the cycle with n vertices is vertex decomposable if and only if n is 3 or 5. The same holds for shellability, and for the sequential Cohen–Macaulay property over any nontrivial commutative ring. |
| Theorem 10, the top pure skeleton | `TopComb.FlagObstructions.not_cm_cycle` | proved | For n = 4 and n ≥ 6 the top-dimensional pure skeleton of the independence complex of the cycle with n vertices is not Cohen–Macaulay. |
| Theorem 10, odd cycles | `TopComb.FlagObstructions.not_cm_odd` | proved | For odd n ≥ 7 the top-dimensional pure skeleton is not Cohen–Macaulay. |
| Theorem 10, face numbers for odd cycles | `TopComb.FlagObstructions.faceCount_odd` | proved | For n = 2r + 1 the top-dimensional pure skeleton has n · C(r − 1, j) faces of dimension j. |
| Theorem 18 | `TopComb.FlagObstructions.flag_obstruction_iff` | proved | A finite flag complex is not shellable, with all its proper induced subcomplexes shellable, if and only if it is the independence complex of a cycle of length 4 or of length at least 6. |
| Theorem 18, for graphs | `TopComb.FlagObstructions.obstruction_iff` | proved | The same statement for the independence complexes of finite graphs and their induced subgraphs. |
| Note 2 | `TopComb.FlagObstructions.eq_indPre_compl` | proved | A finite flag complex is the independence complex of the complement of its graph. |
| Proof of Theorem 18, proper subgraphs of a cycle | `TopComb.FlagObstructions.proper_allowed` | proved | A proper induced subgraph of a cycle has no chordless cycles. |
| Corollary 19 | `TopComb.FlagObstructions.Sequential.independent_domination` | proved | If the independence complex of a graph G is sequentially Cohen–Macaulay over R, its reduced homology with coefficients in R vanishes in all degrees below i(G) − 1, where i(G) is the least size of a maximal independent set. |
| Proposition 22 | `TopComb.FlagObstructions.star_clique` | proved | If a new vertex is joined to the vertices of a clique K, every vertex of K is a shedding vertex. If the new graph is shellable or sequentially Cohen–Macaulay, so is the old graph without K. |
| Proposition 23 | `TopComb.FlagObstructions.split_clique` | proved | The middle vertex of an added path on three vertices, whose ends are joined to disjoint parts of a clique, is a shedding vertex. If the new graph is shellable or sequentially Cohen–Macaulay, so is the old graph. |
| Proposition 24 | `TopComb.FlagObstructions.sheds_twins` | proved | Two adjacent vertices with the same other neighbors are shedding vertices. |
| Lemmas 3 and 4 | `TopComb.FlagObstructions.Decomposable.shellable` | proved | A graph with a vertex decomposition has a shellable independence complex. |
| Section 2, sequential Cohen–Macaulayness | `TopComb.FlagObstructions.Decomposable.sequential` | proved | A graph with a vertex decomposition has a sequentially Cohen–Macaulay independence complex. |
| Section 2, pure skeleta | `TopComb.FlagObstructions.Decomposable.layer_shellable` | proved | Every pure skeleton of the independence complex of a graph with a vertex decomposition is shellable. |
| Lemma 14, for the graphs of Theorem 1 | `TopComb.FlagObstructions.Allowed.not_extendible` | proved | If every chordless cycle has length 3 or 5 and there is a chordless path on three vertices, then some chordless path on three vertices has no chordless extension at both ends. |
| Lemma 16, for the graphs of Theorem 1 | `TopComb.FlagObstructions.Allowed.extension` | proved | If the middle vertex of a chordless path on three vertices is not a shedding vertex, the path has a chordless extension at both ends. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FlagObstructions.Allowed.conclusions` | [Lean file](../../lib/TopComb/FlagObstructions/Independence.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Allowed.decomposable` | [Lean file](../../lib/TopComb/FlagObstructions/Shedding.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.chordal_conclusions` | [Lean file](../../lib/TopComb/FlagObstructions/Applications.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.cycle_iff` | [Lean file](../../lib/TopComb/FlagObstructions/Classification.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.not_cm_cycle` | [Lean file](../../lib/TopComb/FlagObstructions/Classification.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.not_cm_odd` | [Lean file](../../lib/TopComb/FlagObstructions/FaceCount.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.faceCount_odd` | [Lean file](../../lib/TopComb/FlagObstructions/FaceCount.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.flag_obstruction_iff` | [Lean file](../../lib/TopComb/FlagObstructions/Flag.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.obstruction_iff` | [Lean file](../../lib/TopComb/FlagObstructions/Classification.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.eq_indPre_compl` | [Lean file](../../lib/TopComb/FlagObstructions/Flag.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.proper_allowed` | [Lean file](../../lib/TopComb/FlagObstructions/Proper.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Sequential.independent_domination` | [Lean file](../../lib/TopComb/FlagObstructions/Applications.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.star_clique` | [Lean file](../../lib/TopComb/FlagObstructions/Applications.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.split_clique` | [Lean file](../../lib/TopComb/FlagObstructions/Applications.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.sheds_twins` | [Lean file](../../lib/TopComb/FlagObstructions/Applications.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Decomposable.shellable` | [Lean file](../../lib/TopComb/FlagObstructions/Independence.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Decomposable.sequential` | [Lean file](../../lib/TopComb/FlagObstructions/Independence.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Decomposable.layer_shellable` | [Lean file](../../lib/TopComb/FlagObstructions/Independence.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Allowed.not_extendible` | [Lean file](../../lib/TopComb/FlagObstructions/Path.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |
| `TopComb.FlagObstructions.Allowed.extension` | [Lean file](../../lib/TopComb/FlagObstructions/Shedding.lean) | [Audit](../../lib/Audit/FlagObstructions.lean) |

## Differences from the paper

In Theorem 18 the proper subcomplexes in the definition of an obstruction are induced subcomplexes,
as in the proof in the paper. The complex I(C₇) contains two disjoint edges, which form a complex
that is not shellable, as a subcomplex that is not induced.

In Theorem 10 the odd cycles with at least seven vertices are treated with face numbers. The third
h-number of the top pure skeleton is negative. The paper shows with collapses that this skeleton is
homotopy equivalent to a circle.

Lemma 14 is a cited lemma of Chvátal, Rusu and Sritharan on 5-chordal graphs. It is proved here for
graphs whose chordless cycles have length 3 or 5, which is the case that Theorem 1 needs.

The proof of Theorem 1 treats chordal graphs and the other graphs together. If no chordless path on
three vertices exists, every neighbor of a vertex is a shedding vertex.

The pure skeleta of a vertex decomposable independence complex are shelled directly. The paper cites
the theorem that shellable complexes are sequentially Cohen–Macaulay.

The coefficients are any commutative ring. The paper has a field or the ring of integers.


## Not formalized

- Lemma 11 on the homotopy type of the complexes with facets {i, i + 2, …, i + 2d}.
- Theorem 17 of Billera and Myers on posets, which the paper derives from Corollary 7.
- Lemma 20 on disjoint unions of graphs and joins.
- Lemma 14 for all 5-chordal graphs, and Lemma 16 for a single path in an arbitrary graph.
- The examples, the discussion of the complexes M₅, M₆ and M₇ of Wachs, and the comments on perfect
  graphs.

## Sources consulted

- arXiv:0810.0311v3 (full text)
