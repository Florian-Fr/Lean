# Puzzles and polytope isomorphisms

Roswitha Blind, Peter Mani-Levitska, *Puzzles and polytope isomorphisms*, Aequationes Math. 34
(1987), 287–297.

Source: doi:10.1007/BF01830678 — https://doi.org/10.1007/BF01830678

Formalized in this collection; the authors of the paper were not involved.

The graph of a simple polytope determines its face lattice. Theorem 2, which is the conjecture of M.
A. Perles. Theorem 1 is the dual statement on simplicial polytopes and is not stated in Lean.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2, p. 296 | `TopComb.Polytopes.exists_orderIso_of_graph_iso` | proved | Every isomorphism of the graphs of two simple polytopes extends to an isomorphism of their face lattices that sends each vertex to its image under the isomorphism of graphs. |
| Duality, used for Theorem 2 | `TopComb.Polytopes.exists_dual` | proved | For every nonempty polytope there is a polytope of the same dimension with the opposite face lattice. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.exists_orderIso_of_graph_iso` | [Lean file](../../lib/TopComb/Polytopes/BlindMani.lean) | [Audit](../../lib/Audit/PolytopeGraphs.lean) |
| `TopComb.Polytopes.exists_dual` | [Lean file](../../lib/TopComb/Polytopes/FaceLattice.lean) | [Audit](../../lib/Audit/PolytopeFaceLattices.lean) |

## Differences from the paper

The paper assumes that both polytopes have the same dimension d ≥ 2. Lean does not assume that the
dimensions are equal and has no lower bound for them.

A combinatorial isomorphism of the boundary complexes is stated as an isomorphism of the partially
ordered sets of all faces, including the empty face and the polytope.

The proof is different. The paper derives the theorem from Theorem 1 with homology and intersection
numbers. Lean follows G. Kalai, A simple way to tell a simple polytope from its graph, 1988.


## Not formalized

- Theorem 1: an isomorphism of the puzzles of two simplicial (d + 1)-polytopes, that is, of the
  incidences of facets and their common faces of codimension one, extends in a unique way to an
  isomorphism of the boundary complexes. It is the dual form of Theorem 2.
- The uniqueness of the extension in Theorem 2.
- The lemmas on puzzles of balls and spheres. Questions 1 and 2 on p. 296 are not treated.

## Sources consulted

- Aequationes Math. 34 (1987), 287–297 (full text; the conjecture of M. A. Perles on p. 287,
  Theorems 1 and 2 on p. 296)
