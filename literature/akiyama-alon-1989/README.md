# Disjoint Simplices and Geometric Hypergraphs

J. Akiyama, N. Alon, *Disjoint Simplices and Geometric Hypergraphs*, Annals of the New York Academy
of Sciences 555, 1–3 (1989).

Source: doi:10.1111/j.1749-6632.1989.tb22429.x — https://doi.org/10.1111/j.1749-6632.1989.tb22429.x

Formalized in this collection; the authors of the paper were not involved.

Rainbow disjoint simplex partitions of equal color classes, with an extremal application to
geometric hypergraphs. Theorem 1, the disjoint rainbow partition theorem.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Transversal.exists_rainbowPartition` | proved | For d disjoint classes of n points in ℝᵈ and at most d points on any hyperplane, Lean produces a partition into d-tuples with pairwise disjoint convex hulls, one of each color. The n tuples and simplex dimension follow from the cardinalities and general position for the usual nontrivial range. |
| Theorem 1 | `TopComb.Transversal.exists_rainbowPartition_of_generalPosition` | proved | General position is expressed by affine independence of every subset of at most d+1 points. |
| Theorem 1 (as Theorem 3.2.1 of Matoušek, Using the Borsuk–Ulam theorem) | `UsingBorsukUlam.theorem_3_2_1` | proved | The book package's statement of the same theorem: d pairwise disjoint finite sets of n points each in ℝᵈ, no hyperplane {x : ⟪u, x⟫ = c} with u ≠ 0 containing more than d points of the union, give a finite set of rainbow d-tuples covering every point exactly once with pairwise disjoint convex hulls. It is proved by applying TopComb.Transversal.exists_rainbowPartition. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Transversal.exists_rainbowPartition` | [Lean file](../../lib/TopComb/Convex/RainbowPartition.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `TopComb.Transversal.exists_rainbowPartition_of_generalPosition` | [Lean file](../../lib/TopComb/Convex/RainbowPartition.lean) | [Audit](../../lib/Audit/MatousekChapters1to4.lean) |
| `UsingBorsukUlam.theorem_3_2_1` | [Lean file](../../books/using-borsuk-ulam/UsingBorsukUlam/Chapter3.lean) | [Audit](../../books/using-borsuk-ulam/AuditChapter3.lean) |

## Differences from the paper

Partition encoded as a finite set of maps Fin d → ℝᵈ; existence of exactly n disjoint simplices of
dimension d−1 is expressed via one-per-color and unique occurrence of each vertex, with the second
form using affine independence.

"Each class has its own colour" is read, as in Matoušek's restatement, as: the classes A₁, …, A_d ⊆
ℝᵈ are pairwise disjoint. General position is stated as: no hyperplane {x : ⟪u, x⟫ = c} with u ≠ 0
contains more than d points of the union.


## Not formalized

- Theorem 2 (extremal bound on nonintersecting edges of geometric uniform hypergraphs) has not been
  mapped; Conjecture 1 is separate.

## Sources consulted

- https://web.math.princeton.edu/~nalon/PDFS/Publications/Disjoint%20simplices%20and%20geometric%20hypergraphs.pdf
  (Theorems 1–2 and Lemma 2)
- https://cris.tau.ac.il/en/publications/disjoint-simplices-and-geometric-hypergraphs/
- J. Matoušek, Using the Borsuk–Ulam theorem, Theorem 3.2.1, p. 53 (restatement attributed to
  Akiyama and Alon)
