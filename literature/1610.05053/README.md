# Pach’s selection theorem does not admit a topological extension

Imre Bárány, Roy Meshulam, Eran Nevo, Martin Tancer, *Pach’s selection theorem does not admit a
topological extension*, Discrete & Computational Geometry 60(2), 420–429, 2018.

Source: arXiv:1610.05053 — https://arxiv.org/abs/1610.05053

Formalized in this collection; the authors of the paper were not involved.

Pach’s selection theorem finds, in d + 1 sets of n points in d-dimensional space, subsets of size
proportional to n such that all simplices with one vertex in each subset have a common point. The
paper shows that this does not hold for continuous maps in place of affine ones: the size of the
subsets is then at most of order n^(1/d). A size of order (log n)^(1/d) is always possible. Theorems
1.2, 1.3 and 2.1, with the blocking property behind Proposition 3.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.TopologicalPach.upper` | proved | For d ≥ 1 and n ≥ (2d)^d the topological Pach number τ(d, n) is at most 16 d n^(1/d). |
| Theorem 1.3 | `TopComb.TopologicalPach.lower` | proved | For every d ≥ 1 there is c > 0 such that τ(d, n) is at least c (log n)^(1/d) for all n ≥ 1. |
| Theorem 2.1 | `TopComb.TopologicalPach.lattice_bound` | proved | In a finite graded lattice of rank d + 1 with at least n(d + 1) atoms there is a set of τ(d, n) atoms whose number of coatoms above is at most d/(d + 1) times the sum of the number of all coatoms and the largest number of coatoms above one atom. |
| Definition of τ(d, n) | `TopComb.TopologicalPach.guaranteed_number` | proved | For every continuous map of the join of d + 1 sets of n points to ℝ^d there are subsets of size τ(d, n) such that the images of all simplices with one vertex in each subset have a common point. |
| Proposition 3.1, blocking property | `TopComb.TopologicalPach.ideal_map` | proved | For vertices labelled by nonzero elements of a finite lattice of rank d + 1 there is a continuous map to ℝ^d with the following property. For every point u there are at most d vertices such that every proper lattice element c, for which u is in the image of a face with labels below c, is above the label of one of them. |
| Proof of Theorem 1.2, finite fields | `TopComb.TopologicalPach.field_bound` | proved | If a finite field has q ≥ 2(d + 1) elements and n ≤ q^d, then τ(d, n) is at most 2(d + 1) q. |
| Proof of Theorem 1.3, topological overlap | `TopComb.TopologicalPach.transversal_overlap` | proved | For every d ≥ 1 there is δ > 0 such that for every continuous map of the join of d + 1 sets of n points to ℝ^d some point is in the images of at least δ n^(d+1) of the maximal simplices. |
| Theorem 4.2, partite form | `TopComb.TopologicalPach.logarithmic_bound` | proved | If a set of (d + 1)-tuples has density at least δ and contains no box of side m + 1, then m is at least a constant times (log n)^(1/d). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TopologicalPach.upper` | [Lean file](../../lib/TopComb/TopologicalPach/Upper.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.lower` | [Lean file](../../lib/TopComb/TopologicalPach/Lower.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.lattice_bound` | [Lean file](../../lib/TopComb/TopologicalPach/Lattice.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.guaranteed_number` | [Lean file](../../lib/TopComb/TopologicalPach/Pach.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.ideal_map` | [Lean file](../../lib/TopComb/TopologicalPach/Flats.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.field_bound` | [Lean file](../../lib/TopComb/TopologicalPach/FieldBound.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.transversal_overlap` | [Lean file](../../lib/TopComb/TopologicalPach/Lower.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |
| `TopComb.TopologicalPach.logarithmic_bound` | [Lean file](../../lib/TopComb/TopologicalPach/Logarithm.lean) | [Audit](../../lib/Audit/TopologicalPach.lean) |

## Differences from the paper

The constant in Theorem 1.2 is 16d. The proof in the paper gives 4(d + 1)((d + 1)² n)^(1/d).

Theorem 1.3 is stated for n ≥ 1.

Theorem 2.1 is proved for every strictly increasing rank function with the value 0 at the least and
d + 1 at the greatest element, and for arbitrary subsets of the elements of rank 1 and of rank d.

The map of Claim 3.2 is affine on the barycentric subdivision of the join. The paper extends it from
skeleton to skeleton, with the contractibility of cones.

In the application to finite fields the d + 1 vertex sets are labelled with the same points of an
affine chart, and linear forms are counted in place of hyperplanes. The paper uses disjoint sets of
atoms. A second moment estimate replaces the inequality of Corrádi.

The lower bound uses a count of boxes in (d + 1)-partite hypergraphs in place of the theorem of
Erdős on uniform hypergraphs.


## Not formalized

- The stronger form of Theorem 1.2 from the proof overview: one map of a large simplex to ℝ^d such
  that the bound holds for any choice of d + 1 disjoint sets of n vertices.
- Theorem 1.1 of Pach, the first selection theorem (Theorem 1.4), and Theorem 4.2 of Erdős for
  hypergraphs that are not partite.
- The later bound of Bukh and Hubard, which the paper mentions.

## Sources consulted

- arXiv:1610.05053v2 (full text)
