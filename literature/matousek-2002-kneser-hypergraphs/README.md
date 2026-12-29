# On the chromatic number of Kneser hypergraphs

Jiří Matoušek, *On the chromatic number of Kneser hypergraphs*, Proceedings of the American
Mathematical Society 130, 2509–2514 (2002).

Formalized in this collection; the authors of the paper were not involved.

A short proof of the theorem of Kříž, which bounds the chromatic number of a Kneser hypergraph from
below by the r-colorability defect of the set system divided by r − 1. A coloring gives an
equivariant map between two complexes of tuples of sets, and their indices are compared. Theorem 1.1
for every r ≥ 2, for a prime r with the proof of the paper.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, with the proof of the paper | `TopComb.TupleComplex.colorabilityDefect_le_familyChromatic` | proved | For a family F of nonempty subsets of a finite set and r ≥ 2, cd_r(F) ≤ (r − 1)·χ(KG^r(F)). |
| Theorem 1.1, noncolorability form, with the proof of the paper | `TopComb.TupleComplex.not_familyColorable` | proved | If (r − 1)m < cd_r(F), the hypergraph KG^r(F) has no proper coloring with m colors. |
| Theorem 1.1 for a prime r = p (Section 3), with the proof of the paper | `TopComb.TupleComplex.colorabilityDefect_le_of_prime` | proved | If KG^p(F) has a proper coloring with m colors, then cd_p(F) ≤ m(p − 1). |
| Section 3, the map f: K → L | `TopComb.TupleComplex.colorEquivariantMap` | proved | A proper coloring of KG^p(F) with m colors gives an equivariant map from the complex K(X, p, l) of tuples of disjoint sets that miss at most l points to the complex L of tuples of color sets, for l < cd_p(F). |
| Section 3, the index of L | `TopComb.TupleComplex.succ_gIndex_colorTuple_le` | proved | ind L + 1 ≤ m(p − 1), from the dimension of L and the free action. |
| Section 3, the index of K | `TopComb.TupleComplex.le_gIndex_coverTuple` | proved | ind K(X, p, l) ≥ l for l < n, by the inequality of Sarkaria for the join of K and the complex K₁ of the remaining tuples. |
| Theorem 1.1, by another proof | `TopComb.colorabilityDefect_le_familyChromatic` | proved | For a family F of nonempty subsets of a finite set and r ≥ 2, cd_r(F) ≤ (r − 1)·χ(KG^r(F)). |
| Theorem 1.1, noncolorability form, by another proof | `TopComb.not_familyColorable_of_colorabilityDefect` | proved | If (r − 1)c < cd_r(F), the hypergraph KG^r(F) has no proper coloring with c colors. |
| Introduction, theorem of Alon, Frankl and Lovász (quoted) | `TopComb.familyChromatic_kSets` | proved | For r ≥ 2, k ≥ 1 and n ≥ rk the chromatic number of the r-uniform Kneser hypergraph of the k-subsets of an n-set is ⌈(n − r(k − 1))/(r − 1)⌉. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TupleComplex.colorabilityDefect_le_familyChromatic` | [Lean file](../../lib/TopComb/Kneser/TupleComplexes.lean) | [Audit](../../lib/Audit/KneserTupleComplexes.lean) |
| `TopComb.TupleComplex.not_familyColorable` | [Lean file](../../lib/TopComb/Kneser/TupleComplexes.lean) | [Audit](../../lib/Audit/KneserTupleComplexes.lean) |
| `TopComb.TupleComplex.colorabilityDefect_le_of_prime` | [Lean file](../../lib/TopComb/Kneser/TupleComplexes.lean) | [Audit](../../lib/Audit/KneserTupleComplexes.lean) |
| `TopComb.TupleComplex.colorEquivariantMap` | [Lean file](../../lib/TopComb/Kneser/TupleComplexes.lean) | [Audit](../../lib/Audit/KneserTupleComplexes.lean) |
| `TopComb.TupleComplex.succ_gIndex_colorTuple_le` | [Lean file](../../lib/TopComb/Kneser/TupleComplexes.lean) | [Audit](../../lib/Audit/KneserTupleComplexes.lean) |
| `TopComb.TupleComplex.le_gIndex_coverTuple` | [Lean file](../../lib/TopComb/Kneser/TupleComplexes.lean) | [Audit](../../lib/Audit/KneserTupleComplexes.lean) |
| `TopComb.colorabilityDefect_le_familyChromatic` | [Lean file](../../lib/TopComb/Kneser/Product.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.not_familyColorable_of_colorabilityDefect` | [Lean file](../../lib/TopComb/Kneser/Product.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.familyChromatic_kSets` | [Lean file](../../lib/TopComb/Kneser/AlmostBounds.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

The members of the set system are nonempty in Lean. If the empty set is a member, no tuple of sets
satisfies the condition in the definition of the colorability defect.

The ground set in Lean is {0, …, n − 1}, the vertices of the hypergraph are the members of the
family, and an edge consists of r pairwise disjoint members.

The paper proves the case of a prime r and quotes the step to composite r from Kříž. Lean proves
this step (TopComb.not_familyColorable_mul), as in arXiv:1710.09434.

For the complex L the preprint prints the dimension m(p − 1). The formalization uses m(p − 1) − 1:
the union of the smallest tuple of a chain is nonempty, so a chain has at most m(p − 1) elements.
With the lower bound l for the index of K this gives l < m(p − 1) for all l below the colorability
defect, which is the theorem.

The paper identifies the barycentric subdivision of a join of n copies of ℤ/p with the complex of
all tuples of disjoint sets. Lean uses the map in one direction, for the tuples that miss at most l
points.

The library has a second proof of Theorem 1.1, for prime powers with a topological Tverberg theorem
with constraints, followed by the same product step.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Preprint of the author, KAM Series 2000-460, Charles University, Prague (6 pages; read in full)
- Proc. Amer. Math. Soc. 130 (2002), 2509–2514 (the journal version was not compared)
