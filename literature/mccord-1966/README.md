# Singular homology groups and homotopy groups of finite topological spaces

Michael C. McCord, *Singular homology groups and homotopy groups of finite topological spaces*, Duke
Math. J. 33 (1966), 465–474.

Source: doi:10.1215/S0012-7094-66-03352-7 — https://doi.org/10.1215/S0012-7094-66-03352-7

Formalized in this collection; the authors of the paper were not involved.

Finite topological spaces and finite simplicial complexes have the same homotopy types up to weak
homotopy equivalence. The order complex of a finite T₀ space maps to the space by a weak homotopy
equivalence, and the poset of simplices of a complex is a finite space that receives such a map from
the complex. The paper proves both statements for Alexandroff spaces and arbitrary complexes, with
naturality. McCord’s map for finite T₀ spaces and for T₀ Alexandroff spaces in which every point has
a finite smallest neighborhood, and the passage from an arbitrary space to its T₀ quotient.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (i), Theorem 2 for finite spaces | `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_mccordMap` | proved-weaker | For a finite poset X with the lower sets as open sets, McCord’s map from the realization of the order complex to X is a weak homotopy equivalence. The map sends a point to the minimum of the vertices of its open simplex, as in the paper. Theorem 1 (i) for a finite space that is not T₀ follows with Theorem 4 (i). |
| Theorem 2, locally finite spaces | `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_mccordMap_of_finite_Iic` | proved-weaker | The same for every poset in which each element has finitely many elements below it, that is, for locally finite T₀ spaces. Theorem 2 is for all T₀ spaces in which arbitrary intersections of open sets are open. |
| Section 2, topologies and orders | `TopComb.FiniteSpaces.isLowerSet_specializationOrder` | proved | A T₀ Alexandroff space carries the topology of the lower sets of its specialization order. |
| Theorem 4 (i) | `TopComb.FiniteSpaces.separationQuotientHomotopyEquiv` | proved | The quotient map of a space to its T₀ quotient is a homotopy equivalence. The formal statement is for all topological spaces; Theorem 4 is for Alexandroff spaces. Parts (ii) and (iii) are in Mathlib. |
| Homotopy classes of maps, existence (further result) | `TopComb.FiniteSpaces.exists_homotopic_mccordMap_comp` | proved | For a finite T₀ space X, every map from a space P with P and P × [0, 1] normal to X lifts to the order complex up to homotopy. |
| Homotopy classes of maps, uniqueness (further result) | `TopComb.FiniteSpaces.homotopic_of_mccordMap_comp` | proved | Two maps to the order complex are homotopic if their compositions with McCord’s map are homotopic. |
| Theorem 6 (compare) | `TopComb.StratifyingPoset.exists_homotopyEquiv` | proved-weaker | A gluing theorem for homotopy equivalences: finitely many open sets of a metrizable space, indexed by a finite poset, such that every point of the intersection of two of them lies in one that is contained in both. Theorem 6 is for weak homotopy equivalences, arbitrary spaces and arbitrary covers of this kind. |
| Theorem 6, homotopy equivalences (compare) | `TopComb.exists_isOpen_union_isEmpty_homotopyEquiv` | proved | A map from the circle to a space with four points that restricts to homotopy equivalences over two open sets and their intersection is not a homotopy equivalence. So the conclusion of Theorem 6 is a weak homotopy equivalence for general spaces. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_mccordMap` | [Lean file](../../lib/TopComb/FiniteSpaces/McCord.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.isWeakHomotopyEquivalence_mccordMap_of_finite_Iic` | [Lean file](../../lib/TopComb/FiniteSpaces/McCord.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.isLowerSet_specializationOrder` | [Lean file](../../lib/TopComb/FiniteSpaces/Fences.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.separationQuotientHomotopyEquiv` | [Lean file](../../lib/TopComb/FiniteSpaces/FiniteTopology.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.exists_homotopic_mccordMap_comp` | [Lean file](../../lib/TopComb/FiniteSpaces/McCord.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.homotopic_of_mccordMap_comp` | [Lean file](../../lib/TopComb/FiniteSpaces/McCord.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.StratifyingPoset.exists_homotopyEquiv` | [Lean file](../../lib/TopComb/GraphConfiguration/StratifyingPoset.lean) | [Audit](../../lib/Audit/GraphConfiguration.lean) |
| `TopComb.exists_isOpen_union_isEmpty_homotopyEquiv` | [Lean file](../../lib/TopComb/Hocolim/GluingExample.lean) | [Audit](../../lib/Audit/NerveDiagrams.lean) |

## Differences from the paper

Posets are the formal model of T₀ Alexandroff spaces, with the lower sets as open sets. The same
convention is used in the paper.

The formal results on McCord’s map assume that the space is finite or that every point has a finite
smallest neighborhood. Theorem 2 has no such condition.

The formal theorems on homotopy classes of maps to finite spaces do not occur in the paper.


## Not formalized

- Theorem 1 (i) as one statement for all finite spaces.
- Theorem 1 (ii) and Theorem 3: the weak homotopy equivalence from a simplicial complex to the space
  of its simplices, with its naturality up to homotopy.
- Theorem 2 for T₀ Alexandroff spaces that are not locally finite.
- Theorem 5: the non-Hausdorff suspension.
- Theorem 6: weak homotopy equivalences are detected on basis-like open covers.
- Corollaries 1 and 2: the homology of pairs and local homology.

## Sources consulted

- Printed paper (full text, pp. 465–474)
