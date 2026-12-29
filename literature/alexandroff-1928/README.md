# Über den allgemeinen Dimensionsbegriff und seine Beziehungen zur elementaren geometrischen Anschauung

Paul Alexandroff, *Über den allgemeinen Dimensionsbegriff und seine Beziehungen zur elementaren
geometrischen Anschauung*, Math. Ann. 98 (1928), 617–635.

Source: https://eudml.org/doc/159232 — https://eudml.org/doc/159232

Formalized in this collection; the authors of the paper were not involved.

A compact subset of a Euclidean space, or of the Hilbert cube, has dimension n if and only if n is
the least dimension of the polyhedra into which it can be deformed with arbitrarily small
displacements. The deformation can be chosen on the whole space, and such that it carries a
neighborhood of the set into a polyhedron. A supplement characterizes the dimension of compact
metric spaces by maps onto polyhedra with small fibers. The characterization of dimension by maps
onto polyhedra with small fibers, and the characterization by small displacements for compact
subsets of normed spaces.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Supplementary remark, p. 635 | `TopComb.hasCoveringDimLE_iff_forall_exists_surjective_realization` | proved | A compact metric space has covering dimension at most n if and only if for every ε > 0 there is a map onto the realization of a finite simplicial complex of dimension at most n such that points with the same image have distance less than ε. |
| Satz I, with the principle of invariance | `IsCompact.hasCoveringDimLE_iff_forall_exists_displacement` | proved-weaker | A compact subset of a normed space has covering dimension at most n if and only if for every ε > 0 it has a continuous map into a finite union of simplices of dimension at most n that moves every point by less than ε. In Satz I the map is onto the complex and is the restriction of a deformation of the whole space that moves no point by more than ε. |
| Subdivided nerves (compare) | `TopComb.exists_surjective_realization` | proved | For a finite open cover of a compact Hausdorff space of covering dimension at most n there are a finite complex of dimension at most n, with members of the cover as vertices, and a map onto its realization such that each vertex coordinate vanishes outside of the member. |
| Sufficiency of maps with small fibers | `TopComb.hasCoveringDimLE_of_forall_exists_fiber_subset` | proved | If every finite open cover admits a closed map to a space of covering dimension at most n whose nonempty fibers lie in members of the cover, the space has covering dimension at most n. |
| Dimension of a complex | `TopComb.hasCoveringDimLE_realization` | proved | A finite simplicial complex of dimension at most n has covering dimension at most n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.hasCoveringDimLE_iff_forall_exists_surjective_realization` | [Lean file](../../lib/TopComb/Dimension/EpsilonMaps.lean) | [Audit](../../lib/Audit/EpsilonMaps.lean) |
| `IsCompact.hasCoveringDimLE_iff_forall_exists_displacement` | [Lean file](../../lib/TopComb/Dimension/EpsilonMaps.lean) | [Audit](../../lib/Audit/EpsilonMaps.lean) |
| `TopComb.exists_surjective_realization` | [Lean file](../../lib/TopComb/Dimension/EpsilonMaps.lean) | [Audit](../../lib/Audit/EpsilonMaps.lean) |
| `TopComb.hasCoveringDimLE_of_forall_exists_fiber_subset` | [Lean file](../../lib/TopComb/Dimension/EpsilonMaps.lean) | [Audit](../../lib/Audit/EpsilonMaps.lean) |
| `TopComb.hasCoveringDimLE_realization` | [Lean file](../../lib/TopComb/Dimension/EpsilonMaps.lean) | [Audit](../../lib/Audit/EpsilonMaps.lean) |

## Differences from the paper

Dimension is covering dimension, the form of the definition that the paper uses in its proofs
through covers by small closed sets.

The paper states Satz I and Satz II for sets of dimension exactly λ, with complexes of dimension λ
that cannot be replaced by complexes of smaller dimension for small ε. The formal statements are
equivalences for dimension at most n, which give this form.

The complexes of Satz I may have simplices that intersect in the ambient space. So the finite unions
of simplices in the formal statement are complexes in the sense of the paper.


## Not formalized

- Satz I: the map onto the complex, and the deformation of the whole space.
- Satz II: a deformation of the whole space that carries a closed neighborhood of the set into a
  complex of the same dimension and, for Euclidean spaces, fixes the points of distance more than ε
  from the set.
- The auxiliary theorem on systems of polyhedra (Hilfssatz) and the description of the complexes as
  subdivided nerves.

## Sources consulted

- Printed paper in German (full text, pp. 617–635)
