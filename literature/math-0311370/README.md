# The Bergman complex of a matroid and phylogenetic trees

Federico Ardila, Carly Klivans, *The Bergman complex of a matroid and phylogenetic trees*, arXiv
preprint; to appear in J. Combin. Theory Ser. B (2003).

Source: arXiv:math/0311370 — https://arxiv.org/abs/math/0311370

Formalized in this collection; the authors of the paper were not involved.

The Bergman complex of a matroid has a subdivision that is the order complex of the proper part of
the lattice of flats. The theorem on the fine subdivision (Theorem 1) and the homotopy type of the
Bergman complex.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, the fan | `TopComb.MatroidGeometry.isFanComplex_chainComplex` | proved | Every vector of the Bergman fan is in exactly one way the sum of a constant vector and a nonnegative combination of the indicator vectors of a chain of proper flats. |
| Theorem 1, flags of flats | `TopComb.MatroidGeometry.mem_bergmanFan_iff_isFlat` | proved | A vector lies in the Bergman fan if and only if its level sets are flats. |
| Theorem 1, the complex | `TopComb.MatroidGeometry.exists_homeomorph_orderComplex_bergmanComplex` | proved | The order complex of the proper part of the lattice of flats is homeomorphic to the Bergman complex, with an explicit map. |
| Corollary of Theorem 1 | `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_bergmanComplex` | proved | For a matroid of rank r ≥ 2 the Bergman complex is homotopy equivalent to a wedge of spheres of dimension r − 2. Their number is the absolute value of the Möbius number of the lattice of flats. |
| Definition of the Bergman fan | `TopComb.MatroidGeometry.mem_bergmanFan_iff_loopless` | proved | A vector lies in the Bergman fan if and only if the matroid of its optimal bases has no loops. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidGeometry.isFanComplex_chainComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/BergmanComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.mem_bergmanFan_iff_isFlat` | [Lean file](../../lib/TopComb/MatroidGeometry/BergmanFan.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.exists_homeomorph_orderComplex_bergmanComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/BergmanComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_bergmanComplex` | [Lean file](../../lib/TopComb/MatroidGeometry/BergmanComplex.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |
| `TopComb.MatroidGeometry.mem_bergmanFan_iff_loopless` | [Lean file](../../lib/TopComb/MatroidGeometry/InitialMatroid.lean) | [Audit](../../lib/Audit/MatroidGeometry.lean) |

## Differences from the paper

The paper uses the bases of minimal weight and the sublevel sets of a vector. Lean uses the bases of
maximal weight and the superlevel sets, so the fan is the negative of the fan in the paper.

The matroid has no loops. For a matroid with loops the Bergman fan is empty.


## Not formalized

- Theorem 2: the condition under which neighboring cells of the fine subdivision belong to the same
  cell of the coarse subdivision.
- Theorem 3: for the complete graph the Bergman fan is the set of ultrametrics, and hence the space
  of phylogenetic trees.
- Shellability and purity of the fine subdivision are part of the corollary in the paper. They are
  not separate statements for the Bergman complex in Lean.

## Sources consulted

- https://arxiv.org/abs/math/0311370v2 (full text; Propositions 1 and 2, Theorems 1, 2 and 3, and
  the corollary of Theorem 1)
