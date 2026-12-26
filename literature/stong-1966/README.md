# Finite topological spaces

R. E. Stong, *Finite topological spaces*, Trans. Amer. Math. Soc. 123 (1966), no. 2, 325–340.

Source: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/stong2.pdf — https://webhomes.maths.ed.ac.uk/~v1ranick/papers/stong2.pdf

Formalized in this collection; the authors of the paper were not involved.

The classification of finite topological spaces by homotopy type, by means of cores. The homotopy
classification of finite spaces in Section 4 (Theorems 2, 3 and 4 and Corollary 4) without base
points, and the description of homotopies between maps of finite spaces.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 7 | `TopComb.FiniteSpaces.nonempty_homeomorph_iff_orderIso` | proved | Two spaces whose open sets are the lower sets of a preorder are homeomorphic if and only if the preorders are isomorphic. |
| Corollaries 2 and 3 | `TopComb.FiniteSpaces.homotopic_iff_fence` | proved | Two maps between finite spaces are homotopic if and only if they are connected by a sequence of maps in which neighbors are comparable. |
| Theorem 2, T₀ spaces | `TopComb.FiniteSpaces.exists_isCore` | proved | Every finite partially ordered set has a core: a subset without linear and colinear points that is reached by the removal of such points one at a time. |
| Theorem 2, the retraction | `TopComb.FiniteSpaces.IsBeatPoint.deformsOnto` | proved | The removal of a linear or colinear point is a strong deformation retraction. |
| Theorem 2, all finite spaces | `TopComb.FiniteSpaces.exists_isMinimalFinite` | proved | Every finite space is homotopy equivalent to a minimal finite space. In Lean this space is a subspace of the T₀ quotient of the given space. |
| Theorem 3 | `TopComb.FiniteSpaces.eq_id_of_homotopic` | proved | A map of a core to itself that is homotopic to the identity is the identity. |
| Theorem 3, relative form | `TopComb.FiniteSpaces.eq_id_of_homotopicRel` | proved | The same for homotopies relative to a subset that contains all linear and colinear points. For a subset with one point this is the statement with a base point. |
| Theorem 4, T₀ spaces | `TopComb.FiniteSpaces.nonempty_homotopyEquiv_iff_orderIso_core` | proved | Two finite T₀ spaces are homotopy equivalent if and only if their cores are isomorphic as partially ordered sets. |
| Theorem 4, homeomorphisms | `TopComb.FiniteSpaces.IsMinimalFinite.exists_homeomorph` | proved | Every homotopy equivalence between minimal finite spaces is a homeomorphism. |
| Remark 2 after Theorem 4 | `TopComb.FiniteSpaces.natCard_le_of_homotopyEquiv` | proved | A core has the smallest number of points among the finite T₀ spaces of its homotopy type. |
| Corollary 4 | `TopComb.FiniteSpaces.contractibleSpace_iff_strongCollapsesTo_point` | proved | A finite T₀ space is contractible if and only if it is reduced to a point by the removal of linear and colinear points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FiniteSpaces.nonempty_homeomorph_iff_orderIso` | [Lean file](../../lib/TopComb/FiniteSpaces/Fences.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.homotopic_iff_fence` | [Lean file](../../lib/TopComb/FiniteSpaces/Fences.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.exists_isCore` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.IsBeatPoint.deformsOnto` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.exists_isMinimalFinite` | [Lean file](../../lib/TopComb/FiniteSpaces/FiniteTopology.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.eq_id_of_homotopic` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.eq_id_of_homotopicRel` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.nonempty_homotopyEquiv_iff_orderIso_core` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.IsMinimalFinite.exists_homeomorph` | [Lean file](../../lib/TopComb/FiniteSpaces/FiniteTopology.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.natCard_le_of_homotopyEquiv` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |
| `TopComb.FiniteSpaces.contractibleSpace_iff_strongCollapsesTo_point` | [Lean file](../../lib/TopComb/FiniteSpaces/BeatPoints.lean) | [Audit](../../lib/Audit/FiniteSpaces.lean) |

## Differences from the paper

The terms are those of later papers: a linear or colinear point is a beat point in Lean. The core of
a finite space is constructed for T₀ spaces. Other spaces are replaced by their T₀ quotient, whereas
the paper takes a subspace.

Theorems 2 and 4 are formalized without base points.


## Not formalized

- Theorem 1: the correspondence between finite spaces and classes of integer matrices.
- Theorems 2 and 4 for spaces with a base point.
- Theorems 5 and 6: the classification of the finite H-spaces.
- Theorem 7 and Corollary 5: homotopy classes of maps from a finite simplicial complex to a finite
  space.

## Sources consulted

- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/stong2.pdf (full text, a scan; Theorems 1–7,
  Corollaries 1–5)
