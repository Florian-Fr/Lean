# Cellular strings on polytopes

L. J. Billera, M. M. Kapranov, B. Sturmfels, *Cellular strings on polytopes*, Proc. Amer. Math. Soc.
122 (1994), no. 2, 549–555.

Source: doi:10.1090/S0002-9939-1994-1205482-0 — https://doi.org/10.1090/S0002-9939-1994-1205482-0

Formalized in this collection; the authors of the paper were not involved.

The poset of the cellular strings on an n-dimensional polytope has the homotopy type of a sphere of
dimension n − 2. Theorem 1.2, which the paper calls its main result, and the monotone path polytopes
of the simplex and the cube (Examples 3.1 and 3.2).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Polytopes.nonempty_homotopyEquiv_sphere_cellularString` | proved | For a polytope of dimension d + 2 and a linear functional that is not constant on any edge, the order complex of the poset of the cellular strings other than the polytope itself is homotopy equivalent to the sphere of dimension d. |
| Theorem 1.2 (compare) | `TopComb.Polytopes.nonempty_homotopyEquiv_Ioo_cellularString` | proved | The same poset is homotopy equivalent to the proper part of the face lattice of the vertex figure at the minimal vertex. |
| Section 1, monotone paths | `TopComb.Polytopes.isMin_cellularString_iff` | proved | The minimal cellular strings are the strings of edges, the monotone paths. |
| Section 2, coherent strings (cited) | `TopComb.FiberPolytopes.fiberFaceOrderIso` | proved | For a linear projection of a polytope, the nonempty faces of the fiber polytope are the coherent subdivisions of the projected vertices, ordered by refinement. For projections to a line this is the description of the faces of the monotone path polytope by coherent strings, stated for subdivisions in place of strings. |
| Example 3.1 | `TopComb.FiberPolytopes.monotonePathSimplexOrderIso` | proved | The monotone path polytope of a simplex of dimension m + 1 has the face poset of the cube of dimension m. |
| Example 3.2 | `TopComb.FiberPolytopes.fiberPolytope_cube` | proved | The monotone path polytope of the cube for the sum of the coordinates is the permutohedron, up to a translation and a positive factor. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.nonempty_homotopyEquiv_sphere_cellularString` | [Lean file](../../lib/TopComb/Polytopes/CellularStrings.lean) | [Audit](../../lib/Audit/CellularStrings.lean) |
| `TopComb.Polytopes.nonempty_homotopyEquiv_Ioo_cellularString` | [Lean file](../../lib/TopComb/Polytopes/CellularStrings.lean) | [Audit](../../lib/Audit/CellularStrings.lean) |
| `TopComb.Polytopes.isMin_cellularString_iff` | [Lean file](../../lib/TopComb/Polytopes/MonotonePaths.lean) | [Audit](../../lib/Audit/CellularStrings.lean) |
| `TopComb.FiberPolytopes.fiberFaceOrderIso` | [Lean file](../../lib/TopComb/FiberPolytopes/Basic.lean) | [Audit](../../lib/Audit/FiberPolytopes.lean) |
| `TopComb.FiberPolytopes.monotonePathSimplexOrderIso` | [Lean file](../../lib/TopComb/FiberPolytopes/Simplex.lean) | [Audit](../../lib/Audit/FiberPolytopes.lean) |
| `TopComb.FiberPolytopes.fiberPolytope_cube` | [Lean file](../../lib/TopComb/FiberPolytopes/Cube.lean) | [Audit](../../lib/Audit/FiberPolytopes.lean) |

## Differences from the paper

The dimension is written as n = d + 2. The case n = 1, where the sphere is empty, is not included.

A cellular string is in Lean a set of faces with more than one point whose images are consecutive.
The string that consists of the whole polytope is excluded, as in the paper, which uses proper
faces.

The proof is different. The paper compares the strings with the fibers of the functional over the
points between consecutive values at the vertices. Lean maps a string to its first face. Both use
theorems of D. Quillen on fibers.


## Not formalized

- Theorem 2.3: the inclusion of the space Ω_con, which belongs to the coherent strings, into the
  space Ω, which belongs to all strings, is a homotopy equivalence.
- The identification of the poset of the coherent strings with the boundary of the monotone path
  polytope is not stated in terms of strings.
- Example 3.3 on the permutohedron. The generalized Baues problem of Section 3 is a question of the
  paper.

## Sources consulted

- Proc. Amer. Math. Soc. 122 (1994), 549–555 (full text; Theorem 1.2, Proposition 2.1, Theorem 2.3,
  Examples 3.1–3.3)
