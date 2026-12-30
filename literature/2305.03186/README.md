# The Nevo–Santos–Wilson spheres are shellable

Yirong Yang, *The Nevo–Santos–Wilson spheres are shellable*, arXiv (2023).

Source: arXiv:2305.03186 — https://arxiv.org/abs/2305.03186

Formalized in this collection; the authors of the paper were not involved.

Nevo, Santos and Wilson constructed 2^Ω(N^d) combinatorially distinct simplicial (2d − 1)-spheres
with N vertices by modifying a join of d paths. The paper shows that all spheres of this
construction are shellable. With results of Kalai, Lee, Benedetti and Ziegler and the upper bound
theorem it follows that there are 2^Θ(N^⌈D/2⌉) shellable simplicial D-spheres with N vertices for
every D ≥ 3. Theorem 1.1, Corollary 1.2, Proposition 3.2 for the whole ball, the shelling of the
cone over the boundary in Section 4, and the description of the construction in Section 2.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.NSWConstruction.shellable_sphere` | proved | For d ≥ 2, paths with at least three vertices and every choice of one of the two triangulations at each diagonal cell, the complex of Construction 3 of Nevo, Santos and Wilson, as described in Section 2.2, is shellable and a combinatorial (2d − 1)-sphere. |
| Section 2.2, the complex | `TopComb.NSWConstruction.construction_eq` | proved | The union of the triangulated diagonal cells, the cones over the connecting paths and the cone over the boundary is the complex that is shelled. |
| Section 2.2, the corner cell | `TopComb.NSWConstruction.omitted_iff` | proved | A cell of the grid lies in no block B_k if and only if all its coordinates are maximal and d + 2 divides d(n − 1). |
| Section 2.2, the modified ball | `TopComb.NSWConstruction.ball_boundary` | proved | The modified ball is shellable and a combinatorial ball, and its boundary is the link of the last cone point. |
| Section 2.2, the cone over the boundary | `TopComb.NSWConstruction.coning` | proved | The sphere is the union of the modified ball and the cone over its boundary. |
| Section 2.2, vertices | `TopComb.NSWSpheres.vertex_iff` | proved | The vertices of the sphere are the vertices of the paths, the cone points of the blocks and the last cone point. |
| Section 2.2, number of vertices | `TopComb.NSWSpheres.vertices_card` | proved | For paths with n vertices there are d·n + ⌈d(n − 1)/(d + 2)⌉ + 1 such vertices. |
| Proposition 3.2 | `TopComb.NSWSpheres.Tile.ball_shellable` | proved | The modified ball is shellable, for every choice of the triangulations. |
| Section 4 | `TopComb.NSWSpheres.Tile.cap_shellable` | proved | The cone over the boundary of the modified ball is shellable. |
| Corollary 1.2 | `TopComb.SphereCounts.yang` | proved | For every D ≥ 3 there are positive integers A and B such that for all large N the number of combinatorial types of shellable D-spheres with N vertices lies between 2^⌊N^⌈D/2⌉/A⌋ and 2^(B·N^⌈D/2⌉). |
| Corollary 1.2, lower bound | `TopComb.SphereCounts.lower` | proved | The lower bound for the number of combinatorial types, for all large N. |
| Corollary 1.2, upper bound | `TopComb.SphereCounts.upper` | proved | The upper bound for the number of combinatorial types, for all N ≥ D + 1. |
| Corollary 1.2, labeled spheres | `TopComb.NSWSpheres.count_lower` | proved | For D ≥ 3 and all large N there are at least 2^⌊N^⌈D/2⌉/A⌋ shellable combinatorial D-spheres with the vertex set {0, …, N − 1}, from the construction in dimension 2d − 1 and its suspension in dimension 2d. |
| Corollary 1.2, encoding | `TopComb.ShellableCount.encodings` | proved | For D ≥ 3 there is a constant C such that the shellable combinatorial D-spheres with N vertices and at most M facets have at most 2^(CM) combinatorial types. |
| Corollary 1.2, upper bound theorem | `TopComb.SphereCounts.facets` | proved | A shellable combinatorial D-sphere with N ≥ D + 1 vertices has at most (D + 2)·N^⌈D/2⌉ facets. |
| Section 2.1, simplicial spheres | `TopComb.SphereCounts.spheres_iff` | proved | A shellable complex is a combinatorial sphere if and only if its geometric realization is homeomorphic to a sphere. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.NSWConstruction.shellable_sphere` | [Lean file](../../lib/TopComb/NSWConstruction/Main.lean) | [Audit](../../lib/Audit/NSWConstruction.lean) |
| `TopComb.NSWConstruction.construction_eq` | [Lean file](../../lib/TopComb/NSWConstruction/Main.lean) | [Audit](../../lib/Audit/NSWConstruction.lean) |
| `TopComb.NSWConstruction.omitted_iff` | [Lean file](../../lib/TopComb/NSWConstruction/Corner.lean) | [Audit](../../lib/Audit/NSWConstruction.lean) |
| `TopComb.NSWConstruction.ball_boundary` | [Lean file](../../lib/TopComb/NSWConstruction/Boundary.lean) | [Audit](../../lib/Audit/NSWConstruction.lean) |
| `TopComb.NSWConstruction.coning` | [Lean file](../../lib/TopComb/NSWConstruction/Boundary.lean) | [Audit](../../lib/Audit/NSWConstruction.lean) |
| `TopComb.NSWSpheres.vertex_iff` | [Lean file](../../lib/TopComb/NSWSpheres/Vertices.lean) | [Audit](../../lib/Audit/NSWSpheres.lean) |
| `TopComb.NSWSpheres.vertices_card` | [Lean file](../../lib/TopComb/NSWSpheres/Vertices.lean) | [Audit](../../lib/Audit/NSWSpheres.lean) |
| `TopComb.NSWSpheres.Tile.ball_shellable` | [Lean file](../../lib/TopComb/NSWSpheres/Ball.lean) | [Audit](../../lib/Audit/NSWSpheres.lean) |
| `TopComb.NSWSpheres.Tile.cap_shellable` | [Lean file](../../lib/TopComb/NSWSpheres/Closing.lean) | [Audit](../../lib/Audit/NSWSpheres.lean) |
| `TopComb.SphereCounts.yang` | [Lean file](../../lib/TopComb/SphereCounts/Yang.lean) | [Audit](../../lib/Audit/SphereCounts.lean) |
| `TopComb.SphereCounts.lower` | [Lean file](../../lib/TopComb/SphereCounts/Yang.lean) | [Audit](../../lib/Audit/SphereCounts.lean) |
| `TopComb.SphereCounts.upper` | [Lean file](../../lib/TopComb/SphereCounts/Yang.lean) | [Audit](../../lib/Audit/SphereCounts.lean) |
| `TopComb.NSWSpheres.count_lower` | [Lean file](../../lib/TopComb/NSWSpheres/Counting.lean) | [Audit](../../lib/Audit/NSWSpheres.lean) |
| `TopComb.ShellableCount.encodings` | [Lean file](../../lib/TopComb/ShellableCount/Encoding.lean) | [Audit](../../lib/Audit/ShellableCount.lean) |
| `TopComb.SphereCounts.facets` | [Lean file](../../lib/TopComb/SphereCounts/Facets.lean) | [Audit](../../lib/Audit/SphereCounts.lean) |
| `TopComb.SphereCounts.spheres_iff` | [Lean file](../../lib/TopComb/SphereCounts/Topological.lean) | [Audit](../../lib/Audit/SphereCounts.lean) |

## Differences from the paper

The shelling of the modified ball orders the facets of each block by the potential 2∑ i·x_i − (s(x)
− s_k)², where s(x) is the index sum and s_k the least index sum of the block, in place of the
recursive order of Section 3.3 and the induction on layers. The sphere property is proved with the
criterion for shellable closed pseudomanifolds.

If d + 2 divides d(n − 1), the corner cell (n − 1, …, n − 1) lies in no block B_k and is not in the
modified ball, as in Section 4. The remark in Section 2.2 that the join of paths is the union of the
balls B_k does not hold in this case. The formal construction follows Section 4.

The choice of a triangulation at each diagonal cell is an arbitrary predicate on the cells. The
cells are indexed from 0, and the formal statements use paths with n + 2 vertices.

The lower bound of Corollary 1.2 is proved with a subfamily of the construction, in which the
choices can be read off from the faces, and with suspensions for even D. The results of Kalai and
Lee are not used. Stellar subdivisions of facets give every large number of vertices.

The upper bound of Corollary 1.2 uses an encoding of shellable spheres by their shellings and the
upper bound theorem, in place of the count of locally constructible spheres of Benedetti and
Ziegler.

Simplicial spheres are combinatorial spheres; for shellable complexes this is equivalent to a
geometric realization homeomorphic to a sphere. Combinatorial types are orbits under the
permutations of the N vertices.


## Not formalized

- The count of locally constructible spheres of Benedetti and Ziegler and the count of Nevo, Santos
  and Wilson for the whole construction.
- The recursive order of Section 3.3 with Lemmas 3.5 to 3.12, Proposition 3.4, and the shelling of
  the boundary in Lemma 4.1 and Proposition 4.2.
- The figures and examples.

## Sources consulted

- arXiv:2305.03186v2 (full text)
