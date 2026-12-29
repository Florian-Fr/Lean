# Stellar theory for flag complexes

Frank H. Lutz, Eran Nevo, *Stellar theory for flag complexes*, Mathematica Scandinavica 118 (2016),
no. 1, 70–82.

Source: arXiv:1302.5197 — https://arxiv.org/abs/1302.5197

Formalized in this collection; the authors of the paper were not involved.

Two flag simplicial complexes are piecewise linearly homeomorphic if and only if they are connected
by a sequence of flag complexes in which subsequent complexes differ by the subdivision of an edge.
Subdivisions of edges and contractions of edges in no induced 4-cycle lead from the octahedral
sphere to all flag piecewise linear spheres of the same dimension. Main Theorem 1.2, Corollaries
1.3, 4.1 and 6.2, Proposition 3.1, and Lemmas 5.1 and 5.2 with two examples.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main Theorem 1.2 | `TopComb.StellarMoves.plHomeomorphic_iff_exists_flag_sequence` | proved | Two finite flag complexes are piecewise linearly homeomorphic if and only if they are connected, up to relabeling, by subdivisions of edges and their inverses with flag complexes only. |
| Corollary 1.3 | `TopComb.StellarMoves.plHomeomorphic_cliqueComplex_iff` | proved | The clique complexes of two finite graphs are piecewise linearly homeomorphic if and only if the graphs are connected by the operation that places a vertex in the middle of an edge and joins it to all common neighbors of the ends, and its inverse. |
| Proposition 3.1 | `TopComb.StellarMoves.reflTransGen_barycentricSubdivision` | proved | Every finite simplicial complex is connected to its barycentric subdivision by a sequence of subdivisions of edges. |
| Corollary 4.1 | `TopComb.StellarMoves.plHomeomorphic_iff_exists_edge_sequence` | proved | Two finite simplicial complexes are piecewise linearly homeomorphic if and only if they are connected, up to relabeling, by subdivisions of edges and their inverses. |
| Corollary 6.2 | `TopComb.StellarMoves.isFlag_and_isCombinatorialSphere_iff_reflTransGen` | proved | A complex is a flag complex and a combinatorial n-sphere if and only if it can be reached from the octahedral n-sphere by subdivisions of edges and admissible contractions. |
| Corollary 6.2, flag complexes | `TopComb.StellarMoves.IsAdmissibleContraction.isFlag` | proved | The contraction of an edge in no induced cycle of length four preserves flag complexes. |
| Corollary 6.2, spheres | `TopComb.StellarMoves.isCombinatorialSphere_map_contractTo` | proved | The contraction of an edge of a flag sphere gives a combinatorial sphere. |
| Corollary 6.2, inverse operation | `TopComb.StellarMoves.IsEdgeSubdivision.isAdmissibleContraction` | proved | The inverse of the subdivision of an edge of a flag complex is an admissible contraction. |
| Lemma 5.2, flag complexes | `TopComb.StellarMoves.IsEdgeSubdivision.isFlag` | proved | The subdivision of an edge of a flag complex is a flag complex. |
| Lemma 5.2, example | `TopComb.StellarMoves.exists_missingFaceSizeSum_lt` | proved | There is a complex with an edge in no missing face of at least three vertices for which the sum of the sizes of these missing faces increases from 3 to 6 under the subdivision of the edge. |
| Lemma 5.1, example | `TopComb.StellarMoves.exists_missingFaceSizeSum_eq` | proved | There is a complex with an edge in a missing face of three vertices for which this sum is 6 before and after the subdivision of the edge. |
| Barycentric subdivisions | `TopComb.StellarMoves.sameEdgeType_faceChains` | proved | The barycentric subdivisions of a finite complex and of its subdivision at an edge are connected by subdivisions of edges and their inverses with flag complexes only. |
| Reduction to edges | `TopComb.StellarMoves.stellarSubdivision_induction` | proved | A symmetric and transitive relation between finite complexes that contains the subdivisions at vertices and edges contains all stellar subdivisions. |
| Clique complexes | `TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex_eq` | proved | The subdivisions of two edges in the clique complexes of two graphs agree if the graphs differ by the exchange of these edges and the common neighbors agree. |
| Clique complexes | `TopComb.StellarMoves.isEdgeSubdivision_middleSubdivision` | proved | The operation on graphs in Corollary 1.3 is the subdivision of an edge of the clique complex. |
| Octahedral spheres | `TopComb.StellarMoves.isCombinatorialSphere_octahedralSphere` | proved | The boundary of the cross-polytope is a combinatorial sphere. |
| Barycentric subdivisions | `TopComb.StellarMoves.map_barycentricSubdivision` | proved | The complex of the chains of faces, as a complex on finite sets, is the barycentric subdivision. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.StellarMoves.plHomeomorphic_iff_exists_flag_sequence` | [Lean file](../../lib/TopComb/StellarMoves/FlagComplexes.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.plHomeomorphic_cliqueComplex_iff` | [Lean file](../../lib/TopComb/StellarMoves/FlagGraphs.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.reflTransGen_barycentricSubdivision` | [Lean file](../../lib/TopComb/StellarMoves/BarycentricEdges.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.plHomeomorphic_iff_exists_edge_sequence` | [Lean file](../../lib/TopComb/StellarMoves/FlagComplexes.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.isFlag_and_isCombinatorialSphere_iff_reflTransGen` | [Lean file](../../lib/TopComb/StellarMoves/FlagSpheres.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.IsAdmissibleContraction.isFlag` | [Lean file](../../lib/TopComb/StellarMoves/FlagSpheres.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.isCombinatorialSphere_map_contractTo` | [Lean file](../../lib/TopComb/StellarMoves/FlagSpheres.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.IsEdgeSubdivision.isAdmissibleContraction` | [Lean file](../../lib/TopComb/StellarMoves/FlagSpheres.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.IsEdgeSubdivision.isFlag` | [Lean file](../../lib/TopComb/StellarMoves/EdgeSubdivisions.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.exists_missingFaceSizeSum_lt` | [Lean file](../../lib/TopComb/StellarMoves/MissingFaceSizes.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.exists_missingFaceSizeSum_eq` | [Lean file](../../lib/TopComb/StellarMoves/MissingFaceSizes.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.sameEdgeType_faceChains` | [Lean file](../../lib/TopComb/StellarMoves/DerivedFlips.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.stellarSubdivision_induction` | [Lean file](../../lib/TopComb/StellarMoves/EdgeSubdivisions.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.stellarSubdivision_supportedCliqueComplex_eq` | [Lean file](../../lib/TopComb/StellarMoves/CliqueFlips.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.isEdgeSubdivision_middleSubdivision` | [Lean file](../../lib/TopComb/StellarMoves/FlagGraphs.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.isCombinatorialSphere_octahedralSphere` | [Lean file](../../lib/TopComb/StellarMoves/FlagSpheres.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |
| `TopComb.StellarMoves.map_barycentricSubdivision` | [Lean file](../../lib/TopComb/StellarMoves/BarycentricEdges.lean) | [Audit](../../lib/Audit/FlagStellarMoves.lean) |

## Differences from the paper

The complexes are finite. The sequences consist of complexes with natural numbers as vertices, and
the two given complexes occur up to a relabeling of their vertices.

The proof of the Main Theorem goes through barycentric subdivisions, which are flag complexes. A
flag complex is connected to its barycentric subdivision by Proposition 3.1. For an arbitrary
complex and its subdivision at an edge, the barycentric subdivisions are connected by exchanges of
two edges in clique complexes.

The proof in the paper uses the sum d of the sizes of the missing faces with at least three
vertices. By the two examples, d can increase from 3 to 6 in the situation of Lemma 5.2, and it can
remain unchanged in the situation of Lemma 5.1. The statement of Lemma 5.2 on flag complexes holds
as printed.

Corollary 6.2 is proved for all dimensions n = d - 1 ≥ 0 and without the cited theorem on
contractions with the link condition. The contracted vertex keeps the name of one end of the edge.

The theorem of Alexander on stellar subdivisions is used from the library, where it is proved.


## Not formalized

- Lemma 3.2, on general sequences of stellar subdivisions that give the barycentric subdivision, is
  left out. The proof of Proposition 3.1 describes the complexes of one sequence explicitly.
- Conjectures 1.4, 6.1 and 6.3 and the remarks on the numbers γ_1 and γ_2 in Section 6 are left out.

## Sources consulted

- arXiv:1302.5197v3 (full text)
