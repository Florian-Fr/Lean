# The face lattice of any simplicial polytope is Hamiltonian

> R. Lauff, *The face lattice of any simplicial polytope is Hamiltonian*,
> [arXiv:2609.19938](https://arxiv.org/abs/2609.19938).

The package formalizes all numbered theorems, propositions, lemmas and corollaries of the paper.
These are Hamilton cycles in the cover graphs of the face lattices of simplicial and simple
polytopes, of polytopes with at most one facet that is not a simplex, and of shellable simplicial
spheres, with prescribed neighbors of the polytope, and Chari's perfect matchings. The cited
theorems of Gregor and of Bruggesser and Mani are included. The remaining parts are listed under
"Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`HamiltonFaceLattices`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, simplicial polytopes | `theorem_1` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Section 2, Hamilton path after Theorem 1 | `theorem_1_path` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Corollary 2, simple polytopes | `corollary_2` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Proposition 3, simplicial spheres | `proposition_3` | [`Spheres.lean`](HamiltonFaceLattices/Spheres.lean) |
| Theorem 5 (Chari), perfect matchings | `theorem_5` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Corollary 6, one exceptional facet | `corollary_6` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Section 2, shellings of simplicial spheres are reversible | `isShellingOrder_rev` | [`Spheres.lean`](HamiltonFaceLattices/Spheres.lean) |
| Section 3.2, definitions (1) and (2) agree for simplicial complexes | `isShelling_ofFn_iff_isShellingOrder` | [`Spheres.lean`](HamiltonFaceLattices/Spheres.lean) |
| Section 3.2, reversed shellings (Ziegler, cited) | `TopComb.Polytopes.isShelling_boundary_reverse_iff` | [`Polytopes/PartialShellings.lean`](../../lib/TopComb/Polytopes/PartialShellings.lean) |
| Theorem 7 (Bruggesser and Mani, cited) | `theorem_7` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Theorem 8 (Gregor, cited) | `theorem_8` | [`Cubes.lean`](HamiltonFaceLattices/Cubes.lean) |
| Lemma 9, faces added by a facet | `lemma_9` | [`RestrictionFaces.lean`](HamiltonFaceLattices/RestrictionFaces.lean) |
| Lemma 10, complementary restriction faces | `lemma_10`, `lemma_10_sphere` | [`RestrictionFaces.lean`](HamiltonFaceLattices/RestrictionFaces.lean) |

**Not formalized:** Remark 4, which compares Theorem 5 with Chari's discrete Morse matchings, and
the acyclicity of these matchings; the statement (4) on the restriction faces of the intermediate
facets and the remark after the proof of Theorem 5 that `k < N` is necessary, which are not used as
separate statements; the remarks of the introduction on the two parts of the cover graph and Euler's
relation; the remark that Lemma 10 fails for more general complexes; the applications to cyclic
polytopes and graph associahedra in Section 4; the examples, the figures and Table 1; and the
questions of Section 6, which are open. Fink's theorem, which Section 4 cites, is the case of one
cube in Theorem 8.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| polytope | `Convex.IsPolytope` | [`Zonotope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/Zonotope.lean) |
| facet | `Convex.IsFacet` | [`Polytope.lean`](../../lib/Vendor/PaperLib/Analysis/PolyhedralBanach/Polytope.lean) |
| face lattice `𝓛(P)` | `TopComb.Polytopes.FaceLattice` | [`Polytopes/FaceLattice.lean`](../../lib/TopComb/Polytopes/FaceLattice.lean) |
| simplicial polytope, boundary complex | `TopComb.Polytope.IsSimplicial`, `TopComb.Polytope.boundaryComplex` | [`Polytope/BoundaryComplex.lean`](../../lib/TopComb/Polytope/BoundaryComplex.lean) |
| simple polytope | `TopComb.Polytopes.IsSimple` | [`Polytopes/BlindMani.lean`](../../lib/TopComb/Polytopes/BlindMani.lean) |
| shelling of the boundary of a polytope | `TopComb.CellShelling.IsShelling` | [`CellShelling/Basic.lean`](../../lib/TopComb/CellShelling/Basic.lean) |
| faces of a complex, with `∅` | `TopComb.LexShelling.FaceOrEmpty` | [`LexShelling/SimplicialComplexes.lean`](../../lib/TopComb/LexShelling/SimplicialComplexes.lean) |
| simplex, as a facet | `TopComb.Polytopes.IsSimplex` | [`Polytopes/SimplexFaces.lean`](../../lib/TopComb/Polytopes/SimplexFaces.lean) |
| disjoint cubes | `TopComb.Hamiltonicity.cubesGraph` | [`Hamiltonicity/Cubes.lean`](../../lib/TopComb/Hamiltonicity/Cubes.lean) |

**Cover graphs.** The cover graph of a partially ordered set is Mathlib's `SimpleGraph.hasse`. In
the face lattice, `⊥` is the empty face and `⊤` is the polytope.

**Hamilton cycles.** A Hamilton cycle through a vertex `x` is a closed walk `p` at `x` with
Mathlib's `p.IsHamiltonianCycle`. The two neighbors of `x` on the cycle are the second vertex
`p.snd` and the last but one vertex `p.penultimate`.

**Shellings of polytopes.** `IsShelling (Set.Iio ⊤) l` is the recursive definition of Section 3.2
for the list `l` of the facets, in terms of the partially ordered set of the faces. The case of
facets that are points is contained in the recursion, since the empty face is a face.

**Shellings of simplicial complexes.** A shelling with `N` facets is a family `F : Fin N → Finset ι`
of vertex sets with the property `PreAbstractSimplicialComplex.IsShellingOrder d F`, where the
facets have `d + 1` elements, and `PreAbstractSimplicialComplex.ofFacets F` is the complex of its
faces. The restriction face of `F i` is `PreAbstractSimplicialComplex.restrictionSet F i`, defined
as in (3).

**Simplicial spheres.** The space of a complex `K` is `TopComb.Nerve.Poly K`. A simplicial sphere of
dimension `d` is a finite complex with a homeomorphism from its space to the unit sphere of
`EuclideanSpace ℝ (Fin (d + 1))`. The poset `𝓛̂(Δ)` is `WithTop (TopComb.LexShelling.FaceOrEmpty
K)`.

**Disjoint cubes.** In Theorem 8 the disjoint cubes are a graph `E` with an isomorphism from
`cubesGraph n`, the disjoint union of the graphs of the cubes of dimension `n i`.

## Differences from the paper

**Theorem 1, Corollary 2 and Corollary 6.** The statements do not assume that the dimension is
positive, which follows from the existence of a facet or of two different vertices.

**Proposition 3.** The sphere of dimension `0`, which the paper treats after the proof, is included.

**Theorem 5.** The positive dimension of the polytope, which the paper assumes throughout
(Section 3), is a hypothesis.

**Corollary 6.** The statement also contains that `F` is a neighbor of `P` on the cycle, as in the
proof in the paper.

**Theorem 7.** The paper assumes that the dimension of the polytope is at least two. `theorem_7`
holds without this hypothesis.

**Lemma 9.** The statement holds for the shellings of all pure simplicial complexes.

**Lemma 10.** `lemma_10` is the statement for every shelling of the boundary complex of a simplicial
polytope of dimension at least two. `lemma_10_sphere` is the statement for simplicial spheres of
dimension at least one, which the paper uses for Proposition 3.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Corollary 6 with both neighbors of `P` prescribed | `corollary_6_prescribed` | [`Polytopes.lean`](HamiltonFaceLattices/Polytopes.lean) |
| Hamilton cycles for posets with an Eulerian rank | `TopComb.CellShelling.IsShelling.exists_isHamiltonianCycle` | [`Shelling/HamiltonCycles.lean`](../../lib/TopComb/Shelling/HamiltonCycles.lean) |

The second result is checked in [`lib/Audit/HamiltonCycles.lean`](../../lib/Audit/HamiltonCycles.lean).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Hamiltonicity.MatchingCompletion`, `TopComb.Hamiltonicity.AlternatingCycles` and
  `TopComb.Hamiltonicity.Cubes`: the completion of perfect matchings (`exists_matching_of_blocks`),
  Hamilton cycles from two matchings (`exists_isHamiltonianCycle`) and Gregor's theorem
  (`exists_isHamiltonianCycle_cubes`);
* `TopComb.Shelling.PerfectMatchings`, `TopComb.Shelling.HamiltonCycles` and
  `TopComb.Shelling.ReversedRestrictionSets`: Chari's matchings (`IsShelling.isMatched_initial`,
  `IsShelling.isMatched_final`), the Hamilton cycle along a shelling
  (`IsShelling.exists_isHamiltonianCycle`) and restriction sets (`restrictionSet_rev`);
* `TopComb.Polytopes.LineShellingExistence` and `TopComb.Polytopes.PartialShellings`: line shellings
  with prescribed first and last facets (`exists_isShelling_first_last`) and reversed shellings
  (`isShelling_boundary_reverse_iff`);
* `TopComb.Polytopes.FaceLattice` and `TopComb.Polytopes.SimpleForms`: dual polytopes
  (`exists_dual`) and simple polytopes (`IsCombinatoriallyPolar.isSimple_iff`);
* `TopComb.FaceNumbers.SimplicialSphere` and `TopComb.Rigidity.Pseudomanifold`: triangulations of
  spheres (`isEulerianSphere_of_homeomorph_sphere`, `isNormalPseudomanifold_of_homeomorph_sphere`).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.

## Layout

```
HamiltonFaceLattices/Polytopes.lean          Theorems 1, 5 and 7, Corollaries 2 and 6
HamiltonFaceLattices/Spheres.lean            Proposition 3, shellings of simplicial complexes
HamiltonFaceLattices/Cubes.lean              Theorem 8
HamiltonFaceLattices/RestrictionFaces.lean   Lemmas 9 and 10
Audit.lean                                   statements and axiom checks
scripts/verify.sh                            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.
