# Lattices in finite real reflection groups

Thomas Brady, Colum Watt, *Lattices in finite real reflection groups*, arXiv preprint; published as
Non-crossing partition lattices in finite real reflection groups, Trans. Amer. Math. Soc. 360
(2008), 1983–2005.

Source: arXiv:math/0501502 — https://arxiv.org/abs/math/0501502

Formalized in this collection; the authors of the paper were not involved.

For a Coxeter element of a finite real reflection group, the elements below it in the order by
reflection length form a lattice. Theorem 7.8, the lattice property for all Coxeter elements, and
the counterparts of the simplicial complexes in the proof.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 7.8 | `TopComb.CoxeterCatalan.IsCoxeterElement.lattice` | proved | For a finite reflection group W on a Euclidean space and a Coxeter element c, the elements of W below c in the absolute order form a lattice. |
| Theorem 7.8, for Coxeter systems | `TopComb.CoxeterCatalan.AbsolutePoset.lattice` | proved | The same for a finite Coxeter system and the product of the simple reflections in any order. |
| Theorem 7.6 and Corollary 7.7 for σ = γ, existence (compare) | `TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList` | proved-weaker | Every vector in the cone of the simple roots is a combination with positive coefficients of pairwise compatible positive roots. |
| Corollary 7.5 for σ = γ, uniqueness (compare) | `TopComb.CoxeterCatalan.IsSimpleList.isClusterList_unique` | proved-weaker | This set of positive roots is unique. So the cones of the sets of compatible roots form a simplicial fan. |
| Theorem 8.2 (compare) | `TopComb.CoxeterCatalan.nonempty_homeomorph_sphere_multiclusterComplex` | proved-weaker | The multi-cluster complexes, which are defined by subwords of a word in the simple reflections, are homeomorphic to spheres. For k = 1 this is the cluster complex. |
| Theorems 8.2 and 8.3 (compare) | `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff` | proved-weaker | The faces of the cluster complex correspond to the sets of pairwise compatible almost positive roots, where compatibility is defined by the bilinear form of the Coxeter element. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CoxeterCatalan.IsCoxeterElement.lattice` | [Lean file](../../lib/TopComb/CoxeterCatalan/Lattice.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.AbsolutePoset.lattice` | [Lean file](../../lib/TopComb/CoxeterCatalan/AbsolutePoset.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterFan.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsSimpleList.isClusterList_unique` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterFan.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.nonempty_homeomorph_sphere_multiclusterComplex` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterComplex.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |
| `TopComb.CoxeterCatalan.IsOrthogonalRep.exists_mem_clusterComplex_iff` | [Lean file](../../lib/TopComb/CoxeterCatalan/ClusterRoots.lean) | [Audit](../../lib/Audit/CoxeterCatalan.lean) |

## Differences from the paper

Section 2 of the paper assumes that W is irreducible, and Section 3 chooses a Coxeter element from a
bipartite order of the simple reflections. Lean assumes neither.

The lattice is in Lean a definition. It extends the absolute order on the set of the elements below
the Coxeter element.

The proof is related to that of the paper. It uses a decomposition of the positive cone into cones
of compatible roots, with inductions by rotation.


## Not formalized

- The complexes X(σ) for the elements σ below the Coxeter element, with their dimension and
  convexity (Theorem 7.4 to Corollary 7.7).
- Theorem 8.2 for the complex EX(γ) as defined in the paper. The complex in Lean is defined by
  subwords.
- Theorem 8.3: for crystallographic groups, EX(γ) is isomorphic to the generalized associahedron of
  S. Fomin and A. Zelevinsky.

## Sources consulted

- https://arxiv.org/abs/math/0501502v1 (full text of the preprint; Theorems 7.4, 7.6, 7.8, 8.2 and
  8.3, Corollaries 7.5 and 7.7). The published version was not compared, and its numbering may
  differ.
