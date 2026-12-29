# An explicit example of a nonpolytopal Bier sphere

Arina Ferents, Ivan Limonchenko, *An explicit example of a nonpolytopal Bier sphere*, preprint
(2026).

Source: arXiv:2612.02875 — https://arxiv.org/abs/2612.02875

Formalized in this collection; the authors of the paper were not involved.

The Bier sphere of an explicit simplicial complex with 24327 vertices is starshaped but not
polytopal. It has dimension 24325 and 48654 vertices. Iterated cones and ghost vertices give
infinite families, and with at least one ghost vertex the spheres are not joins. Lemmas 2.2 and 2.5,
Theorem 2.3 with the dimension, the number of the vertices and the starshaped realization, and
Corollaries 2.4 and 2.6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.3 | `TopComb.Bier.not_isPolytopal_universalComplex` | proved | The Bier sphere of K_{17,8} is not isomorphic to the boundary complex of a simplicial polytope. |
| Theorem 2.3, dimension | `TopComb.Bier.dimension_universalComplex` | proved | The Bier sphere of K_{17,8} has dimension 24325. |
| Theorem 2.3, vertices | `TopComb.Bier.ncard_vertices_universalComplex` | proved | The Bier sphere of K_{17,8} has 48654 vertices. |
| Theorem 2.3, starshaped | `TopComb.Bier.isStarshaped_universalComplex` | proved | The Bier sphere of K_{17,8} has a starshaped realization in a space of dimension 24326. |
| Starshaped realizations (Jevtić, Timotijević and Živaljević) | `TopComb.Bier.isStarshaped_bierPre` | proved | The Bier sphere of every simplicial complex that is not the full simplex has a starshaped realization. |
| Lemma 2.2 | `TopComb.Bier.link_universalComplex` | proved | For every family H of subsets of R with r elements, the link of the face F_H in the Bier sphere of K_{m,r} is the Bier sphere of K_H. |
| Count of sign patterns | `TopComb.Bier.two_pow_choose_le_of_universal` | proved | If the Bier sphere of K_{m,r} is polytopal, then 2 to the power C(m, r) is at most an explicit bound of the form (8m(2 C(2m, m) + 4m² + 1)) to the power 2m². |
| Corollary 2.4 | `TopComb.Bier.not_isPolytopal_coneComplex` | proved | The Bier spheres of the iterated cones over K_{17,8} are not polytopal. |
| Lemma 2.5 | `TopComb.Bier.link_bierPre_compl` | proved | The link of the face formed by the primed vertices outside of W is the Bier sphere of the induced subcomplex on W. |
| Corollary 2.6 | `TopComb.Bier.not_isPolytopal_ghostComplex` | proved | The Bier spheres of K_{17,8} with n additional ghost vertices are not polytopal. |
| Corollary 2.6, dimension | `TopComb.Bier.dimension_ghostComplex` | proved | The Bier sphere of K_{17,8} with n additional ghost vertices has dimension n + 24325. |
| Corollary 2.6, links | `TopComb.Bier.link_ghostComplex` | proved | The Bier sphere with n ghost vertices is the link of a specified vertex in the Bier sphere with n + 1 ghost vertices. |
| Corollary 2.6, indecomposability | `TopComb.Bier.isIndecomposable_ghostComplex` | proved | For n ≥ 1 the Bier sphere of K_{17,8} with n ghost vertices is not a join of two complexes with vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Bier.not_isPolytopal_universalComplex` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.dimension_universalComplex` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.ncard_vertices_universalComplex` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.isStarshaped_universalComplex` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.isStarshaped_bierPre` | [Lean file](../../lib/TopComb/BierSpheres/Starshaped.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.link_universalComplex` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.two_pow_choose_le_of_universal` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.not_isPolytopal_coneComplex` | [Lean file](../../lib/TopComb/BierSpheres/InfiniteFamilies.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.link_bierPre_compl` | [Lean file](../../lib/TopComb/BierSpheres/Nonpolytopal.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.not_isPolytopal_ghostComplex` | [Lean file](../../lib/TopComb/BierSpheres/InfiniteFamilies.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.dimension_ghostComplex` | [Lean file](../../lib/TopComb/BierSpheres/InfiniteFamilies.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.link_ghostComplex` | [Lean file](../../lib/TopComb/BierSpheres/InfiniteFamilies.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |
| `TopComb.Bier.isIndecomposable_ghostComplex` | [Lean file](../../lib/TopComb/BierSpheres/InfiniteFamilies.lean) | [Audit](../../lib/Audit/NonpolytopalBierSphere.lean) |

## Differences from the paper

Theorem 2.3 is derived from a count of the sign patterns of determinants by the theorem of Warren,
in place of the upper bound of Goodman and Pollack for the number of the combinatorial types of
simplicial polytopes.

The links of a polytopal sphere are represented by vectors that support their cones, so that it is
not used that links of polytopal spheres are polytopal.

The starshaped realization uses the positive and negative parts of a vector minus a threshold.

A complex is called indecomposable if there is no set that contains some but not all of its vertices
such that a set is a face whenever its two parts are faces or empty.


## Not formalized

- Corollary 2.7 on toric manifolds that are not quasitoric.
- The number of the combinatorial types of nonpolytopal Bier spheres in each dimension at least
  24325, which is noted after Corollary 2.6, and the remark on the links of the faces of the
  complex.

## Sources consulted

- arXiv:2612.02875v1 (full text)
