# Simplicial moves on complexes and manifolds

W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
299–320.

Source: arXiv:math/9911256 — https://arxiv.org/abs/math/9911256

Formalized in this collection; the authors of the paper were not involved.

Proofs of the theorems of J. W. Alexander, M. H. A. Newman and U. Pachner on moves between
triangulations. The theorem on stellar moves (Theorem 4.5), the theorem on bistellar moves for
closed manifolds (Theorem 5.9), and a form of the theorem for manifolds with boundary (Theorem
5.10).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.5 (J. W. Alexander) | `TopComb.StellarMoves.sameStellarType_iff_plHomeomorphic` | proved | Two finite simplicial complexes are piecewise linearly homeomorphic if and only if they are related by stellar subdivisions, their inverses and relabelings. |
| Theorem 5.9 (M. H. A. Newman; U. Pachner) | `TopComb.StellarMoves.sameBistellarType_iff_plHomeomorphic` | proved | Two closed combinatorial manifolds are piecewise linearly homeomorphic if and only if they are related by bistellar moves. |
| Theorem 5.10 (compare) | `TopComb.StellarMoves.exists_manifoldMoveEquivalent_iff_plHomeomorphic` | proved-weaker | The theorem for manifolds with or without boundary, with bistellar moves, elementary shellings and their inverses. The theorem in the paper uses only elementary shellings and their inverses. |
| Corollary 5.8 (compare) | `TopComb.StellarMoves.bistellarEquivalent_stellarSubdivision_of_link` | proved | A stellar subdivision at a face whose link is a combinatorial sphere is a composition of bistellar moves. |
| Combinatorial and piecewise linear manifolds | `TopComb.StellarMoves.isCombinatorialManifold_iff_isPLManifold` | proved | A finite complex is a combinatorial manifold if and only if its realization is a piecewise linear manifold. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.StellarMoves.sameStellarType_iff_plHomeomorphic` | [Lean file](../../lib/TopComb/StellarMoves/Alexander.lean) | [Audit](../../lib/Audit/StellarMoves.lean) |
| `TopComb.StellarMoves.sameBistellarType_iff_plHomeomorphic` | [Lean file](../../lib/TopComb/StellarMoves/Pachner.lean) | [Audit](../../lib/Audit/StellarMoves.lean) |
| `TopComb.StellarMoves.exists_manifoldMoveEquivalent_iff_plHomeomorphic` | [Lean file](../../lib/TopComb/StellarMoves/ManifoldMoves.lean) | [Audit](../../lib/Audit/StellarMoves.lean) |
| `TopComb.StellarMoves.bistellarEquivalent_stellarSubdivision_of_link` | [Lean file](../../lib/TopComb/StellarMoves/SphereLinks.lean) | [Audit](../../lib/Audit/StellarMoves.lean) |
| `TopComb.StellarMoves.isCombinatorialManifold_iff_isPLManifold` | [Lean file](../../lib/TopComb/StellarMoves/PLManifold.lean) | [Audit](../../lib/Audit/StellarMoves.lean) |

## Differences from the paper

The complexes in Theorem 4.5 may have different dimensions in Lean. Homeomorphic complexes have the
same dimension.

Corollary 5.8 of the paper assumes that the link is shellable. Lean assumes that it is a
combinatorial sphere.

Theorem 5.9 follows the paper. For Theorem 4.5 Lean compares barycentric subdivisions, where the
paper stars balls; for manifolds with boundary (Theorem 5.10) Lean takes another route.


## Not formalized

- Theorem 5.10 for connected manifolds with nonempty boundary, with elementary shellings and inverse
  shellings only.
- Theorems 3.6, 3.8 and 3.9 on stellar balls, spheres and manifolds as separate statements.

## Sources consulted

- https://arxiv.org/abs/math/9911256v1 (full text; Theorems 3.6, 3.8, 3.9, 4.5, 5.9 and 5.10,
  Corollary 5.8)
