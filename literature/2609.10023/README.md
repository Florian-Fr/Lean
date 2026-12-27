# Overlap-Helly theorems

Andreas F. Holmsen, Alfredo Hubard, *Overlap-Helly theorems*, preprint (2026).

Source: arXiv:2609.10023 — https://arxiv.org/abs/2609.10023

Formalized in this collection; the authors of the paper were not involved.

Forms of the theorem of Helly for continuous maps: under conditions on the intersections of convex
sets there is one point whose fiber meets all, or many, of the sets. The colorful form is equivalent
to a theorem on the slices of a cube. Theorems 1 and 5, Corollary 2, Propositions 3, 8 and 10 and
Lemma 14.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.OverlapHelly.exists_fiber_meets_family` | proved | For d + 1 finite families of convex sets with the colorful intersection property and a continuous map to a complex of dimension at most d, some fiber meets all members of one family. |
| Theorem 1, maps on a convex set | `TopComb.OverlapHelly.exists_fiber_meets_family_of_continuousOn` | proved | The same for maps from a convex set to a Hausdorff space whose compact subsets have covering dimension at most d. |
| Corollary 2 | `TopComb.OverlapHelly.exists_fiber_meets_forall` | proved | If every d + 1 or fewer sets have a common point, some fiber meets all sets. |
| Proposition 3 | `TopComb.OverlapHelly.exists_convex_family_of_good_cover` | proved | Every good cover of a contractible space comes from convex sets and a continuous map. |
| Colorful Helly theorem for good covers | `TopComb.OverlapHelly.exists_forall_mem_family_of_good_cover` | proved | A consequence of Theorem 1 and Proposition 3. |
| Theorem 5 | `TopComb.OverlapHelly.exists_fiber_meets_integer_slices` | proved | For a continuous map from the cube [1, n]^(d+1) to a complex of dimension at most d some fiber meets all integer slices in one direction. |
| Theorem 5, all slices | `TopComb.OverlapHelly.exists_fiber_meets_slices` | proved | The form for all slices of the cube in one direction. |
| Topological centerpoint theorem | `TopComb.OverlapHelly.exists_forall_mem_image_face` | proved | A consequence of Corollary 2. |
| Proposition 8 | `TopComb.OverlapHelly.exists_weak_net_of_continuousOn` | proved | Weak ε-nets for continuous maps of a simplex to ℝ^d, of a size that depends only on ε and d. |
| Lemma 14 | `TopComb.OverlapHelly.exists_map_poly_mem_of_mem_support` | proved | A continuous map from the nerve of convex sets that sends each face into the union of its sets. |
| Proposition 10 | `TopComb.OverlapHelly.HasOverlapProperty.exists_fiber_meets_fraction` | proved | An overlap property of the nerve gives a fiber that meets a fraction of the convex sets. |
| Proposition 10, the constant | `TopComb.OverlapHelly.exists_intervals_hasOverlapProperty_one` | proved | Examples that show that the constant depends on the density of the nerve. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OverlapHelly.exists_fiber_meets_family` | [Lean file](../../lib/TopComb/OverlapHelly/Colorful.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_fiber_meets_family_of_continuousOn` | [Lean file](../../lib/TopComb/OverlapHelly/Colorful.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_fiber_meets_forall` | [Lean file](../../lib/TopComb/OverlapHelly/Colorful.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_convex_family_of_good_cover` | [Lean file](../../lib/TopComb/OverlapHelly/GoodCovers.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_forall_mem_family_of_good_cover` | [Lean file](../../lib/TopComb/OverlapHelly/GoodCovers.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_fiber_meets_integer_slices` | [Lean file](../../lib/TopComb/OverlapHelly/SlicedCube.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_fiber_meets_slices` | [Lean file](../../lib/TopComb/OverlapHelly/SlicedCube.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_forall_mem_image_face` | [Lean file](../../lib/TopComb/OverlapHelly/Colorful.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_weak_net_of_continuousOn` | [Lean file](../../lib/TopComb/OverlapHelly/WeakNets.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_map_poly_mem_of_mem_support` | [Lean file](../../lib/TopComb/OverlapHelly/FractionalHelly.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.HasOverlapProperty.exists_fiber_meets_fraction` | [Lean file](../../lib/TopComb/OverlapHelly/FractionalHelly.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |
| `TopComb.OverlapHelly.exists_intervals_hasOverlapProperty_one` | [Lean file](../../lib/TopComb/OverlapHelly/FractionalHelly.lean) | [Audit](../../lib/Audit/OverlapHelly.lean) |

## Differences from the paper

In Proposition 10 the constant contains the density α of the d-faces of the nerve among all sets of
d + 1 vertices: sα/(d + 1) in place of s/(d + 1).

Theorems 1 and 5 and Corollary 2 are stated without compactness of the convex sets, and for more
general target spaces.

Theorem 5 is proved with a partition of unity and the theorem of Poincaré and Miranda, in place of
the HEX lemma.


## Not formalized

- Corollary 4, with conditions on homotopy groups.
- Proposition 11 on random complexes and Theorem 12 on tame maps.

## Sources consulted

- arXiv:2609.10023v2 (full text)
