# Maximum persistent Betti numbers of Čech complexes

Herbert Edelsbrunner, Matthew Kahle, Shu Kanazawa, *Maximum persistent Betti numbers of Čech
complexes*, arXiv (2024).

Source: arXiv:2409.05241 — https://arxiv.org/abs/2409.05241

Formalized in this collection; the authors of the paper were not involved.

The Čech complex of n points in ℝ^d can have many more than n holes, but only few of them survive a
small enlargement of the balls. The number of holes at radius 1 that are still present at radius 1 +
ε is at most a constant times n, and the constant depends only on ε and d. The same bound holds for
Vietoris–Rips complexes and for Alpha complexes, whose persistent Betti numbers agree with those of
Čech complexes. The proof maps each point to a nearby representative and counts the simplices of the
image complex by a packing argument. Theorem 6 with its versions for Vietoris–Rips and Alpha
complexes, Lemma 4, Corollary 5, and the statement of the introduction that Alpha and Čech complexes
have the same maximal persistent Betti numbers.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 6 | `TopComb.PersistentCech.linear_bound` | proved | For every dimension d and every ε > 0 there is one constant c such that the persistent Betti number between radius 1 and radius 1 + ε is at most c times the number of points, for all finite sets in ℝ^d, all degrees and all coefficient fields. |
| Remark after Theorem 6 | `TopComb.PersistentCech.linear_bound_rips` | proved | The same statement for Vietoris–Rips complexes, where the radius of a set of points is half of its diameter. |
| Section 1, other scales | `TopComb.PersistentCech.linear_bound_ratio` | proved | One constant works for all intervals from r to (1 + ε)r with r > 0, for both complexes. |
| Theorem 6, explicit constant | `TopComb.PersistentCech.cechBetti_le` | proved | For radii 0 ≤ s < t the constant can be chosen as 2 to the power ⌊(2t + δ/2)^d/(δ/2)^d⌋ with δ = t − s. |
| Remark after Theorem 6, explicit constant | `TopComb.PersistentCech.ripsBetti_le` | proved | The same constant for Vietoris–Rips complexes. |
| Lemma 4 | `TopComb.PersistentCech.sub_mem_boundaries_of_snap_eq` | proved | Two cycles in the smaller Čech complex with the same image under a map that moves every point by at most t − s are homologous in the larger complex. |
| Lemma 4, homology classes | `TopComb.PersistentCech.inclusion_eq_of_snap_eq` | proved | Two homology classes with the same image under such a map agree in the larger complex. |
| Corollary 5 | `TopComb.PersistentCech.cech_persistentBetti_le_snap` | proved | The persistent Betti number is at most the Betti number of the image complex, for every map of the points that moves each point by at most t − s. |
| Remark after Corollary 5 | `TopComb.SetChain.RedHom.simplicialMap_eq_of_contiguous` | proved | Contiguous simplicial maps out of a finite complex induce the same map on reduced homology. |
| Remark after Corollary 5, commuting triangle | `TopComb.PersistentCech.inclusion_eq_comp_snap` | proved | The inclusion of the smaller complex and the composition through the image complex agree on homology. |
| Section 4, packing | `TopComb.PersistentCech.exists_net_capacity` | proved | A finite set in ℝ^d contains a net such that the number of nonempty subsets of the net with bounded diameter is at most a constant times the number of points. |
| Abstract and Section 5, Alpha complexes | `TopComb.AlphaPersistence.linear_bound_alpha` | proved | For every dimension d and every ε > 0 there is one constant c such that the persistent Betti number of the Alpha complexes between radius 1 and radius 1 + ε is at most c times the number of points, for all finite sets in ℝ^d, all degrees and all coefficient fields. |
| Alpha complexes, explicit constant | `TopComb.AlphaPersistence.alphaBetti_le` | proved | For radii 0 ≤ s < t the constant of the Čech complexes, 2 to the power ⌊(2t + δ/2)^d/(δ/2)^d⌋ with δ = t − s, works for Alpha complexes. |
| Introduction, Alpha and Čech complexes | `TopComb.AlphaExtrema.alpha_bijective` | proved | At every radius r ≥ 0 the inclusion of the Alpha complex in the Čech complex induces an isomorphism on reduced homology in every degree. |
| Introduction, persistent Betti numbers of Alpha complexes | `TopComb.AlphaExtrema.alphaBetti_eq_cech` | proved | For radii 0 ≤ s ≤ t the persistent Betti numbers of the Alpha complexes and of the Čech complexes of the same points are equal, in every degree. |
| Introduction, maxima (1) and (2) | `TopComb.AlphaExtrema.maxima_eq` | proved | The maxima of these numbers over all sets of n points are the same for Alpha and Čech complexes. |
| Introduction, maxima (1) and (2), attainment | `TopComb.AlphaExtrema.common_maximizer` | proved | If there are sets of n points, then one set of n points attains the maxima for both complexes. |
| Theorem 6 for the maxima | `TopComb.AlphaExtrema.linear_maxima` | proved | For d ≥ 1 and ε > 0 one constant c bounds the maxima over all sets of n points of the persistent Betti numbers between radius r and radius (1 + ε)r by c n, for every r > 0, for Čech, Alpha and Vietoris–Rips complexes, in all degrees and over all fields. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PersistentCech.linear_bound` | [Lean file](../../lib/TopComb/PersistentCech/Bound.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.linear_bound_rips` | [Lean file](../../lib/TopComb/PersistentCech/Bound.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.linear_bound_ratio` | [Lean file](../../lib/TopComb/PersistentCech/Bound.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.cechBetti_le` | [Lean file](../../lib/TopComb/PersistentCech/Bound.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.ripsBetti_le` | [Lean file](../../lib/TopComb/PersistentCech/Bound.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.sub_mem_boundaries_of_snap_eq` | [Lean file](../../lib/TopComb/PersistentCech/Complexes.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.inclusion_eq_of_snap_eq` | [Lean file](../../lib/TopComb/PersistentCech/Complexes.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.cech_persistentBetti_le_snap` | [Lean file](../../lib/TopComb/PersistentCech/Complexes.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.SetChain.RedHom.simplicialMap_eq_of_contiguous` | [Lean file](../../lib/TopComb/PersistentCech/Contiguity.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.inclusion_eq_comp_snap` | [Lean file](../../lib/TopComb/PersistentCech/Snap.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.PersistentCech.exists_net_capacity` | [Lean file](../../lib/TopComb/PersistentCech/Packing.lean) | [Audit](../../lib/Audit/PersistentCech.lean) |
| `TopComb.AlphaPersistence.linear_bound_alpha` | [Lean file](../../lib/TopComb/AlphaPersistence/Bound.lean) | [Audit](../../lib/Audit/AlphaPersistence.lean) |
| `TopComb.AlphaPersistence.alphaBetti_le` | [Lean file](../../lib/TopComb/AlphaPersistence/Bound.lean) | [Audit](../../lib/Audit/AlphaPersistence.lean) |
| `TopComb.AlphaExtrema.alpha_bijective` | [Lean file](../../lib/TopComb/AlphaExtrema/Equality.lean) | [Audit](../../lib/Audit/AlphaExtrema.lean) |
| `TopComb.AlphaExtrema.alphaBetti_eq_cech` | [Lean file](../../lib/TopComb/AlphaExtrema/Equality.lean) | [Audit](../../lib/Audit/AlphaExtrema.lean) |
| `TopComb.AlphaExtrema.maxima_eq` | [Lean file](../../lib/TopComb/AlphaExtrema/Maximum.lean) | [Audit](../../lib/Audit/AlphaExtrema.lean) |
| `TopComb.AlphaExtrema.common_maximizer` | [Lean file](../../lib/TopComb/AlphaExtrema/Maximum.lean) | [Audit](../../lib/Audit/AlphaExtrema.lean) |
| `TopComb.AlphaExtrema.linear_maxima` | [Lean file](../../lib/TopComb/AlphaExtrema/Maximum.lean) | [Audit](../../lib/Audit/AlphaExtrema.lean) |

## Differences from the paper

Theorem 6 is new as an explicit statement. The paper explains that it can also be derived from
earlier work on sparse filtrations, and its own contribution is a direct proof. The formal proof has
the same two parts: comparison with the image complex and packing.

The comparison follows the remark after Corollary 5 with contiguous maps. Lemma 4 is then a
consequence. The paper proves Lemma 4 first, by gluing two vertices at a time.

The points are mapped to a maximal subset with distances greater than ε. The paper uses a partition
of ℝ^d into cubes of diameter ε, and the vertices of its snap complex are the occupied cubes. The
formal image complex has the chosen representatives as vertices.

The formal count uses volumes of balls and counts the simplices of all dimensions together, so that
one constant is valid for all degrees. The paper counts cubes in a larger cube and simplices of one
dimension.

The formal statements use reduced homology over an arbitrary field. The proof in the paper is
written for coefficients in ℤ/2ℤ, with a remark on other fields.

The Alpha complex for radius r is the nerve of the intersections of the closed balls of radius r
with the closed Voronoi regions of the points. The formal proof shows that its inclusion in the Čech
complex is a homotopy equivalence for every r ≥ 0, so that it induces isomorphisms on homology, and
compares the two persistent Betti numbers through the commuting square of inclusions. The paper
refers to the homotopy equivalence of the two complexes.

The maxima (1) and (2) are taken for the Čech complexes, with reduced homology, which agrees with
ordinary homology in positive degrees. The identification of (1) with the union of the balls by the
nerve theorem is not part of the formal statements. The bound for other scales is stated for r > 0;
for r = 0 the two radii coincide.


## Not formalized

- Lemma 1 on the radii of smallest enclosing spheres and Lemmas 2 and 3 on gluing two vertices.
- The examples after Corollary 5 and the comparison with sparse filtrations in Section 1.

## Sources consulted

- arXiv:2409.05241v2 (full text)
