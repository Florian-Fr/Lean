# On the topology of complexes of injective words

Wojtek Chachólski, Ran Levi, Roy Meshulam, *On the topology of complexes of injective words*,
preprint (2019).

Source: arXiv:1908.03394 — https://arxiv.org/abs/1908.03394

Formalized in this collection; the authors of the paper were not involved.

Some suspension of every finite complex is homotopy equivalent to the complex of the subwords of
finitely many permutations. For two permutations this complex is contractible or a wedge of spheres.
The complex of injective words of a connected simplicial complex is a wedge of suspensions of links.
Theorems 1.2, 1.5, 1.6 and 1.8 and the results of Sections 2 to 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.InjectiveWords.exists_permutationComplex` | proved | For every finite simplicial complex Y a suspension Σ^r Y with r ≥ 1 is homotopy equivalent to a permutation complex. |
| Theorem 2.5 | `TopComb.InjectiveWords.exists_permutationComplex_orderDimension` | proved | If Y has n nonempty faces and its face poset has order dimension d, then d permutations of n + 2d elements give a complex homotopy equivalent to Σ^(2d-1) Y. |
| Example 2.6 | `TopComb.InjectiveWords.exists_permutationComplex_projectivePlane` | proved | For every d ≥ 6 the suspension Σ^(2d-1) ℝP² is homotopy equivalent to the complex of d permutations of 31 + 2d elements. The paper has d = 15. |
| Theorem 1.6 (a) | `TopComb.InjectiveWords.contractibleSpace_or_exists_sphereWedge` | proved | The complex of two permutations is contractible or homotopy equivalent to a wedge of spheres of dimensions at least one. |
| Theorem 1.6 (b) | `TopComb.InjectiveWords.exists_permutationComplex_two_sphereWedge` | proved | Every finite wedge of spheres of dimensions at least one is homotopy equivalent to the complex of two permutations. |
| Theorem 1.8 | `TopComb.InjectiveWords.nonempty_homotopyEquiv_wedge_iterSuspension_link` | proved | For a finite connected complex K the complex Γ(K) is homotopy equivalent to the wedge of D(\|σ\|) copies of Σ^\|σ\| lk(K, σ) over all faces σ, the empty face included. |
| Theorem 1.2 | `TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_injWord` | proved | The complex of all injective words on n ≥ 1 letters is homotopy equivalent to a wedge of D(n) spheres of dimension n - 1, with D(n) the number of derangements. |
| Lemma 2.2 | `TopComb.InjectiveWords.nonempty_homeomorph_iInf_permutationComplex` | proved | The intersection of the complexes of single permutations is homeomorphic to the order complex of the common partial order. |
| Lemma 2.3 | `TopComb.Nerve.nonempty_homotopyEquiv_iSup_iterSuspension` | proved | If all proper intersections of d complexes are contractible, their union is homotopy equivalent to the (d - 1)-fold suspension of the intersection of all. |
| Theorem 3.4 (a), suspension | `TopComb.InjectiveWords.exists_isFacetWedge_suspension_increasingComplex` | proved-weaker | The suspension of Y(R, φ) is contractible or homotopy equivalent to a wedge of spheres. |
| Theorem 3.4 (b) | `TopComb.InjectiveWords.exists_perm_increasingComplex_sphereWedge` | proved | Every finite wedge of spheres of dimensions at least zero is homotopy equivalent to a complex Y(R, φ). |
| Theorem 3.4 (c) | `TopComb.InjectiveWords.succ_le_alternationNumber` | proved | If the reduced homology of Y(R, φ) in degree k is not zero, then there is a (k + 1)-alternating sequence. |
| Corollary 4.2 | `TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_equiv` | proved | The reduced homology of Γ(K) with coefficients in a module over a principal ideal domain is the direct sum of the shifted reduced homology of the links. |
| Corollary 4.3 | `TopComb.InjectiveWords.reducedPoincarePolynomial_injectiveWordComplex` | proved | The formula for the reduced Poincaré polynomial of Γ(K) over a field. |
| Proposition 4.5 | `TopComb.InjectiveWords.connGE_injectiveWordComplex` | proved | If K is weakly Cohen–Macaulay of dimension n, then Γ(K) is (n - 1)-connected. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.InjectiveWords.exists_permutationComplex` | [Lean file](../../lib/TopComb/InjectiveWords/Realization.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.exists_permutationComplex_orderDimension` | [Lean file](../../lib/TopComb/InjectiveWords/Realization.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.exists_permutationComplex_projectivePlane` | [Lean file](../../lib/TopComb/InjectiveWords/ProjectivePlaneExample.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.contractibleSpace_or_exists_sphereWedge` | [Lean file](../../lib/TopComb/InjectiveWords/TwoPermutations.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.exists_permutationComplex_two_sphereWedge` | [Lean file](../../lib/TopComb/InjectiveWords/TwoPermutations.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.nonempty_homotopyEquiv_wedge_iterSuspension_link` | [Lean file](../../lib/TopComb/InjectiveWords/Decomposition.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.nonempty_homotopyEquiv_sphereBouquet_injWord` | [Lean file](../../lib/TopComb/InjectiveWords/Derangements.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.nonempty_homeomorph_iInf_permutationComplex` | [Lean file](../../lib/TopComb/InjectiveWords/Intersections.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.Nerve.nonempty_homotopyEquiv_iSup_iterSuspension` | [Lean file](../../lib/TopComb/Nerve/ContractibleUnions.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.exists_isFacetWedge_suspension_increasingComplex` | [Lean file](../../lib/TopComb/InjectiveWords/IntersectionComplex.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.exists_perm_increasingComplex_sphereWedge` | [Lean file](../../lib/TopComb/InjectiveWords/TwoPermutations.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.succ_le_alternationNumber` | [Lean file](../../lib/TopComb/InjectiveWords/IntersectionComplex.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.nonempty_reducedCoeffHomology_injectiveWordComplex_equiv` | [Lean file](../../lib/TopComb/InjectiveWords/DecompositionHomology.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.reducedPoincarePolynomial_injectiveWordComplex` | [Lean file](../../lib/TopComb/InjectiveWords/DecompositionHomology.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |
| `TopComb.InjectiveWords.connGE_injectiveWordComplex` | [Lean file](../../lib/TopComb/InjectiveWords/Decomposition.lean) | [Audit](../../lib/Audit/InjectiveWords.lean) |

## Differences from the paper

Theorem 3.4 (a) is proved for the suspension of Y(R, φ), which is what Theorem 1.6 (a) needs. The
complex Y(R, φ) can be a disjoint union of two circles, for example for the values 6, 5, 8, 7, 2, 1,
4, 3.

In Theorem 2.5 the complex Y has at least one vertex.

Theorem 1.2, which the paper quotes from A. Björner and M. L. Wachs, is proved.

Corollaries 4.2 and 4.3 do not assume that K is connected.

Theorem 3.4 (c) holds for homology with coefficients in every commutative ring.


## Not formalized

- Theorem 1.3 on the chain complex of the words, which is quoted; its consequence for the Euler
  characteristic is proved for the complex of all injective words.
- Proposition 1.10 and Section 5 on random permutation complexes.
- Statement (a) of Theorem 3.4 for the connected components of Y(R, φ).

## Sources consulted

- arXiv:1908.03394v1 (full text)
