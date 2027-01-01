# Completing shellings with d − 2 extra vertices

Suho Oh, *Completing shellings with d − 2 extra vertices*, preprint (2026).

Source: arXiv:2609.32721 — https://arxiv.org/abs/2609.32721

Formalized in this collection; the authors of the paper were not involved.

Simon's conjecture asked whether every pure d-dimensional shellable complex on n vertices can be
extended to the d-skeleton of the simplex on its n vertices one facet at a time while staying
shellable; Bolognini and Sentinelli showed that it does not hold for d ≥ 3. The paper shows that
such an extension exists once d − 2 new vertices are allowed, for k-decomposable complexes with any
k ≥ 1 and so for all shellable complexes. The number d − 2 cannot be lowered: an inflation of the
example of Bolognini and Sentinelli is a 1-decomposable complex on 8(d − 1) vertices that cannot be
extended with d − 3 new vertices, even while only staying shellable. Theorems 1.2 (= 3.5), 3.6 and
4.12, the statements of Section 2.1, Lemmas 2.2 to 2.5, 2.9, 2.12, 3.1, 3.4, 4.1, 4.4 and 4.7 to
4.10, Corollary 3.2, Proposition 4.11 and the examples.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.6 | `TopComb.IsDecomposable.extendsTo_skeleton` | proved | For d ≥ 2 and k ≥ 1, a pure d-dimensional k-decomposable complex extends to the d-skeleton of the simplex on its vertex set together with a set A of new vertices, one facet at a time while staying k-decomposable, for every A with at least d − 2 elements. The paper has exactly d − 2 new vertices. |
| Theorem 3.6, as printed | `TopComb.IsDecomposable.extendsTo_skeleton_range` | proved | The same with vertex set {0, …, n − 1}, extended to the d-skeleton of the simplex on {0, …, n + d − 3}. |
| Theorem 3.6, shellable complexes | `TopComb.IsShellable.extendsTo_skeleton` | proved | The case k = d: a pure d-dimensional shellable complex extends in this way while staying shellable. |
| Theorem 3.6, shelling completable | `TopComb.IsShellable.isShellingCompletable` | proved | The same in the language of shelling completable complexes. |
| Equivalence of the two languages | `TopComb.isShellingCompletable_iff_extendsTo` | proved | Extending one facet at a time while staying shellable is the same as completing every shelling. |
| Remark 3.7 | `TopComb.IsShellable.extendsTo_skeleton_two` | proved | For d = 2 no new vertex is needed. |
| Theorem 1.2 (= Theorem 3.5) | `TopComb.IsDecomposable.extendsTo_skeleton_of_zero` | proved | A pure d-dimensional 0-decomposable complex extends to the d-skeleton of the simplex on every finite set that contains its vertices, one facet at a time while staying 0-decomposable. The paper cites this from arXiv:2011.12225 for the vertex set itself. |
| Theorem 4.12 | `TopComb.not_extendsTo_inflationSkeleton_quietTriangles` | proved | For d ≥ 3 the d-dimensional inflation of the complex Γ₀ of Bolognini and Sentinelli on 8(d − 1) vertices cannot be extended to the d-skeleton of the simplex on its vertices and at most d − 3 further vertices while staying shellable. The further vertices need not be disjoint from the classes. |
| Theorem 4.12, for every k | `TopComb.exists_isDecomposable_not_extendsTo` | proved | For d ≥ 3 there is a pure d-dimensional complex on 8(d − 1) vertices that is k-decomposable for every k ≥ 1 and cannot be extended to the d-skeleton of the simplex on 8(d − 1) + d − 3 vertices one facet at a time, neither while staying shellable nor while staying k-decomposable for any k. |
| Theorem 4.12, shelling completable | `TopComb.not_isShellingCompletable_inflationSkeleton_quietTriangles` | proved | The same complex is not shelling completable with at most d − 3 further vertices. |
| Definition 2.1 | `TopComb.isDecomposable_iff` | proved | The inductive definition of k-decomposable complexes agrees with the printed one. |
| Section 2.1, k = 0 | `TopComb.isDecomposable_zero_iff_isVertexDecomposable` | proved | 0-decomposable is vertex decomposable. |
| Section 2.1, k = d | `TopComb.isDecomposable_iff_isShellable` | proved | d-decomposable is shellable. |
| Lemma 2.2 | `TopComb.isGluableFace_iff` | proved | The gluing criterion. |
| Lemma 2.3 | `TopComb.IsDecomposable.exists_ordering` | proved | An ordering of the facets whose initial segments are k-decomposable. |
| Lemma 2.4 | `TopComb.isGluableFace_addFacets` | proved | A face that is gluable after all facets are added is gluable at every step at which it is a face. This is the reading recorded under the differences. |
| Lemma 2.9 | `TopComb.IsDecomposable.extendsTo_coning` | proved | Coning by a finite set keeps k-decomposability, one facet at a time. |
| Lemma 3.1 | `TopComb.extendsTo_coning_triangle` | proved | Adding a triangle with at least two edges in the base, for k ≥ 2. |
| Corollary 3.2 | `TopComb.extendsTo_coning_of_addsTriangle` | proved | Repeated addition of such triangles. |
| Lemma 3.4 | `TopComb.IsShellable.reflTransGen_edge` | proved | The graph of a pure shellable complex of positive dimension is connected. |
| Lemma 4.1 | `TopComb.not_isShellable_sup_simplex_of_minimal` | proved | A new facet that contains two distinct minimal nonfaces gives a complex that is not shellable. |
| Section 4.2, echo | `TopComb.inflationSkeleton_eq_echo` | proved | For d = 3 the inflation is the echo of Bolognini and Sentinelli. |
| Lemma 4.4, purity | `TopComb.isPure_inflationSkeleton_of_card` | proved | The inflation is pure of dimension d. |
| Lemma 4.4 (1) | `TopComb.minimal_nonface_inflationSkeleton_iff` | proved | The minimal nonfaces with at most d + 1 elements. |
| Lemma 4.4 (2) | `TopComb.exists_minimal_nonfaces_inflationSkeleton` | proved | A nonface with 4 to d + 1 elements contains two distinct minimal nonfaces. |
| Example 4.6 | `TopComb.isSimplyDecomposable_quietTriangles` | proved | The complex Γ₀ is simply decomposable. |
| Lemma 4.7, link | `TopComb.link_inflationSkeleton` | proved | Links of inflations. |
| Lemma 4.7, deletion | `TopComb.deletion_inflationSkeleton` | proved | Deletions of inflations. |
| Lemma 4.8 | `TopComb.isDecomposable_inflationSkeleton_cone` | proved | Inflations of cones over trees built from an edge by adding leaves. |
| Lemma 4.9 | `TopComb.shedsTo_vertexBundle` | proved | Shedding a vertex bundle. |
| Lemma 4.10 | `TopComb.shedsTo_edgeBundle` | proved | Shedding an edge bundle. |
| Proposition 4.11 | `TopComb.IsSimplyDecomposable.isDecomposable_inflationSkeleton` | proved | Inflations of simply decomposable complexes are 1-decomposable. |
| Proposition 4.11 for Γ₀ | `TopComb.isDecomposable_inflationSkeleton_quietTriangles` | proved | The inflation of Γ₀ is 1-decomposable. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.IsDecomposable.extendsTo_skeleton` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsDecomposable.extendsTo_skeleton_range` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsShellable.extendsTo_skeleton` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsShellable.isShellingCompletable` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isShellingCompletable_iff_extendsTo` | [Lean file](../../lib/TopComb/Shelling/ComplexExtension.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsShellable.extendsTo_skeleton_two` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsDecomposable.extendsTo_skeleton_of_zero` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.not_extendsTo_inflationSkeleton_quietTriangles` | [Lean file](../../lib/TopComb/Shelling/CompletionTightness.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.exists_isDecomposable_not_extendsTo` | [Lean file](../../lib/TopComb/Shelling/CompletionTightness.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.not_isShellingCompletable_inflationSkeleton_quietTriangles` | [Lean file](../../lib/TopComb/Shelling/CompletionTightness.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isDecomposable_iff` | [Lean file](../../lib/TopComb/Shelling/Decomposability.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isDecomposable_zero_iff_isVertexDecomposable` | [Lean file](../../lib/TopComb/Shelling/DecomposabilityCriteria.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isDecomposable_iff_isShellable` | [Lean file](../../lib/TopComb/Shelling/DecomposabilityCriteria.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isGluableFace_iff` | [Lean file](../../lib/TopComb/Shelling/DecomposabilityCriteria.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsDecomposable.exists_ordering` | [Lean file](../../lib/TopComb/Shelling/ComplexExtension.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isGluableFace_addFacets` | [Lean file](../../lib/TopComb/Shelling/ComplexExtension.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsDecomposable.extendsTo_coning` | [Lean file](../../lib/TopComb/Shelling/ConedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.extendsTo_coning_triangle` | [Lean file](../../lib/TopComb/Shelling/ConedTriangles.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.extendsTo_coning_of_addsTriangle` | [Lean file](../../lib/TopComb/Shelling/ConedTriangles.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsShellable.reflTransGen_edge` | [Lean file](../../lib/TopComb/Shelling/DecomposableCompletion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.not_isShellable_sup_simplex_of_minimal` | [Lean file](../../lib/TopComb/Shelling/ShellingStepCriterion.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.inflationSkeleton_eq_echo` | [Lean file](../../lib/TopComb/Shelling/InflatedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isPure_inflationSkeleton_of_card` | [Lean file](../../lib/TopComb/Shelling/InflatedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.minimal_nonface_inflationSkeleton_iff` | [Lean file](../../lib/TopComb/Shelling/InflatedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.exists_minimal_nonfaces_inflationSkeleton` | [Lean file](../../lib/TopComb/Shelling/InflatedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isSimplyDecomposable_quietTriangles` | [Lean file](../../lib/TopComb/Shelling/QuietComplexDecomposition.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.link_inflationSkeleton` | [Lean file](../../lib/TopComb/Shelling/InflatedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.deletion_inflationSkeleton` | [Lean file](../../lib/TopComb/Shelling/InflatedComplexes.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isDecomposable_inflationSkeleton_cone` | [Lean file](../../lib/TopComb/Shelling/InflationBundles.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.shedsTo_vertexBundle` | [Lean file](../../lib/TopComb/Shelling/InflationBundles.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.shedsTo_edgeBundle` | [Lean file](../../lib/TopComb/Shelling/InflationDecomposability.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.IsSimplyDecomposable.isDecomposable_inflationSkeleton` | [Lean file](../../lib/TopComb/Shelling/InflationDecomposability.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |
| `TopComb.isDecomposable_inflationSkeleton_quietTriangles` | [Lean file](../../lib/TopComb/Shelling/QuietComplexDecomposition.lean) | [Audit](../../lib/Audit/CompletingShellings.lean) |

## Differences from the paper

Lemma 2.4, quoted from Lemma 2.10 of arXiv:2508.04555, does not hold as worded when F is not a face
of Δ and i ≤ t: then F is not a face of Δ + ⟨F_1, …, F_i⟩, and by Definition 2.1 a gluable face is a
face. For d = k = 1, Δ = ⟨12, 23⟩, F = 13, t = 1, F_1 = 24 and F_2 = 13, the edge 13 is gluable in Δ
+ ⟨24, 13⟩, whose deletion is ⟨12, 23, 24⟩, and it is not a face of Δ + ⟨24⟩. The paper uses the
lemma only with t = 0, where it holds as worded. The formal statement follows the intended reading:
F is gluable in Δ + ⟨F_1, …, F_i⟩ whenever it is a face of it, that is, when F is a face of Δ, or
when i > t and some F_j contains F. It does not assume that Δ is k-decomposable.

Theorem 3.6 has another proof. The complex is extended to the coning of the clique complex of its
graph, and then edges between vertices with a common neighbour are added with the edge as shedding
face. This covers all k ≥ 1 at once, the case k = 1 included, which the paper cites from
arXiv:2508.04555, Theorem 4.10. It does not use Theorem 3.5, Lemma 3.1 or Corollary 3.2, which are
proved separately.

Theorem 3.5 (= Theorem 1.2), cited from arXiv:2011.12225, is proved, for every finite set that
contains the vertices.

Stronger forms: Theorem 3.6 holds for every set of at least d − 2 new vertices; Theorem 4.12 does
not need the new vertices to be disjoint from the classes; Lemma 4.4 needs only that Γ contains all
vertices and edges and at most two triangles on any four vertices, for d ≥ 2; Lemma 4.9 does not
need the vertex, and Lemma 4.10 not the edge, to be gluable.

A complex has nonempty faces, and the complex {∅} counts as a simplex. Extending one facet at a time
while keeping a property P is a list without repetition of exactly the facets to be added such that
P holds after each step. Lemma 4.8 is stated for trees built from an edge by adding leaves; finite
trees with at least two vertices have this form. The vertices of the examples are numbered from 0.


## Not formalized

- Conjecture 1.1, which the paper only quotes.

## Sources consulted

- arXiv:2609.32721v2 (full text)
