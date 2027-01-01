# Diameter bounds for complexes that are close to flag or close to normal

Bruno Benedetti, Giuliamaria Menara, *Diameter bounds for complexes that are close to flag or close
to normal*, preprint (2026).

Source: arXiv:2611.08071 — https://arxiv.org/abs/2611.08071

Formalized in this collection; the authors of the paper were not involved.

In the dual graph of a pure simplicial complex the facets are the vertices, and two facets are
adjacent if they have a common ridge. For normal flag complexes with n vertices and facets of d
vertices the diameter of this graph is at most n − d, by a theorem of Adiprasito and Benedetti. The
paper studies how this bound changes for complexes that are not flag or not normal. It gives three
measures for the distance from flagness and one for the distance from normality, with a bound for
the diameter in each case, and a conditional interpolation between the bounds of
Adiprasito–Benedetti and Kalai–Kleitman. All five main theorems are formalized; Main Theorem E
assumes Conjecture 7.1 of the paper as a hypothesis, as the paper does. Main Theorems A, B, C, D and
E (conditional on Conjecture 7.1), Theorem 2.1 and Corollary 2.2 on layered families, Lemma 3.2, the
bounds (2) for local diameters, Theorem 4.2 for the class of Main Theorem B, a form of Lemma 6.1,
Corollary 6.2 and Lemma 7.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main Theorem B | `TopComb.FlagDiameter.main_theorem_B` | proved | The dual graph of a finite normal pure complex with n vertices and facets of d ≥ 2 vertices has diameter at most n − d times two to the power fd*. This is at most n − d times two to the power min(fd, d − 2). |
| Main Theorem B, all normal complexes | `TopComb.FlagDiameter.universal_bound` | proved | The diameter is at most 2^(d − 2) (n − d) for every finite normal pure complex. |
| Main Theorem B, locally flag complexes | `TopComb.FlagDiameter.locally_flag_bound` | proved | If all vertex links are flag, the diameter is at most 2(n − d). |
| Section 1, inequality for the deficiencies | `TopComb.FlagDiameter.fdStar_le` | proved | The number fd* is at most fd and at most d − 2. |
| Section 1, locally flag complexes | `TopComb.FlagDiameter.fd_le_one` | proved | If all vertex links are flag, the flag deficiency is at most 1. |
| Section 4, deficiency of links | `TopComb.FlagDiameter.Good.link` | proved | If links of dimension at least two are flag for all faces with at least k vertices, then a vertex link has this property for k − 1. |
| Section 4, adjusted deficiency | `TopComb.FlagDiameter.good_fdStar` | proved | All links of dimension at least two of faces with at least fd* vertices are flag. |
| Section 4, flag case | `TopComb.FlagDiameter.routes_flag` | proved | In a normal flag family with facets of at least two vertices there is a walk to a target set or a target facet that is not longer than the number of its vertices minus the size of a facet. |
| Section 4, first intersection with a set | `TopComb.FlagDiameter.first_entry` | proved | A walk of facets that ends at a facet meeting a set can be cut at the first such facet, and until then only one vertex of the set occurs. |
| Section 4, blocks of a path | `TopComb.FlagDiameter.earlier_block` | proved | A block of the walk fixes a closest vertex to the target, runs in its link and ends as soon as a closer vertex occurs. |
| Section 4, last block | `TopComb.FlagDiameter.last_block` | proved | The last block joins two facets with a common vertex in the link of this vertex. |
| Section 4, count of vertices | `TopComb.FlagDiameter.combine` | proved | A block and the walk after it are joined, and the bound for the joined walk has at most one more factor of two than the bound for the block. |
| Section 4, induction on the distance | `TopComb.FlagDiameter.routes_near` | proved | Walks in all vertex links give a walk in the complex, by induction on the distance from the target. |
| Section 4, walk between two facets | `TopComb.FlagDiameter.Normal.short_walk` | proved | If links of dimension at least two are flag for all faces with at least k vertices, any two facets are joined by a walk of length at most 2^k times the number of its vertices minus the size of a facet. |
| Theorem 2.1, linear bound | `TopComb.LayerBounds.Segment.larman` | proved | A 1-layered family of d-sets on a set W, whose layers avoid a common face T, has at most 2^(d − \|T\| − 1) (\|W\| − d) + 1 layers; for T empty this is λ_r(m) with r = d and m = \|W\|. |
| Theorem 2.1, binomial bound | `TopComb.LayerBounds.Segment.kleitman` | proved | The number of layers is at most (\|W\| − d + 1) C(⌊log₂(\|W\| − d + 1)⌋ + d − \|T\| − 1, d − \|T\| − 1); for T empty this is κ_r(m). |
| Theorem 2.1, comparison | `TopComb.LayerBounds.binomial_le_power` | proved | x C(⌊log₂ x⌋ + p, p) ≤ x^(1 + log₂(p + 1)) for every positive integer x, so κ_r(m) ≤ (m − r + 1)^(1 + log₂ r). |
| Corollary 2.2 | `TopComb.LayerBounds.kleitman_distance` | proved | In a normal pure complex with facets of d vertices on n vertices, any two facets have distance at most (n − d + 1) C(⌊log₂(n − d + 1)⌋ + d − 1, d − 1) − 1. |
| Lemma 3.2 | `TopComb.LayerBounds.ridge_count` | proved | Along a walk in the star of a face that is monotone for a 1-Lipschitz labeling, the number of distinct ridges gives the bound of Lemma 3.2 for the link of the face. |
| Equation (2) | `TopComb.LayerBounds.delta_le` | proved | For k ≥ 1 the k-local diameter is at most the minimum of ⌊(C(n − d + k + 1, k) − (k + 1))/k⌋, 2^(k − 1)(n − d) and (n − d + 1) C(⌊log₂(n − d + 1)⌋ + k, k) − 1. |
| Main Theorem A | `TopComb.LayerBounds.main_theorem_A` | proved | If a normal pure complex and its flag completion are pure of the same dimension and normal on the same n vertices, and all cliques with at most d − k vertices are faces, where k ≤ d − 2, then any two facets have distance at most (n − d) times the k-local diameter, which is 1 for k = 0. |
| Main Theorem A, explicit bounds | `TopComb.LayerBounds.main_theorem_A_bounds` | proved | For k ≥ 1 the distance is at most 2^(k − 1)(n − d)², at most n^(k + 1), and at most (n − d)(n − d + 1)^(1 + log₂(k + 1)). |
| Main Theorem C | `TopComb.LayerBounds.main_theorem_C` | proved | If the dual graph is connected and any two distinct minimal nonfaces meet only inside a set X, then any two facets have distance at most κ (n − d + 1) − 1 ≤ 2^\|X\| (n − d + 1) − 1, where κ is the number of traces of facets on X. |
| Lemma 6.1 | `TopComb.LayerBounds.cover_bound` | proved | For a q-normal complex with connected dual graph, if every 1-Lipschitz labeling of the facets has the cost bound of Lemma 6.1 on the stars of faces with q vertices, then b (dist + 1) + 3Ca ≤ 3C f_(q−1) + εb with a = C(d, q) and b = C(d − 1, q − 1). |
| Main Theorem D | `TopComb.LayerBounds.main_theorem_D` | proved | For a q-normal complex with connected dual graph, 1 ≤ q < d and flag deficiency at most p, b · dist ≤ 3 · 2^h (f_(q−1) − C(d, q)) with h = min(p − q, d − q − 2), and b · dist < 3 C(⌊log₂(n − d + 1)⌋ + d − q − 1, d − q − 1)(f_(q−1) − C(d, q) + b), where b = C(d − 1, q − 1). |
| Main Theorem D, lower estimate for μ_q | `TopComb.LayerBounds.level_lower` | proved | If every vertex lies in a facet and the dual graph is connected, f_(q−1) ≥ C(d, q) + C(d − 1, q − 1)(n − d), that is, μ_q ≥ n − d. |
| Main Theorem D, upper estimate for μ_q | `TopComb.LayerBounds.level_upper` | proved | f_(q−1) ≤ C(n, q). |
| Corollary 6.2 | `TopComb.CliqueWeights.corollary_6_2` | proved | For a flag complex with connected dual graph whose vertices all lie in facets, q-normal with 2 ≤ q < d, q d^q · dist ≤ 3d (n^q − d^q). |
| Corollary 6.2, faces of a flag complex | `TopComb.CliqueWeights.level_bound` | proved | A flag pure complex with facets of d vertices on n vertices has f_(q−1) d^q ≤ C(d, q) n^q. |
| Lemma 7.2 | `TopComb.LayerBounds.conditional_layer_bound` | proved | Assuming Conjecture 7.1, a 1-layered family of d-sets on W with flag deficiency at most p has at most (\|W\| − d + 1) C(⌊log₂(\|W\| − d + 1)⌋ + p, p) layers. |
| Main Theorem E (a) | `TopComb.LayerBounds.main_theorem_Ea` | proved | Assuming Conjecture 7.1, in a normal complex with connected dual graph and flag deficiency at most p, any two facets have distance less than (n − d + 1) C(⌊log₂(n − d + 1)⌋ + p, p). |
| Main Theorem E (b) | `TopComb.LayerBounds.main_theorem_Eb` | proved | Assuming Conjecture 7.1, in a q-normal complex with connected dual graph, 1 ≤ q < d and flag deficiency at most p, b · dist < 3 C(⌊log₂(n − d + 1)⌋ + p′, p′)(f_(q−1) − C(d, q) + b) with p′ = max(p − q, 0) and b = C(d − 1, q − 1). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FlagDiameter.main_theorem_B` | [Lean file](../../lib/TopComb/FlagDiameter/Main.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.universal_bound` | [Lean file](../../lib/TopComb/FlagDiameter/Main.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.locally_flag_bound` | [Lean file](../../lib/TopComb/FlagDiameter/Main.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.fdStar_le` | [Lean file](../../lib/TopComb/FlagDiameter/Main.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.fd_le_one` | [Lean file](../../lib/TopComb/FlagDiameter/Main.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.Good.link` | [Lean file](../../lib/TopComb/FlagDiameter/Basic.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.good_fdStar` | [Lean file](../../lib/TopComb/FlagDiameter/Main.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.routes_flag` | [Lean file](../../lib/TopComb/FlagDiameter/BaseCases.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.first_entry` | [Lean file](../../lib/TopComb/FlagDiameter/BaseCases.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.earlier_block` | [Lean file](../../lib/TopComb/FlagDiameter/Blocks.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.last_block` | [Lean file](../../lib/TopComb/FlagDiameter/Blocks.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.combine` | [Lean file](../../lib/TopComb/FlagDiameter/Counting.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.routes_near` | [Lean file](../../lib/TopComb/FlagDiameter/Routes.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.FlagDiameter.Normal.short_walk` | [Lean file](../../lib/TopComb/FlagDiameter/Routes.lean) | [Audit](../../lib/Audit/FlagDiameter.lean) |
| `TopComb.LayerBounds.Segment.larman` | [Lean file](../../lib/TopComb/LayerBounds/Blocks.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.Segment.kleitman` | [Lean file](../../lib/TopComb/LayerBounds/Pascal.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.binomial_le_power` | [Lean file](../../lib/TopComb/LayerBounds/Powers.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.kleitman_distance` | [Lean file](../../lib/TopComb/LayerBounds/Distance.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.ridge_count` | [Lean file](../../lib/TopComb/LayerBounds/Ridges.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.delta_le` | [Lean file](../../lib/TopComb/LayerBounds/Local.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.main_theorem_A` | [Lean file](../../lib/TopComb/LayerBounds/Completion.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.main_theorem_A_bounds` | [Lean file](../../lib/TopComb/LayerBounds/Completion.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.main_theorem_C` | [Lean file](../../lib/TopComb/LayerBounds/Exchange.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.cover_bound` | [Lean file](../../lib/TopComb/LayerBounds/Cover.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.main_theorem_D` | [Lean file](../../lib/TopComb/LayerBounds/Main.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.level_lower` | [Lean file](../../lib/TopComb/LayerBounds/Faces.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.level_upper` | [Lean file](../../lib/TopComb/LayerBounds/Faces.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.CliqueWeights.corollary_6_2` | [Lean file](../../lib/TopComb/CliqueWeights/Bound.lean) | [Audit](../../lib/Audit/CliqueWeights.lean) |
| `TopComb.CliqueWeights.level_bound` | [Lean file](../../lib/TopComb/CliqueWeights/Bound.lean) | [Audit](../../lib/Audit/CliqueWeights.lean) |
| `TopComb.LayerBounds.conditional_layer_bound` | [Lean file](../../lib/TopComb/LayerBounds/Slice.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.main_theorem_Ea` | [Lean file](../../lib/TopComb/LayerBounds/Links.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |
| `TopComb.LayerBounds.main_theorem_Eb` | [Lean file](../../lib/TopComb/LayerBounds/Main.lean) | [Audit](../../lib/Audit/LayerBounds.lean) |

## Differences from the paper

Main Theorems A to E are new in the paper. For flag complexes Main Theorem B is the theorem of
Adiprasito and Benedetti, and for all normal complexes it sharpens the bound of Larman and Barnette.

Main Theorem E is conditional in the paper. The formal statements take Conjecture 7.1 as an explicit
hypothesis, for layered families on the type of vertex labels of the complex; the conjecture of the
paper implies this hypothesis. They are recorded as proved under this hypothesis, not
unconditionally. Main Theorems A to D, Theorem 2.1 and Corollaries 2.2 and 6.2 use no conjecture.

A pure complex is given by its facets, all of size d on a finite ground set W; |W| plays the role of
n. Normality is expressed as connectedness of the stars of all faces with at least q vertices, the
empty face included for q = 0, so that q = 0 means normal with connected dual graph. The diameter
bounds are stated for every pair of facets. The flag deficiency enters as any upper bound p; the
least one gives the printed statements.

In Main Theorem A the condition (G_k) is stated in the equivalent form of Lemma 3.1 (ii): all
cliques with at most d − k vertices are faces. The bound by the k-local diameter in equation (2) has
the third term reduced by one.

Main Theorem D and Main Theorem E (b) are stated with the positive denominator C(d − 1, q − 1) of
μ_q cleared. The second inequality of Main Theorem D is strict, as the proof of the paper gives. The
exponent h = min(p − q, d − q − 2) in natural numbers equals max(0, min(fd − q, r − 2)) for p = fd.
Corollary 6.2 is stated with the denominator q d^q cleared; its form of Zykov's theorem is proved
directly by moving weights between nonadjacent vertices.

Lemma 6.1 is formalized with a cost hypothesis on all 1-Lipschitz labelings of the stars of faces
with q vertices, in place of the printed hypothesis on the diameters of the links; for connected
stars the printed hypothesis implies it, and it gives what Main Theorems D and E (b) need. The proof
counts two suffixes of the layering by distance.

In Main Theorem C the minimal nonfaces are taken over all labels of the ground type; singletons
outside the vertex set do not change the hypothesis. The proof exchanges one vertex at a time
between facets with the same trace on X and does not classify joins of simplex boundaries as in
Lemma 5.1.

For Main Theorem B the formal proof has the structure of the printed one: blocks in the links of
closest vertices, a count of the vertices in at most two blocks, and the flag case as the start. The
paper bounds the length of every monotone conservative path and takes the existence and the
properties of these paths from the literature. The formal proof constructs one walk between any two
facets by induction and does not use these paths.

Theorem 4.2 of the paper is stated for any class of normal complexes that is closed under links. The
formal proof treats only the class for Main Theorem B, the complexes that are flag or of dimension
at most one.

In Main Theorem B the formal statement bounds the extended diameter, so that the connectedness of
the dual graph is a part of the conclusion.


## Not formalized

- Lemma 3.1 as a separate statement; Main Theorem A uses its form (ii) as the hypothesis.
  Proposition 3.3 as a separate statement, Remark 3.4 and Proposition 3.5 on the normality of the
  flag completion.
- The bound n − 2 for t = 1 in Lemma 3.2.
- Theorem 4.2 for general classes of complexes, Remark 4.3 on complexes that are not normal, and
  Proposition 4.4 with the comparison of the flag deficiency and the banner number.
- Lemma 5.1, Corollary 5.2 and Lemma 5.3 on pairwise disjoint minimal nonfaces as separate
  statements, and the consequences for monomial ideals in Section 5.
- The examples in Section 8, among them Proposition 8.3.

## Sources consulted

- arXiv:2611.08071v1 (full text)
