# Introduction to Compact Transformation Groups

> G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
> Academic Press, New York and London, 1972; Library of Congress Catalog Card Number 75-180794.

Results of Chapters 0–III of the book, stated in the book's form and named by its numbering with
Roman chapter numerals (`theorem_III_5_1` is Theorem III.5.1); the proofs are in the shared library.
The formalization covers topological groups, the Haar integral, approximation by representations,
compact Lie groups as closed subgroups of orthogonal groups, connected abelian Lie groups and
maximal tori (Chapter 0, Sections 1 and 3–6), group actions, orbit spaces and homogeneous spaces
(Chapter I, Sections 1–4), twisted products, tubes and slices, the existence of tubes for compact
Lie groups and `G`-spaces with one orbit type (Chapter II, Sections 2–5), path lifting in orbit
spaces, the covering homotopy theorem of Palais and conical orbit structures (Chapter II, Sections
6–8), universal `G`-spaces and their classifying orbit spaces (Chapter II, Section 9), and the
homological theory of finite group actions on simplicial complexes (Chapter III, Sections 1–5):
regular `G`-complexes, the transfer, the Smith sequences, Floyd's theorems, Smith's theorems on
homology spheres and disks, and acyclic orbit spaces, with their topological forms in singular
homology and the fixed-point theorem for `p`-groups. Of the 165 numbered results of Chapters 0–III,
96 are formalized; the rest is listed under "Not formalized". Some statements are formalized in a
precise reading or a more general form, as explained under "Differences from the book". Page numbers
are those of the 1972 edition.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CompactTransformationGroups`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

### Chapter 0

Chapter 0: 33 of 41 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Lemma 0.1.1, `V g V ⊆ U` | `lemma_0_1_1` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Lemma 0.1.2, `Vⁿ ⊆ U` | `lemma_0_1_2` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.3, closures of subgroups | `proposition_0_1_3` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.4, coset spaces | `proposition_0_1_4` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.5, quotient groups | `proposition_0_1_5` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.6, the identity component | `proposition_0_1_6` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.7, `G/ker φ → H` | `proposition_0_1_7` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.8 | `proposition_0_1_8` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.9, normalizers of closed subgroups | `proposition_0_1_9` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.10, conjugation-invariant neighborhoods | `proposition_0_1_10` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.11 | `proposition_0_1_11` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.1.12 | `proposition_0_1_12` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Theorem 0.3.1, the Haar integral | `theorem_0_3_1` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.3.2 | `proposition_0_3_2` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Theorem 0.3.3 | `theorem_0_3_3` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.3.4, Fubini | `proposition_0_3_4` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Theorem 0.3.5, orthogonal representations | `theorem_0_3_5` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Proposition 0.3.6, complete reducibility | `proposition_0_3_6` | [`Chapter0.lean`](CompactTransformationGroups/Chapter0.lean) |
| Lemma 0.4.1, the operator `K` | `lemma_0_4_1` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Theorem 0.4.2, `ρ` is contained in a restriction | `theorem_0_4_2` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Theorem 0.4.3, `H ⊆ G_v ⊆ U H` | `theorem_0_4_3` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Corollary 0.4.4, `ker ψ ⊆ U` | `corollary_0_4_4` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Corollary 0.4.5, no small subgroups | `corollary_0_4_5` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Theorem 0.5.1, compact Lie groups in `O(n)` | `theorem_0_5_1` | [`Chapter0Section5.lean`](CompactTransformationGroups/Chapter0Section5.lean) |
| Theorem 0.5.2, a prescribed isotropy group | `theorem_0_5_2` | [`Chapter0Section5.lean`](CompactTransformationGroups/Chapter0Section5.lean) |
| Lemma 0.5.3, `exp` of a connected abelian Lie group | `lemma_0_5_3` | [`Chapter0Section5.lean`](CompactTransformationGroups/Chapter0Section5.lean) |
| Theorem 0.5.4, `G ≅ Tᵏ × ℝⁿ⁻ᵏ` | `theorem_0_5_4` | [`Chapter0Section5.lean`](CompactTransformationGroups/Chapter0Section5.lean) |
| Lemma 0.6.1, `Aut T` is discrete | `lemma_0_6_1` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.2, the Weyl group is finite | `corollary_0_6_2` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Theorem 0.6.4, conjugation into a maximal torus | `theorem_0_6_4` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.5, maximal tori are conjugate | `corollary_0_6_5` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.6 | `corollary_0_6_6` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.7 | `corollary_0_6_7` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |

**Not formalized:**

* Section 0.2 (results 0.2.1–0.2.4: the matrix exponential and the classical groups): background
  on matrix groups, which the other results of this formalization do not use.
* The facts (a)–(c) on the characteristic values and functions of the operator `K` (p. 16), which
  the book lists without proof: the proofs of Theorems 0.4.2 and 0.4.3 here do not use them.
* Proposition 0.6.3 (`χ(G/N(T)) = 1` and `χ(G/T) = |W|`): it needs Euler characteristics of
  compact manifolds and a Lefschetz-type fixed-point count, which the library does not have.
* Corollary 0.6.8 and Theorems 0.6.9, 0.6.10 (the centralizer of a torus, compact connected Lie
  groups as finite central quotients, compactness of the universal covering group in the semisimple
  case): they need the structure theory of compact Lie groups (roots and the fundamental group),
  which is not formalized.

### Chapter I

Chapter I: 13 of 21 numbered results; Exercise 8 of Chapter I is under "Beyond the numbered
results".

| Book | Lean | File |
| --- | --- | --- |
| Proposition I.1.1, the kernel of an action | `proposition_I_1_1` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.1.2, the action map is closed | `theorem_I_1_2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Corollary I.1.3, saturations | `corollary_I_1_3` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Proposition I.2.2 | `proposition_I_2_2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.2.3, Tietze–Gleason | `theorem_I_2_3` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.3.1(1) | `theorem_I_3_1_part1` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.3.1(2) | `theorem_I_3_1_part2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.3.1(3) | `theorem_I_3_1_part3` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.3.1(4) | `theorem_I_3_1_part4` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.3.1(5) | `theorem_I_3_1_part5` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Proposition I.3.2, cross sections | `proposition_I_3_2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Proposition I.3.2, converse | `proposition_I_3_2_converse` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.3.3, equivariant extension | `theorem_I_3_3` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Corollary I.3.4 | `corollary_I_3_4` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Proposition I.4.1, `G/G_x ≅ G(x)` | `proposition_I_4_1` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.4.2(1) | `theorem_I_4_2_part1` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.4.2(2) | `theorem_I_4_2_part2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.4.2(3) | `theorem_I_4_2_part3` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Theorem I.4.2(4) | `theorem_I_4_2_part4` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Corollary I.4.3, first sentence | `corollary_I_4_3_selfMap` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Corollary I.4.3, `N(H)/H ≅ Homeo_G(G/H)` | `corollary_I_4_3` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Corollary I.4.4 | `corollary_I_4_4` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |

**Not formalized:**

* Theorems I.8.1–I.8.4 (the examples of actions with prescribed fixed sets on disks and Euclidean
  spaces): they need inverse limits, Čech acyclicity and regular neighborhoods in Euclidean space,
  which the library does not have.
* Theorems I.9.1–I.9.3 and Corollary I.9.4 (lifting actions to covering spaces): they need the
  universal covering group of a connected Lie group and the lifting of actions along coverings,
  which are not formalized.

### Chapter II

Chapter II: 39 of 53 numbered results, and Definitions II.4.1 (`TopComb.IsSlice`, see
"Definitions"), II.8.1 and II.9.6.

| Book | Lean | File |
| --- | --- | --- |
| Proposition II.2.1 | `proposition_II_2_1` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.2.2, `X ×_G G ≅ X` | `proposition_II_2_2` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.2.3, associativity | `proposition_II_2_3` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.3.1, `G ×_K B ≅ G ×_H (H ×_K B)` | `proposition_II_3_1` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.3.2 | `proposition_II_3_2` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.3.3, `A/H ≅ (G ×_H A)/G` | `proposition_II_3_3` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Display (3.4) of Section II.3, `G_[e,a] = H_a` | `equation_II_3_4` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Theorem II.4.2, tubes, slices and retractions | `theorem_II_4_2` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Corollary II.4.3 | `corollary_II_4_3` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Theorem II.4.4 | `theorem_II_4_4` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Theorem II.4.5 | `theorem_II_4_5` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Corollary II.4.6 | `corollary_II_4_6` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.4.7 | `proposition_II_4_7` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Lemma II.5.1, a local cross section and `V_ε` | `lemma_II_5_1` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.2, `G ×_H V_ε ≅ G(V_ε)` | `corollary_II_5_2` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.3, the retraction `G(V_ε) → G(v₀)` | `corollary_II_5_3` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.4, existence of tubes | `theorem_II_5_4` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.5, nearby orbit types | `corollary_II_5_5` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.6, nearby subgroups | `corollary_II_5_6` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.7, `(G/H)^K / N(K)` is finite | `corollary_II_5_7` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.8, first part: local products and transition maps | `theorem_II_5_8` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.9, `G ×_N X^H ≅ X` | `theorem_II_5_9` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.10, `X^H / N ≅ X / G` | `corollary_II_5_10` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.11, `(G/H) ×_K X^H ≅ X` | `corollary_II_5_11` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.12, restriction to `X^H` | `corollary_II_5_12` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.13, equivariant maps and cross sections | `theorem_II_5_13` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Lemma II.6.1, cross sections over `I` | `lemma_II_6_1` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Theorem II.6.2, path lifting | `theorem_II_6_2` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Corollary II.6.3, `π₁(X) → π₁(X/G)` is onto | `corollary_II_6_3`, `corollary_II_6_3_simplyConnected` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Corollary II.6.4, `X/G` is locally simply connected | `corollary_II_6_4` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Corollary II.6.5, `H₁(X; ℚ) → H₁(X/G; ℚ)` is onto | `corollary_II_6_5` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Theorem II.7.1, `G`-spaces over `Y × I` | `theorem_II_7_1` | [`ChapterIISection7.lean`](CompactTransformationGroups/ChapterIISection7.lean) |
| Lemma II.7.2, extension over the fixed point set | `lemma_II_7_2` | [`ChapterIISection7.lean`](CompactTransformationGroups/ChapterIISection7.lean) |
| Theorem II.7.3, the covering homotopy theorem of Palais | `theorem_II_7_3` | [`ChapterIISection7.lean`](CompactTransformationGroups/ChapterIISection7.lean) |
| Theorem II.7.4, pull-backs along homotopic maps | `theorem_II_7_4` | [`ChapterIISection7.lean`](CompactTransformationGroups/ChapterIISection7.lean) |
| Definition II.8.1, conical orbit structures | `isConical_iff` | [`ChapterIISection8.lean`](CompactTransformationGroups/ChapterIISection8.lean) |
| Theorem II.8.2, homeomorphisms of conical orbit structures | `theorem_II_8_2`, `theorem_II_8_2_orbitType` | [`ChapterIISection8.lean`](CompactTransformationGroups/ChapterIISection8.lean) |
| Theorem II.8.3, conical neighborhoods of a closed invariant set | `theorem_II_8_3`, `isConicalCollapse_iff` | [`ChapterIISection8.lean`](CompactTransformationGroups/ChapterIISection8.lean) |
| Corollary II.8.4, a linear coordinate system about a stationary vertex | `corollary_II_8_4` | [`ChapterIISection8.lean`](CompactTransformationGroups/ChapterIISection8.lean) |
| Corollary II.8.5, a linear slice at the vertex orbit | `corollary_II_8_5` | [`ChapterIISection8.lean`](CompactTransformationGroups/ChapterIISection8.lean) |
| `G`-spaces of type `Σ` (p. 105) | `hasOrbitTypesIn_iff` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Definition II.9.6, `n`-universal `G`-spaces | `isNUniversal_iff` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Theorem II.9.7, classifying orbit spaces | `theorem_II_9_7_part1`, `theorem_II_9_7_part2` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |

**Not formalized:**

* Section II.1 and results II.2.4–II.2.8 (principal bundles, bundles with structure group and
  associated bundles): bundles with structure group are not formalized in the library.
* The converse in Theorem II.5.8 (every bundle with fiber `G/H` and structure group `N(H)/H`
  comes from such an action) and the second sentence of Theorem II.5.9 (for `G` Lie, `X` is
  equivalent to the bundle over `G/N` with fiber `X^H` associated with the principal bundle
  `G → G/N`): bundles with structure group are not formalized in the library.
* The naturality of the correspondence in Theorem II.5.13: the theorem is stated as a bijection
  for fixed `X` and `Y` (see "Differences from the book"); its naturality in `X` and `Y` is not
  stated.
* Lemma II.9.1, the extension of maps from closed subsets of a paracompact space of covering
  dimension at most `n` into compact `(n−1)`-connected polyhedra: its proof needs maps to nerves of
  refinements of order at most `n + 1`, extension of maps from `n`-dimensional polyhedra into
  `(n−1)`-connected ones, and homotopy extension into absolute neighborhood retracts, none of which
  is in Mathlib or the library. Lemmas II.9.2 and II.9.4 and Theorems II.9.3 and II.9.5 (extension
  of equivariant maps into universal `G`-spaces), Theorem II.10.1 of Mostow and Corollary II.10.2
  (linear embeddings of `G`-spaces) rest on it.
* The conjecture on p. 98 (equivariant mapping cylinders) is open in the book.

### Chapter III

Chapter III: 11 of 50 numbered results, Definitions III.1.2 and III.3.2, the displays (2.2),
(2.3), (2.5), (2.6) and (3.4)–(3.8), and the two statements on realizations of p. 117 (see
"Differences from the book").

| Book | Lean | File |
| --- | --- | --- |
| Proposition III.1.1 | `proposition_III_1_1` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| Definition III.1.2, regular actions | `isRegularAction_iff` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| p. 117, the realization of `K^G` is the fixed set of the realization | `range_realization_fixedComplex` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| p. 117, the orbit space of the realization is the realization of `K/G` | `exists_homeomorph_orbitSpace_realization` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| Lemma III.2.1 | `lemma_III_2_1` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Display (2.2) of Section III.2, `π_* μ_*` and `μ_* π_* = σ_*` | `equation_III_2_2` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Display (2.3) of Section III.2 | `equation_III_2_3` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Theorem III.2.4 | `theorem_III_2_4` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Display (2.5) of Section III.2 | `equation_III_2_5` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Display (2.6) of Section III.2 | `equation_III_2_6` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Theorem III.3.1 | `theorem_III_3_1` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Definition III.3.2, Smith special homology | `smithHomology_eq` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Theorem III.3.3, the Smith sequence | `theorem_III_3_3` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.4) of Section III.3 | `equation_III_3_4` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.5) of Section III.3 | `equation_III_3_5` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.6) of Section III.3 | `equation_III_3_6` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.7) of Section III.3 | `equation_III_3_7` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.8) of Section III.3 | `equation_III_3_8` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Theorem III.4.1, Floyd's rank inequality | `theorem_III_4_1` | [`Section4.lean`](CompactTransformationGroups/ChapterIII/Section4.lean) |
| Theorem III.4.3, Floyd's Euler characteristic formula | `theorem_III_4_3` | [`Section4.lean`](CompactTransformationGroups/ChapterIII/Section4.lean) |
| Theorem III.5.1, Smith's theorem on homology spheres | `theorem_III_5_1` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.2, homology disks | `theorem_III_5_2` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.4, acyclic orbit spaces | `theorem_III_5_4` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.5, vanishing homology of orbit spaces | `theorem_III_5_5` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |

**Not formalized:**

* Sections III.6 and III.7 (Čech cohomology of `G`-spaces, finitistic spaces) and everything that
  rests on them: Sections III.9 (Newman's theorem) and III.10 (toral actions, Borel's formula).
  The library has no Čech theory for pairs of `G`-spaces and no covering dimension.
* Theorems III.8.1 and III.8.2 (`ℤ_p × ℤ_p` and noncyclic abelian groups do not act freely on
  cohomology spheres): the book states them for finitistic spaces in Čech cohomology, which rests
  on Section III.7; a version for regular `G`-complexes was optional for this part and was not
  done.
* Theorems III.8.3–III.8.5 (Milnor's theorem on involutions, the degree of maps commuting with a
  free involution, compact Lie groups acting freely on spheres): they apply Smith theory to
  noncompact manifolds or need the classification of compact Lie groups of rank one.
* The displays (3.9), (3.10) and the dual of Theorem III.2.4 (cohomology): simplicial cohomology
  of these complexes is not formalized. The explicit isomorphism (5.3) (p. 130): the topological
  forms below use the case `L = ∅` instead.
* The identity `μ_H ∘ μ_{G/H} = μ_G` for transfers (p. 121): with the canonical vertex orders of
  `K`, `K/H` and `K/G`, the orbit map `π_H` need not preserve the orientation of cells, so the
  identity needs a comparison of orientations that is not formalized; (2.5) and (2.6) are
  formalized.
* Independence of the vertex order for the relative homology groups `H(K, L)`: for `L = ∅` it
  follows from the comparison with singular homology (see "Definitions"); singular homology of
  pairs is not available in the library.

## Definitions

| Book | Lean | File |
| --- | --- | --- |
| topological group, `G`-space | `[IsTopologicalGroup G] [T2Space G]`, `[MulAction G X] [ContinuousSMul G X] [T2Space X]` | Mathlib |
| orbit space `X/G`, saturation `G(A)`, isotropy group `G_x` | `MulAction.orbitRel.Quotient G X`, `(univ : Set G) • A`, `MulAction.stabilizer G x` | Mathlib |
| equivariant map, equivalence of `G`-spaces | `EquivariantMap G X Y`, `EquivariantHomeomorph G X Y` | vendored PaperLib |
| Haar integral `∫ f(g) dg` | `TopComb.haarIntegral G`, integration against `TauCeti.haarProb G` | [`HaarIntegral.lean`](../../lib/TopComb/TransformationGroups/HaarIntegral.lean) |
| `Homeo_G(G/H)` | `TopComb.equivariantHomeomorphSubgroup` | [`Homogeneous.lean`](../../lib/TopComb/TransformationGroups/Homogeneous.lean) |
| maximal torus, Weyl group | `TauCeti.Lie.IsMaximalTorus`, `N(T) ⧸ T` | TauCeti |
| twisted products `X ×_G Y`, `G ×_H A` | `TauCeti.BalancedProduct G X Y`, `TopComb.TwistedProduct H A` | [`TwistedProduct.lean`](../../lib/TopComb/TransformationGroups/TwistedProduct.lean) |
| orbit of type `G/H`, tube, slice (Definition II.4.1) | `TopComb.IsOrbitOfType`, `TopComb.IsTube`, `TopComb.IsSlice` | [`TubesSlices.lean`](../../lib/TopComb/TransformationGroups/TubesSlices.lean) |
| Lie group | `LieGroup I ∞ G`; in Theorem 0.5.1 `TopologicalGroup.IsFiniteDimRealLieGroup G` | Mathlib, vendored PaperLib |
| the operator `K` of Section 0.4 | `TopComb.kernelOperator h` | [`KernelOperator.lean`](../../lib/TopComb/CompactLie/KernelOperator.lean) |
| Lie algebra, `exp` | `LeftInvariantDerivation I G`, `TauCeti.lieExp` | Mathlib, TauCeti |
| orthogonal action `g(v) = ρ(g) v` on `ℝⁿ` | `TopComb.orthogonalMulAction ρ` | [`OrthogonalAction.lean`](../../lib/TopComb/TransformationGroups/OrthogonalAction.lean) |
| normal space `V` to `G(v₀)` at `v₀`, `V_ε` | `TopComb.orthogonalNormal`, `TopComb.orthogonalNormalBall` | [`LinearSlice.lean`](../../lib/TopComb/TransformationGroups/LinearSlice.lean) |
| `(G/H)^K` with the action of `N(K)` | `TopComb.fixedPointsNormalizer K H` | [`NearbySubgroups.lean`](../../lib/TopComb/TransformationGroups/NearbySubgroups.lean) |
| `N(H)/H`, `X^H`, right translation on `G/H` | `TopComb.NormalizerQuotient H`, `TopComb.fixedSubMulAction H X`, `TopComb.rightTranslate` | [`OneOrbitType.lean`](../../lib/TopComb/TransformationGroups/OneOrbitType.lean) |
| orbit types `𝒪_G`, orbit structure `τ : X/G → 𝒪_G`, maps preserving orbit structures, the map `X/G → Y/G` induced by an equivariant map | `OrbitType G` (vendored PaperLib), `TopComb.orbitStructure G`, `TopComb.PreservesOrbitStructure`, `TopComb.orbitSpaceMap` | [`OrbitStructure.lean`](../../lib/TopComb/TransformationGroups/OrbitStructure.lean) |
| pull-back `h*X` of a `G`-space along `h : B → X/G`, `(h*X)/G ≈ B` | `TopComb.Pullback h`, `TopComb.Pullback.orbitHomeomorph h` | [`Pullback.lean`](../../lib/TopComb/TransformationGroups/Pullback.lean) |
| orbit map `π : X → X/G` as a continuous map, locally simply connected space | `TopComb.orbitMap G X`, `TopComb.IsLocallySimplyConnected` | [`OrbitFundamentalGroup.lean`](../../lib/TopComb/TransformationGroups/OrbitFundamentalGroup.lean) |
| space every open subspace of which is paracompact | `TopComb.HereditarilyParacompact` | [`ParacompactOrbit.lean`](../../lib/TopComb/TransformationGroups/ParacompactOrbit.lean) |
| `π⁻¹(Y × {0})` in Theorem II.7.1 | `TopComb.levelZero e` | [`CoveringHomotopy.lean`](../../lib/TopComb/TransformationGroups/CoveringHomotopy.lean) |
| open cone `C°B`, its vertex | `TopComb.OpenCone B`, `TopComb.OpenCone.mk b 0` | [`OpenCone.lean`](../../lib/TopComb/TransformationGroups/OpenCone.lean) |
| conical orbit structure (Definition II.8.1) | `TopComb.IsConical` | [`ConicalOrbit.lean`](../../lib/TopComb/TransformationGroups/ConicalOrbit.lean) |
| conical orbit structure on `(X/A)/G` with vertex `{A}*`, read through `X/G` | `TopComb.IsConicalCollapse`, `TopComb.isConicalCollapse_iff_exists_homeomorph` | [`ConicalNeighborhood.lean`](../../lib/TopComb/TransformationGroups/ConicalNeighborhood.lean) |
| `G`-space of type `Σ`, `n`-universal `G`-space (Definition II.9.6), covering dimension `dim X ≤ n` | `TopComb.HasOrbitTypesIn`, `TopComb.IsNUniversal`, `HasCoveringDimLE` | [`Classification.lean`](../../lib/TopComb/TransformationGroups/Classification.lean), vendored PaperLib |
| simplicial complex, its realization | `AbstractSimplicialComplex V`, `K.Realization` | TauCeti |
| simplicial `G`-complex, `K/G` | `AbstractSimplicialComplex.IsSimplicialAction`, `K.quotient G` | vendored PaperLib |
| conditions (A), (A′), (B), regular action | `TopComb.Smith.ConditionA`, `ConditionA'`, `ConditionB`, `IsRegularAction` | [`GComplex.lean`](../../lib/TopComb/Smith/GComplex.lean) |
| `K^G`, `L^G`, `L/G` | `TopComb.Smith.fixedComplex`, `preFixedComplex`, `preQuotient` | [`GComplex.lean`](../../lib/TopComb/Smith/GComplex.lean) |
| chains `C(K, L; R)` | `TopComb.Smith.relChainComplex K L R` | [`Chains.lean`](../../lib/TopComb/Smith/Chains.lean) |
| transfer `μ_*` | `TopComb.Smith.transfer` | [`Transfer.lean`](../../lib/TopComb/Smith/Transfer.lean) |
| `ρ C(K, L; 𝔽_p)`, `H^ρ(K, L; 𝔽_p)` | `TopComb.Smith.smithChainComplex`, `TopComb.Smith.smithHomology` | [`Sequence.lean`](../../lib/TopComb/Smith/Sequence.lean) |
| rank, Euler characteristic | `TopComb.rankENat`, `TopComb.homologyEulerChar` | [`HomologyRank.lean`](../../lib/TopComb/Smith/HomologyRank.lean) |
| mod `p` homology sphere and disk | `TopComb.Smith.IsModHomologySphere`, `TopComb.Smith.IsModHomologyDisk` | [`Spheres.lean`](../../lib/TopComb/Smith/Spheres.lean) |
| acyclic over `R` | `TopComb.Smith.IsAcyclic` | [`Acyclic.lean`](../../lib/TopComb/Smith/Acyclic.lean) |
| singular homology of the realization, its fixed set and its orbit space | `TopComb.Smith.singularHomologyModule` | [`Singular.lean`](../../lib/TopComb/Smith/Singular.lean) |

**Standing assumptions.** Topological groups and `G`-spaces are Hausdorff (pp. 1, 32), and every
statement of Chapters 0–II assumes `T2Space` for the groups and spaces it involves; "map" means
continuous map. Homomorphisms of topological groups are continuous (p. 3). In Chapter III the
group acting on a complex is arbitrary in Section III.1, as printed, and finite (or of prime order)
where the book says so.

**`G`-spaces.** A right `G`-space is a left `G`-space through `x g = g⁻¹ • x`. The orbit space
carries the quotient topology. An orbit has type `G/H` when its isotropy groups are conjugate to
`H`. The book's `G ×_H A` is TauCeti's balanced product of `G` and `A` (the quotient of `G × A` by
`(g h, a) ∼ (g, h a)`), with classes `[g, a]` and the action `g [g', a] = [g g', a]`. In
Theorem II.4.2(i) the space `A` of the tube is quantified over the universe of `X`, which loses
nothing since (ii) ⇒ (i) takes `A = S`.

**Haar integrals.** Theorem 0.3.1 is existence and uniqueness of a positive, normalized, left- and
right-invariant linear functional on `C(G, ℝ)`; `R_h f = f(· h)` and `L_h f = f(h⁻¹ ·)` as on
p. 11. In Propositions 0.3.2–0.3.4 the integral `∫ f(g) dg` is the Bochner integral against
TauCeti's normalized Haar measure `haarProb G`, which equals the functional of Theorem 0.3.1
(`TopComb.haarIntegral_eq_integral`).

**Representations.** A representation of `G` on a finite-dimensional real normed space is a
`ContRepresentation ℝ G V` with `Continuous π`. "Equivalent to an orthogonal representation" is a
linear isomorphism to `EuclideanSpace ℝ (Fin n)` that makes every `π(g)` preserve the inner product;
"completely reducible" means that the `ℝ[G]`-module is spanned by an independent family of simple
submodules. In Section 0.4 and Theorem I.2.3, a representation is a continuous homomorphism
`ρ : G →* GL(n, ℝ)` (`Matrix.GeneralLinearGroup (Fin n) ℝ`) acting on `ℝⁿ = Fin n → ℝ` by
`v ↦ ρ(g) *ᵥ v`. In Theorem 0.4.2, "`η | H = ρ ⊕ μ`" is a linear isomorphism `e : ℝⁿ × ℝᵏ ≃ ℝᵐ` with
`η(h) e(u, w) = e(ρ(h) u, μ(h) w)` for `h ∈ H`. In Sections 0.5 and II.5, `O(n)` is
`Matrix.orthogonalGroup (Fin n) ℝ` with the subspace topology of the matrices, and "`G` acts
orthogonally on `ℝⁿ`" is a continuous homomorphism `ρ : G →* O(n)` acting on
`EuclideanSpace ℝ (Fin n)` by the matrices `ρ(g)`. "Isomorphic to a closed subgroup of `O(n)`" is an
isomorphism of topological groups `G ≃ₜ* K` onto a closed subgroup `K`.

**Compact-open topologies.** The compact-open topology on `Homeo_G(G/H)` (Corollary I.4.3) and on
`Aut T` (Lemma 0.6.1) is the subspace topology of the space of continuous maps `C(X, X)` with the
compact-open topology: Corollary I.4.3 states the isomorphism `N(H)/H ≅ Homeo_G(G/H)` together
with the fact that its composite with `Homeo_G(G/H) → C(G/H, G/H)` is a topological embedding,
and Lemma 0.6.1 states that the image of `T ≃ₜ* T` in `C(T, T)` is discrete.

**Lie groups.** Sections 0.6 and II.5 and Theorem 0.5.2, Lemma 0.5.3 and Theorem 0.5.4 use Mathlib's
model of a Lie group: a group with a chosen smooth structure `LieGroup I ∞ G` modelled on a
finite-dimensional real space `E`, while the book treats being a Lie group as a property of the
topological group (p. 23). This is an encoding: such a group is Hausdorff and a topological group,
so the standing assumptions hold, and it is a Lie group in the sense of Theorem 0.5.1
(`TopComb.isFiniteDimRealLieGroup_of_lieGroup`). Theorem 0.5.1 characterizes the compact Lie groups,
so there "Lie group" is a property of the topological group (see "Differences from the book"). In
Lemma 0.5.3 and Theorem 0.5.4 the book's `ℝⁿ` is the Lie algebra `LeftInvariantDerivation I G`, of
dimension `n = dim E`, and `exp` is TauCeti's `lieExp`; `Tᵏ` is `Fin k → Circle` and `ℝⁿ⁻ᵏ` is the
additive group `Fin (n - k) → ℝ`, written multiplicatively. Tori and maximal tori are TauCeti's
`IsTorus` (a compact connected commutative subgroup) and `IsMaximalTorus`.

**Section II.5.** In Lemma II.5.1, the normal space `V` is the linear subspace `T^⊥` of `ℝⁿ`, the
orthogonal complement of the tangent space `T` of `G(v₀)` at `v₀` (the range of the differential of
`g ↦ g(v₀)` at `e`); the book's remark that `V` passes through the origin is stated as `v₀ ∈ V`. A
completely regular `G`-space has `[CompletelyRegularSpace X] [T2Space X]`. The orbit `Q = G(y)` has
`type(Q) ≥ type(P)` for `P = G(x)` when `G_y` is conjugate to a subgroup of `G_x` (p. 42). For one
orbit type, all isotropy groups are conjugate to `H`; `N = N(H)`, `K = N(H)/H`, and the book's right
action of `K` on `G/H`, `gH · nH = gnH`, is the left action `k • q = q k⁻¹`. `(G/H) ×_K X^H` and
`Y^H ×_K X^H` are TauCeti's balanced products.

**Sections II.6–II.8.** In Section II.6 a path is a continuous map `C(unitInterval, Y)`, a cross
section of `π` is a continuous map `σ : X/G → X` with `π ∘ σ = id`, and "arcwise connected" is
`[PathConnectedSpace X]`. Fundamental groups are Mathlib's `FundamentalGroup`; `H₁(Y; R)` is the
homology in degree `1` of TauCeti's singular chain complex `TauCeti.singularChains R`, and the
statements in homology take `X` in the universe `Type` of that complex. An orbit structure on a
space `Y` is a function `Y → OrbitType G`, and `f : Y₁ → Y₂` preserves orbit structures
`t₁`, `t₂` when `t₂ ∘ f = t₁`. The pull-back `h*X` is the subspace of `B × X` of pairs `(b, x)`
with `h(b) = π(x)`. In Section II.7 the group acts trivially on `I`: an equivalence `W ≈ X × I`
is a homeomorphism `φ : W ≃ₜ X × unitInterval` with `φ(g w) = (g φ(w)₁, φ(w)₂)`, and an
equivariant homotopy is a map `F : X × I → Y` with `F(g x, t) = g F(x, t)`. In Lemma II.7.2 the
fixed point set `X^G` is `MulAction.fixedPoints G X`, `X − X^G` is the subspace of `X` of
non-fixed points, and the conclusion states that the extension exists, is unique, and is
continuous. In Section II.8 the open cone `C°B` is the quotient of `B × ℝ≥0` collapsing
`B × {0}` to the vertex, with the quotient topology, and the projection `pr : C°B − {b₀} → B` is
read off the representatives `OpenCone.mk b s` with `s ≠ 0`. In Theorem II.8.3 an invariant open
set `U ⊆ X` is a `SubMulAction G X` with open carrier, a completely paracompact space (p. 102) is a
Hausdorff space every open subspace of which is paracompact (`TopComb.HereditarilyParacompact`),
and "the identity in some neighborhood of `A`" is equality on an open `V` with `A ⊆ V ⊆ U`. In
Corollaries II.8.4 and II.8.5 a manifold carries charts in `ℝⁿ = EuclideanSpace ℝ (Fin n)`
(`ChartedSpace`), a linear action is a continuous representation `π`
(`ContRepresentation ℝ G ℝⁿ`), and an equivalence of `M` with euclidean space is a homeomorphism
`Ψ : M ≃ₜ ℝⁿ` with `Ψ(g x) = π(g) Ψ(x)`. The slice `V` of Corollary II.8.5 is a `SubMulAction` of
`H = G_{x₀}` with `TopComb.IsSlice G x₀ V`, and `G ×_H V` is `TopComb.TwistedProduct H V`.
Manifolds are Hausdorff and second countable; for a paracompact manifold with a conical orbit
space this holds, since `M` has finitely many components. In Corollary II.8.4 the coordinate
system about `x₀` is a chart `φ` whose domain is an invariant open neighborhood of `x₀`, with
`φ(g x) = π(g) φ(x)` there; `φ(x₀) = 0` is not required.

**Theorem II.8.3.** The orbit space `(X/A)/G`, the space `X/G` with `A/G` collapsed to `{A}*`, is
read through `X/G`: a conical structure on it with vertex `{A}*` and base `(B, tB)` is a quotient
map `c : X/G → C°B` sending exactly `A/G` to the vertex, injective off `A/G`, and carrying the
orbit type of each `x ∉ A` to the label of the ray through `c(G x)` (`TopComb.IsConicalCollapse`,
unfolded in `isConicalCollapse_iff`). Such maps are exactly the composites of the collapse
`X/G → (X/G)/(A/G)` with homeomorphisms `(X/G)/(A/G) ≅ C°B` taking `{A}*` to the vertex
(`TopComb.isConicalCollapse_iff_exists_homeomorph`).

**Section II.9.** Dimension is the Lebesgue covering dimension of the vendored PaperLib:
`dim X ≤ n` is `HasCoveringDimLE X n`, and `dim W ≤ n − 1` is `HasCoveringDimLT W n`. A type
`Σ = (H₁, …, H_k)` is a family `Hs : Fin k → Subgroup G`, and a `G`-space has type `Σ` when each
of its orbit types is `OrbitType.mk (Hs i)` for some `i`; following the convention of p. 105, in
Theorem II.9.7 the `Hᵢ` are closed and represent distinct types. An equivariant map `φ : A → Y` on
a closed invariant subspace is an `EquivariantMap G A Y` on a `SubMulAction G X` with closed
carrier, and it preserves orbit structure when the induced map `A/G → Y/G` does. "Equivalent over
`B`" is an equivariant homeomorphism commuting with the projections to `B`. A homotopy preserving
orbit structure is a `ContinuousMap.Homotopy f₀ f₁` all of whose stages induce the orbit structure
of `f₀`. In Definition II.9.6 the metrizable `G`-spaces `X` range over one universe, a parameter of
`TopComb.IsNUniversal`; in Theorem II.9.7(ii) it is the universe `max v w` of `W : Type v` and
`Y : Type w`.

**Simplicial `G`-complexes.** Complexes are TauCeti's `AbstractSimplicialComplex V` (nonempty
faces, every vertex a face: conditions (1), (2) on p. 115), possibly infinite; the realization
`|K|` carries the weak topology (p. 115). A simplicial `G`-complex is an action on `V` by
simplicial maps. An invariant subcomplex `L` is a `PreAbstractSimplicialComplex V`, with
`L ≤ K.toPreAbstractSimplicialComplex` for the book's `L ⊆ K` where it is used. The fixed
complex `K^G` is the full subcomplex on the fixed vertices (by (A), the simplices fixed
pointwise); `K/G` is the vendored `K.quotient G`, whose vertices are the orbits. A complex is
finite-dimensional when `K.dimension < ⊤`. Condition (B) is stated with one group element `f v`
for each vertex `v` of a face `s`: if the translates `f v • v` lie in a face, then one element
moves every vertex of `s` as `f` does. The book lists vertices `v₀, …, vₙ` with elements
`g₀, …, gₙ`; repeated vertices reduce to the form with one element per vertex by (A′), which (B)
implies (`TopComb.Smith.ConditionB.conditionA'`), and `TopComb.Smith.conditionB_iff_image` is
the form in which the translated face itself is a face.

**Chains and homology.** Chains are TauCeti's ordered simplicial chains for a linear order on the
vertices that is compatible with the orbits: the orbits are ordered, and the vertices within an
orbit. For a regular action every `g` and the orbit map are increasing on every face, so `G`
permutes the oriented simplices without signs, as for the orientations the book chooses on
pp. 118 and 126. The book-form statements use the canonical such order
(`TopComb.Smith.orbitLinearOrder`, `TopComb.Smith.orbitQuotientLinearOrder`). For `L = ∅` the
homology groups do not depend on the order: they are isomorphic to the singular homology of `|K|`
for every order (`TopComb.Smith.relHomologyBotIsoSingularHomology`), so the conditions of
Theorems III.5.1, III.5.2 and III.5.4 for `L = ∅` do not depend on it
(`TopComb.Smith.isModHomologySphere_iff_singular`, `TopComb.Smith.isAcyclic_iff_singular`).
Relative chains `C(K, L)` are the cells of `K` not in `L`. In Section III.3 the group has prime
order `p` and a fixed generator `g`, `τ = 1 − g`, `σ = 1 + g + ⋯ + g^{p−1}`, and the Smith groups
are the homology of `ρ C(K, L; 𝔽_p)`, not of `ρ C(K, L; ℤ) ⊗ 𝔽_p` (remark on p. 123). In (3.5)
the group `C(K^G ∪ L*, L*)` is identified with `C(K^G, L^G)` (excision), mapped to `C(K*, L*)`
by the inclusion followed by the orbit map.

**Ranks, spheres and acyclicity.** Ranks are `Module.rank` converted to `ℕ∞`
(`TopComb.rankENat`), so that Theorem III.4.1 holds as printed when ranks are infinite; sums over
degrees are `tsum`s in `ℕ∞`. The Euler characteristic is `∑ (−1)^i rk H_i` for finite total rank,
and Theorem III.4.3 also states that the Euler characteristics of `(K^G, L^G)` and `(K*, L*)` are
defined. A mod `p` homology `n`-sphere is given by the ranks of `H_i(K; 𝔽_p)`, and a mod `p`
homology `n`-disk `(K, L)` by `H_i(K, L; 𝔽_p) = 0` for `i ≠ n` and `H_n(K, L; 𝔽_p) ≅ 𝔽_p`; the
sphere of dimension `−1` is the empty complex, so Theorem III.5.1 states the case `r = −1` as the
disjunct "`K^G` is empty". "Acyclic" includes `H̃_{−1}`: the augmentation `C_0(K; R) → R` is onto
with kernel the boundaries, so an acyclic complex is nonempty. `H_i = 0` is stated as
`Subsingleton`.

**Topological forms.** Singular homology is Mathlib's `singularHomologyFunctor`; the fixed set
`|K|^G` and the orbit space `|K|/G` of the realized action are a subspace and a quotient space of
`|K|`. These forms are stated for simplicial actions, which the book allows by passing to the
second barycentric subdivision (p. 117).

## Differences from the book

**Section III.2: the transfer.** The book defines the transfer and states (2.2) and (2.6) for any
coefficient group (p. 119). The formalization (`equation_III_2_2`, `equation_III_2_3`,
`equation_III_2_5`, `equation_III_2_6`, `transfer_naturality`, `TopComb.Smith.transfer`) takes
coefficients in an arbitrary commutative ring `R`, which covers `ℤ`, `𝔽_p` and fields, the
coefficients the book uses later. This version is confirmed by the maintainer.

**Section III.1, p. 117: `|K^G| = |K|^G` and `|K|/G ≅ |K/G|`.** "`|K^G| = |K|^G`" is read as: the
realization of the inclusion `K^G → K` is injective, with image the fixed set of the action on
`|K|` (`range_realization_fixedComplex`, under (A), as the book allows: "or, in fact, by (A)").
"`|K|/G ≅ |K/G|`" is read as: the realization of the orbit map `K → K/G` induces a homeomorphism
from the orbit space `|K|/G` onto `|K/G|` (`exists_homeomorph_orbitSpace_realization`). This
reading is confirmed by the maintainer.

**Lemma 0.4.1.** The lemma is stated for every continuous `h : G → ℝ` (`lemma_0_4_1`), a
stronger form: the book assumes `h(x) = h(x⁻¹)` throughout Section 0.4 (p. 16), and the lemma
holds without it.

**Theorem 0.5.1: Lie groups.** The book calls a topological group Lie when it has analytic
coordinates near `e` (p. 22). In Theorem 0.5.1 "Lie group" is the vendored PaperLib property
`TopologicalGroup.IsFiniteDimRealLieGroup G`: `G` is Hausdorff and carries a smooth (`C^∞`) Lie
group structure compatible with its topology, with charts in some `ℝᵈ` (`theorem_0_5_1`). This
reading is confirmed by the maintainer.

**Lemma 0.5.3: the universal covering group.** "`exp` identifies `ℝⁿ` with the universal covering
group of `G`" is read as: `exp` is a surjective homomorphism, a covering map and a local
diffeomorphism, and `ℝⁿ` is simply connected (`lemma_0_5_3`). This reading is confirmed by the
maintainer.

**Theorem II.5.8.** The formalization states the first part: `X/G` is covered by open sets `A`
with `G`-equivariant homeomorphisms `(G/H) × A ≅ π⁻¹(A)` over `A`, and any two of them differ over
`A ∩ B` by right translation by a continuous map `A ∩ B → N(H)/H` (`theorem_II_5_8`). The converse
is listed under "Not formalized". This reading is confirmed by the maintainer.

**Theorem II.5.13.** The cross sections of `Y^H ×_K X^H → X/G` are read as the continuous maps
`f̄ : X^H / K → Y^H ×_K X^H` that are sections of `[y, x] ↦ K(x)`, with `X^H / K ≅ X/G` by
Corollary II.5.10; the correspondence is a bijection with the equivariant maps `X → Y`,
characterized by `f̄(K(x)) = [f(x), x]` for `x ∈ X^H` (`theorem_II_5_13`). The bundle structure is
not part of the statement. This reading is confirmed by the maintainer.

**Orbit structures.** The book asks an orbit structure on a space to be continuous for the
topology on the set of orbit types of Exercise I.4. In the formalization an orbit structure is any
function to `OrbitType G`, with no continuity hypothesis; the statements of Sections II.7
and II.8 that take an orbit structure on a space (`theorem_II_7_1`, `theorem_II_7_4`,
`isConical_iff`, `theorem_II_8_2_orbitType`, `theorem_II_8_3`, `corollary_II_8_4`,
`corollary_II_8_5`) hold in this more general form, and the topology of Exercise I.4 is not used.
This version is confirmed by the maintainer.

**Corollary II.6.3.** The surjection `π₁(X) → π₁(X/G)` is stated at every base point
(`corollary_II_6_3`), a stronger form.

**Corollary II.6.4.** "Locally simply connected" is read in the pointed form used in the proof:
every neighborhood `V` of `y` contains a neighborhood `U` of `y` such that every loop at `y` in `U`
is null-homotopic in `V` (`TopComb.IsLocallySimplyConnected`). This reading is confirmed by the
maintainer.

**Theorem II.7.1.** No Hausdorff hypothesis is put on `Y` (`theorem_II_7_1`), a stronger form.

**Theorem II.7.4.** The printed conclusion reads `f₀*X` and `f₁*X`; the formalization uses the
intended pull-backs `f₀*Y` and `f₁*Y` of the `G`-space `Y` of the statement. The space `B` is
Hausdorff, as paracompact spaces are in the book, so that the pull-backs are `G`-spaces. This
reading is confirmed by the maintainer.

**Section II.8.** Definition II.8.1 and Theorem II.8.2 are stated for labels in an arbitrary type
`α` (`TopComb.IsConical`), as the remark at the end of the section allows any structure constant
along the rays; `theorem_II_8_2_orbitType` is the case `α = OrbitType G`. The vertex condition
`h(b₀) = y₀` is `h (OpenCone.mk b 0) = y₀` for every `b`; this assumes the base `B` nonempty, as the
book implicitly does (the cone over the empty space has no vertex). Paracompact bases are Hausdorff,
as in Dugundji's *Topology*, which the book cites (p. 102), here and in Theorem II.8.3 (completely
paracompact: Hausdorff and hereditarily paracompact). This reading is confirmed by the maintainer.

**Theorem II.9.7(ii).** The `G`-space `Y` is metrizable: the proof applies universality to the
pull-back of `Y` over `W × I`, which must be metrizable. The space `Y` of Theorem II.9.5, a Palais
join in a euclidean space, is metrizable. This reading is confirmed by the maintainer.

## Beyond the numbered results

| Result | Lean | File |
| --- | --- | --- |
| Exercise 8 of Chapter I, Theorem I.2.3 for completely regular `X` (p. 69; used for Theorem II.5.4) | `exercise_I_8` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 5 of Chapter I, orbit structures of pull-backs and of equivariant maps (p. 68; used in Section II.7) | `exercise_I_5_part1`, `exercise_I_5_part2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 10 of Chapter I, orbit structure preserving open maps (p. 69) | `exercise_I_10` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 11 of Chapter I, equivariant maps over the identity of `X/G` (p. 69) | `exercise_I_11` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Lemma II.6.1 for completely regular `X` with `X/G` homeomorphic to an interval of `ℝ` (p. 90) | `lemma_II_6_1_interval` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Theorem II.6.2 with a prescribed starting point (p. 91) | `theorem_II_6_2_start` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| Corollary II.6.5 with integer coefficients: a positive multiple of every class of `H₁(X/G; ℤ)` lifts (p. 92) | `corollary_II_6_5_integral` | [`ChapterIISection6.lean`](CompactTransformationGroups/ChapterIISection6.lean) |
| (A) is equivalent to (A′) for simplicial actions (p. 116) | `conditionA_iff_conditionA'` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| (B) implies (A′) (p. 116) | `conditionA'_of_conditionB` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| A simplicial action is regular on the second barycentric subdivision (p. 117) | `isRegularAction_second_barycentricSubdivision` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| The simplices over a simplex of `K/G` form one orbit (p. 117) | `exists_smul_eq_of_image_eq` | [`Section1.lean`](CompactTransformationGroups/ChapterIII/Section1.lean) |
| Lemma III.2.1 over base rings in which the order of `G` is not a zero divisor (p. 119) | `ker_norm_eq_ker_orbitMap_of_mem_nonZeroDivisors` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Naturality of the transfer (p. 121) | `transfer_naturality` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Theorem III.4.3 for finite complexes, by counting simplices (p. 127) | `eulerChar_formula_of_finite` | [`Section4.lean`](CompactTransformationGroups/ChapterIII/Section4.lean) |
| Theorem III.4.3 in singular homology, for `L = ∅` (p. 127) | `theorem_III_4_3_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| Theorem III.5.1 in singular homology (p. 129) | `theorem_III_5_1_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| Theorem III.5.2 in singular homology, for `L = ∅` (pp. 130–131) | `theorem_III_5_2_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| Theorem III.5.4 in singular homology (p. 131) | `theorem_III_5_4_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| A finite `p`-group acting simplicially on a finite-dimensional complex with mod `p` acyclic realization has a fixed point (p. 131) | `exists_fixedPoint_of_isPGroup` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |

The topological forms of Theorems III.4.3 and III.5.2 concern `L = ∅`: singular homology of pairs
is not available in the library. In them the vertex type `V` is in `Type`, the universe of
Mathlib's singular homology; the simplicial statements allow any universe.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses the
library modules listed in `lib/README.md` under "Compact transformation groups" (including
`CompactLie/`) and "Simplicial `G`-complexes and Smith theory", which build on TauCeti's balanced
products, Haar measures, compact representations and their Peter–Weyl density, Lie exponential,
closed subgroups of Lie groups, maximal tori, ordered simplicial chains, realizations,
subdivisions and the comparison of simplicial with singular homology, and on the vendored
PaperLib's equivariant maps, simplicial quotients and compact Lie groups as algebraic subgroups of
orthogonal groups.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
and the audit file of each module (`AuditChapter0.lean`, `AuditChapter0Section4.lean`,
`AuditChapter0Section5.lean`, `AuditChapter0Section6.lean`, `AuditChapterI.lean`,
`AuditChapterII.lean`, `AuditChapterIISection5.lean`, `AuditChapterIISection6.lean`,
`AuditChapterIISection7.lean`, `AuditChapterIISection8.lean`, `AuditChapterIIISection1.lean` …
`AuditChapterIIISection5.lean`, `AuditChapterIIITopologicalForms.lean`: the statement of every
result and a `#print axioms` guard for each), and replays the modules of this package through
Lean's kernel with `leanchecker`. [`verification.log`](verification.log) is the output of a run.

## Layout

```
CompactTransformationGroups/Chapter0.lean                    Chapter 0, Sections 1 and 3
CompactTransformationGroups/Chapter0Section4.lean            Section 0.4: approximation
CompactTransformationGroups/Chapter0Section5.lean            Section 0.5: compact Lie groups
CompactTransformationGroups/Chapter0Section6.lean            Chapter 0, Section 6: maximal tori
CompactTransformationGroups/ChapterI.lean                    Chapter I, Sections 1–4, Exercises
CompactTransformationGroups/ChapterII.lean                   Chapter II, Sections 2–4
CompactTransformationGroups/ChapterIISection5.lean           Section II.5: the existence of tubes
CompactTransformationGroups/ChapterIISection6.lean           Section II.6: path lifting
CompactTransformationGroups/ChapterIISection7.lean           Section II.7: covering homotopy
CompactTransformationGroups/ChapterIISection8.lean           Section II.8: conical orbit structures
CompactTransformationGroups/ChapterIISection9.lean           Section II.9: universal `G`-spaces
CompactTransformationGroups/ChapterIII/Section1.lean         Section III.1: simplicial actions
CompactTransformationGroups/ChapterIII/Section2.lean         Section III.2: the transfer
CompactTransformationGroups/ChapterIII/Section3.lean         Section III.3: the Smith sequences
CompactTransformationGroups/ChapterIII/Section4.lean         Section III.4: Floyd's theorems
CompactTransformationGroups/ChapterIII/Section5.lean         Section III.5: Smith's theorems
CompactTransformationGroups/ChapterIII/TopologicalForms.lean the forms in singular homology
CompactTransformationGroups/Basic.lean                       the namespace
CompactTransformationGroups.lean                             imports every module
Audit*.lean                                                  statements and axiom checks
scripts/verify.sh                                            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The package contains no text of the
book: statements are paraphrased and cited by number and page. The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the book is described
above.
