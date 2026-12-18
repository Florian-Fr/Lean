# Introduction to Compact Transformation Groups

> G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
> Academic Press, New York and London, 1972; Library of Congress Catalog Card Number 75-180794.

Results of Chapters 0–IV of the book, stated in the book's form and named by its numbering with
Roman chapter numerals (`theorem_III_5_1` is Theorem III.5.1); the proofs are in the shared library.
The formalization covers topological groups, the Haar integral, approximation by representations,
the matrix exponential and the classical groups, compact Lie groups as closed subgroups of
orthogonal groups, connected abelian Lie groups, maximal tori and the Euler characteristics of `G/T`
and `G/N(T)` (Chapter 0, Sections 1–6), group actions, orbit spaces and homogeneous spaces (Chapter
I, Sections 1–4), covering actions (Chapter I, Section 9), fiber bundles with structure group and
associated bundles, twisted products, tubes and slices, the existence of tubes for compact Lie
groups and `G`-spaces with one orbit type (Chapter II, Sections 1–5), path lifting in orbit spaces,
the covering homotopy theorem of Palais and conical orbit structures (Chapter II, Sections 6–8),
extension theorems for maps into polyhedra and associated bundles, universal `G`-spaces and their
classifying orbit spaces (Chapter II, Section 9), Mostow's theorem on equivariant embeddings in
orthogonal representations (Chapter II, Section 10), and the homological theory of finite group
actions on simplicial complexes (Chapter III, Sections 1–5): regular `G`-complexes, the transfer,
the Smith sequences, Floyd's theorems, Smith's theorems on homology spheres and disks, and acyclic
orbit spaces, with their topological forms in singular homology and the fixed-point theorem for
`p`-groups, `G`-coverings, their nerves and the Čech cohomology of fixed point sets and orbit spaces
(Chapter III, Section 6), Smith theory in Čech cohomology for finitistic spaces: the transfer, the
Smith sequences, Floyd's theorems, Smith's theorems for `p`-groups, acyclic orbit spaces and the
vanishing of the cohomology of orbit spaces (Chapter III, Section 7), free actions on Čech
cohomology spheres (Chapter III, Section 8), fixed sets of toral actions, the Smith–Gysin sequence
of circle actions and powers of classes on finitistic spaces (Chapter III, Section 10),
and locally smooth actions with the principal orbit theorem, the finiteness of orbit types of toral
actions on mod `p` acyclic manifolds, the dimensions of the orbit-type strata and the manifold part
of the orbit space, and actions with orbits of codimension one or two (Chapter IV, Sections 1, 3, 4
and 8). Of the 165 numbered results of Chapters 0–III, 141 are formalized, and 21 of the 56 of
Chapter IV; the rest is listed under "Not formalized". Some statements are formalized in a precise
reading or a more general form, as explained under "Differences from the book". Page numbers are
those of the 1972 edition.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CompactTransformationGroups`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

### Chapter 0

Chapter 0: 39 of 41 numbered results; the facts (a)–(c) of Section 0.4 are under "Beyond the
numbered results".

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
| Lemma 0.2.1, `e^(A+B) = e^A e^B` | `lemma_0_2_1` | [`Chapter0Section2.lean`](CompactTransformationGroups/Chapter0Section2.lean) |
| Proposition 0.2.2, fixed vectors of `e^(tA)` | `proposition_0_2_2` | [`Chapter0Section2.lean`](CompactTransformationGroups/Chapter0Section2.lean) |
| Theorem 0.2.3, exponentials of real, skew symmetric, skew Hermitian and trace-zero matrices | `theorem_0_2_3` | [`Chapter0Section2.lean`](CompactTransformationGroups/Chapter0Section2.lean) |
| Corollary 0.2.4, `exp` charts of the classical groups | `corollary_0_2_4_generalLinear_complex`, `corollary_0_2_4_generalLinear_real`, `corollary_0_2_4_specialLinear_complex`, `corollary_0_2_4_specialLinear_real`, `corollary_0_2_4_unitary`, `corollary_0_2_4_specialUnitary`, `corollary_0_2_4_orthogonal_complex`, `corollary_0_2_4_specialOrthogonal_complex`, `corollary_0_2_4_orthogonal_real`, `corollary_0_2_4_specialOrthogonal_real` | [`Chapter0Section2.lean`](CompactTransformationGroups/Chapter0Section2.lean) |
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
| Proposition 0.6.3, `χ(G/N(T)) = 1` and `χ(G/T) = ord(N(T)/T)` | `proposition_0_6_3`, `proposition_0_6_3_normalizer`, `proposition_0_6_3_torus` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Theorem 0.6.4, conjugation into a maximal torus | `theorem_0_6_4` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.5, maximal tori are conjugate | `corollary_0_6_5` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.6 | `corollary_0_6_6` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.7 | `corollary_0_6_7` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.8, the centralizer of a torus | `corollary_0_6_8` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |

**Not formalized:**

* Theorems 0.6.9 and 0.6.10 (compact connected Lie groups as finite central quotients, compactness
  of the universal covering group in the semisimple case): they need the correspondence between Lie
  subalgebras and connected subgroups, and the book's sketch of 0.6.10 the de Rham theorem, which
  are not formalized.

### Chapter I

Chapter I: 17 of 21 numbered results; Exercise 8 of Chapter I is under "Beyond the numbered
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
| Theorem I.9.1, covering actions of a covering group | `theorem_I_9_1`, `theorem_I_9_1_unique`, `theorem_I_9_1_kernel`, `theorem_I_9_1_finite`, `theorem_I_9_1_stationary` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Theorem I.9.2, lifting an action with a stationary point | `theorem_I_9_2`, `theorem_I_9_2_unique` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Theorem I.9.3, lifting an action to a regular covering | `theorem_I_9_3`, `theorem_I_9_3_exact` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Corollary I.9.4, the orientable double covering | `corollary_I_9_4_cover` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Corollary I.9.4, the covering action by orientation preserving homeomorphisms | `corollary_I_9_4`, `corollary_I_9_4_unique` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |

**Not formalized:**

* Theorems I.8.1–I.8.4 (the examples of actions with prescribed fixed sets on disks and Euclidean
  spaces): they need inverse limits, Čech acyclicity and regular neighborhoods in Euclidean space,
  which the library does not have.

### Chapter II

Chapter II: 53 of 53 numbered results, the remark on free actions after Corollary II.1.2, the
remark after Corollary II.10.2, and Definitions II.4.1 (`TopComb.IsSlice`, see
"Definitions"), II.8.1 and II.9.6.

| Book | Lean | File |
| --- | --- | --- |
| Theorem II.1.1, the induced action on a bundle | `theorem_II_1_1` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Corollary II.1.2, the action on a principal bundle | `corollary_II_1_2` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Remark after Corollary II.1.2, free actions of compact Lie groups (Gleason) | `remark_II_1_2` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Proposition II.2.1 | `proposition_II_2_1` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.2.2, `X ×_G G ≅ X` | `proposition_II_2_2` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Proposition II.2.3, associativity | `proposition_II_2_3` | [`ChapterII.lean`](CompactTransformationGroups/ChapterII.lean) |
| Theorem II.2.4, associated bundles | `theorem_II_2_4` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Lemma II.2.5, the pull-back square | `lemma_II_2_5` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Theorem II.2.6, equivariant maps and cross sections | `theorem_II_2_6` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Theorem II.2.7, maps over `B` of associated bundles | `theorem_II_2_7` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Corollary II.2.8, equivariant maps over `B` | `corollary_II_2_8` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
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
| Theorem II.5.8, first part as a fiber bundle, and the converse | `theorem_II_5_8_structureBundle`, `theorem_II_5_8_converse` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Theorem II.5.9, `G ×_N X^H ≅ X` | `theorem_II_5_9` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.9, second sentence: the bundle over `G/N` with fiber `X^H` | `theorem_II_5_9_associatedBundle` | [`ChapterIIBundles.lean`](CompactTransformationGroups/ChapterIIBundles.lean) |
| Corollary II.5.10, `X^H / N ≅ X / G` | `corollary_II_5_10` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.11, `(G/H) ×_K X^H ≅ X` | `corollary_II_5_11` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Corollary II.5.12, restriction to `X^H` | `corollary_II_5_12` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.13, equivariant maps and cross sections | `theorem_II_5_13` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.13, naturality in `Y` | `theorem_II_5_13_natural_Y` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
| Theorem II.5.13, naturality in `X` | `theorem_II_5_13_natural_X` | [`ChapterIISection5.lean`](CompactTransformationGroups/ChapterIISection5.lean) |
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
| Lemma II.9.1, extension into compact `(n − 1)`-connected polyhedra | `lemma_II_9_1` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Lemma II.9.2, extension of cross sections | `lemma_II_9_2` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| `G`-spaces of type `Σ` (p. 105) | `hasOrbitTypesIn_iff` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Theorem II.9.3, extension into `(G/H) ×_K E` | `theorem_II_9_3` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Lemma II.9.4, extension into the cone `CY` | `lemma_II_9_4` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Theorem II.9.5, the Palais join is `n`-universal | `theorem_II_9_5` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Definition II.9.6, `n`-universal `G`-spaces | `isNUniversal_iff` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Theorem II.9.7, classifying orbit spaces | `theorem_II_9_7_part1`, `theorem_II_9_7_part2` | [`ChapterIISection9.lean`](CompactTransformationGroups/ChapterIISection9.lean) |
| Theorem II.10.1 (Mostow), equivariant embeddings in orthogonal representations | `theorem_II_10_1` | [`ChapterIISection10.lean`](CompactTransformationGroups/ChapterIISection10.lean) |
| Corollary II.10.2, closed embeddings of locally compact `G`-spaces | `corollary_II_10_2` | [`ChapterIISection10.lean`](CompactTransformationGroups/ChapterIISection10.lean) |
| Remark after Corollary II.10.2, the representation depends only on `dim X/G` and the orbit types | `remark_II_10_2` | [`ChapterIISection10.lean`](CompactTransformationGroups/ChapterIISection10.lean) |

**Not formalized:**

* The conjecture on p. 98 (equivariant mapping cylinders) is open in the book.

### Chapter III

Chapter III: 32 of 50 numbered results, Definitions III.1.2 and III.3.2, the displays (2.2), (2.3),
(2.5), (2.6), (3.4)–(3.10) and (5.3), the displays (7.1), (7.5), (7.6) and (7.8) in Čech cohomology,
the displays (10.5) and (10.6), the remark on p. 143 on (3.8), Theorem III.2.4 in cohomology and the
composition of transfers (p. 121), the remark on p. 126 on contiguous maps, Theorems III.4.1,
III.4.3, III.5.1 and III.5.2 in cohomology, the statement after Lemma III.6.4, the remark after
Proposition III.6.5, the remark on p. 141 for Theorem III.6.7, the remark on p. 148 for even `n` in
Čech cohomology, the remark on p. 162 on `μ^*`, and the two statements on realizations of p. 117
(see "Differences from the book").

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
| p. 121, `μ_H μ_{G/H} = μ_G` | `transfer_tower` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| p. 121, Theorem III.2.4 in cohomology | `theorem_III_2_4_cohomology` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Theorem III.3.1 | `theorem_III_3_1` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Definition III.3.2, Smith special homology | `smithHomology_eq` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Theorem III.3.3, the Smith sequence | `theorem_III_3_3` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.4) of Section III.3 | `equation_III_3_4` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.5) of Section III.3 | `equation_III_3_5` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.6) of Section III.3 | `equation_III_3_6` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.7) of Section III.3 | `equation_III_3_7` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.8) of Section III.3 | `equation_III_3_8` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.9) of Section III.3, the Smith sequence in cohomology | `equation_III_3_9` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| Display (3.10) of Section III.3 | `equation_III_3_10` | [`Section3.lean`](CompactTransformationGroups/ChapterIII/Section3.lean) |
| p. 126, contiguous equivariant maps are equivariantly chain homotopic | `remark_III_3_contiguity` | [`Contiguity.lean`](CompactTransformationGroups/ChapterIII/Contiguity.lean) |
| p. 126, the same in homology, for pairs and the groups `H^ρ` | `remark_III_3_contiguity_homology` | [`Contiguity.lean`](CompactTransformationGroups/ChapterIII/Contiguity.lean) |
| p. 126, the same in cohomology | `remark_III_3_contiguity_cohomology` | [`Contiguity.lean`](CompactTransformationGroups/ChapterIII/Contiguity.lean) |
| Theorem III.4.1, Floyd's rank inequality | `theorem_III_4_1` | [`Section4.lean`](CompactTransformationGroups/ChapterIII/Section4.lean) |
| Theorem III.4.3, Floyd's Euler characteristic formula | `theorem_III_4_3` | [`Section4.lean`](CompactTransformationGroups/ChapterIII/Section4.lean) |
| Theorem III.4.1 in cohomology (p. 129) | `theorem_III_4_1_cohomology` | [`CohomologyForms.lean`](CompactTransformationGroups/ChapterIII/CohomologyForms.lean) |
| Theorem III.4.3 in cohomology (p. 129) | `theorem_III_4_3_cohomology` | [`CohomologyForms.lean`](CompactTransformationGroups/ChapterIII/CohomologyForms.lean) |
| Theorem III.5.1, Smith's theorem on homology spheres | `theorem_III_5_1` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.2, homology disks | `theorem_III_5_2` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.1 in cohomology (p. 132) | `theorem_III_5_1_cohomology` | [`CohomologyForms.lean`](CompactTransformationGroups/ChapterIII/CohomologyForms.lean) |
| Theorem III.5.2 in cohomology (p. 132) | `theorem_III_5_2_cohomology` | [`CohomologyForms.lean`](CompactTransformationGroups/ChapterIII/CohomologyForms.lean) |
| Display (5.3) of Section III.5, the isomorphism `H_n(K, L) ≅ H_r(K^G, L^G)` | `equation_III_5_3` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.4, acyclic orbit spaces | `theorem_III_5_4` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.5.5, vanishing homology of orbit spaces | `theorem_III_5_5` | [`Section5.lean`](CompactTransformationGroups/ChapterIII/Section5.lean) |
| Theorem III.6.1, regular `G`-coverings are cofinal | `theorem_III_6_1` | [`Section6.lean`](CompactTransformationGroups/ChapterIII/Section6.lean) |
| Proposition III.6.2, `K(𝒰)/G ≅ K(𝒰_G)` | `proposition_III_6_2` | [`Section6.lean`](CompactTransformationGroups/ChapterIII/Section6.lean) |
| Lemma III.6.3, star refinements | `lemma_III_6_3_star`, `lemma_III_6_3_equivariant` | [`Section6.lean`](CompactTransformationGroups/ChapterIII/Section6.lean) |
| Lemma III.6.4, limits of systems with approximate inverses | `lemma_III_6_4_inverse`, `lemma_III_6_4_direct` | [`Section6.lean`](CompactTransformationGroups/ChapterIII/Section6.lean) |
| p. 139, after Lemma III.6.4: `K(𝒰\|A)` and `K̄(𝒰\|A)` give the same limits for pairs `(A, B)` | `remark_III_6_4` | [`SubcomplexPairs.lean`](CompactTransformationGroups/ChapterIII/SubcomplexPairs.lean) |
| Proposition III.6.5, `G`-coverings adapted to fixed points | `proposition_III_6_5` | [`Section6.lean`](CompactTransformationGroups/ChapterIII/Section6.lean) |
| Remark after Proposition III.6.5, `K̄(𝒱\|A)^G = K̄(𝒱\|A^G)` | `remark_III_6_5` | [`Section6.lean`](CompactTransformationGroups/ChapterIII/Section6.lean) |
| Theorem III.6.6, `Ȟ*(X^G, A^G)` as the limit of `H*(K(𝒰)^G, K(𝒰\|A)^G)` | `theorem_III_6_6` | [`FixedPointSet.lean`](CompactTransformationGroups/ChapterIII/FixedPointSet.lean) |
| Theorem III.6.7, `Ȟ*(X*, A* ∪ X^G)` as the limit of `H*(K(𝒰)/G, (K(𝒰\|A) ∪ K(𝒰)^G)/G)` | `theorem_III_6_7`, `theorem_III_6_7_natural` | [`OrbitSpace.lean`](CompactTransformationGroups/ChapterIII/OrbitSpace.lean) |
| p. 141, Theorem III.6.7 over a cofinal system of `G`-coverings | `remark_III_6_7_cofinal` | [`OrbitSpace.lean`](CompactTransformationGroups/ChapterIII/OrbitSpace.lean) |
| (7.1) in Čech cohomology, `μ^* π^* = \|G\|` and `π^* μ^* = ∑ g^*` (pp. 141–142) | `equation_III_7_1` | [`CechTransfer.lean`](CompactTransformationGroups/ChapterIII/CechTransfer.lean) |
| Theorem III.7.2, the statement in Čech cohomology | `theorem_III_7_2` | [`CechTransfer.lean`](CompactTransformationGroups/ChapterIII/CechTransfer.lean) |
| Display (7.5), the Smith sequence in Čech cohomology | `equation_III_7_5` | [`CechSmithSequences.lean`](CompactTransformationGroups/ChapterIII/CechSmithSequences.lean) |
| Remark on p. 143, (3.8) in Čech cohomology | `remark_III_7_3_8` | [`CechSmithSequences.lean`](CompactTransformationGroups/ChapterIII/CechSmithSequences.lean) |
| Display (7.6), `Ȟ_σ(X, A) ≅ Ȟ(X*, A* ∪ X^G)` | `equation_III_7_6` | [`CechSmithSequences.lean`](CompactTransformationGroups/ChapterIII/CechSmithSequences.lean) |
| Display (7.8), the Smith sequence and the sequence of `(X*, A* ∪ X^G, A*)` | `equation_III_7_8` | [`CechSmithSequences.lean`](CompactTransformationGroups/ChapterIII/CechSmithSequences.lean) |
| Theorem III.7.9, Floyd's inequality in Čech cohomology | `theorem_III_7_9` | [`CechFloyd.lean`](CompactTransformationGroups/ChapterIII/CechFloyd.lean) |
| Theorem III.7.10, Euler characteristics in Čech cohomology | `theorem_III_7_10` | [`CechFloyd.lean`](CompactTransformationGroups/ChapterIII/CechFloyd.lean) |
| Theorem III.7.11, spheres and disks for `p`-groups in Čech cohomology | `theorem_III_7_11` | [`CechSpheres.lean`](CompactTransformationGroups/ChapterIII/CechSpheres.lean) |
| Theorem III.7.12, acyclic orbit spaces in Čech cohomology | `theorem_III_7_12` | [`CechAcyclic.lean`](CompactTransformationGroups/ChapterIII/CechAcyclic.lean) |
| Theorem III.7.13, vanishing of the Čech cohomology of orbit spaces | `theorem_III_7_13` | [`CechQuotientVanishing.lean`](CompactTransformationGroups/ChapterIII/CechQuotientVanishing.lean) |
| Corollary III.7.14, maps of orbit spaces inducing isomorphisms in low degrees | `corollary_III_7_14` | [`CechOrbitMaps.lean`](CompactTransformationGroups/ChapterIII/CechOrbitMaps.lean) |
| Theorem III.8.1, `ℤ_p ⊕ ℤ_p` does not act freely on a finitistic mod `p` cohomology sphere | `theorem_III_8_1` | [`CechFreeActions.lean`](CompactTransformationGroups/ChapterIII/CechFreeActions.lean) |
| Theorem III.8.2, groups acting freely on a finitistic integral cohomology sphere | `theorem_III_8_2` | [`CechFreeActions.lean`](CompactTransformationGroups/ChapterIII/CechFreeActions.lean) |
| The remark on p. 148 for finite groups and even `n`, in Čech cohomology | `remark_III_8_even_cech` | [`CechFreeActions.lean`](CompactTransformationGroups/ChapterIII/CechFreeActions.lean) |
| Lemma III.10.1, the elements of `p`-power order are dense in `Tᵏ` | `lemma_III_10_1` | [`ToralActions.lean`](CompactTransformationGroups/ChapterIII/ToralActions.lean) |
| Theorem III.10.2, toral actions on integral cohomology spheres | `theorem_III_10_2` | [`ToralActions.lean`](CompactTransformationGroups/ChapterIII/ToralActions.lean) |
| Theorem III.10.3, toral actions on integral cohomology disks | `theorem_III_10_3` | [`ToralActions.lean`](CompactTransformationGroups/ChapterIII/ToralActions.lean) |
| Lemma III.10.4, semifree circle actions: `Ȟⁱ⁺²(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^T)` | `lemma_III_10_4` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| Lemma III.10.4, finitely many orbit types, rational coefficients | `lemma_III_10_4_rational` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| (10.5), the Smith–Gysin sequence of a semifree circle action | `equation_III_10_5` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| (10.5), finitely many orbit types, rational coefficients | `equation_III_10_5_rational` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| (10.6), the Smith–Gysin sequence of a pair | `equation_III_10_6` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| The remark on p. 162: `μ^*` is the cup product with the Euler class | `remark_III_10_5` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| Lemma III.10.8, `αᵏβ = 0` for large `k` on finitistic spaces | `lemma_III_10_8` | [`CupPowers.lean`](CompactTransformationGroups/ChapterIII/CupPowers.lean) |

**Not formalized:**

* Theorems III.6.6 and III.6.7 in Čech homology (inverse limits), and the identification of the
  limit of `H(K(𝒰|A), K(𝒰|B))` with the Čech groups of the subspace pair `(A, B)` (p. 139): the
  library has no Čech homology, and the Čech groups of subspaces are taken as limits over the
  coverings of `X`. This restriction is confirmed by the maintainer.
* The statements of Section III.7 in Čech homology: (7.1) and Theorem III.7.2 in homology, (7.4),
  (7.7), and the homology forms of Theorems III.7.9–III.7.11 for compact `X`; the library has no
  Čech homology. This restriction is confirmed by the maintainer.
* In Section III.7: the diagrams induced by (3.6) and (3.7) (p. 144), the remark after Theorem
  III.7.11 on explicit isomorphisms, the Example after Theorem III.7.12, and the remarks of
  pp. 147–148.
* Corollary III.7.15: it uses a Künneth or Vietoris–Begle theorem in Čech cohomology for
  `Ȟ(Y) → Ȟ(X × Y)`.
* Section III.9 (Newman's theorem).
* III.10.7 and III.10.9–III.10.14 (vanishing theorems, the rational Floyd theorems, Borel's
  formula and finite generation), and the sequence (10.6) with rational coefficients.
* Lemma III.10.4 and the sequences (10.5) and (10.6) when the orbit space `X*` is not finitistic.
* Theorems III.8.3–III.8.5 (Milnor's theorem on involutions, the degree of maps commuting with a
  free involution, compact Lie groups acting freely on spheres): they apply Smith theory to
  noncompact manifolds or need the classification of compact Lie groups of rank one.
* The remark after (5.3) that the isomorphism does not depend on the choice of `ρ` (p. 130).

### Chapter IV

Chapter IV: 21 of 56 numbered results, the remarks of pp. 170–172 on locally smooth actions, the mod
`p` form of Corollary IV.1.5, the display (3.10) of Section IV.3, the discussion of pp. 204–205 on
orbits of codimension one, the remark after Theorem IV.8.1, and the sentence after Proposition
IV.8.3 on the corners of `∂M*`.

| Book | Lean | File |
| --- | --- | --- |
| Remark on pp. 170–171, linear tubes | `remark_IV_1_linearTube` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Remark on p. 171, orthogonal actions are locally smooth | `remark_IV_1_orthogonal` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Remark on p. 171, locally smooth spaces are locally Euclidean | `remark_IV_1_locallyEuclidean` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Remark on p. 171, stationary points | `remark_IV_1_fixedPoints` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Proposition IV.1.1 | `proposition_IV_1_1` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Remark after Proposition IV.1.1, smooth actions are locally smooth | `remark_IV_1_1` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Proposition IV.1.2 | `proposition_IV_1_2` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Theorem IV.1.3, finitely many orbit types of toral actions on mod `p` acyclic manifolds | `theorem_IV_1_3` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| Lemma IV.1.4, fixed sets of subgroups converging to `G` | `lemma_IV_1_4` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| p. 174, in the proof of Lemma IV.1.4: `F(G_i, M) = F(G, M)` for large `i` | `remark_IV_1_4_fixedPoints` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| p. 173, convergence of subgroups in the Hausdorff metric | `remark_IV_1_4_hausdorff` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| Corollary IV.1.5, mod `p` form: `M^T` is mod `p` acyclic | `corollary_IV_1_5_mod` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| Theorem IV.3.1, the principal orbit theorem | `theorem_IV_3_1` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Theorem IV.3.2 | `theorem_IV_3_2_i`, `theorem_IV_3_2_ii`, `theorem_IV_3_2_iii`, `theorem_IV_3_2_iv`, `theorem_IV_3_2_v` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Theorem IV.3.3 | `theorem_IV_3_3` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Lemma IV.3.4 | `lemma_IV_3_4` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Lemma IV.3.5 | `lemma_IV_3_5` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Theorem IV.3.6 | `theorem_IV_3_6` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Proposition IV.3.7 | `proposition_IV_3_7` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Theorem IV.3.8 | `theorem_IV_3_8` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Display (3.10) of Section IV.3 | `equation_IV_3_10` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Lemma IV.4.1 | `lemma_IV_4_1` | [`ManifoldPart.lean`](CompactTransformationGroups/ChapterIV/ManifoldPart.lean) |
| Lemma IV.4.2 | `lemma_IV_4_2` | [`ManifoldPart.lean`](CompactTransformationGroups/ChapterIV/ManifoldPart.lean) |
| Theorem IV.4.3 | `theorem_IV_4_3` | [`ManifoldPart.lean`](CompactTransformationGroups/ChapterIV/ManifoldPart.lean) |
| pp. 204–205, for `n = d + 1`: `M*` is a `1`-manifold with boundary whose interior is the image of the principal orbits | `remark_IV_8_boundary` | [`CodimensionOne.lean`](CompactTransformationGroups/ChapterIV/CodimensionOne.lean) |
| Theorem IV.8.1 | `theorem_IV_8_1` | [`CodimensionOne.lean`](CompactTransformationGroups/ChapterIV/CodimensionOne.lean) |
| Remark after Theorem IV.8.1, `G ×_K D` is the mapping cylinder of `G/H → G/K` (p. 206) | `remark_IV_8_cylinder` | [`CodimensionOneCompact.lean`](CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean) |
| Theorem IV.8.2 | `theorem_IV_8_2` | [`CodimensionOneCompact.lean`](CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean) |
| Proposition IV.8.3, `∂M* = B* ∪ cl(SE*)` | `proposition_IV_8_3` | [`CodimensionTwo.lean`](CompactTransformationGroups/ChapterIV/CodimensionTwo.lean) |
| p. 207, for `n = d + 2`: the set `C*` of corners of `∂M*` is discrete | `remark_IV_8_corners` | [`CodimensionTwoCorners.lean`](CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean) |
| Lemma IV.8.4 | `lemma_IV_8_4` | [`CodimensionTwoCorners.lean`](CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean) |
| Lemma IV.5.1 | `lemma_IV_5_1` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Proposition IV.9.1 | `proposition_IV_9_1` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |

**Not formalized:**

* Corollary IV.1.5 with integral coefficients: it rests on Theorem III.10.14.
* Section IV.2, Proposition IV.3.9, Theorem
  IV.3.12, Theorems IV.4.4–IV.4.7 and the remaining results of Sections IV.5–IV.10: they rest on
  the Čech cohomology of Sections III.6 and III.7, or on results proved with it.
* Proposition IV.3.11 (principal orbits of an orientable manifold are orientable): it needs
  orientations of products in local homology.

## Definitions

| Book | Lean | File |
| --- | --- | --- |
| topological group, `G`-space | `[IsTopologicalGroup G] [T2Space G]`, `[MulAction G X] [ContinuousSMul G X] [T2Space X]` | Mathlib |
| orbit space `X/G`, saturation `G(A)`, isotropy group `G_x` | `MulAction.orbitRel.Quotient G X`, `(univ : Set G) • A`, `MulAction.stabilizer G x` | Mathlib |
| equivariant map, equivalence of `G`-spaces | `EquivariantMap G X Y`, `EquivariantHomeomorph G X Y` | vendored PaperLib |
| `O(n, ℂ)`, `SO(n, ℂ)` (p. 5) | `TopComb.complexOrthogonalGroup`, `TopComb.complexSpecialOrthogonalGroup` (`Aᵀ A = 1`) | [`ClassicalGroups.lean`](../../lib/TopComb/CompactLie/ClassicalGroups.lean) |
| Haar integral `∫ f(g) dg` | `TopComb.haarIntegral G`, integration against `TauCeti.haarProb G` | [`HaarIntegral.lean`](../../lib/TopComb/TransformationGroups/HaarIntegral.lean) |
| `Homeo_G(G/H)` | `TopComb.equivariantHomeomorphSubgroup` | [`Homogeneous.lean`](../../lib/TopComb/TransformationGroups/Homogeneous.lean) |
| the operator `K f(x) = ∫ k(x, y) f(y) dy` of Section 0.4 for a kernel `k` on `G × G` | `TopComb.kernelIntegralOperator k` | [`KernelSpectrum.lean`](../../lib/TopComb/CompactLie/KernelSpectrum.lean) |
| maximal torus, Weyl group | `TauCeti.Lie.IsMaximalTorus`, `N(T) ⧸ T` | TauCeti |
| Euler characteristic `χ(M) = Σ (-1)ⁱ rank Hᵢ(M)` (p. 27) | `∑ᶠ i, (-1) ^ i * finrank ℚ Hᵢ(M; ℚ)`, `Hᵢ(M; ℚ)` from `AlgebraicTopology.singularHomologyFunctor` | Mathlib |
| orientation of a topological manifold, orientable double covering (p. 66) | `TauCeti.HomologicalOrientation M ℝⁿ n`, `TopComb.OrientationCover M ℝⁿ n` | TauCeti, [`OrientationCover.lean`](../../lib/TopComb/Manifold/OrientationCover.lean) |
| chart `F × U ≅ p⁻¹(U)`, fiber bundle with fiber `F` and structure group `K`, principal bundle (Section II.1) | `TopComb.BundleChart F p`, `TopComb.IsStructureBundle r p Φ`, `TopComb.IsPrincipalBundle p Φ` | [`StructureBundle.lean`](../../lib/TopComb/TransformationGroups/StructureBundle.lean) |
| principal `K`-bundle with its canonical action (Corollary II.1.2), equivariant chart | `TopComb.HasEquivariantCharts K p`, `TopComb.BundleChart.IsEquivariant` | [`StructureBundle.lean`](../../lib/TopComb/TransformationGroups/StructureBundle.lean) |
| projection `F ×_K X → B` of an associated bundle | `TopComb.balancedProj K F p` | [`AssociatedBundle.lean`](../../lib/TopComb/TransformationGroups/AssociatedBundle.lean) |
| `Map(A, A')`, the fibered product `Δ`, `Map_G(A, A')` (Section II.2) | `TopComb.MapST S T A A'`, `TopComb.FiberProd hX hY`, `TopComb.equivariantMaps G` | [`BundleMaps.lean`](../../lib/TopComb/TransformationGroups/BundleMaps.lean) |
| `G → G/N` and `G ×_N A → G/N` as bundles (Theorem II.5.9) | `TopComb.cosetCharts N`, `TopComb.twistedProj N A`, `TopComb.twistedCharts N A` | [`FreeActionBundle.lean`](../../lib/TopComb/TransformationGroups/FreeActionBundle.lean) |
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
| closed cone `CY`, cone coordinate `CY → [0, 1]` (p. 106) | `TopComb.ClosedCone Y`, `TopComb.ClosedCone.coord` | [`ClosedCone.lean`](../../lib/TopComb/TransformationGroups/ClosedCone.lean) |
| `X_(H)` (p. 107) | `TopComb.pointsOfType G H` | [`OrbitTypeSets.lean`](../../lib/TopComb/TransformationGroups/OrbitTypeSets.lean) |
| neighborhood equivariant retract in an orthogonal action (p. 106) | `TopComb.IsOrthogonalNeighborhoodRetract G Y` | [`UniversalSpace.lean`](../../lib/TopComb/TransformationGroups/UniversalSpace.lean) |
| join, Palais join `Y₁ ⊛ ⋯ ⊛ Y_k` (p. 108) | `TopComb.coneJoinSet Y`, `TopComb.palaisJoin G Y` | [`PalaisJoin.lean`](../../lib/TopComb/TransformationGroups/PalaisJoin.lean) |
| compact polyhedron, `(n − 1)`-connected | `L.Realization` for `L : AbstractSimplicialComplex V`, `[Finite V]`; `TopologicalSpace.IsConnBelow n` | TauCeti, Mathlib |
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
| linear slice, locally smooth `G`-space, linear tube (p. 170) | `TopComb.IsLinearSlice G x S`, `TopComb.IsLocallySmooth G X`; linear tubes: `remark_IV_1_linearTube` | [`LocallySmooth.lean`](../../lib/TopComb/TransformationGroups/LocallySmooth.lean) |
| maximum orbit type `G/H`, principal isotropy group (p. 179) | `TopComb.IsPrincipalIsotropy G X H` | [`LocallySmooth.lean`](../../lib/TopComb/TransformationGroups/LocallySmooth.lean) |
| principal, exceptional, singular orbits (p. 181), special exceptional orbits (p. 185) | `TopComb.IsPrincipalOrbit`, `TopComb.IsExceptionalOrbit`, `TopComb.IsSingularOrbit`, `TopComb.IsSpecialExceptionalOrbit` | [`PrincipalOrbit.lean`](../../lib/TopComb/TransformationGroups/PrincipalOrbit.lean), [`StrataEstimates.lean`](../../lib/TopComb/TransformationGroups/StrataEstimates.lean) |
| `M_(K)`, `M*_(K)`, `B_(K)`, `E_(K)` (pp. 182–183) | `TopComb.pointsOfType G K`, `TopComb.quotientPointsOfType G K`, `TopComb.singularSet G K`, `TopComb.exceptionalSet G K` | [`OrbitTypeSets.lean`](../../lib/TopComb/TransformationGroups/OrbitTypeSets.lean), [`StrataDimension.lean`](../../lib/TopComb/TransformationGroups/StrataDimension.lean) |
| dimension (Chapter IV) | covering dimension `coveringDim` (vendored PaperLib), in `WithBot ℕ∞` | vendored PaperLib |
| locally Euclidean of dimension `m` at `x` | `TopComb.IsLocallyEuclideanAt x m` | [`ManifoldDimension.lean`](../../lib/TopComb/Dimension/ManifoldDimension.lean) |
| invariant open covering (p. 133), `G`-covering: an invariant open covering whose members meet their translates only when equal (p. 134); open covering | `TopComb.Cech.GCovering G X`, `TopComb.Cech.Covering X` | [`Basic.lean`](../../lib/TopComb/Cech/Basic.lean) |
| refinement, regular `G`-covering (p. 134), finite-dimensional, finitistic (p. 133) | `TopComb.Cech.GCovering.Refines`, `GCovering.IsRegular`, `GCovering.DimLE`, `TopComb.Cech.Finitistic X` | [`Basic.lean`](../../lib/TopComb/Cech/Basic.lean) |
| nerve `K(𝒰)`, `K(𝒰\|A)` and the full subcomplex `K̄(𝒰\|A)` (p. 136) | `GCovering.nerve`, `GCovering.nerveRel A`, `GCovering.nerveFull A` | [`Basic.lean`](../../lib/TopComb/Cech/Basic.lean) |
| `𝒰_G`, the covering of `X/G` by the sets `U*`, and its nerve `K(𝒰_G)` (p. 135) | `TopComb.Cech.GCovering.orbitSet`, `GCovering.orbitNerve` | [`OrbitCovering.lean`](../../lib/TopComb/Cech/OrbitCovering.lean) |
| star refinement, star projection (p. 136) | `TopComb.Cech.GCovering.IsStarRefinement`, `GCovering.IsStarProjection` | [`StarRefinement.lean`](../../lib/TopComb/Cech/StarRefinement.lean) |
| Čech cohomology `Ȟ*(A, B)` as the limit over coverings (pp. 136 and 139), for `G`-coverings | `TopComb.Cech.cohomology G X A M n k`, with `k = .rel` for `K(𝒰\|A)` and `k = .full` for `K̄(𝒰\|A)` | [`Cohomology.lean`](../../lib/TopComb/Cech/Cohomology.lean) |
| the limit of `Hⁿ(K(𝒰\|A), K(𝒰\|B))` over the `G`-coverings of `X` (p. 139) | `TopComb.Cech.cohomologyIn G X hBA M n k` for `hBA : B ⊆ A` | [`Sequence.lean`](../../lib/TopComb/Cech/Sequence.lean) |
| Smith groups `H^ρ` of the nerves, in the limit over `G`-coverings (p. 142) | `TopComb.Cech.smithCohomology`, for one `G`-covering `GCovering.smithCohomology` | [`Cohomology.lean`](../../lib/TopComb/Cech/Cohomology.lean) |
| `Ȟ*(X^G, A^G)` (p. 143) | `TopComb.Cech.fixedPointsCohomology G X p M A n` | [`SmithFixed.lean`](../../lib/TopComb/Cech/SmithFixed.lean) |
| transfer `μ^*`, `π^*` and `g^*` in Čech cohomology (pp. 141–142) | `TopComb.Cech.transferCohomology`, `TopComb.Cech.quotientProjCohomologyMap`, `TopComb.Cech.smulCohomologyMap` | [`Transfer.lean`](../../lib/TopComb/Cech/Transfer.lean) |
| mod `p` Čech cohomology sphere and disk (p. 145) | `TopComb.Cech.IsModCohomologySphere`, `TopComb.Cech.IsModCohomologyDisk` | [`Spheres.lean`](../../lib/TopComb/Cech/Spheres.lean) |
| acyclic in integral Čech cohomology (p. 145) | `TopComb.Cech.IsAcyclic X` | [`Acyclic.lean`](../../lib/TopComb/Cech/Acyclic.lean) |
| mod `p` cohomology sphere and disk | `TopComb.Smith.IsModCohomologySphere`, `TopComb.Smith.IsModCohomologyDisk` | [`CohomologyRank.lean`](../../lib/TopComb/Smith/CohomologyRank.lean) |
| manifold with boundary of dimension `k + 1`, its boundary | `TopComb.IsManifoldWithBoundaryOfDim X k`, `TopComb.manifoldBoundary X k` | [`WithBoundary.lean`](../../lib/TopComb/Manifold/WithBoundary.lean) |
| the set `C*` of corners of `∂M*` (p. 207) | `TopComb.orbitTypeCorners G M` | [`CodimensionTwoCorners.lean`](../../lib/TopComb/TransformationGroups/CodimensionTwoCorners.lean) |
| mapping cylinder `M_f` of an equivariant map `f : X → Y`, with `G` acting on both ends | `TauCeti.MappingCylinder f` with `TopComb.MappingCylinder.instMulAction` | [`MappingCylinderAction.lean`](../../lib/TopComb/TransformationGroups/MappingCylinderAction.lean) |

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

**Section 0.2.** `K` is `ℝ` or `ℂ`, an `RCLike` field, and `e^A` is Mathlib's
`NormedSpace.exp` on `Matrix (Fin n) (Fin n) K`. The groups of p. 5 are subsets of `M_n(ℂ)`:
`Gl(n, ℂ)` is the set of units, `Sl(n, ℂ)` the matrices of determinant `1`, `U(n)` and `SU(n)` are
Mathlib's `Matrix.unitaryGroup` and `Matrix.specialUnitaryGroup`, and the real groups lie in
`M_n(ℂ)` through the entrywise inclusion `B ↦ B.map (algebraMap ℝ ℂ)`. A matrix is real when all
its entries have imaginary part `0`. In Proposition 0.2.2 the tangent vector at `t = 0` is the
derivative `deriv` at `0` of `t ↦ e^(tA) v` for real `t`. In Corollary 0.2.4 the neighborhoods of
`0` in `T_G` and of `I` in `G` carry the subspace topologies of `M_n(ℂ)`.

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

**Section I.9.** A Lie group is `LieGroup I ∞ G` as in Section 0.6; the proofs use only that it is a
topological group, locally path connected and semilocally simply connected (p. 62). "Locally arcwise
connected" is `LocallyPathConnectedSpace`, a covering space of `X` is a covering map `p : X' → X`
(`IsCoveringMap p`) with connected total space `X'`, an effective action is `FaithfulSMul`, the deck
transformations are Mathlib's `deck p`, and `F(G, X)` is `MulAction.fixedPoints G X`. A covering
group of `G` is a connected topological group `G'` with a homomorphism `π : G' →* G` that is a
covering map, and an action of `G'` on `X'` covers the action on `X` when
`p (g' • x') = π g' • p x'`. In Theorem I.9.2, `g ∈ G` fixing `x₀` acts on `π₁(X, x₀)` by the map
induced by `x ↦ g x`. In Theorem I.9.3 a regular covering is one whose deck transformations act
transitively on the fibres (TauCeti's `Deck.IsRegular`), and `[S¹, X]` is the set of path components
of the free loop space `C(S¹, X)`. In Corollary I.9.4 a manifold of dimension `n` is a Hausdorff
space with charts to `ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`, `M : Type`), an orientation
is TauCeti's homological orientation (generators of `H_n(M, M ∖ {x}; ℤ)` invariant under transport
along paths), a nonorientable manifold is a connected manifold with no orientation, and the
orientable double covering is `TopComb.OrientationCover M ℝⁿ n`, the pairs of a point `x` and a
generator of `H_n(M, M ∖ {x}; ℤ)`; its covering map, two sheets, connectedness and orientability are
proved (`corollary_I_9_4_cover`). A homeomorphism `h` of it preserves an orientation `o` when the
pullback of `o` along `h` is `o`. These readings are confirmed by the maintainer.

**Sections II.1 and II.2.** A chart of `p : X → B` with fiber `F` over an open `U ⊆ B` is a
homeomorphism `φ : F × U ≅ p⁻¹(U)` with `p(φ(f, u)) = u` (condition (1)), and a fiber bundle with
fiber `F` and structure group `K` is a set `Φ` of charts satisfying conditions (2)–(4): the
domains cover `B`, restrictions to open subsets stay in `Φ`, and two charts over the same `U`
differ by a map `θ : U → K` (`TopComb.IsStructureBundle (fun f k => k⁻¹ • f) p Φ`, with `p`
continuous). From Section II.2 on, a principal `K`-bundle is given together with its canonical
action of Corollary II.1.2: an action of `K` on `X` with `TopComb.HasEquivariantCharts K p`,
every point of `B` lying in the domain of a chart with `φ(g k, u) = g φ(k, u)`; by Corollary II.1.2
and `TopComb.HasEquivariantCharts.isPrincipalBundle` this is the same data. `F ×_K X` is TauCeti's
balanced product, a cross section of `π : Z → B` is a map `s` with `π ∘ s = id`, and a map over
`B` commutes with the projections to `B`. In Theorem II.2.7, `A` is locally compact, `Map(A, A')`
carries the compact-open topology and the action `((s, t) f)(a) = t f(s⁻¹ a)`; in Corollary II.2.8
`G` acts on `A ×_S X` by `g [a, x] = [g a, x]`.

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
`Y : Type w`. A compact polyhedron is a space homeomorphic to the realization `|L|` of a simplicial
complex `L` on a finite vertex type, and "`(n − 1)`-connected" is `IsConnBelow n` (nonempty, with
trivial homotopy groups in degrees below `n`). Paracompact spaces are Hausdorff. In Lemma II.9.2
the bundle is a fiber bundle of Section II.1 with any structure group. In Theorems II.9.3 and
II.9.5 and Lemma II.9.4, the total space `E` of a principal `K`-bundle, `K = N(H)/H`, is a compact
Hausdorff space with a free continuous action of `K` (written `P` in the Lean statements, which
use `E` for the model space of `G`), and `Y = (G/H) ×_K E` is TauCeti's balanced product with the
action of `G` through `G/H`. In Lemma II.9.4, `φ⁻¹(0)` is the set where the cone coordinate of `φ`
vanishes and `X_(H)` is `TopComb.pointsOfType G H`; "`Y` embeds in an orthogonal `G`-action as a
neighborhood equivariant retract" is an equivariant embedding into `ℝᵐ` with a continuous
homomorphism `G →* O(m)`, together with an invariant open neighborhood of the image and an
equivariant retraction of it onto `Y`. The Palais join is the invariant subset of
`CY₁ × ⋯ × CY_k` of the points `(t₁y₁, …, t_ky_k)` with `∑ tᵢ = 1` and `G_p = G_{tᵢyᵢ}` for some
`i` with `tᵢ ≠ 0`; for `tᵢ ≠ 0` the group `G_{tᵢyᵢ}` is the book's `G_{yᵢ}`
(`TopComb.mem_palaisJoin_iff`).

**Section II.10.** A separable metric space is a metrizable space with a countable dense subset;
`X` is finite-dimensional when `HasCoveringDimLE X d` for some `d : ℕ`, and "only a finite number
of orbit types" is the finiteness of the set of types `orbitTypeOf G x`, `x ∈ X`. An orthogonal
`G`-action on `ℝᵐ` is a continuous homomorphism `ρ : G →* O(m)` acting on
`EuclideanSpace ℝ (Fin m)` by `TopComb.orthogonalOp ρ`, and an equivariant embedding is an
embedding `f` with `f (g • x) = ρ(g) (f x)`; its image is invariant. The spaces `E` constructed
after Theorem II.9.3 are the orthonormal `r`-frames in `ℝ^(r + n)` (`TopComb.StiefelSpace`), with
`K = N(H)/H` acting through a continuous injective homomorphism `K →* O(r)`; the library proves
Lemmas II.9.1–II.9.4 and Theorem II.9.5 for compact Euclidean neighborhood retracts
(`TopComb.IsEuclideanNeighborhoodRetract`), of which compact polyhedra and these frame spaces are
examples.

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
(`TopComb.Smith.orbitLinearOrder`, `TopComb.Smith.orbitQuotientLinearOrder`). The homology
groups `H(K, L)` do not depend on the order (`TopComb.Smith.relHomologyOrderIso`); for `L = ∅`
they are isomorphic to the singular homology of `|K|` for every order
(`TopComb.Smith.relHomologyBotIsoSingularHomology`), so the conditions of Theorems III.5.1, III.5.2
and III.5.4 for `L = ∅` are conditions on `|K|` (`TopComb.Smith.isModHomologySphere_iff_singular`,
`TopComb.Smith.isAcyclic_iff_singular`).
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

**Theorem III.2.4 in cohomology and (3.9), (3.10).** Cohomology is the homology of the cochains
`Hom(C(K, L), A)` (`TopComb.Smith.relCohomology`). Theorem III.2.4 in cohomology is stated for a
`k`-module `A` over a field `k` in which `|G| ≠ 0`, as the homology form
(`theorem_III_2_4_cohomology`); in (3.9) and (3.10) the coefficients `A` are any module over `𝔽_p`,
and (3.9) is stated for every `ρ = τ^i`, `1 ≤ i ≤ p − 1` (`equation_III_3_9`,
`equation_III_3_10`). These readings are confirmed by the maintainer.

**The composition of transfers (p. 121).** `μ_H μ_{G/H} = μ_G` is stated with a vertex order of
`K` adapted to the subgroup `H` (`TopComb.Smith.towerLinearOrder`), so that the orbit maps
`K → K/H → K/G` send oriented cells to oriented cells (`transfer_tower`). The library form
`TopComb.Smith.subgroupTransfer_comp_transfer` holds for any vertex orders with this property. This
version is confirmed by the maintainer.

**(5.3).** The display is stated for every `ρ = τ^i`, `1 ≤ i ≤ p − 1`, as a list of isomorphisms:
`r ≤ n`; if `r = n`, the inclusion `H_n(K^G, L^G) → H_n(K, L)` is an isomorphism; if `r < n`,
`i_* : H^ρ_n(K, L) → H_n(K, L)` and the components of the connecting maps `δ_*` of the Smith
sequences are isomorphisms (`equation_III_5_3`). The composite isomorphism is
`TopComb.Smith.smithDiskEquiv`. These readings are confirmed by the maintainer.

**The remark on p. 126: contiguous maps.** For a pair, `f₀` and `f₁` are contiguous on `L` when
`f₀(s) ∪ f₁(s)` is a simplex of `L'` for every simplex `s` of `L`. `G` is any group acting regularly
on `K` and `K'`. "Equivariantly chain homotopic" is read as: a chain homotopy `D` with `D h = h D`
for every `h ∈ G`; it is stated for coefficients in any commutative ring
(`remark_III_3_contiguity`). The forms in homology and cohomology have coefficients in `ℤ_p` and
hold for the groups `H^ρ` with `ρ = τ^i`, `τ = 1 − g`, for every `g ∈ G` and every `i`.
These readings are confirmed by the maintainer.

**Theorems III.4.1, III.4.3, III.5.1 and III.5.2 in cohomology.** Cohomology with coefficients in
`𝔽_p` is the cohomology of `Hom(C(K, L), 𝔽_p)`, with `𝔽_p` the module
`TopComb.Smith.fieldCoeff (ZMod p)` (`ZMod p` lifted to the universe of the chains). Ranks have
values in `ℕ∞`. A mod `p` cohomology sphere or disk is defined by the ranks of its cohomology
groups, and is the same as a mod `p` homology sphere or disk
(`TopComb.Smith.isModCohomologySphere_iff`, `TopComb.Smith.isModCohomologyDisk_iff`).
These readings are confirmed by the maintainer.

**Section III.6.** Coverings are sets of open sets: `TopComb.Cech.GCovering G X` is an invariant
open covering whose members meet their translates only when equal, and the vertices of its nerve are
the nonempty members. `G` is a finite group acting by homeomorphisms (`ContinuousConstSMul G X`),
with no topology on `G`, and a paracompact space is a paracompact Hausdorff space
(`ParacompactSpace X`, `T2Space X`).
* Theorem III.6.1: "locally finite" is local finiteness of the family of members, and
  "finite-dimensional" is `DimLE n` for some `n` (`theorem_III_6_1`). The proof shows the star
  property of the covering by inverse images of open vertex stars from the barycentric coordinates
  of the second barycentric subdivision, where the book quotes Dugundji.
* Proposition III.6.2: the covering `𝒰_G` is indexed by the orbits of vertices, so the isomorphism
  `{g U} ↦ U*` is the identity of `𝒰/G`. The statement is an equality of the quotient complex
  `K(𝒰)/G` (faces: images of faces) with `K(𝒰_G)`, together with: faces of `K(𝒰)` with the same
  image are translates of each other (`proposition_III_6_2`). Regularity is used only in the second
  part.
* Lemma III.6.3, first part: the hypothesis is that `p` is a star projection, for coverings without
  a group and any subset `A` (`lemma_III_6_3_star`).
* Lemma III.6.4: a directed set is a preorder `D` with `IsDirected D (· ≤ ·)`, and a system of
  abelian groups is a functor from `Dᵒᵖ` (inverse systems) or from `D` (direct systems) to
  `AddCommGrpCat`. The index `β > α` is kept as printed (`lemma_III_6_4_inverse`,
  `lemma_III_6_4_direct`); the library form allows `β ≥ α` and any category with the limits
  (`TopComb.Cech.isIso_limMap_of_approx`, `TopComb.Cech.isIso_colimMap_of_approx`).
* Proposition III.6.5: `A^G` is `A ∩ X^G`, and `L^G` for a subcomplex `L` of `K(𝒱)` is the
  subcomplex of the faces of `L` whose vertices are fixed (`TopComb.Smith.fixedSubcomplex`). The
  space is Hausdorff; paracompactness is not used, and the invariance of `A` is a hypothesis as
  printed that the proof does not use (`proposition_III_6_5`).
* The remark after Proposition III.6.5 is stated for every `G`-covering `𝒱` with
  `K(𝒱|A)^G ⊆ K̄(𝒱|A^G)`, the second inclusion of Proposition III.6.5 (`remark_III_6_5`).
  These readings are confirmed by the maintainer.
* The statement after Lemma III.6.4 (p. 139) is formalized in cohomology, with coefficients in a
  module over a commutative ring, for coverings of `X` (`G`-coverings for the trivial group). The
  limit of `Hⁿ(K(𝒰|A), K(𝒰|B))` over the coverings of `X` is `TopComb.Cech.cohomologyIn`, and is not
  identified with the Čech groups of the subspace pair `(A, B)`. Closedness of `A` and `B` is kept
  as printed and is not used; the library statement
  (`TopComb.Cech.isIso_colimMap_cohomologyInDiagramFullToRel`) holds for all subsets `B ⊆ A`, every
  finite group `G` and `G`-coverings (`remark_III_6_4`). This version is confirmed by the
  maintainer.
* Theorem III.6.6 is formalized in cohomology (the direct limit) as an isomorphism of modules, for
  coefficients in a module over a commutative ring; "canonical" is the statement that on the
  cohomology of the fixed complexes of each nerve the isomorphism is the map induced by a projection
  from an open covering of `X^G` to the covering of `X` (`theorem_III_6_6`). `Ȟ*(X^G, A^G)` is the
  Čech cohomology of the subspace `X^G`, built on its open coverings, with `A^G = A ∩ X^G`. The
  invariance of `A` is a hypothesis as printed that the proof does not use. This reading is
  confirmed by the maintainer.
* Theorem III.6.7 is formalized in cohomology as an isomorphism of modules, for coefficients in a
  module over a commutative ring, with `A* ∪ X^G` written `π(A ∪ X^G)` for the orbit map `π`. Its
  naturality is stated in two forms: on the cohomology of each nerve the isomorphism is built from
  the maps of Proposition III.6.2 (`theorem_III_6_7`), and an equivariant map `f : (X, A) → (Y, B)`
  gives a commuting square with the map of `f* : X* → Y*` on Čech cohomology
  (`theorem_III_6_7_natural`). Closedness and invariance of `A` are hypotheses as printed that the
  proof does not use; the library statement holds for every subset `A`. The remark on p. 141 is
  stated for Theorem III.6.7 and any cofinal set of `G`-coverings, for instance the regular ones
  (`remark_III_6_7_cofinal`). These readings are confirmed by the maintainer.
* The Čech groups of the pairs `(K(𝒰|A), K(𝒰|B))` in the limit, and the Čech groups of the subspaces
  `X^G` and `X*` in Theorems III.6.6 and III.6.7, are encodings confirmed by the maintainer.

**Čech cohomology.** The Čech cohomology `TopComb.Cech.cohomology G X A M n` of a `G`-space `X` and
a subset `A` is the colimit over the `G`-coverings `𝒰` of `Hⁿ(K(𝒰), K(𝒰|A); M)`, for every space `X`
and every subset `A`, where the book takes `X` paracompact and `A` closed. For `G` finite and `X`
paracompact Hausdorff, the colimit over `G`-coverings is the colimit over open coverings
(`TopComb.Cech.cohomologyIsoCovering`, by Theorem III.6.1), and colimits over the regular
`G`-coverings agree with it (`TopComb.Cech.cohomologyIsoOfIsCofinal`). The Smith groups `Ȟ_ρ` of
(7.3) are defined for every invariant set `A` and every `g ∈ G`, over all `G`-coverings
(`TopComb.Cech.smithCohomology`). These readings are confirmed by the maintainer. Homology is not
formalized: the library has no Čech homology.

**Section III.7.** The statements are formalized in Čech cohomology; their forms in Čech homology
are listed under "Not formalized". `X` is a paracompact Hausdorff space with an action of `G` by
homeomorphisms (`ContinuousConstSMul G X`), and "finitistic" is `TopComb.Cech.Finitistic X`.
* The transfer `μ^* : Ȟ(X, A) → Ȟ(X*, A*)` of (7.1) and Theorem III.7.2 is the limit of the
  transfers of the nerves over the regular `G`-coverings, which are cofinal by Theorem III.6.1
  (`TopComb.Cech.transferCohomology`); `π^*` is the map of the orbit map. Theorem III.7.2 is
  stated for coefficients in a field in which `|G|` is invertible, in the three parts of Theorem
  III.2.4 (`theorem_III_7_2`). Closedness of `A` is a hypothesis as printed that the proofs of
  (7.1) and Theorem III.7.2 do not use.
* In (7.5), (7.8) and the remark on (3.8), `Ȟ(X, A)` is the colimit over the `G`-coverings,
  identified with the Čech cohomology of `(X, A)` by Theorem III.6.1
  (`TopComb.Cech.cohomologyIsoCovering`); the coefficients are any module over `ℤ_p`. The
  isomorphism (7.6) is the colimit over the regular `G`-coverings of the isomorphisms (3.10),
  followed by Theorem III.6.7 (`equation_III_7_6`). In (7.8) the maps of the top row are the
  colimits over the regular `G`-coverings of the maps of the cohomology sequences of the bottom
  rows of (3.5), with `Ȟ(A* ∪ X^G, A*)` replaced by `Ȟ(X^G, A^G)` through Theorems III.6.6 and
  III.6.7, and `π^*` is the colimit of the maps of the orbit maps `K(𝒰) → K(𝒰)/G`
  (`equation_III_7_8`).
* Theorem III.7.9 is stated with ranks in `ℕ∞`; besides the inequality it states, as in Theorem
  III.4.1, that a finite right-hand side makes `rk Ȟⁿ_ρ(X, A)` and `∑_{i ≥ n} rk Ȟⁱ(X^G, A^G)`
  finite (`theorem_III_7_9`). Theorem III.7.10 is stated in mod `p` Čech cohomology; besides the
  equation it states that `Ȟ*(X^G, A^G)` and `Ȟ*(X*, A*)` have finite total rank, and the
  congruence `χ(X^G, A^G) ≡ χ(X, A) (mod p)`, as in Theorem III.4.3 (`theorem_III_7_10`).
* In Theorem III.7.11, mod `p` Čech cohomology spheres and disks are defined by the ranks of
  `Ȟ*(X; 𝔽_p)` and `Ȟ*(X, A; 𝔽_p)`, unreduced as in the simplicial definitions
  (`TopComb.Cech.IsModCohomologySphere`, `TopComb.Cech.IsModCohomologyDisk`). The sphere of
  dimension `−1` is the empty fixed point set, for which "`n − r` even" reads "`n` odd"
  (`theorem_III_7_11`).
* In Theorem III.7.12, "acyclic with respect to integral Čech cohomology" is: `X` is nonempty and
  the map `X → pt` induces isomorphisms `Ȟⁿ(pt; ℤ) ≅ Ȟⁿ(X; ℤ)` for all `n`
  (`TopComb.Cech.IsAcyclic`). The book derives the theorem from the proof of Theorem III.5.4; that
  proof is carried out in Čech cohomology, with Theorems III.7.9 and III.7.11, (7.6) and the
  sequence of `(X*, X^G, ∅)` for groups of prime order, and in the integral step with the
  Bockstein sequence of `0 → ℤ → ℤ → ℤ_q → 0` in Čech cohomology in place of the universal
  coefficient theorem (`theorem_III_7_12`).
These readings of Section III.7 are confirmed by the maintainer.
* Theorem III.7.13 is stated as printed, with both clauses (`theorem_III_7_13`): the
  `p`-subgroups of `G` are the subgroups `P` with `IsPGroup p P`, `P = {e}` included, and
  `Ȟⁱ = 0` is stated as `Subsingleton`. The book refers to the proof of Theorem III.5.5; in the
  step for `p`-groups, the set `{x | Qx ⊆ Zx}` is the union of the fixed sets `X^H` with
  `HZ = Q`, and the vanishing of its Čech cohomology is obtained on the nerves of the
  `Q`-coverings, from the vanishing on each `X^H` and on `X^Q` (Theorem III.6.6). The integral
  clause uses `μ^* π^* = |G|` and the Bockstein sequence of `0 → ℤ → ℤ → ℤ_q → 0`.
* In Corollary III.7.14 (`corollary_III_7_14`), the equivariant map is `f : C(X, Y)` with
  `f (g • x) = g • f x`; `f^P` is `TopComb.Cech.fixedPointsMap P f hf` and `f/G` is
  `TopComb.Cech.GCovering.orbitMap G f hf`. "Isomorphism for `i < n` and monomorphism for `i = n`"
  is `IsIso` for `i < n` and `Mono` for `i = n` of `TopComb.Cech.cohomologyMap`, and "if this
  holds for all primes `p`" is the hypothesis on `f^P` for every prime `p` and every `p`-subgroup
  `P`. As in the book, Theorem III.7.13 is applied to the mapping cylinder `M_f` modulo its top `X`;
  the proof uses that `M_f` is paracompact Hausdorff, the homotopy invariance of Čech cohomology,
  the exact sequence of the closed pair `(M_f, X)` and the equivariant deformation of `M_f` onto
  `Y`, which passes to the fixed sets and to the orbit space.

**Section III.8.** Theorems III.8.1 and III.8.2 are stated as printed, for paracompact Hausdorff
finitistic spaces (`theorem_III_8_1`, `theorem_III_8_2`). `ℤ_p ⊕ ℤ_p` is
`Multiplicative (ZMod p × ZMod p)`, "`G` acts freely" means that `g • x = x` only if `g = 1`, and an
abelian subgroup is a subgroup whose elements commute. An integral cohomology sphere is a space `X`
with `Ȟⁱ(X; ℤ)` free of rank `1` for `i = 0` and `i = n`, of rank `2` in degree `0` for `n = 0`,
and zero otherwise, for some `n` (`TopComb.Cech.IsIntCohomologySphere`); by the Bockstein sequence
it is a mod `p` cohomology sphere for every prime `p`. The proof of III.8.1 uses the Smith
sequences (7.5) of a subgroup `A ≅ ℤ_p` on `X` and of a complementary `B ≅ ℤ_p` on `X/A`, their
naturality under `X → X/A`, (7.6) and Theorem III.7.9, in place of Corollary III.7.14, lens spaces
and the Künneth formula; for even `n` it uses Euler characteristics (III.7.10). The remark on
p. 148 is stated for finite groups acting freely on finitistic Čech cohomology spheres of even
dimension, mod `p` for every prime `p` dividing `|G|` and integral, and is proved with Euler
characteristics (III.7.10) in place of the Lefschetz fixed point theorem; compact Lie groups are
not covered (`remark_III_8_even_cech`). These readings are confirmed by the maintainer.

**Section III.10.** `Tᵏ` is `Fin k → Circle`, acting continuously (`ContinuousSMul`) on a
paracompact Hausdorff finitistic space; "finitely many orbit types" is the finiteness of the set
of isotropy groups (`Tᵏ` is commutative), and "`Ȟ*(X^G; ℤ)` has finite type" is that every
`Ȟⁱ(X^G; ℤ)` is a finitely generated `ℤ`-module. An integral cohomology `n`-disk `(X, A)` has
`Ȟⁱ(X, A; ℤ)` free of rank `1` for `i = n` and zero otherwise (`TopComb.Cech.IsIntCohomologyDisk`),
and the sphere of dimension `−1` is the empty fixed set, as in Theorem III.7.11. In Theorem
III.10.3, `A` is closed and invariant. Theorems III.10.2 and III.10.3 are proved in unreduced
Čech cohomology, where the book works modulo a point of `X^G`: degree `0` has no torsion by the
coefficient sequence, and `p`-torsion in degree `1` of a mod `p` cohomology `1`-sphere is excluded
by the rank of `Ȟ⁰(X^G; 𝔽_p)` (`lemma_III_10_1`, `theorem_III_10_2`, `theorem_III_10_3`). The mod
`p` forms, without the finite type hypothesis, are in the library
(`TopComb.Cech.torus_fixed_isModCohomologySphere`, `TopComb.Cech.torus_fixed_isModCohomologyDisk`).
These readings are confirmed by the maintainer.

**Section III.10 from (10.4) on.** The circle `T` acts continuously on a paracompact Hausdorff
space `X`, and the orbit space `X*` is assumed finitistic: under this hypothesis the relative Thom
isomorphism for the 2-disk bundle of the free part, which the book assumes (p. 161), holds in the
library (`TopComb.Cech.bijective_thomMap_thomClass`). Lemma III.10.4 is stated relative to a
closed invariant `A ⊆ X`, as `Ȟⁱ⁺²(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^T)` together with
`Ȟᵏ(M_π, X' ∪ M_A) = 0` for `k < 2`, where `X' = X ∪ F` and `F` is the mapping cylinder of `π`
over `X^T`. The package states that the isomorphism exists; the library isomorphism
`TopComb.Cech.semifreeThomIso` is the direct limit, over the closed neighbourhoods `N*` of `X^T`,
of the Thom isomorphisms of the free parts `π⁻¹(X* ∖ int N*)`. "Finitely many orbit types" is
read as finitely many isotropy groups and "rational coefficients" as modules over a commutative
`ℚ`-algebra; the rational case is absolute. The sequences (10.5) and (10.6) are stated as
exactness at each place with the maps named: a product replaces `⊕`, the beginning of each
sequence is stated separately, and the third map is `(a, h) ↦ μ^*a − δh`; (10.5) is the case
`A = ∅` of (10.6). The Euler class is that of the free part over `B_N = X* ∖ int N*`, in
`Ȟ²(B_N; R)`, and `μ^*` is identified with `a ↦ e ∪ a` on the classes restricted from
`Ȟ(X*, A* ∪ N*)` (`remark_III_10_5`). Cup products are the Alexander–Whitney products of nerves,
with `Ȟ(Y; R)` acting on `Ȟ(Y, B; M)` for a module `M` over a commutative ring `R`; in Lemma
III.10.8, `αᵏβ` is `αᵏ ∪ β` (`lemma_III_10_8`). These readings are confirmed by the
maintainer.

**Section III.8 for simplicial complexes.** The book states Theorems III.8.1 and III.8.2 for
finitistic spaces with the Čech cohomology of a sphere. The forms under "Beyond the numbered
results" concern finite-dimensional complexes `K` that are homology spheres, in simplicial
homology for regular complexes (`theorem_III_8_1_complex`, `theorem_III_8_2_complex`) and in the
singular homology of `|K|` for simplicial actions (`theorem_III_8_1_singular`,
`theorem_III_8_2_singular`); "`G` acts freely" refers to the action on `|K|`. An integral
homology `n`-sphere has `H_i(K; ℤ)` free of rank `1` for `i = 0` and `i = n` and zero otherwise,
and an abelian subgroup is a subgroup whose elements commute. The proof of III.8.1 uses the Smith
sequences of a subgroup `A ≅ ℤ_p` on `K` and of a complementary `B ≅ ℤ_p` on `K/A`, their
naturality, and Floyd's theorems III.4.1 and III.4.3. The remark on p. 148 is stated for finite
groups and integral homology spheres of even dimension, and is proved with Euler characteristics
(III.4.3) in place of the Lefschetz fixed point theorem (`remark_III_8_even`). These readings are
confirmed by the maintainer.

**Exercise III.3.** The mod `p` part is formalized (`exercise_III_3`), with the hypothesis
`r < n`: for `r = n` the trivial action on a sphere gives `K/G = K`, whose top homology is `𝔽_p`.
The case `r = −1` is `K^G = ∅`, and "`≅ 𝔽_p`" and "`= 0`" are stated as rank `1` and rank `0`.
The integral part, the parity statement for `p = 2`, the restatement in cohomology and the form
for finitistic spaces are not formalized. These readings are confirmed by the maintainer.

**Exercise III.4.** The coefficients are any commutative ring, the action is regular, and "`G`
acts freely on the simplices of `K` not in `L`" means that `h` fixes such a simplex only if
`h = 1` (`exercise_III_4`). These readings are confirmed by the maintainer.

**Exercise III.5.** An edge `(u, v)` is a pair of vertices of a common simplex, `u = v` allowed,
as in the book's use of `(v, v)` on p. 116 (`exercise_III_5`, `TopComb.Smith.EdgeCondition`). These
readings are confirmed by the maintainer.

**Locally smooth actions.** A `G`-space is locally smooth when every point has a linear slice
(`TopComb.IsLinearSlice`): a slice `S` with a homeomorphism `S ≅ ℝᵐ` carrying the action of `G_x`
to a continuous orthogonal representation. The book's definition through linear tubes
`G ×_H ℝᵐ → M` (p. 170) is equivalent (`remark_IV_1_linearTube`). A compact Lie group is a compact
group with `LieGroup I ∞ G`, and subgroups are closed subgroups. These definitions are confirmed by
the maintainer.

**Section IV.1, Lemma IV.5.1 and Proposition IV.9.1.** The book's `M` is a manifold; the results
are stated for a `T1` space `X` with a continuous action. "Locally smooth spaces are manifolds"
(p. 171) is stated as: every point has an open neighborhood homeomorphic to some `ℝⁿ`, where `n`
may depend on the point (`remark_IV_1_locallyEuclidean`). The remark after Proposition IV.1.1
(smooth actions are locally smooth) is stated for smooth manifolds without boundary that are
Hausdorff and second countable (`remark_IV_1_1`). In Lemma IV.5.1 the subgroup `K` is closed
(`lemma_IV_5_1`). In Proposition IV.9.1, "acts by inner automorphisms" is stated for each `k ∈ K`:
the automorphism of `π₁(X, x)` induced by `k` is the conjugation by some element
(`proposition_IV_9_1`). These readings are confirmed by the maintainer.

**Theorem IV.1.3, Lemma IV.1.4 and Corollary IV.1.5.** `M` is a paracompact Hausdorff manifold
(charts to `ℝⁿ`), `G` a compact commutative Lie group acting locally smoothly, and a toral group a
compact connected commutative Lie group; "acyclic mod `p`" is `Ȟⁱ(M; 𝔽_p)` of rank `1` for
`i = 0` and zero otherwise (`TopComb.Cech.IsModCohomologyDisk p M ∅ 0`). In Lemma IV.1.4, "`G_i`
converges to `G`" is: every nonempty open subset of `G` meets `G_i` for all large `i`; for a
compact metric group this is convergence to `G` in the Hausdorff metric
(`remark_IV_1_4_hausdorff`). The lemma is also stated in the form `F(G_i, M) = F(G, M)` for all
large `i` (`remark_IV_1_4_fixedPoints`). The proof differs from the book's: the induction runs over
tori `S` on the dimension of the subspace that represents `F(S, M)` in a linear chart at a fixed
point, in place of the induction on `dim G` through `G/S` acting on `F(S, M)`; the limits of
subgroups are taken in the Vietoris sense, and "`ord H_i → ∞`" is replaced by the growth of
`χ(H_i)` for a character `χ` that detects the action on that subspace; connected fixed sets that
agree near a point are equal by a clopen argument in linear charts, in place of invariance of
domain. Theorem IV.1.3 holds for every compact commutative Lie group; the connectedness of the
toral group is kept as printed. Corollary IV.1.5 is formalized mod `p` for a single prime: if `M`
is acyclic mod `p`, then so is `M^T` (`corollary_IV_1_5_mod`); that `M` is finitistic is
proved, since a mod `p` acyclic paracompact manifold is connected
(`TopComb.finitistic_of_isModCohomologyDisk`). These readings are confirmed by the maintainer.

**Section IV.3.** `M` is an `n`-manifold: a Hausdorff, second countable space with charts to `ℝⁿ`.
The maximum orbit type `G/H` of Theorem IV.3.1 is stated as a principal isotropy group `H`, of
which every isotropy group contains a conjugate (`TopComb.IsPrincipalIsotropy`). An orbit `G(x)`
that is not principal is exceptional when `G_x/H` is finite and singular when it is infinite, for
a principal isotropy group `H ⊆ G_x` (`TopComb.IsExceptionalOrbit`, `TopComb.IsSingularOrbit`);
for a compact Lie group `G_x` this is the book's condition `dim G_x/H = 0`. In Theorem IV.3.2 the
tube `G ×_K V` is the saturation `G(S)` of a linear slice `S`; in (iii) and (iv) the identifications
`G ×_K V = (G/K) × V` and `(G/K) × V^K` are not stated (`theorem_IV_3_2_i` …
`theorem_IV_3_2_v`). These readings are confirmed by the maintainer.

**Dimensions of the strata (Theorem IV.3.3 to (3.10)).** Dimension is covering dimension, with
values in `WithBot ℕ∞`, and the book's `dim A ≤ dim B − k` and `dim A < dim B` are stated as
`dim A + k ≤ dim B` and `dim A + 1 ≤ dim B`.
* Theorem IV.3.3: "`M_(K)` is a topological manifold" is stated as: every point has an open
  neighborhood homeomorphic to some `ℝᵏ`, as components of `M_(K)` may have different dimensions.
  The bundle is the orbit map of `M_(K)`, whose orbit space is identified with `M*_(K)`
  (`theorem_IV_3_3`).
* Lemma IV.3.4: every orbit has an invariant open neighborhood `U` such that `U ∩ M_(K)` has
  finitely many components (`lemma_IV_3_4`).
* Lemma IV.3.5 is stated for every subset `C` of `M`, not only for locally closed invariant ones,
  with the maximum written as a supremum (`lemma_IV_3_5`).
* Theorem IV.3.6 is stated for the component of `M*_(K)` containing any point `q`
  (`theorem_IV_3_6`).
* Proposition IV.3.7: `B_(K)` and `E_(K)` are defined through the covering dimension of orbits
  (`proposition_IV_3_7`).
* Theorem IV.3.8 also states that every orbit has dimension at most `d`; `B` and `E` are the sets
  of singular and exceptional orbits (`theorem_IV_3_8`).
* (3.10): a special exceptional orbit is an exceptional orbit with a linear slice in which the
  fixed set of the isotropy group has codimension `1` (`TopComb.IsSpecialExceptionalOrbit`), and
  `E* − SE*` is the image of `E − SE` in `M/G` (`equation_IV_3_10`). These readings are confirmed
  by the maintainer.

The proofs combine local bounds at linear slices by the sum theorem for countably many locally
closed sets, in place of the book's induction on orbit types in Lemma IV.3.5 and the use of Lemma
IV.3.4 in Theorem IV.3.6. These readings are confirmed by the maintainer.

**Section IV.4.** The book's `(n − d)`-manifold with boundary is
`TopComb.IsManifoldWithBoundaryOfDim M* k` for `n = d + k + 1`, a space locally homeomorphic to open
subsets of the half-space `EuclideanHalfSpace (k + 1)`; for `n = d` a `0`-manifold is read as a
discrete space. `d` is the dimension of the principal orbits, and bounds `dim A ≤ n − d − k` are
stated as `dim A + d + k ≤ n`. Lemma IV.4.2 is stated at a point `q` of `M*_(K)`, for the component
of `M*_(K)` through `q` (`lemma_IV_4_2`). In Theorem IV.4.3 `C*` is the union of the components `D`
of the sets `M*_(K)` with `dim D + d + 3 ≤ n`, and `M* − C*` is the subspace of the complement
(`theorem_IV_4_3`). The proof shows that `C*` is closed from the local structure at linear slices,
in place of Lemma IV.3.4. These readings are confirmed by the maintainer.

**Section IV.8.** `M` is an `n`-manifold with a locally smooth action of a compact Lie group `G`
whose principal orbits have dimension `d`, and `M*` is connected, as in Sections IV.3 and IV.4.
* The discussion of pp. 204–205 for `n = d + 1` is stated as: `M*` is a `1`-manifold with boundary,
  and the complement of its boundary is the image of the principal orbits (`remark_IV_8_boundary`);
  that `U*` is open, connected and dense is not part of the statement. This reading is confirmed
  by the maintainer.
* Theorem IV.8.1 is stated for `G : Type`, since the mod 2 fundamental class used for its last
  assertion lives in the lowest universe. The trivial action of `G` on `ℝ` is written out as the
  formula `Φ (g q, t) = g Φ (q, t)`. The group `K` of the second case is the isotropy group `G_{x₀}`
  of a nonprincipal orbit, `V` is `ℝᵐ` with a continuous homomorphism `K → O(m)` that is transitive
  on the unit sphere, "`M` is euclidean space" is `Nonempty (M ≃ₜ ℝⁿ)`, and `M ≈ V` is a
  homeomorphism `Ψ : M ≃ₜ ℝᵐ` with `Ψ (g x) = g Ψ(x)` (`theorem_IV_8_1`). The first case is proved
  with a cross section of `M^H → M*` (Lemma II.6.1 for `N(H)` acting on `M^H`), in place of the
  triviality of bundles over a line. These readings are confirmed by the maintainer.
* The remark after Theorem IV.8.1 is stated on its own: `K` is a closed subgroup of `G` acting
  orthogonally on `ℝᵐ`, transitively on the unit sphere, `H = K_v` for a unit vector `v`, and `D` is
  the unit disk (`remark_IV_8_cylinder`). The mapping cylinder is `TauCeti.MappingCylinder`, in
  which the face `G/H` is `{0} × G/H` and `G/K` is glued at `t = 1`. That `G ×_K D` is a disk bundle
  over `G/K` with sphere bundle `G/H` is not part of the statement. This version is confirmed by
  the maintainer.
* Theorem IV.8.2: in the first case the `G/H`-bundle with structure group `N(H)/H` is the conclusion
  of Theorem II.5.8. In the second case the two nonprincipal orbits are given by points `x₀`, `x₁`
  whose isotropy groups `K₀`, `K₁` contain `H`, and `M ≈ M_{f₀} ∪ M_{f₁}` is stated as `M = A₀ ∪ A₁`
  with `A₀`, `A₁` closed and invariant and meeting in one orbit, together with equivalences of the
  mapping cylinders of `fᵢ : G/H → G/Kᵢ` with `Aᵢ` that agree on the face `G/H` and send `gKᵢ` to
  `g xᵢ` (`theorem_IV_8_2`). The proof builds a cross section over `M* ≅ [0, 1]` from rays in linear
  slices at the two ends and a cross section over the principal part. This reading is confirmed
  by the maintainer.
* Proposition IV.8.3 includes the statement that `M*` is a `2`-manifold with boundary (Lemma
  IV.4.1), which the book presupposes (`proposition_IV_8_3`). For exceptional orbits the proof shows
  that `S/K` is a circle exactly when every point of the slice circle `S` lies on a principal
  `K`-orbit, by the discussion of pp. 204–205 for `K` acting on `S`, in place of the finite
  subgroups of `O(2)`. This reading is confirmed by the maintainer.
* In the sentence after Proposition IV.8.3 and in Lemma IV.8.4, `C*` is the set of points
  `x* ∈ ∂M*` such that every neighbourhood of `x*` contains a point of `∂M*` whose orbit type
  differs from that of `x*` (`TopComb.orbitTypeCorners`); "discrete" is the discrete subspace
  topology (`remark_IV_8_corners`; the library also shows that every point of `M*` has a
  neighbourhood meeting `C*` in at most that point). In Lemma IV.8.4 the dimension of an orbit
  `G(y)` is the covering dimension of `G(y) ⊆ M`, and the nearby orbits are those other than `x*`
  in some neighbourhood of `x*` in `M*` (`lemma_IV_8_4`). The proof uses, in place of the identity
  component `G₀` of the isotropy group, the isotropy group of a vector with finite orbit in the
  slice. These readings are confirmed by the maintainer.
The trivial action on `ℝ` as a formula, the mapping cylinders with their `G`-action, the form
`M = A₀ ∪ A₁` of Theorem IV.8.2 and the universe of Theorem IV.8.1 are encodings confirmed by the
maintainer.

**Exercise IV.1.** The exercise is stated for effective actions with `M/G` connected: for the
trivial action of the circle on a point the principal isotropy group is the circle
(`exercise_IV_1`). This reading is confirmed by the maintainer.

**Section 0.2.** Lemma 0.2.1 and Proposition 0.2.2 are stated for `K = ℝ` and `K = ℂ` (an
`RCLike` field). `O(n, ℂ)` and `SO(n, ℂ)` are defined by `Aᵀ A = 1`, equivalent to the book's
`A Aᵀ = I` (`TopComb.mem_complexOrthogonalGroup_iff'`); Mathlib's `Matrix.orthogonalGroup (Fin n) ℂ`
uses the conjugation of `ℂ`. In Theorem 0.2.3, "for `A` in a suitable neighborhood of `0`" is read
as one neighborhood `W` of `0` on which the four implications are equivalences (`theorem_0_2_3`).
This reading is confirmed by the maintainer.

**Lemma 0.4.1.** The lemma is stated for every continuous `h : G → ℝ` (`lemma_0_4_1`), a
stronger form: the book assumes `h(x) = h(x⁻¹)` throughout Section 0.4 (p. 16), and the lemma
holds without it.

**Facts (a)–(c) of Section 0.4.** `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, so that
`(f, g) = ∫ ⟪f x, g x⟫ dx` is the euclidean pairing of the book. In (c) the book's sequence
`φ₁, φ₂, …` with `|cᵢ|` decreasing to 0 is an orthonormal family over a countable index type with
`cᵢ → 0` along the cofinite filter, and the convergence is `HasSum` in `C(G, ℝⁿ)` with the uniform
norm, unconditional, so the partial sums converge in any enumeration (`fact_0_4_c`). Fact (b) holds
without the symmetry of `k` and is stated without it (`fact_0_4_b`). These readings are confirmed
by the maintainer.

**Theorem 0.5.1: Lie groups.** The book calls a topological group Lie when it has analytic
coordinates near `e` (p. 22). In Theorem 0.5.1 "Lie group" is the vendored PaperLib property
`TopologicalGroup.IsFiniteDimRealLieGroup G`: `G` is Hausdorff and carries a smooth (`C^∞`) Lie
group structure compatible with its topology, with charts in some `ℝᵈ` (`theorem_0_5_1`). This
reading is confirmed by the maintainer.

**Lemma 0.5.3: the universal covering group.** "`exp` identifies `ℝⁿ` with the universal covering
group of `G`" is read as: `exp` is a surjective homomorphism, a covering map and a local
diffeomorphism, and `ℝⁿ` is simply connected (`lemma_0_5_3`). This reading is confirmed by the
maintainer.

**Proposition 0.6.3.** The Euler characteristic `χ(M) = Σ (-1)ⁱ rank Hᵢ(M)` is written as
`Σ (-1)ⁱ dim Hᵢ(M; ℚ)`, the rank of `Hᵢ(M)` being the dimension of `Hᵢ(M; ℚ)` by the universal
coefficient theorem; that the groups `Hᵢ(G/T; ℚ)` and `Hᵢ(G/N(T); ℚ)` are finite-dimensional is
stated as well (`proposition_0_6_3_torus`, `proposition_0_6_3_normalizer`). The group `G` is in
`Type`, since Mathlib's singular homology and its coefficients live in the universe of the space
(`proposition_0_6_3`). This reading is confirmed by the maintainer.

**Fiber bundles (Section II.1).** A fiber bundle is a set of charts satisfying conditions
(1)–(4); the maximality condition (5) is not imposed, since it only selects the unique maximal set
of charts, and no statement depends on that choice. This reading is confirmed by the maintainer.

**Effective actions (Section II.1).** The action of the structure group on the fiber is not assumed
effective (`theorem_II_1_1`, `theorem_II_2_4`, `lemma_II_9_2`), a more general form. This form is
confirmed by the maintainer.

**Theorem II.5.8.** The formalization states the first part: `X/G` is covered by open sets `A`
with `G`-equivariant homeomorphisms `(G/H) × A ≅ π⁻¹(A)` over `A`, and any two of them differ over
`A ∩ B` by right translation by a continuous map `A ∩ B → N(H)/H` (`theorem_II_5_8`). This reading
is confirmed by the maintainer.

**Theorem II.5.8, converse.** "Comes from such an action" is read as: there is a continuous action
of `G` on `X`, all of whose orbits have type `G/H`, for which the charts are equivariant and `p`
induces a homeomorphism `X/G ≅ B` (`theorem_II_5_8_converse`). That `X` is completely regular is
not part of the conclusion. This reading is confirmed by the maintainer.

**Theorem II.5.9, second sentence.** The subgroup `H` is closed (`theorem_II_5_9_associatedBundle`),
which holds whenever `X` is nonempty. This reading is confirmed by the maintainer.

**Theorem II.5.13.** The cross sections of `Y^H ×_K X^H → X/G` are read as the continuous maps
`f̄ : X^H / K → Y^H ×_K X^H` that are sections of `[y, x] ↦ K(x)`, with `X^H / K ≅ X/G` by
Corollary II.5.10; the correspondence is a bijection with the equivariant maps `X → Y`,
characterized by `f̄(K(x)) = [f(x), x]` for `x ∈ X^H` (`theorem_II_5_13`). The bundle structure is
not part of the statement. This reading is confirmed by the maintainer.

**Naturality in Theorem II.5.13.** "Natural" is read as commuting with equivariant maps in `Y` and
in `X`: for bijections `e_Y`, `e_{Y'}` with the characterization of `theorem_II_5_13` and an
equivariant map `φ : Y → Y'`, the section of `φ ∘ f` is `(φ^H ×_K id) ∘ f̄`
(`theorem_II_5_13_natural_Y`); for `e_X`, `e_{X'}` and an equivariant map `ψ : X' → X`, the section
`s` of `f ∘ ψ` satisfies `(id ×_K ψ^H) ∘ s = f̄ ∘ ψ̄`, with `ψ̄ : X'^H/K → X^H/K` the induced map
(`theorem_II_5_13_natural_X`). The statements hold for every group `G`, subgroup `H` and `G`-spaces,
for any bijections with the characterization; the hypotheses of Theorem II.5.13 are what make such
bijections exist. This reading is confirmed by the maintainer.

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

**Section II.9: polyhedra and principal bundles.** A compact polyhedron is a space homeomorphic to
the realization of a simplicial complex on a finite vertex type, "`(n − 1)`-connected" is
`IsConnBelow n`, and in Theorems II.9.3 and II.9.5 and Lemma II.9.4 the total space `E` of a
principal `K`-bundle is a compact Hausdorff space with a free continuous action of `K`
(`theorem_II_9_3`, `lemma_II_9_4`, `theorem_II_9_5`). This reading is confirmed by the maintainer.

**Theorem II.9.5.** The conclusion is that the Palais join is `n`-universal for `G`-structures of
type `Σ` (Definition II.9.6, `TopComb.IsNUniversal`), which contains the printed extension property
and states in addition that the Palais join has type `Σ` (`theorem_II_9_5`). This form is confirmed
by the maintainer.

**Theorem II.9.7(ii).** The `G`-space `Y` is metrizable: the proof applies universality to the
pull-back of `Y` over `W × I`, which must be metrizable. The space `Y` of Theorem II.9.5, a Palais
join in a euclidean space, is metrizable. This reading is confirmed by the maintainer.

**Section I.9.** In Theorem I.9.1 the statements on the kernel of `G' → G`, on finitely many sheets
(read as: every fibre of `p` is finite) and on stationary points are made for every covering group
with an effective covering action (`theorem_I_9_1_kernel`, `theorem_I_9_1_finite`,
`theorem_I_9_1_stationary`); by the uniqueness part (`theorem_I_9_1_unique`) this is the group of
the theorem. The invariance of `p_*π₁(X', x₀')` in Theorem I.9.2 is stated as the inclusion of its
image under each `g` in it, equivalent for a group action (`theorem_I_9_2`), and the uniqueness as
uniqueness of continuous lifts fixing `x₀'` (`theorem_I_9_2_unique`). In Theorem I.9.3 a covering
group of `G` "in the nonconnected sense" is a topological group `G'` with a surjective
homomorphism onto `G` that is a covering map; "the action of `G` on `[S¹, X]` preserves the image of
`[S¹, X'] → [S¹, X]`" is read as: each `g` maps the image into itself (`theorem_I_9_3`); the exact
sequence `1 → Δ' → G' → G → 1` is stated for the group of all lifts of the elements of `G`, as an
isomorphism of the kernel of `G' → G` with `deck p` compatible with the actions
(`theorem_I_9_3_exact`). These readings are confirmed by the maintainer.

**Corollary I.9.4.** The corollary is stated for topological manifolds without boundary, with no
countability condition, in `Type`. The existence of the covering action asserts that each `g`
preserves every orientation of the orientable double covering (`corollary_I_9_4`); the uniqueness
holds for any one orientation and any family of open embeddings covering `x ↦ g x`, with no
continuity in `g` (`corollary_I_9_4_unique`). The action of `G` on `M` is not assumed effective.
These readings are confirmed by the maintainer.

**Exercise II.3.** The exercise is stated for `G`-spaces with finitely many orbit types, the case
used in the proof of Theorem II.10.1 (`exercise_II_3`), with PaperLib's `coveringDim`. The library
form `TopComb.coveringDim_orbitRel_quotient_le` needs only countably many orbit types and a
metrizable `X`. This reading is confirmed by the maintainer.

**The remark after Corollary II.10.2.** "Depends only on `dim X/G` and on the orbit types" is read
as: for `n : ℕ` and a type `Σ = (H₁, …, H_k)` of closed, mutually nonconjugate subgroups there is
one continuous `ρ : G →* O(m)` in which every separable metric `G`-space of type `Σ` with
`dim X/G ≤ n` embeds equivariantly (`remark_II_10_2`). This reading is confirmed by the maintainer.

## Beyond the numbered results

| Result | Lean | File |
| --- | --- | --- |
| Section 0.4, fact (a): finitely many characteristic values `λ` with `\|λ\| > c` (p. 16) | `fact_0_4_a` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Section 0.4, fact (b): the characteristic functions of `λ ≠ 0` span a finite-dimensional space (p. 16) | `fact_0_4_b` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Section 0.4, fact (c): uniform convergence of the Fourier series of `K f` (p. 16) | `fact_0_4_c` | [`Chapter0Section4.lean`](CompactTransformationGroups/Chapter0Section4.lean) |
| Exercise 8 of Chapter I, Theorem I.2.3 for completely regular `X` (p. 69; used for Theorem II.5.4) | `exercise_I_8` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 5 of Chapter I, orbit structures of pull-backs and of equivariant maps (p. 68; used in Section II.7) | `exercise_I_5_part1`, `exercise_I_5_part2` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 10 of Chapter I, orbit structure preserving open maps (p. 69) | `exercise_I_10` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 11 of Chapter I, equivariant maps over the identity of `X/G` (p. 69) | `exercise_I_11` | [`ChapterI.lean`](CompactTransformationGroups/ChapterI.lean) |
| Exercise 3 of Chapter II, `dim X/G ≤ dim X` for finitely many orbit types (p. 112; used for Theorem II.10.1) | `exercise_II_3` | [`ChapterIIExercises.lean`](CompactTransformationGroups/ChapterIIExercises.lean) |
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
| Theorem III.8.1 for finite-dimensional regular complexes, in simplicial homology (p. 148) | `theorem_III_8_1_complex` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Theorem III.8.2 for finite-dimensional regular complexes, in simplicial homology (p. 149) | `theorem_III_8_2_complex` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Theorem III.8.1 for finite-dimensional simplicial complexes, in singular homology (p. 148) | `theorem_III_8_1_singular` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Theorem III.8.2 for finite-dimensional simplicial complexes, in singular homology (p. 149) | `theorem_III_8_2_singular` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| The remark on p. 148 for finite groups and even `n`: only groups of order at most `2` act freely on an integral homology `n`-sphere | `remark_III_8_even` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Exercise 3 of Chapter III, mod `p` part: the homology of `K/G` for a homology sphere `K` (p. 167) | `exercise_III_3` | [`Exercises.lean`](CompactTransformationGroups/ChapterIII/Exercises.lean) |
| Exercise 4 of Chapter III, exactness of 3.1 for free cyclic actions (p. 167) | `exercise_III_4` | [`Exercises.lean`](CompactTransformationGroups/ChapterIII/Exercises.lean) |
| Exercise 5 of Chapter III, the edge condition (p. 167) | `exercise_III_5` | [`Exercises.lean`](CompactTransformationGroups/ChapterIII/Exercises.lean) |
| The homology `H(K, L)` does not depend on the vertex order | `homology_vertexOrder_independent` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Exercise 2 of Chapter II, an orthogonal action has finitely many orbit types (p. 112; used for Proposition IV.1.2) | `exercise_II_2` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Exercise 1 of Chapter IV for effective actions: the principal isotropy group of a compact abelian Lie group is trivial (p. 222) | `exercise_IV_1` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Section III.6: for a finite group `G` acting on a finitistic paracompact Hausdorff space `X`, the orbit space `X/G` is finitistic | `TopComb.Cech.finitistic_orbitRel_quotient` | [`FinitisticOrbit.lean`](../../lib/TopComb/Cech/FinitisticOrbit.lean) |
| The classification of connected one-manifolds with boundary: `[0, 1]`, the circle, `[0, ∞)` or `ℝ` (used for Lemma IV.4.1) | `TopComb.classification_oneManifold` | [`OneManifold.lean`](../../lib/TopComb/Manifold/OneManifold.lean) |
| The exact sequences of Čech pairs and triples, `⋯ → Ȟⁿ(X, A) → Ȟⁿ(X, B) → Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A) → ⋯`, natural in equivariant maps | `TopComb.Cech.exact_cohomologyMapOfSubset_cohomologyToIn`, `TopComb.Cech.exact_cohomologyToIn_connecting`, `TopComb.Cech.exact_connecting_cohomologyMapOfSubset` | [`Sequence.lean`](../../lib/TopComb/Cech/Sequence.lean) |
| `lim→ Hⁿ(K(𝒰)/G, K(𝒰\|S)/G) ≅ Ȟⁿ(X*, π(S))` for every subset `S`, any coefficients | `TopComb.Cech.orbitCohomologyIso` | [`OrbitCohomology.lean`](../../lib/TopComb/Cech/OrbitCohomology.lean) |
| Section III.7, p. 142: the transfer of a subgroup `H ≤ G` in Čech cohomology, `(μ_{G/H})^* q^* = [G : H]` for `q : X/H → X/G` | `TopComb.Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology`, `TopComb.Cech.injective_subgroupQuotientCohomologyMap` | [`SubgroupTransfer.lean`](../../lib/TopComb/Cech/SubgroupTransfer.lean) |
| Homotopy invariance of Čech cohomology for paracompact Hausdorff spaces: homotopic maps of pairs, homotopy equivalences and deformation retracts (used for Corollary III.7.14) | `TopComb.Cech.cohomologyMap_eq_of_homotopy`, `TopComb.Cech.cohomologyIsoOfHomotopyEquiv`, `TopComb.Cech.isIso_cohomologyMap_of_deformationRetract` | [`Homotopy.lean`](../../lib/TopComb/Cech/Homotopy.lean) |
| Mapping cylinders of maps of paracompact Hausdorff spaces are paracompact Hausdorff (proof of Corollary III.7.14, p. 147) | `TopComb.MappingCylinder.paracompactSpace`, `TopComb.MappingCylinder.t2Space` | [`MappingCylinder.lean`](../../lib/TopComb/Cech/MappingCylinder.lean) |
| The exact sequence of a closed pair `(X, S)` in Čech cohomology, with `Ȟ(S)` the Čech cohomology of the subspace | `TopComb.Cech.exact_closedPair₁`, `TopComb.Cech.exact_closedPair₂`, `TopComb.Cech.exact_closedPair₃` | [`ClosedSubspace.lean`](../../lib/TopComb/Cech/ClosedSubspace.lean) |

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
PaperLib's equivariant maps, simplicial quotients, compact Lie groups as algebraic subgroups of
orthogonal groups, covering dimension and the Nöbeling–Pontryagin embedding theorem.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) and
the audit file `AuditChapter….lean` of each chapter and section module (the statement of every
result and a `#print axioms` guard for each), and replays the modules of this package through Lean's
kernel with `leanchecker`. [`verification.log`](verification.log) is the output of a run.

## Layout

```
CompactTransformationGroups/Chapter0.lean                    Chapter 0, Sections 1 and 3
CompactTransformationGroups/Chapter0Section2.lean            Section 0.2: the classical groups
CompactTransformationGroups/Chapter0Section4.lean            Section 0.4: approximation
CompactTransformationGroups/Chapter0Section5.lean            Section 0.5: compact Lie groups
CompactTransformationGroups/Chapter0Section6.lean            Chapter 0, Section 6: maximal tori
CompactTransformationGroups/ChapterI.lean                    Chapter I, Sections 1–4, Exercises
CompactTransformationGroups/ChapterISection9.lean            Section I.9: covering actions
CompactTransformationGroups/ChapterII.lean                   Chapter II, Sections 2–4
CompactTransformationGroups/ChapterIIBundles.lean            Chapter II: fiber bundles
CompactTransformationGroups/ChapterIIExercises.lean          Chapter II: Exercise 3
CompactTransformationGroups/ChapterIISection5.lean           Section II.5: the existence of tubes
CompactTransformationGroups/ChapterIISection6.lean           Section II.6: path lifting
CompactTransformationGroups/ChapterIISection7.lean           Section II.7: covering homotopy
CompactTransformationGroups/ChapterIISection8.lean           Section II.8: conical orbit structures
CompactTransformationGroups/ChapterIISection9.lean           Section II.9: universal `G`-spaces
CompactTransformationGroups/ChapterIISection10.lean          Section II.10: Mostow's theorem
CompactTransformationGroups/ChapterIII/Section1.lean         Section III.1: simplicial actions
CompactTransformationGroups/ChapterIII/Section2.lean         Section III.2: the transfer
CompactTransformationGroups/ChapterIII/Section3.lean         Section III.3: the Smith sequences
CompactTransformationGroups/ChapterIII/Contiguity.lean       Section III.3: contiguous maps (p. 126)
CompactTransformationGroups/ChapterIII/Section4.lean         Section III.4: Floyd's theorems
CompactTransformationGroups/ChapterIII/Section5.lean         Section III.5: Smith's theorems
CompactTransformationGroups/ChapterIII/CohomologyForms.lean  Sections III.4 and III.5 in cohomology
CompactTransformationGroups/ChapterIII/Section6.lean         Section III.6: `G`-coverings
CompactTransformationGroups/ChapterIII/SubcomplexPairs.lean  Section III.6: the pairs (p. 139)
CompactTransformationGroups/ChapterIII/FixedPointSet.lean    III.6.6: the fixed point set
CompactTransformationGroups/ChapterIII/OrbitSpace.lean       III.6.7: the orbit space
CompactTransformationGroups/ChapterIII/CechTransfer.lean     (7.1), III.7.2: the transfer
CompactTransformationGroups/ChapterIII/CechSmithSequences.lean (7.5)–(7.8): Smith sequences
CompactTransformationGroups/ChapterIII/CechFloyd.lean        III.7.9, III.7.10: Floyd's theorems
CompactTransformationGroups/ChapterIII/CechSpheres.lean      III.7.11: spheres and disks
CompactTransformationGroups/ChapterIII/CechAcyclic.lean      III.7.12: acyclic orbit spaces
CompactTransformationGroups/ChapterIII/CechQuotientVanishing.lean III.7.13: orbit spaces
CompactTransformationGroups/ChapterIII/CechOrbitMaps.lean    III.7.14: maps of orbit spaces
CompactTransformationGroups/ChapterIII/CechFreeActions.lean  III.8.1, III.8.2: free actions
CompactTransformationGroups/ChapterIII/ToralActions.lean     III.10.1–III.10.3: toral actions
CompactTransformationGroups/ChapterIII/SmithGysin.lean       III.10.4, (10.5), (10.6): Smith–Gysin
CompactTransformationGroups/ChapterIII/CupPowers.lean        III.10.8: powers of classes
CompactTransformationGroups/ChapterIII/Section8.lean         Section III.8: free actions on spheres
CompactTransformationGroups/ChapterIII/Exercises.lean        Chapter III: Exercises 3–5
CompactTransformationGroups/ChapterIII/TopologicalForms.lean the forms in singular homology
CompactTransformationGroups/ChapterIV/LocallySmooth.lean     Section IV.1, IV.5.1, IV.9.1
CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean   IV.1.3–IV.1.5: toral actions
CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean   IV.3.1, IV.3.2, Exercises II.2, IV.1
CompactTransformationGroups/ChapterIV/Strata.lean            IV.3.3–IV.3.8: dimensions of strata
CompactTransformationGroups/ChapterIV/ManifoldPart.lean      IV.4.1–IV.4.3: the orbit space M*
CompactTransformationGroups/ChapterIV/CodimensionOne.lean    IV.8.1: codimension one
CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean IV.8.2: mapping cylinders
CompactTransformationGroups/ChapterIV/CodimensionTwo.lean    IV.8.3: codimension two
CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean IV.8.4: corners of ∂M*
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
