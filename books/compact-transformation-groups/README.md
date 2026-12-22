# Introduction to Compact Transformation Groups

> G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
> Academic Press, New York and London, 1972; Library of Congress Catalog Card Number 75-180794.

Results of Chapters 0–V of the book, stated in the book's form and named by its numbering with Roman
chapter numerals (`theorem_III_5_1` is Theorem III.5.1); the proofs are in the shared library. The
formalization covers topological groups, the Haar integral, approximation by representations, the
matrix exponential and the classical groups, compact Lie groups as closed subgroups of orthogonal
groups, connected abelian Lie groups, maximal tori and the Euler characteristics of `G/T` and
`G/N(T)`, and Weyl's theorem on the universal covering group of a compact semisimple Lie group
(Chapter 0, Sections 1–6), group actions, orbit spaces and homogeneous spaces (Chapter I, Sections
1–4), covering actions (Chapter I, Section 9), fiber bundles with structure group and associated
bundles, twisted products, tubes and slices, the existence of tubes for compact Lie groups and
`G`-spaces with one orbit type (Chapter II, Sections 1–5), path lifting in orbit spaces, the
covering homotopy theorem of Palais and conical orbit structures (Chapter II, Sections 6–8),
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
cohomology spheres and free involutions on spheres (Chapter III, Section 8), Newman's theorem
(Chapter III, Section 9), fixed sets of toral actions, the Smith–Gysin sequence of circle actions,
powers of classes on finitistic spaces, vanishing and finite generation for circle actions, the
rational Floyd theorems and Borel's formula (Chapter III, Section 10), and locally smooth actions
with the principal orbit theorem, the finiteness of orbit types of toral actions on mod `p` acyclic
manifolds and the acyclicity of their fixed sets, the dimensions of the orbit-type strata and the
manifold part of the orbit space, actions with orbits of codimension one or two (Chapter IV,
Sections 1, 3, 4 and 8), orientation in Čech cohomology with fixed sets of maps of prime period and
of involutions on cohomology spheres, orientability of orbits, the absence of special exceptional
orbits and the reduction to finite principal isotropy groups (Chapter IV, Sections 2, 3 and 5), the
connectedness of the nonprincipal orbits on acyclic manifolds (Chapter IV, Section 7), actions of
compact Lie groups on tori, which are tori and act as products (Chapter IV, Section 9), the
finiteness of the number of orbit types on orientable manifolds of finite type (Chapter IV, Section
10), the collaring theorem (Chapter V, Section 1), the complementary dimension theorem (Chapter V,
Section 2), reductions of structure groups, the Straightening Lemma, the Tube Theorem and
equivariant maps of homogeneous spaces (Chapter V, Sections 3 and 4), and Brieskorn varieties as
integral cohomology spheres, the deletion of fixed sets and the fixed sets of `O(n)`-spaces (Chapter
V, Sections 9–11). Of the 165 numbered results of Chapters 0–III, 158 are formalized, 45 of the 56
of Chapter IV, and 16 of the 41 of Chapter V; the rest is listed under "Not formalized". Some
statements are formalized in a precise reading or a more general form, as explained under
"Differences from the book". Page numbers are those of the 1972 edition.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CompactTransformationGroups`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

### Chapter 0

Chapter 0: 40 of 41 numbered results; the facts (a)–(c) of Section 0.4 are under "Beyond the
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
| Theorem 0.6.10, the universal covering group of a compact semisimple Lie group is compact (Weyl) | `theorem_0_6_10`, `theorem_0_6_10_finite_center` | [`Chapter0Section6Weyl.lean`](CompactTransformationGroups/Chapter0Section6Weyl.lean) |

**Not formalized:**

* Theorem 0.6.9 (compact connected Lie groups as finite central quotients of
  `T₀ × G₁ × ⋯ × G_k`): it needs the correspondence between Lie subalgebras and connected
  subgroups.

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

Chapter III: 48 of 50 numbered results, Definitions III.1.2 and III.3.2, the displays (2.2), (2.3),
(2.5), (2.6), (3.4)–(3.10) and (5.3), the displays (7.1), (7.5), (7.6) and (7.8) in Čech cohomology,
the displays (10.5) and (10.6), the remark on p. 143 on (3.8), Theorem III.2.4 in cohomology and the
composition of transfers (p. 121), the remark on p. 126 on contiguous maps, Theorems III.4.1,
III.4.3, III.5.1 and III.5.2 in cohomology, the statement after Lemma III.6.4, the remark after
Proposition III.6.5, the remark on p. 141 for Theorem III.6.7, the remark on p. 148 on the infinite
sphere `S^∞`, the remark on p. 148 for even `n` in Čech cohomology, the remark on p. 162 on `μ^*`,
and the two statements on realizations of p. 117 (see "Differences from the book").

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
| Theorem III.8.3, elements of order `2` of a group acting freely on `Sⁿ` are central | `theorem_III_8_3` | [`FreeInvolutions.lean`](CompactTransformationGroups/ChapterIII/FreeInvolutions.lean) |
| Theorem III.8.4, a map commuting with no point of a free involution of `Sⁿ` has even degree | `theorem_III_8_4` | [`FreeInvolutions.lean`](CompactTransformationGroups/ChapterIII/FreeInvolutions.lean) |
| The remark after Corollary III.7.15 (p. 148): `S^∞` is contractible and acyclic, and with its free antipodal involution not finitistic | `remark_III_7_15_contractible`, `remark_III_7_15_acyclic`, `remark_III_7_15_finitistic` | [`FreeInvolutions.lean`](CompactTransformationGroups/ChapterIII/FreeInvolutions.lean) |
| Lemma III.9.1, `π^*` is onto when the nerve of `𝒰` carries `Ȟⁿ(X, A)` and `π⁻¹𝒱` refines `𝒰` | `lemma_III_9_1` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Theorem III.9.2, no effective action of `ℤ_p` with every orbit in a member of `𝒰` | `theorem_III_9_2` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Theorem III.9.3, the same for compact Lie groups, integral coefficients | `theorem_III_9_3` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Theorem III.9.4, a finite open covering of `M⁺` that admits no action with small orbits | `theorem_III_9_4` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Theorem III.9.5, Newman's theorem: `M^G` is nowhere dense | `theorem_III_9_5` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Corollary III.9.6, an orbit of diameter larger than `ε` | `corollary_III_9_6` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Corollary III.9.7, orbits on `ℝⁿ` of unbounded diameter | `corollary_III_9_7` | [`Newman.lean`](CompactTransformationGroups/ChapterIII/Newman.lean) |
| Lemma III.10.1, the elements of `p`-power order are dense in `Tᵏ` | `lemma_III_10_1` | [`ToralActions.lean`](CompactTransformationGroups/ChapterIII/ToralActions.lean) |
| Theorem III.10.2, toral actions on integral cohomology spheres | `theorem_III_10_2` | [`ToralActions.lean`](CompactTransformationGroups/ChapterIII/ToralActions.lean) |
| Theorem III.10.3, toral actions on integral cohomology disks | `theorem_III_10_3` | [`ToralActions.lean`](CompactTransformationGroups/ChapterIII/ToralActions.lean) |
| Lemma III.10.4, semifree circle actions: `Ȟⁱ⁺²(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^T)` | `lemma_III_10_4` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| Lemma III.10.4, finitely many orbit types, rational coefficients | `lemma_III_10_4_rational` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| (10.5), the Smith–Gysin sequence of a semifree circle action | `equation_III_10_5` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| (10.5), finitely many orbit types, rational coefficients | `equation_III_10_5_rational` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| (10.6), the Smith–Gysin sequence of a pair | `equation_III_10_6` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| The remark on p. 162: `μ^*` is the cup product with the Euler class | `remark_III_10_5` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| Proposition III.10.7, vanishing above a degree for `X^T` and `X*`, rational and integral coefficients | `proposition_III_10_7` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Proposition III.10.7, semifree circle actions | `proposition_III_10_7_semifree` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Lemma III.10.8, `αᵏβ = 0` for large `k` on finitistic spaces | `lemma_III_10_8` | [`CupPowers.lean`](CompactTransformationGroups/ChapterIII/CupPowers.lean) |
| Theorem III.10.9, ranks of `Ȟ(X^T, A^T; ℚ)` and Euler characteristics | `theorem_III_10_9` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Theorem III.10.9, semifree circle actions | `theorem_III_10_9_semifree` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Corollary III.10.10, toral actions on rational cohomology spheres and disks | `corollary_III_10_10_sphere`, `corollary_III_10_10_disk` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Corollary III.10.10, semifree circle actions | `corollary_III_10_10_semifree_sphere`, `corollary_III_10_10_semifree_disk` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Corollary III.10.11, rational cohomology in one parity | `corollary_III_10_11` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Corollary III.10.11, semifree circle actions | `corollary_III_10_11_semifree` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Theorem III.10.12, Borel's formula `n + 1 = ∑_H (r(H) + 1)`, with `r(H)` odd | `theorem_III_10_12` | [`BorelFormula.lean`](CompactTransformationGroups/ChapterIII/BorelFormula.lean) |
| Theorem III.10.13, finite generation of `Ȟ*(X^T, A^T; ℤ)` and `Ȟ*(X*, A*; ℤ)` | `theorem_III_10_13` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Theorem III.10.13, semifree circle actions | `theorem_III_10_13_semifree` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |
| Corollary III.10.14, Theorems III.10.2 and III.10.3 for `Tᵏ`-finitistic spaces without finite type | `corollary_III_10_14_sphere`, `corollary_III_10_14_disk` | [`SmithGysinApplications.lean`](CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean) |

**Not formalized:**

* Theorems III.6.6 and III.6.7 in Čech homology (inverse limits), and the identification of the
  limit of `H(K(𝒰|A), K(𝒰|B))` with the Čech groups of the subspace pair `(A, B)` (p. 139): the
  library has no Čech homology, and the Čech groups of subspaces are taken as limits over the
  coverings of `X`. This restriction is confirmed by the maintainer.
* The statements of Section III.7 in Čech homology: (7.1) and Theorem III.7.2 in homology, (7.4),
  (7.7), and the homology forms of Theorems III.7.9–III.7.11 for compact `X`; the library has no
  Čech homology. This restriction is confirmed by the maintainer.
* In Section III.7: the diagrams induced by (3.6) and (3.7) (p. 144), the remark after Theorem
  III.7.11 on explicit isomorphisms, the Example after Theorem III.7.12, the remarks of pp. 147–148
  other than the example `S^∞`, and the spaces `S^∞ * K` and `(S^∞ * K) × Sⁿ` of the remark on
  p. 148 (joins are not formalized).
* Corollary III.7.15: it uses a Künneth or Vietoris–Begle theorem in Čech cohomology for
  `Ȟ(Y) → Ȟ(X × Y)`.
* The sequence (10.6) with rational coefficients, and the remark after Theorem III.10.12 on
  actions with stationary points.
* Lemma III.10.4 and the sequences (10.5) and (10.6) when the orbit space `X*` is not finitistic.
* Theorem III.8.5 (compact Lie groups acting freely on spheres): it needs the classification of
  compact Lie groups of rank one.
* The remark after (5.3) that the isomorphism does not depend on the choice of `ρ` (p. 130).

### Chapter IV

Chapter IV: 45 of 56 numbered results, the remarks of pp. 170–172 on locally smooth actions, the mod
`p` form of Corollary IV.1.5, the display (3.10) of Section IV.3, the discussion of pp. 204–205 on
orbits of codimension one, the remark after Theorem IV.8.1, the sentence after Proposition IV.8.3 on
the corners of `∂M*`, the remark after Proposition IV.3.9 over `ℤ₂` and over `ℤ`, and the freeness
part of Theorem IV.9.3 on its own.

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
| Corollary IV.1.5, `M^T` is acyclic over the integers | `corollary_IV_1_5` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| Corollary IV.1.5, mod `p` form: `M^T` is mod `p` acyclic | `corollary_IV_1_5_mod` | [`ToralOrbitTypes.lean`](CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean) |
| Theorem IV.2.1, groups of odd order (solvable) | `theorem_IV_2_1` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Theorem IV.2.1, tori | `theorem_IV_2_1_torus` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Theorem IV.2.2, `M^G` is homologous to zero mod `p` in `M*` | `theorem_IV_2_2` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Corollary IV.2.3, no action of `ℤ_p` with exactly one fixed point | `corollary_IV_2_3` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Corollary IV.2.4, an involution with isolated fixed points has an even number of them | `corollary_IV_2_4` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Corollary IV.2.5 | `corollary_IV_2_5` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Theorem IV.2.6, the fixed set of an involution on an integral cohomology `n`-sphere, of dimension `n − 1` | `theorem_IV_2_6` | [`TopDegree.lean`](CompactTransformationGroups/ChapterIV/TopDegree.lean) |
| Theorem IV.3.1, the principal orbit theorem | `theorem_IV_3_1` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Theorem IV.3.2 | `theorem_IV_3_2_i`, `theorem_IV_3_2_ii`, `theorem_IV_3_2_iii`, `theorem_IV_3_2_iv`, `theorem_IV_3_2_v` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Theorem IV.3.3 | `theorem_IV_3_3` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Lemma IV.3.4 | `lemma_IV_3_4` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Lemma IV.3.5 | `lemma_IV_3_5` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Theorem IV.3.6 | `theorem_IV_3_6` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Proposition IV.3.7 | `proposition_IV_3_7` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Theorem IV.3.8 | `theorem_IV_3_8` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Display (3.10) of Section IV.3 | `equation_IV_3_10` | [`Strata.lean`](CompactTransformationGroups/ChapterIV/Strata.lean) |
| Proposition IV.3.9, `Ȟᵏ(G(M^K)⁺, ∞; ℤ₂) ≠ 0` | `proposition_IV_3_9` | [`OrientationOrbits.lean`](CompactTransformationGroups/ChapterIV/OrientationOrbits.lean) |
| Remark after Proposition IV.3.9, over `ℤ₂` (p. 185) | `remark_IV_3_9` | [`OrientationOrbits.lean`](CompactTransformationGroups/ChapterIV/OrientationOrbits.lean) |
| Remark after Proposition IV.3.9, over `ℤ`: `Ȟᵏ(A⁺, ∞; ℤ)` has `2`-torsion when `U` is not orientable (p. 185) | `remark_IV_3_9_integral` | [`OrientationRemark.lean`](CompactTransformationGroups/ChapterIV/OrientationRemark.lean) |
| Proposition IV.3.11, orientability of principal and special exceptional orbits | `proposition_IV_3_11` | [`OrientationOrbits.lean`](CompactTransformationGroups/ChapterIV/OrientationOrbits.lean) |
| Theorem IV.3.12, no special exceptional orbits when `H₁(M; ℤ₂) = 0` | `theorem_IV_3_12` | [`TopDegree.lean`](CompactTransformationGroups/ChapterIV/TopDegree.lean) |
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
| Theorem IV.5.2, `M₀^T/N(T) ≅ M/G`, matching principal orbits | `theorem_IV_5_2`, `theorem_IV_5_2_homeomorph`, `theorem_IV_5_2_isPrincipalOrbit` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Theorem IV.5.3, `dim M^{T'} ≤ n − d − r` | `theorem_IV_5_3` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Theorem IV.5.3 for rational homology spheres with `M^{T'} = ∅` | `theorem_IV_5_3_sphere` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Corollary IV.5.4 | `corollary_IV_5_4`, `corollary_IV_5_4_manifold` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| In the proof of Corollary IV.5.4: an effective action is effective on `G/H` | `corollary_IV_5_4_faithfulSMul` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Lemma IV.7.1, a `p`-group is conjugate into `N(T′)` | `lemma_IV_7_1` | [`NonprincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean) |
| Theorem IV.7.2, `B ∪ E` is connected | `theorem_IV_7_2` | [`NonprincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean) |
| Proposition IV.9.1 | `proposition_IV_9_1` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Theorem IV.9.2, `G` acts effectively on `π₁(Tᵏ, x)` | `theorem_IV_9_2` | [`ActionsOnTori.lean`](CompactTransformationGroups/ChapterIV/ActionsOnTori.lean) |
| Theorem IV.9.3, a compact connected Lie group acting effectively on `Tᵏ` is a torus and acts freely | `theorem_IV_9_3` | [`ActionsOnTori.lean`](CompactTransformationGroups/ChapterIV/ActionsOnTori.lean) |
| Theorem IV.9.3, the freeness of the action | `theorem_IV_9_3_free` | [`ActionsOnTori.lean`](CompactTransformationGroups/ChapterIV/ActionsOnTori.lean) |
| Lemma IV.9.4, `π₁(S(x)) → π₁(Tᵏ)` is injective | `lemma_IV_9_4` | [`ActionsOnTori.lean`](CompactTransformationGroups/ChapterIV/ActionsOnTori.lean) |
| Theorem IV.9.5, toral actions on tori are products, `Tᵏ ≈ G × Tᵏ/G` | `theorem_IV_9_5` | [`ActionsOnTori.lean`](CompactTransformationGroups/ChapterIV/ActionsOnTori.lean) |
| Lemma IV.10.1, `M⁺` is clc at `∞` | `lemma_IV_10_1` | [`OrbitTypeFiniteness.lean`](CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean) |
| Corollary IV.10.2, the same over `ℤ_p`, uniformly in `p` | `corollary_IV_10_2` | [`OrbitTypeFiniteness.lean`](CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean) |
| Lemma IV.10.3 | `lemma_IV_10_3` | [`OrbitTypeFiniteness.lean`](CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean) |
| Theorem IV.10.4, a compact set touching every component of the fixed sets of finite `p`-groups | `theorem_IV_10_4` | [`OrbitTypeFiniteness.lean`](CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean) |
| Theorem IV.10.5, finitely many orbit types of toral actions on orientable manifolds of finite type | `theorem_IV_10_5` | [`OrbitTypeFiniteness.lean`](CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean) |

**Not formalized:**

* Theorem IV.2.1 for groups of odd order that are not known to be solvable: the reduction to
  solvable groups is the Feit–Thompson theorem.
* Theorems IV.4.4–IV.4.7: they use fundamental groups, the Hurewicz theorem and the orientability of
  the manifold with boundary `M* − C*`.
* Theorems IV.6.1–IV.6.3 and Theorem IV.7.3: they use Theorem III.8.5, Gysin sequences with their
  ring structure, the Künneth formula and homotopy sequences; Theorem IV.7.3 uses Theorems IV.6.2
  and IV.6.3.
* Theorems IV.8.5–IV.8.7: they use a characterization of the plane, the classification of surfaces
  and Lefschetz duality.
* The printed singular hypotheses of Theorems IV.3.12 and IV.7.2 and of Section IV.10
  (`H₁(M; ℤ₂) = 0`, acyclic over the integers, finite type): the statements use their Čech forms.
  The comparison of Čech and singular cohomology is formalized for spaces with a basis of open sets
  whose nonempty finite intersections are contractible, such as open subsets of `ℝⁿ`
  (`TopComb.Cech.isIso_cechToSingular_of_isTopologicalBasis`), not for manifolds, and Poincaré
  duality with `ℤ₂` coefficients for nonorientable manifolds is not formalized. Keeping the Čech
  forms is confirmed by the maintainer.

### Chapter V

Chapter V: 16 of 41 numbered results (Theorem V.2.1 in part), the remarks of pp. 234 and 236–237 on
reductions and on T- and S-equivalences, the remark after Theorem V.3.1, the remark after
Proposition V.4.3, and the spaces `W(ρ, σ, ψ)` of Section V.5 with their homotopy invariance (see
"Differences from the book").

| Book | Lean | File |
| --- | --- | --- |
| Lemma V.1.1, a homeomorphism of structured spaces made the identity near `U × 0` | `lemma_V_1_1` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Lemma V.1.2, a collar made to agree with another one near an overlap | `lemma_V_1_2` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Lemma V.1.3, collars of a union of two open sets | `lemma_V_1_3` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Theorem V.1.4, a locally collared closed set of a paracompact space is collared | `theorem_V_1_4` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Theorem V.1.5, the equivariant collaring theorem | `theorem_V_1_5` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Theorem V.2.1(a), the nonfixed orbits are principal and equivalent to `Sᵈ` with an orthogonal action | `theorem_V_2_1_a` | [`ComplementaryDimension.lean`](CompactTransformationGroups/ChapterV/ComplementaryDimension.lean) |
| Theorem V.2.1(b), `M^G` is an integral Čech cohomology `(n − d − 1)`-sphere | `theorem_V_2_1_b` | [`ComplementaryDimension.lean`](CompactTransformationGroups/ChapterV/ComplementaryDimension.lean) |
| p. 234, an equivalence of reductions is a homeomorphism | `remark_V_3_equivalence_homeomorph` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| p. 234, `S\Y ≈ (S\T) ×_T Y` | `remark_V_3_orbit_space` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| p. 234, `T → S\T` is a principal bundle when `S` is a compact Lie group | `remark_V_3_cosets` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Theorem V.3.1, reductions and cross sections | `theorem_V_3_1` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Remark after Theorem V.3.1, equivariant homotopies give homotopies of sections | `remark_V_3_1` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Remark after Theorem V.3.1, second half, homotopies of sections come from equivariant homotopies | `remark_V_3_1_converse` | [`ReductionHomotopy.lean`](CompactTransformationGroups/ChapterV/ReductionHomotopy.lean) |
| Theorem V.3.2, reductions and `G`-maps of the associated `G/H`-bundles | `theorem_V_3_2` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Remark on p. 236, T-equivalences are induced maps | `remark_V_3_2_T_equivalence` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Remark on p. 237, S-equivalences | `remark_V_3_2_S_equivalence` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Remark on p. 237, inverses of T- and S-equivalences | `remark_V_3_2_inverse` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Theorem V.3.3(a), existence and uniqueness of `S`-reductions | `theorem_V_3_3_a`, `theorem_V_3_3_a_of_homotopyEquiv` | [`ReductionHomotopy.lean`](CompactTransformationGroups/ChapterV/ReductionHomotopy.lean) |
| Theorem V.3.3(b), a T-equivalence is homotopic through T-equivalences to an S-equivalence | `theorem_V_3_3_b` | [`ReductionHomotopy.lean`](CompactTransformationGroups/ChapterV/ReductionHomotopy.lean) |
| p. 238, `Homeo_I^G(M_π)` is a topological group | `remark_V_4_topologicalGroup` | [`Straightening.lean`](CompactTransformationGroups/ChapterV/Straightening.lean) |
| p. 238, the monomorphism `[N(H) ∩ N(K)]/H → Homeo_I^G(M_π)` | `remark_V_4_monomorphism` | [`Straightening.lean`](CompactTransformationGroups/ChapterV/Straightening.lean) |
| Lemma V.4.1, the Straightening Lemma | `lemma_V_4_1` | [`Straightening.lean`](CompactTransformationGroups/ChapterV/Straightening.lean) |
| pp. 241–242, `S(π)` for an equivariant `π : G/H → G/K` is a strong deformation retract | `remark_V_4_1_general` | [`Straightening.lean`](CompactTransformationGroups/ChapterV/Straightening.lean) |
| Theorem V.4.2, the Tube Theorem | `theorem_V_4_2` | [`TubeTheorem.lean`](CompactTransformationGroups/ChapterV/TubeTheorem.lean) |
| Theorem V.4.2, second part, `M_{π ×_S X} ≈ M_π ×_S X` over `I × B` | `theorem_V_4_2_second_part` | [`TubeTheorem.lean`](CompactTransformationGroups/ChapterV/TubeTheorem.lean) |
| Proposition V.4.3, maps `G/H → G/K` and orbits on `(G/K)^H` | `proposition_V_4_3` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Proposition V.4.3, simultaneous conjugacy classes of pairs | `proposition_V_4_3_pairs` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Proposition V.4.3, `H ⊆ K`: one class if and only if `(G/K)^H = N(H) N(K)/K` | `proposition_V_4_3_unique` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Proposition V.4.3, one class if `N(H)` is transitive on `(G/K)^H` | `proposition_V_4_3_transitive` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Proposition V.4.3, one class if `(G/K)^H` is connected | `proposition_V_4_3_connected` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| Remark after Proposition V.4.3, groups transitive on `Sⁿ⁺¹` (p. 246) | `remark_V_4_3` | [`Reductions.lean`](CompactTransformationGroups/ChapterV/Reductions.lean) |
| p. 247, the `G`-space `W(ρ, σ, ψ)` over `X` | `section_V_5_glueSpaceOver` | [`TubeTheorem.lean`](CompactTransformationGroups/ChapterV/TubeTheorem.lean) |
| p. 247, `W(ρ, σ, ψ)` depends only on the equivariant homotopy class of `ψ` | `section_V_5_homotopy_invariance` | [`TubeTheorem.lean`](CompactTransformationGroups/ChapterV/TubeTheorem.lean) |
| Lemma V.9.1, the orbit space `ℂⁿ/O(n)` | `lemma_V_9_1` | [`Brieskorn.lean`](CompactTransformationGroups/ChapterV/Brieskorn.lean) |
| Theorem V.9.4, `a₀ β = 0` in the cohomology of `W_a` | `theorem_V_9_4` | [`Brieskorn.lean`](CompactTransformationGroups/ChapterV/Brieskorn.lean) |
| Corollary V.9.5, `W_a` is an integral cohomology sphere | `corollary_V_9_5` | [`Brieskorn.lean`](CompactTransformationGroups/ChapterV/Brieskorn.lean) |
| Proposition V.10.1, `G`-spaces over `X` and over `X − F` | `proposition_V_10_1` | [`OrthogonalSpaces.lean`](CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean) |
| Theorem V.11.3, the fixed set of an `O(n)`-space that is a cohomology sphere | `theorem_V_11_3` | [`OrthogonalSpaces.lean`](CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean) |

**Not formalized:**

* Theorem V.1.6 (orbit spaces of CW type): it needs the theory of absolute neighborhood retracts.
* Theorem V.2.1(c), (d) and Corollaries V.2.2 and V.2.3: they use Lefschetz duality, Gysin sequences
  of sphere bundles, obstruction theory, Theorem V.1.6 and the characterization of disks among
  contractible manifolds.
* Sections V.5–V.7 (Theorems V.5.1, V.6.1, V.6.4, V.7.1, Corollaries V.6.2 and V.7.3, Proposition
  V.7.2, Examples V.5.2, V.6.3, V.7.4 and V.7.5): they rest on the classification of Theorem V.5.1,
  of which the construction of `W(ρ, σ, ψ)` and its homotopy invariance are formalized; the examples
  also use Chern classes, the spaces `Σ_k^{2n−1}` of Section I.7 and lens spaces.
* Section V.8 (Theorem V.8.1, equivariant plumbing), Theorem V.9.2 and Corollary V.9.3, Theorems
  V.10.2–V.10.4, V.11.1, V.11.2, V.11.4 and V.11.5: they use plumbing, Poincaré–Lefschetz and
  Alexander duality, the generalized Poincaré conjecture, fundamental groups of complements of
  locally flat submanifolds, and branched coverings.
* The exercises of Chapter V.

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
| open `n`-cell, space locally Euclidean of dimension `n` (Section IV.2) | `TopComb.Cech.IsOpenCell n U`, `TopComb.Cech.IsLocallyEuclidean n X` | [`ManifoldCells.lean`](../../lib/TopComb/Cech/ManifoldCells.lean) |
| orientation and orientability over `R` in Čech cohomology (Section IV.2) | `TopComb.Cech.IsOrientation R n X ε`, `TopComb.Cech.IsOrientable R n X` | [`Orientation.lean`](../../lib/TopComb/Cech/Orientation.lean) |
| maximal torus of a subgroup, rank (Section IV.5) | `TopComb.IsMaximalTorusOf K T`, `TopComb.lieRank K` | [`MaximalRankOrbits.lean`](../../lib/TopComb/TransformationGroups/MaximalRankOrbits.lean), [`LieRank.lean`](../../lib/TopComb/TransformationGroups/LieRank.lean) |
| `M₀^T` (Theorem IV.5.2) | `TopComb.principalFixedComponents G H T M` | [`ReductionPrincipal.lean`](../../lib/TopComb/TransformationGroups/ReductionPrincipal.lean) |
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
| finitely generated `Ȟ*(X, A; M)` (Theorem III.10.13) | `TopComb.Cech.CohomologyFG X A M` | [`GradedFinite.lean`](../../lib/TopComb/Cech/GradedFinite.lean) |
| rational Čech cohomology sphere and disk (Corollary III.10.10) | `TopComb.Cech.IsRatCohomologySphere`, `TopComb.Cech.IsRatCohomologyDisk` | [`RationalSpheres.lean`](../../lib/TopComb/Cech/RationalSpheres.lean) |
| `Tᵏ`-finitistic (p. 164) | `TopComb.Cech.TorusFinitistic k X` | [`ToralIteration.lean`](../../lib/TopComb/Cech/ToralIteration.lean) |
| subtori of `Tᵏ` of dimension `k − 1` (Theorem III.10.12) | `TopComb.Cech.codimOneSubtori k` | [`TorusCharacters.lean`](../../lib/TopComb/Cech/TorusCharacters.lean) |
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

**Theorems III.8.3 and III.8.4, and the remark on `S^∞`.** `Sⁿ` is the unit sphere of `ℝⁿ⁺¹`
(`EuclideanSpace ℝ (Fin (n + 1))`), and cohomology is Čech cohomology. In Theorem III.8.3 `G` is any
group acting freely by homeomorphisms, for every `n` (`theorem_III_8_3`). In Theorem III.8.4 the
involution is a homeomorphism `g` with `g g = 1` and no fixed point, "`f` has even degree" is read
as `f^* = 0` on `Ȟⁿ(Sⁿ; ℤ₂)`, and `n ≥ 1`: on `S⁰` the hypothesis makes `f` constant, and `f^*`
vanishes only on reduced cohomology (`theorem_III_8_4`). The proof is the book's, with Smith theory
on the finitistic manifold `Sⁿ × Sⁿ − Δ` and the retraction of it onto its fixed set along chords.
In the remark after Corollary III.7.15 (p. 148), `S^∞` is the set of unit vectors of `ℓ²(ℕ)` with
finitely many nonzero coordinates, with the metric topology in place of the weak topology; it is
contractible, Čech acyclic, and, with the antipodal involution, not finitistic
(`remark_III_7_15_contractible`, `remark_III_7_15_acyclic`, `remark_III_7_15_finitistic`). These readings are confirmed by the maintainer.

**Section III.9.** In Lemma III.9.1 to Theorem III.9.3 the spaces are paracompact Hausdorff,
finitistic where the book says so; a vanishing group is `Subsingleton`, and `Ȟⁿ(X, A) ≅ ℤ_p`,
`Ȟⁿ(X, A) ≅ ℤ` are linear isomorphisms. An `n`-manifold is a Hausdorff space with charts to `ℝⁿ`
(`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), without second countability, and `M⁺` is
`OnePoint M`; a compact Lie group is a compact group `G` with
`TopologicalGroup.IsFiniteDimRealLieGroup G`, acting continuously; in Theorem III.9.4 and
Corollary III.9.6 the groups range over `G : Type`, and the finite covering of Theorem III.9.4 is a
finite family of open sets of `M⁺`. In Theorems III.9.3–III.9.5 and Corollaries III.9.6 and
III.9.7 the group `G` is nontrivial: the trivial group acts effectively with one-point orbits and
fixes every point. These readings are confirmed by the maintainer.

The top-degree Čech cohomology is proved for connected open subsets `W ⊆ ℝⁿ`: `Ȟⁿ(W⁺, ∞; M) ≅ M`
is carried by every closed ball in `W`, `Ȟⁱ(W⁺, ∞; M) = 0` for `i > n`, and for `n > 0` the
restriction to a proper closed subset is zero (`TopComb.Cech.onePointTopEquiv`,
`TopComb.Cech.cohomologyMap_subtype_eq_zero_of_ne_univ`). Theorem III.9.5 is proved by a local
argument in place of the orientable double covering: a boundary point of the interior of `M^G` has
a connected invariant open neighbourhood in a chart, on which an element of prime order modulo the
kernel acts nontrivially while fixing a ball, and Theorem III.9.2 applies to the covering pulled
back from `ℝⁿ⁺` by the collapse onto that ball. Theorem III.9.4 is proved for every connected `M`
by the book's construction with two disks `D ⊆ int D'` in one chart; the orientable case is not
stated separately. A connected `0`-manifold is a point, on which no nontrivial group acts
effectively. This route is confirmed by the maintainer.

The group `ℤ_p` of Theorem III.9.2 is any group of order `p`, acting by homeomorphisms. The
conclusion "there does not exist an action" is stated for each effective action: some orbit lies
in no member of the covering; in Theorem III.9.4 an orbit lies in a member when its image in `M⁺`
does. In Lemma III.9.1 the closedness of `B` is kept as printed and is not used. In Corollaries
III.9.6 and III.9.7 the actions are effective. Theorem III.9.5 states that `M^G` is nowhere dense
(`IsNowhereDense`). This reading is confirmed by the maintainer.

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

**Proposition III.10.7 to Corollary III.10.14.** "Finitely many orbit types" is kept in the
rational results, as printed, and read as finitely many isotropy groups. "`Ȟ*(X, A)` is finitely
generated" is graded: every `Ȟⁱ(X, A)` is finitely generated and `Ȟⁱ(X, A) = 0` for large `i`
(`TopComb.Cech.CohomologyFG`). Ranks are in `ℕ∞` (`rankENat`) and the sums of Theorem III.10.9
and Corollary III.10.11 are sums in `ℕ∞`, so infinite ranks are allowed. Rational Čech cohomology
spheres and disks are defined by ranks with coefficients in `ℚ`, like the mod `p` ones
(`TopComb.Cech.IsRatCohomologySphere`, `TopComb.Cech.IsRatCohomologyDisk`). "`X` is
`Tᵏ`-finitistic" is that the orbit spaces of all subtori, the closed connected subgroups with the
trivial one included, are finitistic (`TopComb.Cech.TorusFinitistic`). These readings are confirmed
by the maintainer. Rational coefficients in Proposition III.10.7 are modules over a commutative
`ℚ`-algebra, and the proposition is one statement whose conclusion is the conjunction of the
rational and the integral case; `X` finitistic is used in the integral case only. Theorem III.10.9
is split into `n ≥ 1`, with `Ȟⁿ⁻¹`, and `n = 0`, reading `Ȟ⁻¹ = 0`, and Corollary III.10.11 is the
conjunction of the odd and the even case ("respectively"). In Theorem III.10.9 and Corollary
III.10.11 the hypothesis "`X` finitistic" is kept as printed and is not used in the proofs.
Corollary III.10.10 is stated as Theorems III.10.2 and III.10.3 with rational coefficients and
"`Tᵏ`-finitistic" in place of "finitistic"; Corollary III.10.14 is stated as Theorems III.10.2 and
III.10.3 without the finite type hypothesis and with "`Tᵏ`-finitistic", which contains
"finitistic" through the trivial subtorus. Theorem III.10.13 is stated with integral coefficients,
as printed. Proposition III.10.7, Theorem III.10.9, Corollaries III.10.10 and III.10.11 and Theorem
III.10.13 are also stated for semifree circle actions (`…_semifree`), the case to which the book's
proofs reduce through `X/K`: there only `X*` is assumed finitistic, and the coefficients are any
module in Proposition III.10.7 and any module over a Noetherian ring in Theorem III.10.13. In
Corollary III.10.11 the book adds and cancels the sums `∑ rk Ȟʲ(X*, A* ∪ X^T)`; since these may be
infinite in `ℕ∞`, the proof first shows that `Ȟ(X*, A* ∪ X^T)` vanishes in one parity. In Theorem
III.10.12 the subtori of `Tᵏ` of dimension `k − 1` are the kernels of the characters
`t ↦ ∏ t_j^{a_j}` with primitive weights (`TopComb.Cech.codimOneSubtori`), and "no stationary
points" is `Z^{Tᵏ} = ∅`. The sum over all such `H` is stated over the finite set `𝓗` of those with
`Z^H ≠ ∅`, whose finiteness is part of the conclusion, as is the existence of `r(H) ≤ n` with `Z^H`
a rational Čech cohomology `r(H)`-sphere; for these `H` the conclusion also records that `r(H)` is
odd, which the proof of the book shows (`Ȟⁱ(Z^H/S; ℚ)` is `ℚ` for `i = 0, 2, …, r(H) − 1`); every
other `H` has `Z^H = ∅` (`r(H) = −1`) and contributes `0`. The statement that `r(H)` is odd is
confirmed by the maintainer.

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
toral group is kept as printed. Corollary IV.1.5 is also formalized mod `p` for a single prime: if
`M` is acyclic mod `p`, then so is `M^T` (`corollary_IV_1_5_mod`); that `M` is finitistic is
proved, since a mod `p` acyclic paracompact manifold is connected
(`TopComb.finitistic_of_isModCohomologyDisk`). With integral coefficients, "acyclic" is
`TopComb.Cech.IsAcyclic`, which is equivalent to an integral Čech cohomology `0`-disk relative to
`∅` (`TopComb.Cech.isAcyclic_iff_isIntCohomologyDisk`); `M` is `Tᵏ`-finitistic through an
isomorphism `G ≅ Tᵏ`, as Corollary III.10.14 requires (`corollary_IV_1_5`). These readings are
confirmed by the maintainer.

**Orientation (Sections IV.2, IV.3 and IV.5).** Orientation is defined in Čech cohomology. An open
`n`-cell of a Hausdorff space `X` is an open set homeomorphic to `ℝⁿ` (`TopComb.Cech.IsOpenCell`),
and `X` is locally Euclidean of dimension `n` if every point lies in an open `n`-cell
(`TopComb.Cech.IsLocallyEuclidean`). For an open `n`-cell `U` the group `Ȟⁿ(X⁺, X⁺ − U; R)` of the
one-point compactification is `R`, and an `R`-orientation is a choice of generators of these groups,
compatible with the maps `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, X⁺ − U′; R)` for `U ⊆ U′`
(`TopComb.Cech.IsOrientation`, `TopComb.Cech.IsOrientable R n X`). For connected `X` this is
equivalent to the bijectivity of `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)`, the form in which the book uses
orientability. Every such space is orientable over `ℤ₂`, and for an odd prime `p` orientability over
`ℤ` is equivalent to `Ȟⁿ(X⁺, ∞; ℤ_p) ≠ 0`. "Orientable" means orientable over `ℤ`, and "orientable
over `ℤ_p`" is `TopComb.Cech.IsOrientable (ZMod p) n M`. The comparison with orientations in
singular local homology is not formalized. This definition is confirmed by the maintainer.

**Section IV.2.** `M` is an `n`-manifold as in Section IV.3, with a locally smooth action. The
component of `M^G` through `x` is `connectedComponentIn (fixedPoints G M) x`, and "`F` is an
`r`-manifold" is `IsLocallyEuclidean r F`. A finite group carries the discrete topology, and a torus
is a compact connected commutative Lie group. Theorem IV.2.1 for groups of odd order is stated for
finite solvable groups of odd order; every group of odd order is solvable by the Feit–Thompson
theorem, which is not formalized. This reading is confirmed by the maintainer. The conclusion of
Theorem IV.2.1 is that the component of `M^G` through each fixed point is a manifold of some
dimension `r ≤ n`, orientable over `ℤ` (`theorem_IV_2_1`, `theorem_IV_2_1_torus`). "The cyclic group
of order `p`" is a group `G` with `Nat.card G = p`, and an involution is an action of a group of
order `2`. Theorem IV.2.2 and Corollary IV.2.5 are stated for connected `M` and a nontrivial action,
the setting of their proofs, which use `Ȟⁿ(M; ℤ_p) ≅ ℤ_p` and components of `M^G` of dimension less
than `n`; for the trivial action `M^G = M` is a retract of `M* = M`. This restriction is confirmed
by the maintainer. Corollaries IV.2.3 and IV.2.4 are stated for `n > 0`: in dimension `0`, the group
`ℤ_p` permuting `p + 1` points with one fixed point is an action on a compact `0`-manifold. This
restriction is confirmed by the maintainer. In Theorem IV.2.2 the components of dimension `r` are
indexed by their points, and a class `λᵢ ∈ Ȟʳ(Fᵢ; ℤ_p)` is a class of `Ȟʳ(M^G; ℤ_p)` that restricts
to a nonzero class on `Fᵢ` and to zero on the other components (`theorem_IV_2_2`). In Corollary
IV.2.4 "only isolated fixed points" is the discrete topology on `M^G`, and the conclusion includes
the finiteness of `M^G` (`corollary_IV_2_4`). In Corollary IV.2.5 "`F` is a retract of `M*`" is a
map `ρ : M* → M` with values in `F` and `ρ(π(z)) = z` for `z ∈ F` (`corollary_IV_2_5`).

**Section IV.3.** `M` is an `n`-manifold: a Hausdorff, second countable space with charts to `ℝⁿ`.
The maximum orbit type `G/H` of Theorem IV.3.1 is stated as a principal isotropy group `H`, of
which every isotropy group contains a conjugate (`TopComb.IsPrincipalIsotropy`). An orbit `G(x)`
that is not principal is exceptional when `G_x/H` is finite and singular when it is infinite, for
a principal isotropy group `H ⊆ G_x` (`TopComb.IsExceptionalOrbit`, `TopComb.IsSingularOrbit`);
for a compact Lie group `G_x` this is the book's condition `dim G_x/H = 0`. In Theorem IV.3.2 the
tube `G ×_K V` is the saturation `G(S)` of a linear slice `S`; in (iii) and (iv) the identifications
`G ×_K V = (G/K) × V` and `(G/K) × V^K` are not stated (`theorem_IV_3_2_i` …
`theorem_IV_3_2_v`). These readings are confirmed by the maintainer.

**Theorems IV.2.6 and IV.3.12.** Cohomology is Čech cohomology. In Theorem IV.2.6 an integral
cohomology `n`-sphere is `TopComb.Cech.IsIntCohomologySphere M n`, and "acyclic over the integers"
is `TopComb.Cech.IsAcyclic`; "`Σ^G` of dimension `n − 1`" is read as: `Σ^G` is nonempty and locally
Euclidean of dimension `n − 1`, and the theorem is stated for `n > 0`. The group of order `2`
carries any topology for which the action is continuous, and a global cross section is a continuous
map `s : Σ* → Σ` with `π ∘ s = 1` (`theorem_IV_2_6`). The proof shows that `Σ − Σ^G` is not
connected by top-degree Čech cohomology, `Σ^G` being a mod `2` cohomology `(n − 1)`-sphere by
Theorem III.7.11, in place of Alexander duality, and it uses the Mayer–Vietoris sequence of
`Σ = M₁ ∪ M₂` in place of Poincaré–Lefschetz duality. In Theorem IV.3.12 the hypothesis
`H₁(M; ℤ₂) = 0` is stated in the form the proof uses after Poincaré duality, `Ȟⁿ⁻¹(M⁺, ∞; ℤ₂) = 0`,
and "a principal orbit is connected" is the existence of a connected principal orbit. The conclusion
also states that all orbits are connected, and `dim E ≤ n − 2` is stated as `dim E + 2 ≤ n` for the
set `E` of points on exceptional orbits (`theorem_IV_3_12`). These readings are confirmed by the
maintainer.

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

**Proposition IV.3.9 and the remark after it.** `G(M^K)` is `(univ : Set G) • fixedPoints K M`, the
union of the orbits of type at most `G/K`, and the dimension of `M_(K)` is its covering dimension.
Proposition IV.3.9 holds for every locally smooth action of a compact Lie group on an `n`-manifold;
the connectedness of `M/G` is not used (`proposition_IV_3_9`). The remark is stated over `ℤ₂`: for a
closed `A ⊇ G(M^K)` and a nonempty `U ⊆ A ∩ M_(K)`, open in `A` and locally Euclidean of dimension
`k`, `Ȟᵏ(A⁺, ∞; ℤ₂) ≠ 0`; the hypothesis `k = dim M_(K)` is not used (`remark_IV_3_9`). This version
is confirmed by the maintainer. The proof uses one twisted product `G ×_{N(K)} F`, where `F` is the
union of the parts of `M^K` of one local dimension, in place of the components of `G ×_{N(K)} M^K`.
Over `ℤ`, "`U` is nonorientable" means not orientable over `ℤ`
(`¬ TopComb.Cech.IsOrientable ℤ k U`), and "`Ȟᵏ(A⁺, ∞; ℤ)` contains `2`-torsion" is the existence of
`c ≠ 0` with `2 c = 0` (`remark_IV_3_9_integral`).

**Proposition IV.3.11.** An orbit is a subspace of `M`; as `G(x) ≅ G/G_x`, it is locally Euclidean
of some dimension `k`, and its orientability is stated in that dimension. "Nonorientable" means not
orientable over `ℤ` (over `ℤ₂` every orbit is orientable), and "the principal orbits are connected"
is the hypothesis that every principal orbit is connected. `G` and `M` lie in one universe
(`proposition_IV_3_11`). This reading is confirmed by the maintainer. In the library the first part
holds over every coefficient ring, and the second over every ring in which `2 ≠ 0`.

**Section IV.4.** The book's `(n − d)`-manifold with boundary is
`TopComb.IsManifoldWithBoundaryOfDim M* k` for `n = d + k + 1`, a space locally homeomorphic to open
subsets of the half-space `EuclideanHalfSpace (k + 1)`; for `n = d` a `0`-manifold is read as a
discrete space. `d` is the dimension of the principal orbits, and bounds `dim A ≤ n − d − k` are
stated as `dim A + d + k ≤ n`. Lemma IV.4.2 is stated at a point `q` of `M*_(K)`, for the component
of `M*_(K)` through `q` (`lemma_IV_4_2`). In Theorem IV.4.3 `C*` is the union of the components `D`
of the sets `M*_(K)` with `dim D + d + 3 ≤ n`, and `M* − C*` is the subspace of the complement
(`theorem_IV_4_3`). The proof shows that `C*` is closed from the local structure at linear slices,
in place of Lemma IV.3.4. These readings are confirmed by the maintainer.

**Section IV.5.** `G` is a compact Lie group acting locally smoothly on an `n`-manifold `M` with
`M*` connected, as in Section IV.3, and `H` is a principal isotropy group. A maximal torus `T` of
`H` is `TopComb.IsMaximalTorusOf H T`: `T ≤ H`, and `T` is a maximal torus of `H` (TauCeti's
`IsMaximalTorus`, a maximal compact connected commutative subgroup). `M₀^T` is
`TopComb.principalFixedComponents G H T M`, the union of the components of `M^T` that meet `M_(H)`;
the natural map is a homeomorphism `e` with `e(N(T)(x)) = G(x)`, and a set of principal orbits is
the set of orbits of points on principal orbits (`theorem_IV_5_2`). The rank of a subgroup `K` is
`TopComb.lieRank K`, the largest covering dimension of a torus in `K`. The inequality of Theorem
IV.5.3 is stated as `dim M^{T′} + d + rank G ≤ n + rank H` (`theorem_IV_5_3`). For a rational
homology `n`-sphere with `M^{T′} = ∅` (the book's `dim ∅ = −1`) it is stated as `d + rank G ≤ n + 1
+ rank H`, where a rational homology `n`-sphere is a compact manifold that is a rational Čech
cohomology `n`-sphere (`theorem_IV_5_3_sphere`). This form is confirmed by the maintainer. The proof
of Theorem IV.5.3 runs by induction over orthogonal representations and reduces to linear slices,
and for spheres it applies Borel's formula (Theorem III.10.12) at a point fixed by a subtorus of
codimension one, in place of the reduction through `N(T)/T`. Corollary IV.5.4 is stated for
connected `G` (`corollary_IV_5_4`, `corollary_IV_5_4_manifold`): for `G = T² ⋊ ℤ₂`, with `ℤ₂`
exchanging the two circle factors, and `H = S¹ × 1`, the group `G` acts effectively on `G/H` and
`dim G/H = 1 < 3 = rank G + rank H`. This restriction is confirmed by the maintainer. The step of
its proof that an effective action is effective on `G/H` is `corollary_IV_5_4_faithfulSMul`.

**Section IV.7.** In Lemma IV.7.1 a `p`-group is a finite subgroup `P` with `IsPGroup p P`, a
maximal torus is `TauCeti.Lie.IsMaximalTorus T'`, and `N(T′)` is `Subgroup.normalizer (T' : Set G)`
(`lemma_IV_7_1`). The proof replaces `χ(G/N(T′)) = 1` (Theorem III.10.9) by the congruence
`χ(G/N(T′)) ≡ χ((G/N(T′))^{T′}) = 1` mod `p`, from Floyd's theorem for a finite `p`-subgroup of `T′`
with the same fixed points. In Theorem IV.7.2 "`M` is acyclic over the integers" is
`TopComb.Cech.IsAcyclic M`, `B ∪ E` is the set of points of `M` on singular or exceptional orbits,
and "connected" is `IsPreconnected`, as `B ∪ E` is empty for the trivial action. "The principal
isotropy subgroup has nonmaximal rank" is stated for one point `x` on a principal orbit:
`rank G_x < rank G`, with the rank `TopComb.lieRank` (`theorem_IV_7_2`). The proof does not reduce
to finite principal isotropy groups: for each point `y` on a nonprincipal orbit it finds in `G_y` an
extension `Q` of a finite `p`-group by a torus that is not conjugate into the principal isotropy
group, and `M^Q` is mod `p` acyclic by Theorem III.7.11. These readings are confirmed by the
maintainer.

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

**Section IV.9.** `Tᵏ = ℝᵏ/ℤᵏ` is `Fin k → AddCircle (1 : ℝ)`, with universal covering
`TopComb.Torus.cover k : EuclideanSpace ℝ (Fin k) → Tᵏ`. A compact Lie group is a compact group
`G : Type` with `TopologicalGroup.IsFiniteDimRealLieGroup G`, acting continuously and faithfully. In
Theorem IV.9.2 "`G` acts effectively on `π₁(M, x)`" means that `g ↦ (g_* : π₁(Tᵏ, x) → π₁(Tᵏ, x))`
is injective (`theorem_IV_9_2`); the subgroup acting trivially on `π₁` is handled through the closed
subgroup of the elements whose lift to `ℝᵏ` commutes with the translations by `ℤᵏ`, which acts on
`ℝᵏ` with orbits of bounded diameter, in place of the passage to the identity component. In Lemma
IV.9.4 the circle group is `Circle`, the orbit `S(x)` is the subspace `MulAction.orbit Circle x`
with base point `x`, and "monomorphism" means injective (`lemma_IV_9_4`); the covering action of `ℝ`
on `ℝᵏ` is constructed directly, and a compact covering group is excluded by Corollary III.9.7 in
place of Theorem III.7.11. These readings are confirmed by the maintainer. In Theorem IV.9.3 `G` is
compact and connected (`ConnectedSpace G`), and "the action is free" means that `g • x = x` only if
`g = 1` (`theorem_IV_9_3_free`, confirmed by the maintainer); "`G` is a torus" means that `G` is
isomorphic as a topological group to `(S¹)ʳ` for some `r` (`theorem_IV_9_3`). The proof that `G` is
a torus differs from the book's, which applies Theorem III.7.11 to a cyclic subgroup of prime order
of a compact covering group and uses Theorem 0.6.10: the universal covering group `G̃` acts on `ℝᵏ`,
Haar averaging gives a compact subgroup of `G̃` that contains every commutator and meets `π₁(G)` in
a finite group, and its image in `G` acts effectively on `ℝᵏ` with orbits of bounded diameter, so it
is trivial by Corollary III.9.7; hence `G` is commutative, and a torus by Theorem 0.5.4.

**Theorem IV.9.5.** A toral group is a compact connected commutative group `G : Type` with
`TopologicalGroup.IsFiniteDimRealLieGroup G` (a torus, by Theorem 0.5.4), acting continuously and
effectively on `Tᵏ`; the printed statement does not say "effectively", and without it the trivial
action is an exception. "The orbit map is a trivial principal `G`-fibration, `M ≈ G × M*` with
trivial action on `M*`" is read as a homeomorphism `e : M ≅ G × M*` whose second component is the
orbit map, with `e (g x) = (g e(x)₁, e(x)₂)` (`theorem_IV_9_5`). The proof differs from the book's:
there are no classifying spaces, Gysin sequence or obstruction theory, and no reduction to a circle.
The action of `G ≅ (S¹)ʳ` lifts to an action of `ℝʳ` on `ℝᵏ` (Theorem I.9.1) in which `ℤʳ` acts by
translations `L : ℤʳ → ℤᵏ`. Theorem III.7.11 on `ℝᵏ` and the freeness of the action (Theorem IV.9.3)
show that `L(n) ∈ p ℤᵏ` implies `n ∈ p ℤʳ` for every prime `p`, so that `L` has a left inverse `R`;
this replaces "`π₁(M*)` is free abelian and the sequence splits". Averaging `R(Φ(s, y)) − s` over
`(S¹)ʳ` with Haar measure gives an equivariant map `M → G`, and with it the product. These readings are confirmed by the maintainer.

**Section IV.10.** `M` is an `n`-manifold as in Section IV.3, with one-point compactification `M⁺`.
"Orientable" is `TopComb.Cech.IsOrientable ℤ n M`, and "finite type" (each `Hᵢ(M; ℤ)` finitely
generated) is stated in the Čech form the proofs use, `TopComb.Cech.IsFiniteType M`: each
`Ȟⁱ(M⁺, ∞; ℤ)` is finitely generated; for orientable `M` the two agree by Poincaré duality. A
neighbourhood of `∞` is a member of `𝓝 ∞`, and the maps `Ȟ*(C, ∞) → Ȟ*(C′, ∞)` are the restrictions
along inclusions. In Lemma IV.10.1 the neighbourhood `C′` is also compact, and orientability is not
used (`lemma_IV_10_1`). In Corollary IV.10.2, `ℤ_p` is both the group `TopComb.Cech.modCoeff p` and
the field `TopComb.Smith.fieldCoeff (ZMod p)`, and one `C′` serves every prime and every degree
(`corollary_IV_10_2`). The proof of Lemma IV.10.1 uses the Mayer–Vietoris sequences of the closed
covers `M⁺ = C ∪ (M⁺ − int C₀)` in place of the sequences of the triples `(M⁺, C, ∞)`. In Lemma
IV.10.3, `G = ℤ_p` is a group of order `p`, the neighbourhoods `C₀ ⊇ ⋯ ⊇ C_{n+1}` are the first
terms of a sequence, the coefficients are the field `ℤ_p`, and the hypothesis that the `Cᵢ` are
neighbourhoods of `∞` is not used (`lemma_IV_10_3`). In Theorem IV.10.4 "`K` touches every component
of `F(P, M)`" means that `K` meets the component of `M^P` through every point of `M^P`
(`theorem_IV_10_4`). Theorem IV.10.5 is proved without the induction on `dim T` and without Theorem
III.10.13: the fixed sets of the subgroups whose fixed components all meet the compact set of
Theorem IV.10.4 are finitely many, and the fixed set of every isotropy group is an intersection of
such sets (`theorem_IV_10_5`); the library form `TopComb.finite_image_orbitTypeOf_of_isFiniteType`
holds for every compact commutative Lie group. These readings are confirmed by the maintainer.

**Exercise IV.1.** The exercise is stated for effective actions with `M/G` connected: for the
trivial action of the circle on a point the principal isotropy group is the circle
(`exercise_IV_1`). This reading is confirmed by the maintainer.

**Section V.1: collaring.** A structured space is a space `X` with a function `s : X → S`; for an
orbit space `s` is the orbit structure. A collar of a closed `B ⊆ X` is a TauCeti collar
`c : B × [0, 1) → X` (`TauCeti.IsCollar`) with `s(c(b, t)) = s(b)`; collars of open subsets `U ⊆ B`
are maps `B × [0, 1) → X` that are open embeddings on `U × [0, 1)` (`TopComb.Collaring.IsCollarOn`).
In Lemmas V.1.1–V.1.3 the space is a closed subset `B` of a paracompact Hausdorff space and "open
`F_σ`" is an open set `U = ⋃ Fₙ` with closed `Fₙ`. In Lemma V.1.1 the homeomorphism is
`closure N₁ ≃ₜ closure N₂` preserving `s ∘ pr₁`, and `f(N₁) = N₂` is not used (`lemma_V_1_1`). In
Lemma V.1.2 "`h₂' : U₂ × J → W₂`" is read as: `h₂'` has the same image as `h₂` (`lemma_V_1_2`).
Lemma V.1.3 is stated for tame collars, whose vertical segments stay near `B`, in place of normal
ones; tame collars are normal, and the collars in the proof of Theorem V.1.4 are tame
(`lemma_V_1_3`). Theorem V.1.4 is stated for a paracompact Hausdorff `X` and a closed `B`
(`theorem_V_1_4`); the proof replaces the transfinite induction by an induction over `ℕ` on Milnor's
disjoint, locally finite layers of a partition of unity. In Theorem V.1.5 the paracompact manifold
is metrizable. Local smoothness at a boundary point `x` is a slice at `x` homeomorphic to
`ℝᵐ × [0, ∞)`, with `G_x` acting orthogonally on `ℝᵐ` and trivially on `[0, ∞)`, that meets the
boundary exactly in `ℝᵐ × 0` (`TopComb.IsLocallySmoothWithBoundary`). The collar is an equivariant
embedding `∂M × I → M` onto a neighbourhood of `∂M` (`theorem_V_1_5`). These readings are confirmed by the maintainer.

**Theorem V.2.1.** The theorem is stated in integral Čech cohomology: `M` is a compact `n`-manifold
that is an integral Čech cohomology `n`-sphere, `G` a compact Lie group acting locally smoothly with
principal isotropy group `H`, and `d` the covering dimension of `G/H`. "`dim M^G = n − d − 1`" is
read as: some point of `M^G` has a neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`, and
`n − d − 1 ≥ 1` (`theorem_V_2_1_b`). The Čech form with `n − d − 1 ≥ 1` is confirmed by the
maintainer. Part (a) is stated with one continuous representation `ρ : G → O(d + 1)` for all
nonfixed orbits: each is principal and has a homeomorphism onto the unit sphere of `ℝᵈ⁺¹` carrying
the action to `ρ` (`theorem_V_2_1_a`). These readings are confirmed by the maintainer.

**Sections V.3 and V.4: reductions and maps of homogeneous spaces.** The book's right actions are
read as left actions through inverses: `S\T` is `T⧸S` through `S t ↦ t⁻¹ S`, and `(S\T) ×_T Y` is
`(T⧸S) ×_T Y`. An `S`-reduction of a principal `T`-bundle `Y → B` is a principal `S`-bundle `X → B`
(`HasEquivariantCharts`) with an `S`-equivariant map `X → Y` over `B`. The hypothesis "`T → S\T` is
a bundle" of Theorem V.3.1 is the existence of local cross sections of `T → T⧸S`, which is
equivalent to it for closed `S`; the note before the theorem is stated for a subgroup `S` of a
Hausdorff topological group `T` that is a Lie group in the subspace topology (`remark_V_3_cosets`).
In Theorem V.3.1 the one-one correspondence is stated in two parts: every cross section is the
section of a reduction, the subspace `{y | σ(p y) = [eS, y]}` of `Y`, and two reductions have the
same section exactly when they are equivalent (`theorem_V_3_1`). The remark after Theorem V.3.1 is
stated in two halves: an equivariant homotopy gives a homotopy of sections (`remark_V_3_1`), and,
for paracompact Hausdorff `B`, a homotopy of sections starting at the section of a reduction `f`
comes from an `S`-equivariant homotopy over `B` starting at `f` (`remark_V_3_1_converse`). In
Theorem V.3.2 a map `F` of the associated `G/H`-bundles is a `G`-map over `B` exactly when `F = f'`
for a unique reduction `f`; the closedness of `S` is not used (`theorem_V_3_2`). In the remarks of
pp. 236–237, "`T` is a subgroup of `Map(A, A)` with the compact-open topology" means that
`t ↦ (a ↦ t a)` is an embedding `T → C(A, A)`, an `L`-equivalence is a map whose family of Theorem
II.2.7 takes values in `L`, and only the statement on inverses uses that `A` is locally compact. In
Proposition V.4.3 the orbits of `N(H)/H × N(K)/K` on `(G/K)^H` are written with representatives
`a ∈ N(H)`, `b ∈ N(K)` as `gK ~ a g b K`, the pair attached to a map `φ` is `(H, G_{φ(eH)})`,
"connected" is `IsConnected` and transitivity is `MulAction.IsPretransitive` (`proposition_V_4_3`
and the four statements after it). The remark after Proposition V.4.3 is stated for a compact Lie
group `G` acting linearly and isometrically on `ℝⁿ⁺²`, transitively on the unit sphere, with `K` and
`H` the stabilizers of the last basis vector and of the last two (`remark_V_4_3`). These readings are confirmed by the maintainer.

**Section V.4: the Straightening Lemma.** `Homeo_I^G(M_π)` is the subgroup of `M_π ≃ₜ M_π` of
equivariant homeomorphisms commuting with the height `M_π → I`, with the topology induced from the
compact-open topology of `C(M_π, M_π)`; the identification with the topology of uniform convergence
is not stated. The base of `M_π` is glued at height `1`, so the book's `t` is `1 − height`.
`[N(H) ∩ N(K)]/H` is the image of the action of `N(H) ∩ N(K)` by right translations, whose kernel is
`H`, and the map from the quotient is a closed embedding (`remark_V_4_monomorphism`); Lemma V.4.1
states that this image is a strong deformation retract (`lemma_V_4_1`). In the proof, the tube about
`[N(H) ∩ N(K)]/H` in `N(H)/H` is replaced by a deformation of all of `G/H` inside an orthogonal
neighbourhood retract, and Dowker's insertion theorem by an explicit continuous function. For
`S(π)`, `π` is `R_a : gH ↦ g a⁻¹ K` and `K' = a⁻¹ K a` (`remark_V_4_1_general`). These readings are confirmed by the maintainer.

**Theorem V.3.3.** `S` is a closed subgroup of `T` with local cross sections of `T → T⧸S`, and `B`
is paracompact Hausdorff, without the hypothesis that `B` has the homotopy type of a CW complex. The
weak homotopy equivalence `S ⊆ T` is replaced in (a) by the contractibility of `T⧸S`, and in (b) by
the hypothesis that the inclusion `S ⊆ T` is a homotopy equivalence. These readings are confirmed by
the maintainer. Every use of Theorem V.3.3 in Chapter V has `S` a strong deformation retract of `T`
(Lemma V.4.1). In (a) the reduction is `σ^*Y → Y` for a section `σ`, and "any two reductions are
S-equivariantly homotopic to equivalent reductions" is read as: `f` is `S`-equivariantly homotopic
over `B` to a reduction equivalent to `f'` (`theorem_V_3_3_a`); `theorem_V_3_3_a_of_homotopyEquiv`
obtains the contractibility of `T⧸S` from a homotopy equivalence `S ⊆ T` when `T⧸S` is paracompact
Hausdorff. In (b) "`T → S\T` is a bundle" is not assumed, and "homotopic through T-equivalences" is
a family `Φ_u` of maps over `B`, continuous on `(A ×_S X) × I`, each a T-equivalence, with `Φ_0 = φ`
and `Φ_1` an S-equivalence (`theorem_V_3_3_b`). The proofs use Dold's theorem on numerable bundles
in place of obstruction theory. These readings are confirmed by the maintainer.

**Theorem V.4.2: the Tube Theorem.** `B` is connected and `I × B` hereditarily paracompact, in place
of "`B` paracompact, locally connected, of CW type"; the reading without CW type, with `B`
connected, is confirmed by the maintainer. `W` is a `G`-space over `I × B` (`TopComb.SpaceOver`).
`π` is the projection `G/H' → G/K` for a closed `H' ≤ K` of type `G/H`, `S` is the image of
`[N(H') ∩ N(K)]/H'` in `Homeo_I^G(M_π)`, and the equivalence `M_π ×_S X ≈ W` lies over
`[m, x] ↦ (1 − height m, p(x))`. Uniqueness is stated for Hausdorff principal `S`-bundles `X`, `X'`
with such equivalences and gives an `S`-equivariant homeomorphism `X ≈ X'` over `B`
(`theorem_V_4_2`). The second part is stated for every `S`-space `X` with an `S`-invariant map to
`B`, and for a compact group `G` (`theorem_V_4_2_second_part`). Right actions of `S` are written as
left actions through inverses.

**Section V.5: the spaces `W(ρ, σ, ψ)`.** `X` carries a collar of its boundary `B` as data, a closed
embedding `c : B × [0, 2] → X` with `c(B × [0, 2))` open (`TopComb.BoundaryCollar`), and the orbit
structure is constant along `c({b} × (0, 1])`. `W(ρ, σ, ψ)` is `E(ρ)` with the mapping cylinder of
`ψ` attached (`section_V_5_glueSpaceOver`). "Homotopic through equivariant maps over `B`" is an
equivariant homotopy whose maps all lie over `B`; the homotopy invariance assumes `G` a compact Lie
group and `X` hereditarily paracompact, as Theorem II.7.1 does (`section_V_5_homotopy_invariance`). These readings are confirmed by the maintainer.

**Section V.9.** `W_a` is the Brieskorn variety `Σ(a) = {z ∈ ℂⁿ⁺¹ : ∑ z_j^{a_j} = 0, ‖z‖ = 1}`, with
`a_j > 0`. Lemma V.9.1 is stated as printed for `n ≥ 2`: `A z = A Re z + i A Im z` is the matrix
action, and `z ↦ (∑ |z_j|², ∑ z_j²)` induces a homeomorphism of `ℂⁿ/O(n)` onto `{(r, μ) : |μ| ≤ r}`
(`lemma_V_9_1`). In Theorem V.9.4 the homology of `W_a` is replaced by its Čech cohomology,
`a₀ β = 0` for `β ∈ Ȟⁱ(W_a; ℤ)`, `0 < i < 2n − 1` (`theorem_V_9_4`), and Corollary V.9.5 is stated
in Čech form: with two exponents prime to all others, `W_a` is an integral Čech cohomology
`(2n − 1)`-sphere; that `W_a` is a manifold is not formalized (`corollary_V_9_5`). The proofs use
the transfer of the action of `ℤ_{a_k}` on one coordinate, with orbit space a round sphere, and the
action of `S¹`, which makes every element act by a map homotopic to the identity. These readings are confirmed by the maintainer.

**Proposition V.10.1.** "`G`-space over `X`" is read as a `G`-space `W` with a homeomorphism
`W/G ≈ X` carrying the orbit structure of `W/G` to the given one on `X`, and equivalence as an
equivariant homeomorphism commuting with the projections. `X` is locally compact Hausdorff, all
`G`-spaces are Hausdorff, `W`, `W'`, `Y` and `X` lie in one universe, and the set `F` of points of
`X` of type `G/G` is closed. The one-one correspondence is stated as an equivalence (deletion of the
fixed set preserves and reflects equivalence) together with surjectivity (every `G`-space over
`X − F` arises by deletion). `G` is a compact Lie group as printed; only its compactness is used
(`proposition_V_10_1`). These readings are confirmed by the maintainer.

**Theorem V.11.3.** The theorem is stated for every compact Hausdorff finitistic `O(n)`-space `M`,
`n ≥ 2`, whose isotropy groups are conjugate to `O(n)`, `O(n − 1)` or `O(n − 2)` (the stabilizers of
the first one or two basis vectors), in place of the spaces `M^{2n+k}(Σ)` of Section V.11, whose
construction uses Theorem V.10.2. A cohomology `(−1)`-sphere is the empty set. In the integral case
for even `n` the groups `Ȟⁱ(M^{O(n)}; ℤ)` are assumed finitely generated, as in Theorem III.10.2.
The proof applies Smith theory to the cyclic subgroups generated by `−1` and, for `n = 2m`, by a
rotation of prime order `p` without fixed vectors; under the isotropy hypothesis both have the fixed
set `M^{O(n)}` (`theorem_V_11_3`). These readings are confirmed by the maintainer.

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

**Theorem 0.6.10.** A compact connected Lie group is semisimple when the identity component `T₀` of
its centre is trivial (p. 30), written `connectedComponentIn (Subgroup.center G : Set G) 1 = {1}`
(`theorem_0_6_10`); this holds exactly when the centre is finite
(`TopComb.SemisimpleCover.finite_center_iff`), and the finite-centre form is stated as well
(`theorem_0_6_10_finite_center`). `G` is a `LieGroup I ∞ G` on a finite-dimensional model, and the
universal covering group is TauCeti's `UniversalCover (1 : G)`. The proof does not use de Rham's
theorem: the kernel `π₁(G)` of `G̃ → G` is a finitely generated commutative group, every
homomorphism `π₁(G) → ℤ` extends by Haar averaging over `G` to a continuous homomorphism `G̃ → ℝ`,
and a nonzero one would give a nontrivial continuous homomorphism `G → S¹`, which a compact
connected Lie group with finite centre does not have, as its Lie algebra has trivial centre. These readings are confirmed by the maintainer.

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
| Čech cohomology of disks and spheres in every dimension: `Ȟⁿ(Dⁿ, Sⁿ⁻¹; M) ≅ M` and `Ȟⁿ(ℝⁿ⁺, ∞; M) ≅ M`, zero in other degrees (used for Section III.9) | `TopComb.Cech.unitDiskTopEquiv`, `TopComb.Cech.onePointSphereEquiv` | [`EuclideanSpheres.lean`](../../lib/TopComb/Cech/EuclideanSpheres.lean) |
| Top-degree Čech cohomology of a connected open `W ⊆ ℝⁿ`: `Ȟⁿ(W⁺, ∞; M) ≅ M`, carried by every closed ball in `W` (used for Section III.9) | `TopComb.Cech.onePointTopEquiv`, `TopComb.Cech.bijective_restrictMap_onePointTrace` | [`TopDegree.lean`](../../lib/TopComb/Cech/TopDegree.lean) |
| Top-degree Čech cohomology of a connected manifold `X`: `Ȟⁱ(X⁺, ∞; M) = 0` for `i > n`, and every open `n`-cell carries `Ȟⁿ(X⁺, ∞; M)` (used for Section IV.2) | `TopComb.Cech.subsingleton_cohomology_onePoint_of_isLocallyEuclidean`, `TopComb.Cech.surjective_toInftyMap` | [`ManifoldTopDegree.lean`](../../lib/TopComb/Cech/ManifoldTopDegree.lean) |
| Orientability over `ℤ` and over `ℤ_p`: `X` is `ℤ`-orientable if and only if `Ȟⁿ(X⁺, ∞; ℤ_p) ≠ 0` for an odd prime `p`, and every manifold is `ℤ₂`-orientable | `TopComb.Cech.isOrientable_int_iff_nontrivial`, `TopComb.Cech.isOrientable_zmod_two` | [`OrientationCoeff.lean`](../../lib/TopComb/Cech/OrientationCoeff.lean) |
| `X × ℝᵐ` is orientable if and only if `X` is (used for Proposition IV.3.11) | `TopComb.Cech.isOrientable_prod_iff` | [`OrientationProduct.lean`](../../lib/TopComb/Cech/OrientationProduct.lean) |
| A reflection of `ℝⁿ` acts by `−1` on `Ȟⁿ(ℝⁿ⁺, ∞; M)` | `TopComb.Cech.cohomologyMap_coordReflection_eq_neg` | [`OrientationReflection.lean`](../../lib/TopComb/Cech/OrientationReflection.lean) |
| A compact manifold that is an integral Čech cohomology `n`-sphere, `n ≥ 2`, minus a point is acyclic (used for Theorem V.2.1) | `TopComb.Cech.isAcyclic_compl_singleton` | [`PuncturedManifold.lean`](../../lib/TopComb/Cech/PuncturedManifold.lean) |
| A principal bundle with equivariant charts over a paracompact Hausdorff base is numerable (used for Theorem V.3.3) | `TopComb.Dold.isNumerablePrincipal_of_paracompact` | [`NumerableCharts.lean`](../../lib/TopComb/TransformationGroups/NumerableCharts.lean) |
| `Homeo_I^G(M_π)/S(π)` is contractible and `Homeo_I^G(M_π) → Homeo_I^G(M_π)/S(π)` has a section (p. 242; used for Theorem V.4.2) | `TopComb.contractibleSpace_straighteningSubgroup_quotient`, `TopComb.exists_section_straighteningSubgroup_quotient` | [`StraighteningQuotient.lean`](../../lib/TopComb/TransformationGroups/StraighteningQuotient.lean) |
| The principal `T`-bundle of a bundle with structure group `T` (p. 243; used for Theorem V.4.2) | `TopComb.hasEquivariantCharts_frameBundle`, `TopComb.frameEquiv` | [`FrameBundle.lean`](../../lib/TopComb/TransformationGroups/FrameBundle.lean) |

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
CompactTransformationGroups/Chapter0Section6Weyl.lean        0.6.10: Weyl's theorem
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
CompactTransformationGroups/ChapterIII/Newman.lean           III.9.1–III.9.7: Newman's theorem
CompactTransformationGroups/ChapterIII/ToralActions.lean     III.10.1–III.10.3: toral actions
CompactTransformationGroups/ChapterIII/SmithGysin.lean       III.10.4, (10.5), (10.6): Smith–Gysin
CompactTransformationGroups/ChapterIII/CupPowers.lean        III.10.8: powers of classes
CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean III.10.7, III.10.9–III.10.14
CompactTransformationGroups/ChapterIII/BorelFormula.lean     III.10.12: Borel's formula
CompactTransformationGroups/ChapterIII/Section8.lean         Section III.8: free actions on spheres
CompactTransformationGroups/ChapterIII/FreeInvolutions.lean  III.8.3, III.8.4: free involutions
CompactTransformationGroups/ChapterIII/Exercises.lean        Chapter III: Exercises 3–5
CompactTransformationGroups/ChapterIII/TopologicalForms.lean the forms in singular homology
CompactTransformationGroups/ChapterIV/LocallySmooth.lean     Section IV.1, IV.5.1, IV.9.1
CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean   IV.1.3–IV.1.5: toral actions
CompactTransformationGroups/ChapterIV/FixedPointSets.lean    IV.2.1–IV.2.5: maps of prime period
CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean   IV.3.1, IV.3.2, Exercises II.2, IV.1
CompactTransformationGroups/ChapterIV/Strata.lean            IV.3.3–IV.3.8: dimensions of strata
CompactTransformationGroups/ChapterIV/OrientationOrbits.lean IV.3.9, IV.3.11: orientability
CompactTransformationGroups/ChapterIV/OrientationRemark.lean the remark after IV.3.9 over ℤ
CompactTransformationGroups/ChapterIV/TopDegree.lean         IV.2.6, IV.3.12: top-degree cohomology
CompactTransformationGroups/ChapterIV/ManifoldPart.lean      IV.4.1–IV.4.3: the orbit space M*
CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean IV.5.2–IV.5.4: reduction
CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean IV.7.1, IV.7.2: nonprincipal orbits
CompactTransformationGroups/ChapterIV/CodimensionOne.lean    IV.8.1: codimension one
CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean IV.8.2: mapping cylinders
CompactTransformationGroups/ChapterIV/CodimensionTwo.lean    IV.8.3: codimension two
CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean IV.8.4: corners of ∂M*
CompactTransformationGroups/ChapterIV/ActionsOnTori.lean     IV.9.2–IV.9.5: actions on tori
CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean IV.10.1–IV.10.5: orbit types
CompactTransformationGroups/ChapterV/Collaring.lean          V.1.1–V.1.5: collaring
CompactTransformationGroups/ChapterV/ComplementaryDimension.lean V.2.1: complementary dimension
CompactTransformationGroups/ChapterV/Reductions.lean         V.3.1, V.3.2, V.4.3: reductions
CompactTransformationGroups/ChapterV/ReductionHomotopy.lean  V.3.3: homotopies of reductions
CompactTransformationGroups/ChapterV/Straightening.lean      V.4.1: the Straightening Lemma
CompactTransformationGroups/ChapterV/TubeTheorem.lean        V.4.2, Section V.5: the Tube Theorem
CompactTransformationGroups/ChapterV/Brieskorn.lean          V.9.1, V.9.4, V.9.5: Brieskorn varieties
CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean   V.10.1, V.11.3: O(n)-spaces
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
