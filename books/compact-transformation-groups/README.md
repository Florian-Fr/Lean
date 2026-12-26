# Introduction to Compact Transformation Groups

> G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
> Academic Press, New York and London, 1972; Library of Congress Catalog Card Number 75-180794.

Results of Chapters 0–VII of the book, stated in the book's form and named by its numbering with
Roman chapter numerals (`theorem_III_5_1` is Theorem III.5.1); the proofs are in the shared library.
The formalization covers topological groups, the Haar integral, approximation by representations,
the matrix exponential and the classical groups, compact Lie groups as closed subgroups of
orthogonal groups, connected abelian Lie groups, maximal tori and the Euler characteristics of `G/T`
and `G/N(T)`, the structure theorem for compact connected Lie groups, and Weyl's theorem on the
universal covering group of a compact semisimple Lie group (Chapter 0, Sections 1–6), group actions,
orbit spaces and homogeneous spaces (Chapter I, Sections 1–4), the `O(n)`-spaces `Σ_k^{2n−1}`
(Chapter I, Section 7), actions on disks and euclidean spaces with a fixed point set of a given
homotopy type (Chapter I, Section 8), covering actions (Chapter I, Section 9), fiber bundles with
structure group and associated bundles, twisted products, tubes and slices, the existence of tubes
for compact Lie groups and `G`-spaces with one orbit type (Chapter II, Sections 1–5), path lifting
in orbit spaces, the covering homotopy theorem of Palais and conical orbit structures (Chapter II,
Sections 6–8), extension theorems for maps into polyhedra and associated bundles, universal
`G`-spaces and their classifying orbit spaces (Chapter II, Section 9), Mostow's theorem on
equivariant embeddings in orthogonal representations (Chapter II, Section 10), and the homological
theory of finite group actions on simplicial complexes (Chapter III, Sections 1–5): regular
`G`-complexes, the transfer, the Smith sequences, Floyd's theorems, Smith's theorems on homology
spheres and disks, and acyclic orbit spaces, with their topological forms in singular homology and
the fixed-point theorem for `p`-groups, `G`-coverings, their nerves and the Čech cohomology of fixed
point sets and orbit spaces (Chapter III, Section 6), Smith theory in Čech cohomology for finitistic
spaces: the transfer, the Smith sequences, Floyd's theorems, Smith's theorems for `p`-groups,
acyclic orbit spaces and the vanishing of the cohomology of orbit spaces, with the orbit spaces of
products of free actions (Chapter III, Section 7), free actions on Čech cohomology spheres, the
compact Lie groups acting freely on spheres and free involutions on spheres (Chapter III, Section
8), Newman's theorem (Chapter III, Section 9), fixed sets of toral actions, the Smith–Gysin sequence
of circle actions, powers of classes on finitistic spaces, vanishing and finite generation for
circle actions, the rational Floyd theorems and Borel's formula (Chapter III, Section 10), and
locally smooth actions with the principal orbit theorem, the finiteness of orbit types of toral
actions on mod `p` acyclic manifolds and the acyclicity of their fixed sets, the dimensions of the
orbit-type strata and the manifold part of the orbit space, actions with orbits of codimension one
or two (Chapter IV, Sections 1, 3, 4 and 8), orientation in Čech cohomology with fixed sets of maps
of prime period and of involutions on cohomology spheres, orientability of orbits, the absence of
special exceptional orbits and the reduction to finite principal isotropy groups (Chapter IV,
Sections 2–5), the actions with one orbit type on spheres (Chapter IV, Section 6), the connectedness
of the nonprincipal orbits on acyclic manifolds and its compact components (Chapter IV, Section 7),
actions of compact Lie groups on tori, which are tori and act as products (Chapter IV, Section 9),
the finiteness of the number of orbit types on orientable manifolds of finite type (Chapter IV,
Section 10), the collaring theorem and the homotopy type of manifolds (Chapter V, Section 1), the
complementary dimension theorem with its converse (Chapter V, Section 2), reductions of structure
groups, the Straightening Lemma, the Tube Theorem and equivariant maps of homogeneous spaces
(Chapter V, Sections 3 and 4), the First and Second Classification Theorems, self-equivalences, and
the classification of the `O(n)`-spaces over `D²` by the spaces `Σ_k^{2n−1}` and the homology of
lens spaces (Chapter V, Sections 5–7), equivariant plumbing along the graphs `A_k` and along trees,
with the graph `E₈` (Chapter V, Section 8), and Brieskorn varieties as integral cohomology spheres
and as the spaces `Σ_k^{2n−1}`, the deletion of fixed sets, the classification of the `O(n)`-spaces
with three orbit types over contractible manifolds by means of Alexander duality, the fixed sets of
`O(n)`-spaces and the cohomology of knot manifolds (Chapter V, Sections 9–11), and for smooth
actions invariant tubular neighborhoods and their uniqueness, the integration of isotopies to
equivariant isotopies, equivariant smooth approximation, and Whitney's theorem on even functions
with the functional structures of certain orbit spaces (Chapter VI, Sections 1–5), smooth structures
on special `G`-manifolds (Chapter VI, Section 6), `O(n)`-knot manifolds (Chapter VI, Section 7),
groups of smooth involutions on spheres and elements of infinite order given by Brieskorn manifolds
(Chapter VI, Section 8), semifree circle actions on disks and homotopy spheres and the index as an
invariant of such an action (Chapter VI, Section 9), the exact sequence of the equivariant K-theory
of a suspension and the representations at two fixed points of actions of compact Lie groups
(Chapter VI, Sections 10 and 11), and the equivariant Čech cohomology of actions of groups of prime
order and of the circle with its localization at the fixed point set, the Leray–Hirsch theorem, and
the fixed sets on cohomology projective spaces, on Poincaré duality spaces and on products of two
spheres, with the Steenrod squares and the reduced powers, the theorem on involutions of Section
VII.7 and the equivariant maps of spheres of Section VII.11 (Chapter VII). All 165 numbered results
of Chapters 0–III are formalized, all 56 of Chapter IV (Theorem IV.2.1 for solvable groups), 40 of
the 41 of Chapter V, with one more in part, all 49 of Chapter VI, and all 41 of Chapter VII; the
rest is listed under "Not formalized". Some statements are formalized in a precise reading or a more
general form, as explained under "Differences from the book". Page numbers are those of the 1972
edition.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CompactTransformationGroups`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

### Chapter 0

Chapter 0: 41 of 41 numbered results; the facts (a)–(c) of Section 0.4 are under "Beyond the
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
| Theorem 0.6.9, `G ≅ (T₀ × G₁ × ⋯ × G_k)/K` for a compact connected Lie group `G` | `theorem_0_6_9` | [`Chapter0Section6Structure.lean`](CompactTransformationGroups/Chapter0Section6Structure.lean) |
| p. 29, the Lie algebra is the sum of its centre and simple ideals `𝔤ᵢ` (used for Theorem 0.6.9) | `theorem_0_6_9_lieAlgebra` | [`Chapter0Section6Structure.lean`](CompactTransformationGroups/Chapter0Section6Structure.lean) |
| Theorem 0.6.10, the universal covering group of a compact semisimple Lie group is compact (Weyl) | `theorem_0_6_10`, `theorem_0_6_10_finite_center` | [`Chapter0Section6Weyl.lean`](CompactTransformationGroups/Chapter0Section6Weyl.lean) |

### Chapter I

Chapter I: 21 of 21 numbered results and, from Section I.7, the spaces `Σ_k^{2n−1}` with their
equivalences for `k = 0`, `k = 1` and `±k`, their fixed sets, isotropy groups and orbit space, their
homology, and the actions that are not orthogonal (pp. 50–55); Exercises 1–13 of Chapter I are under
"Beyond the numbered results".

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
| Section I.7, `φ(x, y) = (θ_x(y), x)` and its powers are equivariant (p. 50) | `remark_I_7_phi` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, `Σ_0^{2n−1} ≈ S^{n−1} × Sⁿ` (p. 50) | `remark_I_7_sigma_zero` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, `Σ_{−k}^{2n−1} ≈ Σ_k^{2n−1}` (p. 50) | `remark_I_7_sigma_neg` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, `Σ_1^{2n−1} ≈ S^{2n−1}` (p. 51) | `remark_I_7_sigma_one` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, the fixed sets `F(H, Σ_k^{2n−1}) = Σ_k^{2r−1}` (p. 53) | `remark_I_7_fixed` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, `F(O(n − 2), Σ_k^{2n−1}) = Σ_k^3` and `F(O(n − 1), Σ_k^{2n−1}) = Σ_k^1` (p. 55) | `remark_I_7_fixed_orthogonal` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, the isotropy groups of `Σ_k^{2n−1}` (p. 54) | `remark_I_7_isotropy` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, the cross section `(*) × D²₊` (pp. 54–55) | `remark_I_7_crossSection` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, `Σ_k^{2n−1}/O(n) ≈ D²` (p. 55) | `remark_I_7_orbitSpace` | [`ChapterISigmaSpaces.lean`](CompactTransformationGroups/ChapterISigmaSpaces.lean) |
| Section I.7, the equivariant maps `θ : S^{n−1} → O(n)` (p. 50) | `remark_I_7_theta` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, the matrix of `φ_*` and of its powers (p. 51) | `remark_I_7_phi_homology`, `remark_I_7_phi_homology_powers` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, the homology of `Σ_k^{4m−1}`, `k ≠ 0` (p. 52) | `remark_I_7_homology_even` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, the homology of `Σ_{2i}^{4m+1}` (p. 52) | `remark_I_7_homology_odd_even` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, `Σ_{2i+1}^{4m+1}` is a homology sphere (p. 52) | `remark_I_7_homology_odd_odd` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, `Σ_k^{4m+1} ≈ S^{4m+1}` for odd `k` (p. 52) | `remark_I_7_homeomorphic_sphere` | [`HomotopySpheres.lean`](CompactTransformationGroups/ChapterV/HomotopySpheres.lean) |
| Section I.7, the homology of `Σ_0^{2n−1}` | `remark_I_7_homology_zero` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, `Σ_k^{2n−1}` is simply connected for `n ≥ 3` (p. 52) | `remark_I_7_simplyConnected` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, the `O(n)`-action on `Σ_k^{2n−1}` is orthogonal only for `k = ±1` (pp. 52–54) | `remark_I_7_not_orthogonal` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, the restrictions to `O(r)` and `SO(r)` are not orthogonal (p. 54) | `remark_I_7_not_orthogonal_restrict` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, the `O(3)`-actions on `S⁵` with `F(O(1), S⁵) ≈ L(k, 1)` (pp. 53–54) | `remark_I_7_five_sphere` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Section I.7, `Σ_k^1` (p. 55) | `remark_I_7_sigma_one_dim` | [`ChapterISigmaHomology.lean`](CompactTransformationGroups/ChapterISigmaHomology.lean) |
| Theorem I.8.1, actions of the icosahedral group on `Dⁿ` with a fixed point set of the homotopy type of a given finite complex, or empty | `theorem_I_8_1`, `theorem_I_8_1_empty` | [`ChapterIEuclideanActions.lean`](CompactTransformationGroups/ChapterIEuclideanActions.lean) |
| Theorem I.8.2, a compact acyclic finite-dimensional space with a homeomorphism of period `r` without fixed points, `r` not a prime power | `theorem_I_8_2` | [`ChapterIAcyclic.lean`](CompactTransformationGroups/ChapterIAcyclic.lean) |
| Theorem I.8.3, homeomorphisms of `ℝⁿ` of period `r`, `r` not a prime power, with a fixed point set of the homotopy type of a given finite complex, or empty | `theorem_I_8_3`, `theorem_I_8_3_empty` | [`ChapterIEuclideanActions.lean`](CompactTransformationGroups/ChapterIEuclideanActions.lean) |
| Theorem I.8.4, actions of a compact connected nonabelian Lie group on `ℝⁿ` with a fixed point set of the homotopy type of a given finite complex, or empty | `theorem_I_8_4`, `theorem_I_8_4_empty` | [`ChapterIEuclideanActions.lean`](CompactTransformationGroups/ChapterIEuclideanActions.lean) |
| Theorem I.9.1, covering actions of a covering group | `theorem_I_9_1`, `theorem_I_9_1_unique`, `theorem_I_9_1_kernel`, `theorem_I_9_1_finite`, `theorem_I_9_1_stationary` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Theorem I.9.2, lifting an action with a stationary point | `theorem_I_9_2`, `theorem_I_9_2_unique` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Theorem I.9.3, lifting an action to a regular covering | `theorem_I_9_3`, `theorem_I_9_3_exact` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Corollary I.9.4, the orientable double covering | `corollary_I_9_4_cover` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |
| Corollary I.9.4, the covering action by orientation preserving homeomorphisms | `corollary_I_9_4`, `corollary_I_9_4_unique` | [`ChapterISection9.lean`](CompactTransformationGroups/ChapterISection9.lean) |

**Not formalized:**

* From Section I.7: the remark on the other choices of `θ` (p. 50), and the remarks on
  differentiable structures. `Σ_k^3 ≈ L(k, 1)` (p. 53) is under Chapter V.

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

Chapter III: 50 of 50 numbered results, Definitions III.1.2 and III.3.2, the displays (2.2), (2.3),
(2.5), (2.6), (3.4)–(3.10) and (5.3), the displays (7.1), (7.5), (7.6) and (7.8) in Čech cohomology,
the displays (10.5) and (10.6), the remarks after (5.3), after Theorem III.7.11 (for disks) and
after Theorem III.10.12 (stationary points), the cohomology diagrams of (3.6) and (3.7) on p. 144,
the remark on p. 143 on (3.8), Theorem III.2.4 in cohomology and the composition of transfers (p.
121), the remark on p. 126 on contiguous maps, Theorems III.4.1, III.4.3, III.5.1 and III.5.2 in
cohomology, the statement after Lemma III.6.4, the remark after Proposition III.6.5, the remark on
p. 141 for Theorem III.6.7, the remark on p. 148 on the infinite sphere `S^∞` and its joins
`S^∞ * K`, the remark on p. 148 for even `n` in Čech cohomology and for compact Lie groups, the
remark on p. 162 on `μ^*`, and the two statements on realizations of p. 117 (see "Differences from
the book").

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
| Remark after (5.3), the isomorphism is the same for `ρ = σ` and `ρ = τ` (pp. 130–131) | `remark_III_5_3` | [`SmithRemarks.lean`](CompactTransformationGroups/ChapterIII/SmithRemarks.lean) |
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
| The cohomology diagrams induced by (3.6) and (3.7) in Section III.7 (p. 144) | `diagram_III_7_3_6`, `diagram_III_7_3_7` | [`SmithRemarks.lean`](CompactTransformationGroups/ChapterIII/SmithRemarks.lean) |
| Remark after Theorem III.7.11, explicit isomorphisms, for disks (p. 145) | `remark_III_7_11`, `remark_III_7_11_top` | [`SmithRemarks.lean`](CompactTransformationGroups/ChapterIII/SmithRemarks.lean) |
| Theorem III.7.12, acyclic orbit spaces in Čech cohomology | `theorem_III_7_12` | [`CechAcyclic.lean`](CompactTransformationGroups/ChapterIII/CechAcyclic.lean) |
| Theorem III.7.13, vanishing of the Čech cohomology of orbit spaces | `theorem_III_7_13` | [`CechQuotientVanishing.lean`](CompactTransformationGroups/ChapterIII/CechQuotientVanishing.lean) |
| Corollary III.7.14, maps of orbit spaces inducing isomorphisms in low degrees | `corollary_III_7_14` | [`CechOrbitMaps.lean`](CompactTransformationGroups/ChapterIII/CechOrbitMaps.lean) |
| Corollary III.7.15, the orbit spaces `X/G` and `Y/G` of free actions agree in low degrees | `corollary_III_7_15` | [`ProductOrbits.lean`](CompactTransformationGroups/ChapterIII/ProductOrbits.lean) |
| Theorem III.8.1, `ℤ_p ⊕ ℤ_p` does not act freely on a finitistic mod `p` cohomology sphere | `theorem_III_8_1` | [`CechFreeActions.lean`](CompactTransformationGroups/ChapterIII/CechFreeActions.lean) |
| Theorem III.8.2, groups acting freely on a finitistic integral cohomology sphere | `theorem_III_8_2` | [`CechFreeActions.lean`](CompactTransformationGroups/ChapterIII/CechFreeActions.lean) |
| The remark on p. 148 for finite groups and even `n`, in Čech cohomology | `remark_III_8_even_cech` | [`CechFreeActions.lean`](CompactTransformationGroups/ChapterIII/CechFreeActions.lean) |
| Theorem III.8.3, elements of order `2` of a group acting freely on `Sⁿ` are central | `theorem_III_8_3` | [`FreeInvolutions.lean`](CompactTransformationGroups/ChapterIII/FreeInvolutions.lean) |
| Theorem III.8.4, a map commuting with no point of a free involution of `Sⁿ` has even degree | `theorem_III_8_4` | [`FreeInvolutions.lean`](CompactTransformationGroups/ChapterIII/FreeInvolutions.lean) |
| Theorem III.8.5, a compact Lie group of positive dimension acting freely on a sphere is `S¹`, `N(S¹)` or `S³`, up to isomorphism | `theorem_III_8_5` | [`RankOne.lean`](CompactTransformationGroups/ChapterIII/RankOne.lean) |
| The remark on p. 148 for compact Lie groups and even `n` | `remark_III_8_even_lie` | [`RankOne.lean`](CompactTransformationGroups/ChapterIII/RankOne.lean) |
| The remark after Corollary III.7.15 (p. 148): `S^∞` is contractible and acyclic, and with its free antipodal involution not finitistic | `remark_III_7_15_contractible`, `remark_III_7_15_acyclic`, `remark_III_7_15_finitistic` | [`FreeInvolutions.lean`](CompactTransformationGroups/ChapterIII/FreeInvolutions.lean) |
| The remark on p. 148: the involution on `S^∞ * K`, a contractible space with fixed set `K` | `remark_III_7_15_join` | [`InfiniteSphereJoin.lean`](CompactTransformationGroups/ChapterIII/InfiniteSphereJoin.lean) |
| The remark on p. 148: the involution on `(S^∞ * K) × Sⁿ`, homotopy equivalent to `Sⁿ`, with fixed set `K × Sⁿ` | `remark_III_7_15_join_prod` | [`InfiniteSphereJoin.lean`](CompactTransformationGroups/ChapterIII/InfiniteSphereJoin.lean) |
| The remark on p. 148: these spaces are not finitistic | `remark_III_7_15_join_finitistic` | [`InfiniteSphereJoin.lean`](CompactTransformationGroups/ChapterIII/InfiniteSphereJoin.lean) |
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
| Lemma III.10.4, no assumption on `X*` | `lemma_III_10_4_paracompact`, `lemma_III_10_4_rational_paracompact` | [`SmithGysinParacompact.lean`](CompactTransformationGroups/ChapterIII/SmithGysinParacompact.lean) |
| (10.5), (10.6) and the remark on `μ^*`, no assumption on `X*` | `equation_III_10_5_paracompact`, `equation_III_10_5_rational_paracompact`, `equation_III_10_6_paracompact`, `remark_III_10_5_paracompact` | [`SmithGysinParacompact.lean`](CompactTransformationGroups/ChapterIII/SmithGysinParacompact.lean) |
| (10.6), the Smith–Gysin sequence of a pair | `equation_III_10_6` | [`SmithGysin.lean`](CompactTransformationGroups/ChapterIII/SmithGysin.lean) |
| Lemma III.10.4 relative to `A` and (10.6), rational coefficients (p. 162) | `lemma_III_10_4_rational_relative`, `equation_III_10_6_rational` | [`SmithRemarks.lean`](CompactTransformationGroups/ChapterIII/SmithRemarks.lean) |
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
| Remark after Theorem III.10.12, Borel's formula with stationary points (p. 165) | `remark_III_10_12` | [`SmithRemarks.lean`](CompactTransformationGroups/ChapterIII/SmithRemarks.lean) |
| Remark after Theorem III.10.12, Borel's formula for `(ℤ_p)ᵏ` and for mod `p` disks (p. 165) | `remark_III_10_12_elementary`, `remark_III_10_12_elementary_of_pow_eq_one`, `remark_III_10_12_elementary_disk` | [`ElementaryBorelFormula.lean`](CompactTransformationGroups/ChapterIII/ElementaryBorelFormula.lean) |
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
* In Section III.7: the homology diagrams induced by (3.6) and (3.7) (p. 144), the remark after
  Theorem III.7.11 on explicit isomorphisms for spheres, the Example after Theorem III.7.12, and the
  remarks of pp. 147–148 other than the examples `S^∞`, `S^∞ * K` and `(S^∞ * K) × Sⁿ`.

### Chapter IV

Chapter IV: 56 of 56 numbered results (Theorem IV.2.1 for solvable groups), the remarks of pp.
170–172 on locally smooth actions, the mod `p` form of Corollary IV.1.5, forms of Corollary IV.1.5
and Theorems IV.2.6, IV.4.4, IV.4.6, IV.7.2, IV.8.5 and IV.8.6 in singular (co)homology, the display
(3.10) of Section IV.3, the discussion of pp. 204–205 on orbits of codimension one, the remark after
Theorem IV.8.1, the sentence after Proposition IV.8.3 on the corners of `∂M*`, the remark after
Proposition IV.3.9 over `ℤ₂` and over `ℤ`, and the freeness part of Theorem IV.9.3 on its own.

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
| Corollary IV.1.5 in singular cohomology, over `ℤ` and mod `p` | `corollary_IV_1_5_singular`, `corollary_IV_1_5_mod_singular` | [`SingularForms.lean`](CompactTransformationGroups/ChapterIV/SingularForms.lean) |
| Theorem IV.2.1, groups of odd order (solvable) | `theorem_IV_2_1` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Theorem IV.2.1, tori | `theorem_IV_2_1_torus` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Theorem IV.2.2, `M^G` is homologous to zero mod `p` in `M*` | `theorem_IV_2_2` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Corollary IV.2.3, no action of `ℤ_p` with exactly one fixed point | `corollary_IV_2_3` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Corollary IV.2.4, an involution with isolated fixed points has an even number of them | `corollary_IV_2_4` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Corollary IV.2.5 | `corollary_IV_2_5` | [`FixedPointSets.lean`](CompactTransformationGroups/ChapterIV/FixedPointSets.lean) |
| Theorem IV.2.6, the fixed set of an involution on an integral cohomology `n`-sphere, of dimension `n − 1` | `theorem_IV_2_6` | [`TopDegree.lean`](CompactTransformationGroups/ChapterIV/TopDegree.lean) |
| Theorem IV.2.6 in singular cohomology | `theorem_IV_2_6_singular` | [`SingularForms.lean`](CompactTransformationGroups/ChapterIV/SingularForms.lean) |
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
| Theorem IV.4.4, `H₁(M* − C*; ℤ₂) = 0` and `M* − C*` is orientable when `H₁(M; ℤ₂) = 0` and all orbits are connected | `theorem_IV_4_4`, `theorem_IV_4_4_singular` | [`OrientableOrbits.lean`](CompactTransformationGroups/ChapterIV/OrientableOrbits.lean) |
| Corollary IV.4.5, the orbits of maximal dimension are orientable | `corollary_IV_4_5`, `corollary_IV_4_5_singular` | [`OrientableOrbits.lean`](CompactTransformationGroups/ChapterIV/OrientableOrbits.lean) |
| Theorem IV.4.6, `M* − C*` is an orientable manifold with boundary and `H₁(M* − C*; ℤ₂) = 0`, with `dim C* ≤ n − d − 4` | `theorem_IV_4_6`, `theorem_IV_4_6_singular` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| Corollary IV.4.7, `M*` is a simply connected 3-manifold with or without boundary | `corollary_IV_4_7` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| pp. 204–205, for `n = d + 1`: `M*` is a `1`-manifold with boundary whose interior is the image of the principal orbits | `remark_IV_8_boundary` | [`CodimensionOne.lean`](CompactTransformationGroups/ChapterIV/CodimensionOne.lean) |
| Theorem IV.8.1 | `theorem_IV_8_1` | [`CodimensionOne.lean`](CompactTransformationGroups/ChapterIV/CodimensionOne.lean) |
| Remark after Theorem IV.8.1, `G ×_K D` is the mapping cylinder of `G/H → G/K` (p. 206) | `remark_IV_8_cylinder` | [`CodimensionOneCompact.lean`](CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean) |
| Theorem IV.8.2 | `theorem_IV_8_2` | [`CodimensionOneCompact.lean`](CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean) |
| Proposition IV.8.3, `∂M* = B* ∪ cl(SE*)` | `proposition_IV_8_3` | [`CodimensionTwo.lean`](CompactTransformationGroups/ChapterIV/CodimensionTwo.lean) |
| p. 207, for `n = d + 2`: the set `C*` of corners of `∂M*` is discrete | `remark_IV_8_corners` | [`CodimensionTwoCorners.lean`](CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean) |
| Lemma IV.8.4 | `lemma_IV_8_4` | [`CodimensionTwoCorners.lean`](CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean) |
| Theorem IV.8.5, actions on acyclic manifolds with orbits of codimension two are orthogonal actions on `ℝⁿ` | `theorem_IV_8_5`, `theorem_IV_8_5_singular` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| Theorem IV.8.6, `E* = ∅` and `M*` is a 2-disk with boundary `B*` | `theorem_IV_8_6`, `theorem_IV_8_6_singular` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| Theorem IV.8.7 (i), no special exceptional orbits if `H₁(M; ℤ)` has no 2-torsion | `theorem_IV_8_7_i` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| Theorem IV.8.7 (ii), the rank of `H₁(M; ℤ)` is `dim H₁(M*; ℤ₂)` and its torsion subgroup is `⨁ ℤ/kᵢ` over the exceptional orbits `Qᵢ` | `theorem_IV_8_7_ii` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| Theorem IV.8.7, the remark in the statement: `H₁(P; ℤ) → H₁(M; ℤ)` is trivial if `H₁(Q; ℤ) = 0` for some orbit `Q`, for example if `M^G ≠ ∅` | `theorem_IV_8_7_remark`, `theorem_IV_8_7_remark_fixedPoints` | [`SurfaceOrbitSpaces.lean`](CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean) |
| Lemma IV.5.1 | `lemma_IV_5_1` | [`LocallySmooth.lean`](CompactTransformationGroups/ChapterIV/LocallySmooth.lean) |
| Theorem IV.5.2, `M₀^T/N(T) ≅ M/G`, matching principal orbits | `theorem_IV_5_2`, `theorem_IV_5_2_homeomorph`, `theorem_IV_5_2_isPrincipalOrbit` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Theorem IV.5.3, `dim M^{T'} ≤ n − d − r` | `theorem_IV_5_3` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Theorem IV.5.3 for rational homology spheres with `M^{T'} = ∅` | `theorem_IV_5_3_sphere` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Corollary IV.5.4 | `corollary_IV_5_4`, `corollary_IV_5_4_manifold` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| In the proof of Corollary IV.5.4: an effective action is effective on `G/H` | `corollary_IV_5_4_faithfulSMul` | [`FinitePrincipalIsotropy.lean`](CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean) |
| Theorem IV.6.1, one orbit type on a simply connected (second countable) rational homology `n`-sphere | `theorem_IV_6_1` | [`OneOrbitTypeSpheres.lean`](CompactTransformationGroups/ChapterIV/OneOrbitTypeSpheres.lean) |
| Theorem IV.6.2, one orbit type on `Sⁿ` | `theorem_IV_6_2` | [`OneOrbitTypeSpheres.lean`](CompactTransformationGroups/ChapterIV/OneOrbitTypeSpheres.lean) |
| Corollary IV.6.3, precisely two orbit types near an orbit | `corollary_IV_6_3` | [`OneOrbitTypeSpheres.lean`](CompactTransformationGroups/ChapterIV/OneOrbitTypeSpheres.lean) |
| Lemma IV.7.1, a `p`-group is conjugate into `N(T′)` | `lemma_IV_7_1` | [`NonprincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean) |
| Theorem IV.7.2, `B ∪ E` is connected | `theorem_IV_7_2` | [`NonprincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean) |
| Theorem IV.7.2 in singular cohomology | `theorem_IV_7_2_singular` | [`SingularForms.lean`](CompactTransformationGroups/ChapterIV/SingularForms.lean) |
| Theorem IV.7.3, compact components of `B ∪ E` | `theorem_IV_7_3` | [`OneOrbitTypeSpheres.lean`](CompactTransformationGroups/ChapterIV/OneOrbitTypeSpheres.lean) |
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
* The printed singular hypotheses of Theorem IV.3.12 (`H₁(M; ℤ₂) = 0`) and of Section IV.10 (finite
  type): the statements use their Čech forms. Čech and singular cohomology agree on second countable
  manifolds (`TopComb.Cech.isIso_cechToSingular_of_chartedSpace`), but the hypothesis of Theorem
  IV.3.12 is stated in the form it takes after Poincaré duality with `ℤ₂` coefficients for
  nonorientable manifolds, which is not formalized. Keeping the Čech forms is confirmed by the
  maintainer.

### Chapter V

Chapter V: 40 of 41 numbered results and one more in part (Theorem V.11.4), the remarks of pp. 234
and 236–237 on reductions and on T- and S-equivalences, the remark after Theorem V.3.1, the remark
after Proposition V.4.3, the spaces `W(ρ, σ, ψ)` of Section V.5 with their homotopy invariance, and
the statements of pp. 53, 260 and 275 on `Σ_k^3` and on `W_k^{2n−1}` over `D²` (see "Differences
from the book").

| Book | Lean | File |
| --- | --- | --- |
| Lemma V.1.1, a homeomorphism of structured spaces made the identity near `U × 0` | `lemma_V_1_1` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Lemma V.1.2, a collar made to agree with another one near an overlap | `lemma_V_1_2` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Lemma V.1.3, collars of a union of two open sets | `lemma_V_1_3` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Theorem V.1.4, a locally collared closed set of a paracompact space is collared | `theorem_V_1_4` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Theorem V.1.5, the equivariant collaring theorem | `theorem_V_1_5` | [`Collaring.lean`](CompactTransformationGroups/ChapterV/Collaring.lean) |
| Theorem V.1.6, manifolds have the homotopy type of a CW complex | `theorem_V_1_6`, `theorem_V_1_6_boundary` | [`CWType.lean`](CompactTransformationGroups/ChapterV/CWType.lean) |
| Theorem V.2.1(a), the nonfixed orbits are principal and equivalent to `Sᵈ` with an orthogonal action | `theorem_V_2_1_a` | [`ComplementaryDimension.lean`](CompactTransformationGroups/ChapterV/ComplementaryDimension.lean) |
| Theorem V.2.1(b), `M^G` is an integral Čech cohomology `(n − d − 1)`-sphere | `theorem_V_2_1_b` | [`ComplementaryDimension.lean`](CompactTransformationGroups/ChapterV/ComplementaryDimension.lean) |
| Theorem V.2.1(c), `M*` is an acyclic `(n − d)`-manifold with boundary `(M^G)*` | `theorem_V_2_1_c` | [`CWType.lean`](CompactTransformationGroups/ChapterV/CWType.lean) |
| Theorem V.2.1(d), the orbit map has a cross section in `M^H` | `theorem_V_2_1_d` | [`CWType.lean`](CompactTransformationGroups/ChapterV/CWType.lean) |
| Theorem V.2.1, the correspondence between actions and acyclic manifolds with boundary | `theorem_V_2_1_correspondence`, `theorem_V_2_1_isComplementaryAction` | [`CWType.lean`](CompactTransformationGroups/ChapterV/CWType.lean) |
| Theorem V.2.1, `M` is simply connected if and only if `M*` is, and then `M*` is contractible | `theorem_V_2_1_simplyConnected` | [`CWType.lean`](CompactTransformationGroups/ChapterV/CWType.lean) |
| Theorem V.2.1 for `n − d − 1 = 0`, (a)–(d) | `theorem_V_2_1_zero` | [`Remarks.lean`](CompactTransformationGroups/ChapterV/Remarks.lean) |
| Theorem V.2.1 for `n − d − 1 = 0`, `M` is the unit sphere of `ℝᵈ⁺¹ × ℝ`; uniqueness; simple connectivity | `theorem_V_2_1_zero_classification`, `theorem_V_2_1_zero_unique`, `theorem_V_2_1_zero_simplyConnected` | [`Remarks.lean`](CompactTransformationGroups/ChapterV/Remarks.lean) |
| Compact contractible `k`-manifolds with boundary `S^{k−1}` are balls, `k ≠ 3, 4` (p. 232) | `remark_V_2_ball` | [`LinearActions.lean`](CompactTransformationGroups/ChapterV/LinearActions.lean) |
| The boundary of a compact contractible `k`-manifold, `k > 5`, is `S^{k−1}` if and only if it is simply connected (p. 232) | `remark_V_2_boundary` | [`LinearActions.lean`](CompactTransformationGroups/ChapterV/LinearActions.lean) |
| Corollary V.2.2, the action is equivalent to an orthogonal action if and only if `M^G ≈ S^{n−d−1}` | `corollary_V_2_2` | [`LinearActions.lean`](CompactTransformationGroups/ChapterV/LinearActions.lean) |
| Corollary V.2.2, for `n − d − 1 ≥ 5`, `M^G ≈ S^{n−d−1}` if and only if `M^G` is simply connected | `corollary_V_2_2_simplyConnected` | [`LinearActions.lean`](CompactTransformationGroups/ChapterV/LinearActions.lean) |
| Corollary V.2.2, for `n − d ≥ 5` the action embeds in an orthogonal action on `Sⁿ⁺¹` | `corollary_V_2_2_embedding` | [`LinearActions.lean`](CompactTransformationGroups/ChapterV/LinearActions.lean) |
| Corollary V.2.3, circle actions on homotopy `n`-spheres with `M^G ≈ S^{n−2}`, `n ≠ 4, 5` | `corollary_V_2_3` | [`LinearActions.lean`](CompactTransformationGroups/ChapterV/LinearActions.lean) |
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
| Theorem V.5.1, the First Classification Theorem | `theorem_V_5_1`, `theorem_V_5_1_surjective`, `theorem_V_5_1_surjective_pieces`, `theorem_V_5_1_equivalent_iff` | [`FirstClassification.lean`](CompactTransformationGroups/ChapterV/FirstClassification.lean) |
| Theorem V.5.1, `W(ρ, σ, ψ)` has regular bundle `ρ` and singular bundle `σ` | `theorem_V_5_1_bundles` | [`FirstClassification.lean`](CompactTransformationGroups/ChapterV/FirstClassification.lean) |
| Example V.5.2, classification: `U(n)`-spaces over `D³` with orbit types `U(n)/U(n − 1)` over `S²` and `U(n)/U(n − 2)` inside are equivalent if and only if their classes `c₁` agree | `example_V_5_2_classification` | [`PlumbingOne.lean`](CompactTransformationGroups/ChapterV/PlumbingOne.lean) |
| Example V.5.2, the linear action of `U(n)` on `S^{4n−1}` with `c₁ = 1`, and the reflection of `D³` | `example_V_5_2_linear`, `example_V_5_2_reflection` | [`Plumbing.lean`](CompactTransformationGroups/ChapterV/Plumbing.lean) |
| Example V.5.2, `Ȟ²(W^T; ℤ) ≅ ℤ_k`, `k = ∣c₁∣`, and the homology spheres among the spaces `W` | `example_V_5_2_fixed_torus`, `example_V_5_2_homology_spheres` | [`Plumbing.lean`](CompactTransformationGroups/ChapterV/Plumbing.lean) |
| Example V.5.2, `N(H)/H ≅ U(2)`, `N(K)/K ≅ U(1)`, and one equivariant map `G/H → G/K` up to equivalence | `example_V_5_2_homogeneous` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Example V.5.2, the spaces `W` are `(4n−1)`-manifolds with locally smooth action, and every integer is a class `c₁` | `example_V_5_2_manifold`, `example_V_5_2_realization` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Example V.5.2, `W^T → S²` is the principal circle bundle of `σ`, and `W^T` is a 3-sphere exactly for `c₁ = ±1` | `example_V_5_2_torus_bundle`, `example_V_5_2_torus_sphere` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Example V.5.2, `Sp(n)` over `D⁵`: the linear action on `S^{8n−1}`, the groups, and the manifolds | `example_V_5_2_quaternionic_linear`, `example_V_5_2_quaternionic_homogeneous`, `example_V_5_2_quaternionic_manifold` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Example V.5.2, `Sp(n)` over `D⁵`: classification by the class in `ℤ`, the reflection, the fixed set of the torus, and the homology spheres | `example_V_5_2_quaternionic_classification`, `example_V_5_2_quaternionic_reflection`, `example_V_5_2_quaternionic_torus`, `example_V_5_2_quaternionic_homology_spheres` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Theorem V.6.1, the Second Classification Theorem | `theorem_V_6_1` | [`SecondClassification.lean`](CompactTransformationGroups/ChapterV/SecondClassification.lean) |
| Corollary V.6.2, the classification over a contractible `X`, for a fixed `ρ` | `corollary_V_6_2` | [`SecondClassification.lean`](CompactTransformationGroups/ChapterV/SecondClassification.lean) |
| Example V.6.3, first half: the invariant in `ℤ₊` by the degree, in general and for the `O(n)`-spaces over `D²` | `example_V_6_3_invariant`, `example_V_6_3`, `example_V_6_3_orthogonal` | [`SecondClassification.lean`](CompactTransformationGroups/ChapterV/SecondClassification.lean) |
| Example V.6.3, second half: every `O(n)`-space over `D²` is one `Σ_k^{2n−1}`, `k ≥ 0` | `example_V_6_3_sigma` | [`LensClassification.lean`](CompactTransformationGroups/ChapterV/LensClassification.lean) |
| Example V.6.3, the `O(n)`-spaces over `D²` are proper `(2n−1)`-manifolds with locally smooth action, and the invariant of `Σ_k^{2n−1}` is `∣k∣` | `example_V_6_3_manifold`, `example_V_6_3_sigma_invariant` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Example V.6.3, the pull-back along `z ↦ z^k` and the action of `ℤ_k × O(n)` | `example_V_6_3_pullback`, `example_V_6_3_cyclic` | [`TwoOrbitExamples.lean`](CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean) |
| Theorem V.6.4, classification by `H₁` of the fixed set of `O(n − 2)` | `theorem_V_6_4` | [`LensClassification.lean`](CompactTransformationGroups/ChapterV/LensClassification.lean) |
| pp. 53 and 260, `Σ_k^3 ≈ L(k, 1)` and `H₁(Σ_k^3) ≈ ℤ_k` (used for Theorem V.6.4) | `sigmaSpace_three_lensSpace` | [`LensSpaces.lean`](CompactTransformationGroups/ChapterV/LensSpaces.lean) |
| Theorem V.7.1, the self-equivalences of `Y(ρ, (Q, f))` | `theorem_V_7_1` | [`SelfEquivalences.lean`](CompactTransformationGroups/ChapterV/SelfEquivalences.lean) |
| Proposition V.7.2, automorphisms of a trivial `ρ` preserving the reduction | `proposition_V_7_2` | [`SelfEquivalences.lean`](CompactTransformationGroups/ChapterV/SelfEquivalences.lean) |
| Corollary V.7.3, the self-equivalences as `[X₁, B₁; N, S]`, for `ρ` trivialized with `τ` constant and for contractible `X` with `[τ]*` trivial | `corollary_V_7_3`, `corollary_V_7_3_contractible` | [`SelfEquivalences.lean`](CompactTransformationGroups/ChapterV/SelfEquivalences.lean) |
| Example V.7.4, the `O(n)`-spaces `W(φ)` over `D²` and half turns | `example_V_7_4` | [`HalfTurns.lean`](CompactTransformationGroups/ChapterV/HalfTurns.lean) |
| Example V.7.4 over `I`, uniqueness of `S^{n−1} × S^{n−1}` | `example_V_7_4_interval` | [`Remarks.lean`](CompactTransformationGroups/ChapterV/Remarks.lean) |
| Example V.7.4 over `I`, the self-equivalences are `[I, ∂I; N, S]` | `example_V_7_4_interval_selfEquivalences` | [`Remarks.lean`](CompactTransformationGroups/ChapterV/Remarks.lean) |
| Example V.7.5, the self-equivalences of `Σ_k^{2n−1}` over `D²`, `k ≠ 0` | `example_V_7_5_overDisk` | [`SigmaSelfEquivalences.lean`](CompactTransformationGroups/ChapterV/SigmaSelfEquivalences.lean) |
| Example V.7.5, self-equivalences of `Σ_k^{2n−1}` over homeomorphisms of `D²` | `example_V_7_5_reflection` | [`SigmaSelfEquivalences.lean`](CompactTransformationGroups/ChapterV/SigmaSelfEquivalences.lean) |
| Example V.7.5, `Σ_k^{2n−1}` has an orientation reversing self-equivalence if and only if `n` is odd | `example_V_7_5_orientation` | [`SigmaSelfEquivalences.lean`](CompactTransformationGroups/ChapterV/SigmaSelfEquivalences.lean) |
| Section V.8, the plumbing `P^{2n}(A_k)` and its boundary | `plumbing_chain`, `plumbing_boundary`, `plumbing_boundary_one` | [`Plumbing.lean`](CompactTransformationGroups/ChapterV/Plumbing.lean) |
| Theorem V.8.1, the boundary of `P^{2n}(A_k)` is `Σ_{k+1}^{2n−1}`, `k ≥ 1` | `theorem_V_8_1`, `theorem_V_8_1_disk` | [`Plumbing.lean`](CompactTransformationGroups/ChapterV/Plumbing.lean) |
| Theorem V.8.1 for `k = 1`: the unit tangent sphere bundle of `Sⁿ`, the boundary of `P^{2n}(A₁)`, is `Σ_2^{2n−1}` | `theorem_V_8_1_one` | [`PlumbingOne.lean`](CompactTransformationGroups/ChapterV/PlumbingOne.lean) |
| Remark on Theorem V.8.1 (p. 272), `H_{2m−1}(∂P^{4m}(A_k)) ≈ ℤ_{k+1}` | `remark_V_8_1_homology` | [`HomotopySpheres.lean`](CompactTransformationGroups/ChapterV/HomotopySpheres.lean) |
| Remark on Theorem V.8.1 (p. 272), `∂P^{4m+2}(A_k) ≈ S^{4m+1}` for even `k` | `remark_V_8_1_sphere` | [`HomotopySpheres.lean`](CompactTransformationGroups/ChapterV/HomotopySpheres.lean) |
| Section V.8, plumbing `P^{2n}(T)` according to a graph `T`, the action of `O(n − 1)` | `plumbing_tree` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, `P^{2n}(T)` is a `2n`-manifold with boundary; its boundary is a closed `(2n − 1)`-manifold | `plumbing_tree_manifold`, `plumbing_tree_boundary` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, the fixed points of a reflection of `O(n − 1)` on `P^{2n}(T)` are `P^{2(n−1)}(T)` | `plumbing_tree_fixedPoints` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, `∂P^{2n}(T)` is simply connected for a tree `T`, `n ≥ 3` | `plumbing_tree_simplyConnected` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, the cohomology of `P^{2n}(T)` for a tree `T` | `plumbing_tree_cohomology` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, `P^{2n}(T)` is simply connected for a tree `T`, `n ≥ 2` | `plumbing_tree_simplyConnectedSpace` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, the matrix of `P^{2n}(T)` for a tree `T` (p. 271) | `plumbing_tree_matrix` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, the cohomology of `∂P^{2n}(T)`; it is a cohomology sphere if and only if the determinant is `±1` | `plumbing_tree_boundary_cohomology`, `plumbing_tree_determinant` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Section V.8, `∂P^{2n}(E₈)` has the cohomology of `S^{2n−1}`, and is homeomorphic to it for `n ≥ 3` | `plumbing_eEight`, `plumbing_eEight_sphere` | [`PlumbingTrees.lean`](CompactTransformationGroups/ChapterV/PlumbingTrees.lean) |
| Lemma V.9.1, the orbit space `ℂⁿ/O(n)` | `lemma_V_9_1` | [`Brieskorn.lean`](CompactTransformationGroups/ChapterV/Brieskorn.lean) |
| Theorem V.9.2, `Σ_k^{2n−1} ≈ W_k^{2n−1}` | `theorem_V_9_2` | [`LensClassification.lean`](CompactTransformationGroups/ChapterV/LensClassification.lean) |
| p. 275, `W_k^{2n−1}` is an `O(n)`-space over `D²` (used for Theorem V.9.2) | `brieskorn_spaceOver_disk` | [`LensSpaces.lean`](CompactTransformationGroups/ChapterV/LensSpaces.lean) |
| Corollary V.9.3, `W_k^{2n−1}` | `corollary_V_9_3` | [`HomotopySpheres.lean`](CompactTransformationGroups/ChapterV/HomotopySpheres.lean) |
| Corollary V.9.3, last assertion: `W_k^3 ≈ L(k, 1)` | `corollary_V_9_3_lensSpace` | [`LensSpaces.lean`](CompactTransformationGroups/ChapterV/LensSpaces.lean) |
| Corollary V.9.3 for `n = 3`: `W_k^5 ≈ S⁵` for odd `k` | `corollary_V_9_3_three` | [`SpecialOrthogonal.lean`](CompactTransformationGroups/ChapterV/SpecialOrthogonal.lean) |
| Theorem V.9.4, `a₀ β = 0` in the cohomology of `W_a` | `theorem_V_9_4` | [`Brieskorn.lean`](CompactTransformationGroups/ChapterV/Brieskorn.lean) |
| Corollary V.9.5, `W_a` is an integral cohomology sphere | `corollary_V_9_5` | [`Brieskorn.lean`](CompactTransformationGroups/ChapterV/Brieskorn.lean) |
| Proposition V.10.1, `G`-spaces over `X` and over `X − F` | `proposition_V_10_1` | [`OrthogonalSpaces.lean`](CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean) |
| Theorem V.10.2, amenable and locally smooth `O(n)`-spaces over a contractible manifold: local smoothness and the number of classes | `theorem_V_10_2_manifold`, `theorem_V_10_2_count_manifold`; for a given collar `theorem_V_10_2`, `theorem_V_10_2_count` | [`KnotSpaces.lean`](CompactTransformationGroups/ChapterV/KnotSpaces.lean) |
| Theorem V.10.3, the case of dimension three: the number of classes over `X`, one class as `O(n)`-spaces | `theorem_V_10_3_count_manifold`, `theorem_V_10_3_equivalent_manifold`; for a given collar `theorem_V_10_3_count`, `theorem_V_10_3_equivalent` | [`KnotSpaces.lean`](CompactTransformationGroups/ChapterV/KnotSpaces.lean) |
| Theorem V.10.4, locally smooth `O(n)`-spaces over `D³₊` with boundary `Σ_δ^{2n−1}` | `theorem_V_10_4` | [`KnotSpaces.lean`](CompactTransformationGroups/ChapterV/KnotSpaces.lean) |
| Theorem V.11.1, `M − W` is simply connected | `theorem_V_11_1`; over a contractible manifold `theorem_V_11_1_manifold`, `theorem_V_11_1_general` | [`KnotSpaces.lean`](CompactTransformationGroups/ChapterV/KnotSpaces.lean) |
| Theorem V.11.2, `M^{2n+k}(Σ)` is a mod 2, for even `n` an integral cohomology sphere if `Σ` is one | `theorem_V_11_2_mod_two`, `theorem_V_11_2_integral` | [`KnotManifolds.lean`](CompactTransformationGroups/ChapterV/KnotManifolds.lean) |
| Theorem V.11.3, the fixed set of an `O(n)`-space that is a cohomology sphere | `theorem_V_11_3` | [`OrthogonalSpaces.lean`](CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean) |
| Theorem V.11.4, the case without wild points | `theorem_V_11_4_locally_flat` | [`HomotopySpheres.lean`](CompactTransformationGroups/ChapterV/HomotopySpheres.lean) |
| Theorem V.11.4 with at most one wild point | `theorem_V_11_4_one_wild_point` | [`WildPoints.lean`](CompactTransformationGroups/ChapterV/WildPoints.lean) |
| Theorem V.11.5, the integral cohomology of `M^{2n+1}(Σ)` for odd `n` and a tame knot `Σ`; the branched double covering `M³(Σ)` | `theorem_V_11_5`, `theorem_V_11_5_branched_covering` | [`KnotManifolds.lean`](CompactTransformationGroups/ChapterV/KnotManifolds.lean) |
| Remarks on Theorem V.11.5 (p. 291), `Hⁿ⁺¹(M^{2n+1}(Σ); ℤ)` is finite | `remark_V_11_5_finite` | [`Remarks.lean`](CompactTransformationGroups/ChapterV/Remarks.lean) |
| Remarks on Theorem V.11.5 (p. 291), the homology of `M^{2n+1}(Σ)`, `H_n ≅ H₁(M³(Σ))` | `remark_V_11_5_homology`, `remark_V_11_5_homology_branched` | [`Remarks.lean`](CompactTransformationGroups/ChapterV/Remarks.lean) |

**Not formalized:**

* In the correspondence of Theorem V.2.1 for `n − d − 1 = 0`, that the unit sphere of `ℝᵈ⁺¹ × ℝ`
  with an orthogonal action, transitive on `Sᵈ`, satisfies the hypotheses of the theorem.
* From Section V.8, that the entries of the matrix of a plumbing are the intersection numbers of the
  zero sections; that `P^{2n}(T)` is orientable and parallelizable; that the union of the zero
  sections is a deformation retract of it; smooth structures and the exotic spheres among the
  boundaries; that `∂P⁴(E₈)` is not simply connected, and its identification with `SO(3)/I`.
* Theorem V.11.4 with more than one wild point: the book allows finitely many for `k = 1` and
  changes the knot so that one wild point is left. The case of at most one wild point is
  `theorem_V_11_4_one_wild_point`.
* The remark on Theorem V.11.5 that the order of `Hⁿ⁺¹(M^{2n+1}(Σ); ℤ)` is the value at `−1` of the
  Alexander polynomial of the knot.
* The remark in Exercise V.6 that the results do not hold in the smooth case, and the part of
  Exercise V.2 on `G₂`.

### Chapter VI

Chapter VI: all 49 numbered results: Sections VI.1–VI.7, Lemma VI.8.1, Theorems VI.8.2, VI.8.3 and
VI.8.4, Lemma VI.8.5, Theorem VI.8.6, Theorem VI.9.1, Corollaries VI.9.2 and VI.9.3, Theorem VI.9.4,
Corollaries VI.9.5 and VI.9.6, Section VI.10, and Section VI.11, with the kernels of p. 357 for the
skeletons `E^{2n−1}`. For `n = k` the order in Theorem VI.8.3 is infinite, as on p. 341.

| Book | Lean | File |
| --- | --- | --- |
| Lemma VI.1.1, the fixed points of a smooth action of `ℝ` are the zeros of its velocity | `lemma_VI_1_1` | [`Isotopies.lean`](CompactTransformationGroups/ChapterVI/Isotopies.lean) |
| Theorem VI.1.2, `G/G_x → M` is an embedding | `theorem_VI_1_2`, `theorem_VI_1_2_isEmbedding` | [`Tubes.lean`](CompactTransformationGroups/ChapterVI/Tubes.lean) |
| Corollary VI.1.3, orbits are submanifolds diffeomorphic to `G/G_x` | `corollary_VI_1_3` | [`Tubes.lean`](CompactTransformationGroups/ChapterVI/Tubes.lean) |
| Theorem VI.2.1, a smooth `G`-vector bundle has an invariant inner product | `theorem_VI_2_1` | [`Tubes.lean`](CompactTransformationGroups/ChapterVI/Tubes.lean) |
| Theorem VI.2.2, closed invariant submanifolds have invariant tubular neighborhoods | `theorem_VI_2_2`, `theorem_VI_2_2_closed` | [`Tubes.lean`](CompactTransformationGroups/ChapterVI/Tubes.lean) |
| Lemma VI.2.3, a local homeomorphism is a homeomorphism near a set `A` on which it is one-to-one | `lemma_VI_2_3` | [`Isotopies.lean`](CompactTransformationGroups/ChapterVI/Isotopies.lean) |
| Corollary VI.2.4, smooth actions are locally smooth | `corollary_VI_2_4` | [`Isotopies.lean`](CompactTransformationGroups/ChapterVI/Isotopies.lean) |
| Corollary VI.2.5, `M_(H)` is a smooth submanifold and a smooth `G/H`-bundle over its orbit space | `corollary_VI_2_5`, `corollary_VI_2_5_parts`, `corollary_VI_2_5_bundle` | [`Tubes.lean`](CompactTransformationGroups/ChapterVI/Tubes.lean) |
| Theorem VI.2.6, two invariant tubular neighborhoods are equivariantly isotopic | `theorem_VI_2_6`, `theorem_VI_2_6_closed` | [`Tubes.lean`](CompactTransformationGroups/ChapterVI/Tubes.lean) |
| Theorem VI.3.1, an isotopy that is equivariant outside a compact set is replaced by an equivariant one | `theorem_VI_3_1` | [`Isotopies.lean`](CompactTransformationGroups/ChapterVI/Isotopies.lean) |
| Corollary VI.3.2, points of one component of `M^G` are joined by equivariant isotopies | `corollary_VI_3_2` | [`Isotopies.lean`](CompactTransformationGroups/ChapterVI/Isotopies.lean) |
| Theorem VI.4.1, an equivariant smooth map to a representation that embeds a neighborhood of a compact invariant set | `theorem_VI_4_1` | [`Approximation.lean`](CompactTransformationGroups/ChapterVI/Approximation.lean) |
| Theorem VI.4.2, equivariant smooth approximation relative to a closed set | `theorem_VI_4_2` | [`Approximation.lean`](CompactTransformationGroups/ChapterVI/Approximation.lean) |
| Corollary VI.4.3, smooth representatives and smooth equivariant homotopies | `corollary_VI_4_3` | [`Approximation.lean`](CompactTransformationGroups/ChapterVI/Approximation.lean) |
| Theorem VI.5.1 (Whitney), `f` is smooth on `ℝ₊ × ℝᵐ` if `f(x², y)` is smooth | `theorem_VI_5_1` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| Lemma VI.5.2, functions with prescribed derivatives `∂ⁱφ/∂xⁱ(0, y)` | `lemma_VI_5_2` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| Corollary VI.5.3, `f` is smooth if and only if `f(‖x‖², y)` is smooth | `corollary_VI_5_3` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| Corollary VI.5.4, `ℝⁿ⁺ᵐ/G ≅ ℝ₊ × ℝᵐ` for `G ⊆ O(n)` transitive on `Sⁿ⁻¹` | `corollary_VI_5_4` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| Theorem VI.5.5, diffeomorphisms of `ℝ₊ × ℝᵐ` fixing the boundary lift to equivariant diffeomorphisms | `theorem_VI_5_5` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| The orbit space of a special `G`-manifold is a smooth manifold with boundary (p. 327) | `orbitSpace_VI_6` | [`SpecialManifolds.lean`](CompactTransformationGroups/ChapterVI/SpecialManifolds.lean) |
| The assumption of p. 326 on `N(H) ∩ N(K)` as a condition on the unit sphere | `condition_VI_6_iff` | [`SpecialManifolds.lean`](CompactTransformationGroups/ChapterVI/SpecialManifolds.lean) |
| Theorem VI.6.1, an isotopy of collars of `X` is covered by an equivariant isotopy of invariant tubular neighborhoods | `theorem_VI_6_1`, `theorem_VI_6_1_of_isOpen` | [`SpecialManifoldCollars.lean`](CompactTransformationGroups/ChapterVI/SpecialManifoldCollars.lean) |
| Theorem VI.6.2, the forgetful map `ℳ^∞(G, X) → ℳ⁰(G, X)` is bijective, for rigid pairs | `theorem_VI_6_2` | [`SpecialManifolds.lean`](CompactTransformationGroups/ChapterVI/SpecialManifolds.lean) |
| Theorem VI.6.3, smooth structures on special topological `G`-manifolds, for rigid pairs | `theorem_VI_6_3`, `theorem_VI_6_3_unique` | [`SpecialManifolds.lean`](CompactTransformationGroups/ChapterVI/SpecialManifolds.lean) |
| Theorem VI.6.4, `π₀Diffeo_X^G(M) → π₀Homeo_X^G(M)` is bijective | `theorem_VI_6_4` | [`SpecialManifolds.lean`](CompactTransformationGroups/ChapterVI/SpecialManifolds.lean) |
| The pairs `(O(n), O(n-1))` of Section VI.7 are rigid | `isRigidPair_VI_7` | [`SpecialManifolds.lean`](CompactTransformationGroups/ChapterVI/SpecialManifolds.lean) |
| Lemma VI.7.1, the normal bundle of the fixed point set of an `O(n)`-knot manifold is a trivial `O(n)`-bundle | `lemma_VI_7_1` | [`KnotManifolds.lean`](CompactTransformationGroups/ChapterVI/KnotManifolds.lean) |
| Section VI.7 (p. 334), the pair `(M/G, M^G)` of an `O(n)`-knot manifold | `theorem_VI_7_2_pair` | [`KnotManifolds.lean`](CompactTransformationGroups/ChapterVI/KnotManifolds.lean) |
| Theorem VI.7.2, the classes of `O(n)`-knot manifolds correspond one-one to the classes of pairs `(X, Σ)`, for `dim X ≥ 4` | `theorem_VI_7_2`, `theorem_VI_7_2_existence`, `theorem_VI_7_2_uniqueness` | [`KnotManifolds.lean`](CompactTransformationGroups/ChapterVI/KnotManifolds.lean) |
| Section VI.7 (p. 337), an orientation of `Σ` induces an orientation of the `O(n)`-knot manifold `M`, `n` even | `remark_VI_7_orientation_even` | [`KnotOrientations.lean`](CompactTransformationGroups/ChapterVI/KnotOrientations.lean) |
| Section VI.7 (p. 337), an orientation of the orbit space induces an orientation of `M`, `n` odd | `remark_VI_7_orientation_odd` | [`KnotOrientations.lean`](CompactTransformationGroups/ChapterVI/KnotOrientations.lean) |
| Section VI.7 (p. 337), the four orientations of an `O(n)`-knot manifold | `remark_VI_7_four_orientations` | [`KnotOrientations.lean`](CompactTransformationGroups/ChapterVI/KnotOrientations.lean) |
| Section VI.7 (p. 337), oriented `O(n)`-knot manifolds are equivalent if and only if their oriented pairs are | `remark_VI_7_oriented_correspondence` | [`KnotOrientations.lean`](CompactTransformationGroups/ChapterVI/KnotOrientations.lean) |
| Section VI.7 (p. 336), the `O(n)`-manifold `M(W)` with boundary over the half disk `D₊^{k+4}` | `section_VI_7_half_disk` | [`HalfDisk.lean`](CompactTransformationGroups/ChapterVI/HalfDisk.lean) |
| Section VI.7 (p. 336), uniqueness of `M(W)`, over the half disk and over homeomorphisms of the pairs `(D₊^{k+4}, W)` | `section_VI_7_half_disk_unique`, `section_VI_7_half_disk_unique_pairs` | [`HalfDisk.lean`](CompactTransformationGroups/ChapterVI/HalfDisk.lean) |
| Section VI.7 (p. 336), the boundary of `M(W)` is `M(∂W)` | `section_VI_7_half_disk_boundary`, `section_VI_7_half_disk_boundary_equivalent`, `section_VI_7_half_disk_boundary_points` | [`HalfDisk.lean`](CompactTransformationGroups/ChapterVI/HalfDisk.lean) |
| Section VI.7 (p. 337), `M(W)` is mod 2 acyclic if `W` is, and acyclic if `W` is and `n` is even | `section_VI_7_half_disk_acyclic` | [`HalfDisk.lean`](CompactTransformationGroups/ChapterVI/HalfDisk.lean) |
| Lemma VI.8.1, the fixed set `F` of a smooth involution on `Sⁿ × I` preserving both ends has the mod 2 cohomology of `Sᵏ × I` with its ends, `−1 ≤ k ≤ n`, and is an orientable manifold with boundary `F₀ ∪ F₁` | `lemma_VI_8_1` | [`Involutions.lean`](CompactTransformationGroups/ChapterVI/Involutions.lean) |
| Section VI.8 (pp. 337–338), the connected sum of involutions of `Sⁿ` is well defined, and the classes form an abelian semigroup | `remark_VI_8_semigroup` | [`InvolutionGroups.lean`](CompactTransformationGroups/ChapterVI/InvolutionGroups.lean) |
| Theorem VI.8.2, the `L`-equivalence classes of smooth involutions of `Sⁿ` with oriented fixed set of dimension `k` form an abelian group `Φₖⁿ` under connected sum, `0 < k < n` | `theorem_VI_8_2` | [`InvolutionGroups.lean`](CompactTransformationGroups/ChapterVI/InvolutionGroups.lean) |
| Section VI.8 (p. 338), the fixed point set of a connected sum is the connected sum of the fixed point sets, topologically | `remark_VI_8_fixed_sets` | [`HomotopySphereInvolutions.lean`](CompactTransformationGroups/ChapterVI/HomotopySphereInvolutions.lean) |
| Section VI.8 (p. 340), the `L`-equivalence classes of smooth involutions of homotopy `n`-spheres with oriented fixed set of dimension `k` form an abelian group `Θₖⁿ` under connected sum, `n ≥ 5`, `0 < k < n` | `remark_VI_8_homotopy_spheres` | [`HomotopySphereInvolutions.lean`](CompactTransformationGroups/ChapterVI/HomotopySphereInvolutions.lean) |
| Section VI.8 (p. 340), the homomorphism `Φₖⁿ → Θₖⁿ` is one-to-one, and its image consists of the classes of involutions of manifolds diffeomorphic to `Sⁿ` | `remark_VI_8_homotopy_spheres_hom` | [`HomotopySphereInvolutions.lean`](CompactTransformationGroups/ChapterVI/HomotopySphereInvolutions.lean) |
| Theorem VI.8.3, for `1 ≤ k ≤ n` the involution of `W₃^{4n+1}` that changes the signs of `z_{2k+1}, …, z_{2n+1}` represents an element of `Θ_{4k−1}^{4n+1}` whose order is infinite or divisible by `2^{2k}(2^{2k−1} − 1)a_k`, `a_k = 1` for even `k`, `a_k = 2` for odd `k` | `theorem_VI_8_3` | [`InvolutionsDivisibility.lean`](CompactTransformationGroups/ChapterVI/InvolutionsDivisibility.lean) |
| Theorem VI.8.3 for `n = k`, with infinite order (p. 341): the involution of `W₃^{4n+1}` that changes the sign of `z_{2n+1}` represents an element of infinite order in `Θ_{4n−1}^{4n+1}`, `n ≥ 1` | `theorem_VI_8_3_infinite` | [`InvolutionsInfiniteOrder.lean`](CompactTransformationGroups/ChapterVI/InvolutionsInfiniteOrder.lean) |
| Theorem VI.8.4, the involution of `W_{3,5}^{2k+1}` that changes the sign of `z_k` represents an element of infinite order in `Θ_{2k−1}^{2k+1}`, `k ≥ 2` | `theorem_VI_8_4` | [`InvolutionsInfiniteOrder.lean`](CompactTransformationGroups/ChapterVI/InvolutionsInfiniteOrder.lean) |
| p. 344, transverse extensions of `ξ`, the closed manifolds `W^T · W^T`, their induced orientation | `remark_VI_8_exists_extension`, `remark_VI_8_self_intersection`, `remark_VI_8_induced_orientation` | [`SelfIntersections.lean`](CompactTransformationGroups/ChapterVI/SelfIntersections.lean) |
| p. 344, `I(M, T, ξ) = Index(W^T · W^T, ξ) − Sgn(T, W)` does not depend on `W` | `remark_VI_8_independence`, `remark_VI_8_invariant_eq` | [`SelfIntersections.lean`](CompactTransformationGroups/ChapterVI/SelfIntersections.lean) |
| Lemma VI.8.5 (1), `Index(W^T · W^T, ξ) = 0` and `I(M, T, ξ) = −Sgn(T, W)` if `H_{4k−4n}(W^T; ℚ) = 0` | `lemma_VI_8_5_one` | [`SelfIntersections.lean`](CompactTransformationGroups/ChapterVI/SelfIntersections.lean) |
| Lemma VI.8.5 (2), `I(M, T, ξ)` does not depend on `ξ` | `lemma_VI_8_5_two` | [`SelfIntersections.lean`](CompactTransformationGroups/ChapterVI/SelfIntersections.lean) |
| Theorem VI.8.6, for `k ≠ n` the involution of `W_{3,5}^{4n−1}` that changes the signs of `z_k, …, z_{2n−1}` has infinite order in `Θ_{2k−1}^{4n−1}` | `theorem_VI_8_6` | [`InvolutionsAllCodimensions.lean`](CompactTransformationGroups/ChapterVI/InvolutionsAllCodimensions.lean) |
| Theorem VI.8.6 for `k = 2n − 1`, `n ≥ 2` | `theorem_VI_8_6_codimension_two` | [`InvolutionsInfiniteOrder.lean`](CompactTransformationGroups/ChapterVI/InvolutionsInfiniteOrder.lean) |
| Theorem VI.8.6 for `1 ≤ k < n` | `theorem_VI_8_6_high_codimension` | [`InvolutionsHighCodimension.lean`](CompactTransformationGroups/ChapterVI/InvolutionsHighCodimension.lean) |
| Theorem VI.9.1, a smooth semifree action of `S¹` on `Dⁿ`, `n ≥ 7`, fixing a `k`-disk is smoothly equivalent to an orthogonal action, `k ≥ 1` | `theorem_VI_9_1` | [`SemifreeDisks.lean`](CompactTransformationGroups/ChapterVI/SemifreeDisks.lean) |
| Theorem VI.9.1 for `k = 0`, one fixed point | `theorem_VI_9_1_fixedPoint` | [`SemifreeDisks.lean`](CompactTransformationGroups/ChapterVI/SemifreeDisks.lean) |
| Theorem VI.9.1 for a smooth injective map `Dᵏ → Dⁿ` with injective differentials | `theorem_VI_9_1_of_injective_mfderiv` | [`SemifreeDisks.lean`](CompactTransformationGroups/ChapterVI/SemifreeDisks.lean) |
| Corollary VI.9.2, a smooth semifree action of `S¹` on a homotopy `n`-sphere, `n ≥ 7`, fixing a twisted `k`-sphere is smoothly equivalent to `D_kⁿ ∪_φ D_kⁿ`, `k ≥ 1` (p. 350) | `corollary_VI_9_2` | [`SemifreeSpheres.lean`](CompactTransformationGroups/ChapterVI/SemifreeSpheres.lean) |
| Corollary VI.9.2 for `k = 0`, two fixed points | `corollary_VI_9_2_twoFixedPoints` | [`SemifreeSpheres.lean`](CompactTransformationGroups/ChapterVI/SemifreeSpheres.lean) |
| Corollary VI.9.3, such an action is topologically equivalent to an orthogonal action on `Sⁿ`, by a diffeomorphism outside a point, `k ≥ 1` (p. 350) | `corollary_VI_9_3` | [`SemifreeSpheres.lean`](CompactTransformationGroups/ChapterVI/SemifreeSpheres.lean) |
| Corollary VI.9.3 for `k = 0`, two fixed points | `corollary_VI_9_3_twoFixedPoints` | [`SemifreeSpheres.lean`](CompactTransformationGroups/ChapterVI/SemifreeSpheres.lean) |
| Theorem VI.9.4, the index `τ(W)` of a parallelizable `W` with a circle action that extends a nontrivial smooth action on the homotopy sphere `∂W = Σ^{4n−1}` is an invariant of the action on `Σ` (p. 350) | `theorem_VI_9_4` | [`IndexOfFillings.lean`](CompactTransformationGroups/ChapterVI/IndexOfFillings.lean) |
| Theorem VI.9.4 for two such manifolds with the same boundary | `theorem_VI_9_4_of_eq` | [`IndexOfFillings.lean`](CompactTransformationGroups/ChapterVI/IndexOfFillings.lean) |
| Corollary VI.9.5, for `1 < k < n` there are infinitely many distinct semifree circle actions on `S^{4n−1}` with fixed set diffeomorphic to `S^{4k−1}` (p. 351) | `corollary_VI_9_5` | [`SemifreeCorollaries.lean`](CompactTransformationGroups/ChapterVI/SemifreeCorollaries.lean) |
| Corollary VI.9.6, a smoothable closed manifold `M¹²` with an effective, locally smooth, semifree circle action that has no nontrivial smooth circle action in any differentiable structure (p. 352) | `corollary_VI_9_6` | [`SemifreeCorollaries.lean`](CompactTransformationGroups/ChapterVI/SemifreeCorollaries.lean) |
| Proposition VI.10.1, `K_G(SX) → R(G) → K_G(X)` is exact, for real and complex bundles | `proposition_VI_10_1` | [`KTheory.lean`](CompactTransformationGroups/ChapterVI/KTheory.lean) |
| Section VI.10 (p. 354), the composition `R(G) → K_G(SX) → R(G)` is zero | `remark_VI_10_comp` | [`KTheory.lean`](CompactTransformationGroups/ChapterVI/KTheory.lean) |
| Section VI.10 (p. 357), the kernels of `R(S¹) → K(E^{2n−1}/S¹)` and `R(ℤ_p) → K(E^{2n−1}/ℤ_p)` | `remark_VI_10_kernel_circle`, `remark_VI_10_kernel_cyclic` | [`KTheory.lean`](CompactTransformationGroups/ChapterVI/KTheory.lean) |
| Corollary VI.10.4 and the Remarks after it, the algebra in `ℤ[t]/(1 − tᵖ)` | `corollary_VI_10_4_algebra`, `remark_VI_10_4_algebra` | [`KTheory.lean`](CompactTransformationGroups/ChapterVI/KTheory.lean) |
| Theorem VI.10.2 for `G = S¹` and `G = ℤ_p`, `Θ_x − Θ_y` vanishes in `KO_G(E^m)` | `theorem_VI_10_2_circle`, `theorem_VI_10_2_cyclic`, `theorem_VI_10_2_cyclic_even` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Section VI.10 (p. 354), the universal bundle: a contractible free `G`-complex with finite skeletons | `remark_VI_10_universal_complex` | [`RepresentationsLie.lean`](CompactTransformationGroups/ChapterVI/RepresentationsLie.lean) |
| Theorem VI.10.2 for compact Lie groups, real and complex K-theory | `theorem_VI_10_2`, `theorem_VI_10_2_complex`, `theorem_VI_10_2_skeletons` | [`RepresentationsLie.lean`](CompactTransformationGroups/ChapterVI/RepresentationsLie.lean) |
| Theorem VI.10.2 for finite groups, with the groups `Hⁱ(G; π_i(M))` | `theorem_VI_10_2_finite`, `theorem_VI_10_2_finite_complex`, `remark_VI_10_2_finite` | [`RepresentationsLie.lean`](CompactTransformationGroups/ChapterVI/RepresentationsLie.lean) |
| Remarks after Corollary VI.10.4 (pp. 358–359), the example of `ℤ₅` | `example_VI_10_4_algebra`, `example_VI_10_4_action` | [`RepresentationsLie.lean`](CompactTransformationGroups/ChapterVI/RepresentationsLie.lean) |
| Theorem VI.10.3, `(1 − t)ⁿ` divides `Θ_x − Θ_y` | `theorem_VI_10_3_circle`, `theorem_VI_10_3_cyclic` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Corollary VI.10.4, `pʰ` divides `Θ_x − Θ_y` | `corollary_VI_10_4` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Remarks after Corollary VI.10.4, the dimensions of the fixed point set at `x` and `y` | `remark_VI_10_4_dimension`, `remark_VI_10_4_dimension_odd`, `remark_VI_10_4_chart` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Proposition VI.11.1, orthogonal `G`-vector bundle structures on `X × ℝᴺ` over `X` correspond to equivariant maps `X → Map(G, e; O(N), I)`, naturally in `X` | `proposition_VI_11_1`, `proposition_VI_11_1_natural` | [`BundleStructures.lean`](CompactTransformationGroups/ChapterVI/BundleStructures.lean) |
| Lemma VI.11.2, `ψ^{(2n)} : KO_G(SE^{2n}) → KO(SE^{2n})` is trivial on the reduced groups, `p` odd | `lemma_VI_11_2`, `lemma_VI_11_2_unreduced` | [`RepresentationsStable.lean`](CompactTransformationGroups/ChapterVI/RepresentationsStable.lean) |
| Theorem VI.11.3, `(1 − t)^{μ(k)}` divides `β(x)` for `x` in the kernel of `ψ_p^{(k−1)}` | `theorem_VI_11_3_even`, `theorem_VI_11_3_odd` | [`RepresentationsStable.lean`](CompactTransformationGroups/ChapterVI/RepresentationsStable.lean) |
| Lemma VI.11.7, `(1 − t)^k` divides `f(t)` if and only if it divides `f(t^q)` | `lemma_VI_11_7` | [`Isotopies.lean`](CompactTransformationGroups/ChapterVI/Isotopies.lean) |
| Corollary VI.11.4, first half: `(1 − t)^{μ(k−1)}` divides `Θ_x − Θ_y`, `p` odd | `corollary_VI_11_4_first` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Corollary VI.11.4, second half: `(1 − t)^{μ(k)}` divides `Θ_x − Θ_y` if `T(M)` is stably divisible by `p` over the `k`-skeleton | `corollary_VI_11_4_second` | [`RepresentationsStable.lean`](CompactTransformationGroups/ChapterVI/RepresentationsStable.lean) |
| Corollary VI.11.5, first half: `p^{λ(k−1)}` divides `Θ_x − Θ_y`, `p` an odd prime | `corollary_VI_11_5_first` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Corollary VI.11.5, second half: `p^{λ(k)}` divides `Θ_x − Θ_y` under the same condition, `p` an odd prime | `corollary_VI_11_5_second` | [`RepresentationsStable.lean`](CompactTransformationGroups/ChapterVI/RepresentationsStable.lean) |
| Theorem VI.11.6, smooth involutions: `2^{Φ(k−1)}` divides `Θ_x − Θ_y`, and `2^{Φ(k)}` divides it if `T(M)` is stably divisible by 2 over the `k`-skeleton | `theorem_VI_11_6_first`, `theorem_VI_11_6_second`; for the dimensions of the fixed point set `theorem_VI_11_6_first_dimension`, `theorem_VI_11_6_second_dimension` | [`RealBundles.lean`](CompactTransformationGroups/ChapterVI/RealBundles.lean) |
| Section VI.11 (p. 363), the kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)` is `2^{Φ(n)} I(ℤ₂)` | `theorem_VI_11_6_kernel` | [`RealBundles.lean`](CompactTransformationGroups/ChapterVI/RealBundles.lean) |
| Theorem VI.11.8, first half: `(1 − t)^{ω(n−1)}` divides `Θ_x − Θ_y` for finite `π_{2j}(M)` | `theorem_VI_11_8_first` | [`Representations.lean`](CompactTransformationGroups/ChapterVI/Representations.lean) |
| Theorem VI.11.8, second half: `(1 − t)^{ω(n)}` divides `Θ_x − Θ_y` if `T(M)` is stably trivial over the `2n`-skeleton | `theorem_VI_11_8_second` | [`RepresentationsStable.lean`](CompactTransformationGroups/ChapterVI/RepresentationsStable.lean) |

**Not formalized:**

* In Section VI.7 the remark on actions of `U(n)` and `Sp(n)` (p. 337), and the differentiable
  structure of the `O(n)`-manifolds with boundary over `D₊^{k+4}` (p. 336).
* In Section VI.8 the diffeomorphism of the fixed point set of a connected sum with `Σ₁ # Σ₂` on p.
  338 (the topological form is `remark_VI_8_fixed_sets`), the group `Θⁿ` of homotopy spheres with
  its finiteness and the exactness of the sequence of p. 340 in terms of this group, the last
  sentence of Theorem VI.8.3 on the subgroup `Φ_{4k−1}^{4n+1}`, the equation
  `Sgn(T, X) = Index(X^T · X^T)` for closed manifolds `X` (p. 345), the additivity of `I(M, T)` (p.
  344 and p. 346), and the homomorphism that it defines on a subgroup of `Θ_{2k−1}^{4n−1}`, `k ≠ n`
  (p. 346).
* In Section VI.9 the remark on p. 351 on the rational Eells–Kuiper invariant and the remark on the
  groups of semifree circle actions (p. 352).
* The exercises of Chapter VI other than Exercises VI.1, VI.2 and VI.8–VI.15.

### Chapter VII

Chapter VII: all 41 numbered results (Proposition VII.1.1, Theorems VII.1.4–VII.1.6, VII.2.1,
VII.2.2, VII.3.1–VII.3.6, Corollary VII.3.7, Theorems VII.5.1, VII.5.2, VII.5.5, VII.6.1,
Propositions VII.5.3, VII.5.4 and VII.5.6, Lemmas VII.6.2 and VII.6.3, Theorems VII.7.1–VII.7.6,
VII.8.1–VII.8.4, VII.9.1–VII.9.3, VII.10.1, VII.10.2 and VII.11.1–VII.11.4) with the exact sequences
(1.2) and (1.3) of Section VII.1.

| Book | Lean | File |
| --- | --- | --- |
| Section VII.1 (p. 370), `Ȟⁿ(X_G^{N+1}, A_G^{N+1}; M) ≅ Ȟⁿ(X_G^N, A_G^N; M)` for `n < N`, and the limit over `N` | `remark_VII_1_stability`, `remark_VII_1_limit` | [`BorelConstruction.lean`](CompactTransformationGroups/ChapterVII/BorelConstruction.lean) |
| Section VII.1 (p. 370), the limit is the Čech cohomology of the whole pair `(EG ×_G X, EG ×_G A)` | `remark_VII_1_borel` | [`BorelConstruction.lean`](CompactTransformationGroups/ChapterVII/BorelConstruction.lean) |
| Section VII.1 (p. 370), the groups `Ȟⁿ(X_G, A_G)` do not depend on the universal bundle | `remark_VII_1_universalBundle`, `remark_VII_1_universalBundle_naturality`, `remark_VII_1_universalBundle_map` | [`UniversalBundles.lean`](CompactTransformationGroups/ChapterVII/UniversalBundles.lean) |
| Section VII.1 (p. 370), for finite `G` the limit is the group of the invariant coverings | `remark_VII_1_finite` | [`BorelConstruction.lean`](CompactTransformationGroups/ChapterVII/BorelConstruction.lean) |
| Proposition VII.1.1, `Ȟ(X*, A* ∪ F) ≅ Ȟ_G(X, A ∪ F)` for `G` of prime order, any coefficients | `proposition_VII_1_1` | [`CechBorel.lean`](CompactTransformationGroups/ChapterVII/CechBorel.lean) |
| (1.2), the exact sequence of `X_G`, `F_G` and `(X*, F)` | `equation_VII_1_2` | [`CechBorel.lean`](CompactTransformationGroups/ChapterVII/CechBorel.lean) |
| (1.3), the same for a pair `(X, A)` | `equation_VII_1_3` | [`CechBorel.lean`](CompactTransformationGroups/ChapterVII/CechBorel.lean) |
| Proposition VII.1.1 for `G = S¹` and rational coefficients | `proposition_VII_1_1_circle` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| (1.2) and (1.3) for `G = S¹` and rational coefficients | `equation_VII_1_2_circle`, `equation_VII_1_3_circle` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| Theorem VII.1.4 (Leray–Hirsch), `Ȟ^*(B; Λ) ⊗ Ȟ^*(X, A; Λ) ≅ Ȟ^*(Y, Y′; Λ)` for a fibre bundle pair over a finite CW complex | `theorem_VII_1_4` | [`DualitySpaces.lean`](CompactTransformationGroups/ChapterVII/DualitySpaces.lean) |
| Theorem VII.1.5, `Ȟᵏ_G(X, A; ℤ_p) ≅ Ȟᵏ_G(F, A ∩ F; ℤ_p)` in high degrees | `theorem_VII_1_5` | [`CechBorel.lean`](CompactTransformationGroups/ChapterVII/CechBorel.lean) |
| Theorem VII.1.5, injectivity for `(X, A)` totally nonhomologous to zero | `theorem_VII_1_5_injective` | [`CechBorel.lean`](CompactTransformationGroups/ChapterVII/CechBorel.lean) |
| Theorem VII.1.6, total ranks of `Ȟ(X, A; ℤ_p)` and `Ȟ(F, A ∩ F; ℤ_p)` | `theorem_VII_1_6` | [`CechBorel.lean`](CompactTransformationGroups/ChapterVII/CechBorel.lean) |
| Theorem VII.1.5 for `G = S¹` and rational coefficients | `theorem_VII_1_5_circle`, `theorem_VII_1_5_circle_injective` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| Theorem VII.1.6 for `G = S¹` and rational coefficients | `theorem_VII_1_6_circle` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| Theorem VII.2.1, sums of ranks in degrees of the same parity, `p` odd | `theorem_VII_2_1` | [`ProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/ProjectiveSpaces.lean) |
| Theorem VII.2.2, sums of ranks in degrees of the same parity for an action of `ℤ_p` that is trivial on `Ȟ^*(X, A; ℤ)` | `theorem_VII_2_2` | [`OddPrimes.lean`](CompactTransformationGroups/ChapterVII/OddPrimes.lean) |
| Theorem VII.3.1, the fixed set of `ℤ_p` on `X ∼_p Pʰ(n)` | `theorem_VII_3_1` | [`ProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/ProjectiveSpaces.lean) |
| Theorem VII.3.2, the three cases for the fixed set of an involution on `X ∼₂ Pʰ(n)`, `h ≥ 2` | `theorem_VII_3_2` | [`ProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/ProjectiveSpaces.lean) |
| Theorem VII.3.3, `Ȟⁿ(X; ℤ₄) ≅ ℤ₄` for `X ∼₂ Pʰ(n)`, and the action of the involution on it | `theorem_VII_3_3`; the first assertion without an action `theorem_VII_3_3_group` | [`ProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/ProjectiveSpaces.lean) |
| Theorem VII.3.4, at most `(p + 1)/2` components for `ℤ_p` on `X ∼_p ℚPʰ`, `p` odd | `theorem_VII_3_4` | [`QuaternionicSpaces.lean`](CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean) |
| Theorem VII.3.5, at most one component of `ℚP`-type for `ℤ₃` on `X ∼₃ ℚPʰ` | `theorem_VII_3_5` | [`QuaternionicSpaces.lean`](CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean) |
| Theorem VII.3.6, `Ȟ⁴(X; ℤ₃) ≅ Ȟ⁴(F₀; ℤ₃)` for `F₀ ∼₃ ℂPᵏ`, `k ≥ 2` | `theorem_VII_3_6`; the example `X = ℚP²` `theorem_VII_3_6_projective_plane` | [`QuaternionicSpaces.lean`](CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean) |
| Corollary VII.3.7, the same for groups of order a power of 3 | `corollary_VII_3_7` | [`QuaternionicSpaces.lean`](CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean) |
| Section VII.3, `ℝPʰ ∼₂ Pʰ(1)`, and `ℂPʰ ∼ Pʰ(2)`, `ℚPʰ ∼ Pʰ(4)` over every commutative ring (p. 378) | `example_VII_3_projective_spaces` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.4, the linear involutions of `ℝPʰ` and their fixed sets (p. 388) | `example_VII_4_linear_real` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.4, the linear actions of `ℤ_m` and `S¹` on `ℂPʰ` and their fixed sets (p. 388) | `example_VII_4_linear_complex`, `example_VII_4_linear_complex_circle` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.4, the linear actions of `ℤ_m` and `S¹` on `ℚPʰ` and their fixed sets (p. 388) | `example_VII_4_linear_quaternionic`, `example_VII_4_linear_quaternionic_circle` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.4, involutions on `ℚPʰ` with `F ≈ ℂPʰ` and on `ℂPʰ` with `F ≈ ℝPʰ` (p. 388) | `example_VII_4_quaternionic_involution`, `example_VII_4_conjugation` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.4, the Cayley projective plane `Cay P² ∼_R P²(8)` (pp. 388–389) | `theorem_VII_4_cayley_plane`, `theorem_VII_4_moufang` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, the action of `S³` on `Cay P²` and `ℤ_p` on `Cay P²` with `F = ℚP²` (p. 389) | `theorem_VII_4_quaternion_action`, `theorem_VII_4_quaternion_action_cyclic` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, `ℤ_p` on `Cay P²` with `F = point + S⁸` (`p = 2`) and `F = point + S⁶` (`p` odd) (pp. 389–390) | `theorem_VII_4_cayley_number_two`, `theorem_VII_4_cayley_number_odd` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, `ℤ₃` on `X ∼₃ P²(8)` with `F ∼₃ point + Sʳ`: `r = 0` or `r = 6` (p. 390; in part, see "Differences from the book") | `theorem_VII_4_fixed_sphere_degree` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, the cohomology of the mapping cones `X_n` (p. 390) | `theorem_VII_4_reflection_cone_even`, `theorem_VII_4_reflection_cone_odd`, `theorem_VII_4_reflection_cone_projective`, `theorem_VII_4_reflection_cone_zero` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, the action of `O(n)` on `X_n`, `F(G, X_n) = X_k`, and `ℤ_p` on `X_n` with `F = X_k` (p. 390) | `theorem_VII_4_orthogonal_action`, `theorem_VII_4_fixed_reflection_cone`, `theorem_VII_4_cyclic_reflection_cone` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, the conditions on `P¹` in Theorems VII.3.4 and VII.3.6 are needed; `P¹ = 0` on `X_4` (pp. 390–391) | `theorem_VII_4_condition_3_4`, `theorem_VII_4_condition_3_6`, `theorem_VII_4_reduced_power_reflection_cone` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Section VII.4, the circle action on `S⁴` without the orbit of `(1, 1)`, and the degrees `q` and `p` of the 2-spheres `F(ℤ_p)` and `F(ℤ_q)` (p. 391) | `example_VII_4_four_sphere` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.4, the Brieskorn example: `ℤ_p` on `X = (W_{p,q}^{4n+1} − U)/S¹` with `Ȟ^*(F; ℤ) ≅ ℤ[x, y]/(xⁿ − q y, y²)` and `F ∼_p ℂP^{2n−1} ∼_p X` (pp. 391–392) | `example_VII_4_brieskorn` | [`BrieskornExample.lean`](CompactTransformationGroups/ChapterVII/BrieskornExample.lean) |
| Theorem VII.5.1, the fixed set of `S¹` on `X ∼_ℤ Pʰ(n)`, `n` even | `theorem_VII_5_1` | [`ProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/ProjectiveSpaces.lean) |
| Theorem VII.5.2, the first two statements: the components of `ℚP`-type for `S¹` on `X ∼_ℤ ℚPʰ` | `theorem_VII_5_2_quaternionic_type` | [`QuaternionicSpaces.lean`](CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean) |
| Theorem VII.5.2, the last statement: the cokernel of `Ȟ⁴(X; ℤ) → Ȟ⁴(F₁; ℤ)` for `F₁ ∼_ℤ ℂPᵏ`, `k ≥ 2`, is finite of order prime to 6; `h ≥ 3`, or `h = 2` and `P¹(a) = ±2a²` mod 3 | `theorem_VII_5_2_cokernel` | [`QuaternionicSpaces.lean`](CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean) |
| Proposition VII.5.3, the components of `F(S¹, X)` in the components of `F(ℤ_p, X)`, for `X ∼_ℤ Pʰ(n)` | `proposition_VII_5_3` | [`CircleProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/CircleProjectiveSpaces.lean) |
| Proposition VII.5.4, the restriction `Ȟ^*(X_{S¹}; ℤ) → Ȟ^*(F_{S¹}; ℤ)` is a monomorphism | `proposition_VII_5_4` | [`CircleProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/CircleProjectiveSpaces.lean) |
| Proposition VII.5.4, the ring isomorphism `Ȟ^*(X_{S¹}; ℤ) ≅ ℤ[α, t]/(∏ᵢ (α − cᵢ t^{n/2})^{hᵢ+1})` | `proposition_VII_5_4_ring` | [`CircleProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/CircleProjectiveSpaces.lean) |
| Theorem VII.5.5, the product of the weights of the normal representation on `X ∼_ℤ CPʰ` | `theorem_VII_5_5` | [`CircleProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/CircleProjectiveSpaces.lean) |
| Proposition VII.5.6, the weights at an isolated fixed point | `proposition_VII_5_6` | [`CircleProjectiveSpaces.lean`](CompactTransformationGroups/ChapterVII/CircleProjectiveSpaces.lean) |
| Theorem VII.6.1, the components of the fixed set of `ℤ_p` on a Poincaré duality pair | `theorem_VII_6_1` | [`DualitySpaces.lean`](CompactTransformationGroups/ChapterVII/DualitySpaces.lean) |
| Lemma VII.6.2, for a Poincaré duality pair `(X, A)`: it is totally nonhomologous to zero if `X` is | `lemma_VII_6_2` | [`DualitySpaces.lean`](CompactTransformationGroups/ChapterVII/DualitySpaces.lean) |
| Lemma VII.6.3, products with classes that vanish at a fixed point | `lemma_VII_6_3`; for `p = 2` with the generator of degree one `lemma_VII_6_3_two` | [`DualitySpaces.lean`](CompactTransformationGroups/ChapterVII/DualitySpaces.lean) |
| Theorem VII.6.1 for `G = S¹` and rational coefficients | `theorem_VII_6_1_circle` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| Lemma VII.6.2 for `G = S¹` | `lemma_VII_6_2_circle` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| Lemma VII.6.3 for `G = S¹` | `lemma_VII_6_3_circle` | [`CircleActions.lean`](CompactTransformationGroups/ChapterVII/CircleActions.lean) |
| Theorem VII.7.1, the natural map `Q : Ȟⁿ(X; ℤ₂) → Ȟ²ⁿ_G(X; ℤ₂)` with `i^*Q(a) = a · T^*a` and `j^*Q(a) = ∑ tⁿ⁻ⁱ ⊗ Sqⁱ(a∣F)` | `theorem_VII_7_1` | [`Involutions.lean`](CompactTransformationGroups/ChapterVII/Involutions.lean) |
| Corollary VII.7.2, `a · T^*a` is a permanent cocycle | `corollary_VII_7_2` | [`Involutions.lean`](CompactTransformationGroups/ChapterVII/Involutions.lean) |
| Corollary VII.7.3, classes with `a² ≠ 0` restrict nontrivially to `F` | `corollary_VII_7_3` | [`Involutions.lean`](CompactTransformationGroups/ChapterVII/Involutions.lean) |
| Theorem VII.7.4, `a · T^*a ≠ 0` in the top degree implies `a∣F ≠ 0` | `theorem_VII_7_4`, `theorem_VII_7_4_example` | [`Involutions.lean`](CompactTransformationGroups/ChapterVII/Involutions.lean) |
| Corollary VII.7.5, involutions on `X ∼₂ Sⁿ × Sⁿ` with `T^* ≠ 1` | `corollary_VII_7_5` | [`Involutions.lean`](CompactTransformationGroups/ChapterVII/Involutions.lean) |
| Corollary VII.7.6, involutions on Poincaré duality spaces with odd Euler characteristic | `corollary_VII_7_6` | [`Involutions.lean`](CompactTransformationGroups/ChapterVII/Involutions.lean) |
| Section VII.8, `Sⁿ × Sᵐ` has the property `X ∼₂ Sⁿ × Sᵐ` | `sphere_prod_sphere` | [`DualitySpaces.lean`](CompactTransformationGroups/ChapterVII/DualitySpaces.lean) |
| Theorem VII.8.1, involutions on `X ∼₂ Sⁿ × Sᵐ`, for all `q ≥ 1` in the cases of projective spaces | `theorem_VII_8_1` | [`DualitySpaces.lean`](CompactTransformationGroups/ChapterVII/DualitySpaces.lean) |
| Theorem VII.8.1 with `q` = 1, 2, 4, 8 in the cases 2, 3 and 4 | `theorem_VII_8_1_degrees` | [`ProductInvolutions.lean`](CompactTransformationGroups/ChapterVII/ProductInvolutions.lean) |
| Section VII.8, the degree of a class with nonzero square and no cohomology between | `degree_of_square_ne_zero` | [`ProductInvolutions.lean`](CompactTransformationGroups/ChapterVII/ProductInvolutions.lean) |
| Theorem VII.8.2, the degrees `n`, `m`, `q` for involutions on `X ∼₂ Sⁿ × Sᵐ` with `F ∼₂ P²(q) # −P²(q)` | `theorem_VII_8_2` | [`InvolutionsSquares.lean`](CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean) |
| Theorem VII.8.3, smooth involutions on `Sⁿ × Sᵐ` with `F ∼₂ (point + P²(q))` | `theorem_VII_8_3`; the last sentence `theorem_VII_8_3_ne` | [`SmoothInvolutions.lean`](CompactTransformationGroups/ChapterVII/SmoothInvolutions.lean) |
| Theorem VII.8.4, smooth involutions on `Sⁿ × Sᵐ` with `F ∼₂ S^q + S^r`: `2^{Φ(n)}` divides `r − q` | `theorem_VII_8_4` | [`SmoothInvolutions.lean`](CompactTransformationGroups/ChapterVII/SmoothInvolutions.lean) |
| Section VII.8, a smooth involution on `Sⁿ × Sᵐ` with `F ≈ ℝP³`, `2 ≤ n ≤ m` (p. 413) | `example_VII_8_case_3_real` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.8, a smooth involution on `S⁴ × Sᵐ` with `F ≈ ℂP³`, `m ≥ 5` (p. 414) | `example_VII_8_case_3_complex` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.8, `SU(3) ∼ S³ × S⁵`, and the involution `A ↦ A⁻¹` with `F ≈ point + ℂP²` (p. 414) | `example_VII_8_special_unitary` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Section VII.8, `SU(3)/SO(3) ∼₂ S² × S³`, and the canonical involution with `F ≈ point + ℝP²` (p. 414) | `example_VII_8_special_unitary_quotient` | [`SpecialUnitaryQuotient.lean`](CompactTransformationGroups/ChapterVII/SpecialUnitaryQuotient.lean) |
| Section VII.8, smooth involutions on `Sⁿ × Sᵐ` with `F ≈ S^q + S^r`, if `2^{Φ(n)}` divides `r − q`, and with `F ≈ S^q`, if it divides `q + 1` (p. 415) | `example_VII_8_case_5`, `example_VII_8_case_6` | [`ExamplesLinear.lean`](CompactTransformationGroups/ChapterVII/ExamplesLinear.lean) |
| Theorem VII.9.1, the seven cases for the fixed set of `ℤ_p`, `p` odd, on `X ∼_p Sⁿ × Sᵐ`, `0 < m` | `theorem_VII_9_1` | [`OddPrimes.lean`](CompactTransformationGroups/ChapterVII/OddPrimes.lean) |
| Theorem VII.9.1 with its last assertion, for `X = Sⁿ × Sᵐ`: `n = m = 1`, `3` or `7` in the cases (6) and (7) | `theorem_VII_9_1_spheres` | [`HopfInvariant.lean`](CompactTransformationGroups/ChapterVII/HopfInvariant.lean) |
| Theorem VII.9.2, no smooth `ℤ₃`-action on `Sⁿ × Sᵐ` with `F ∼₃ point + P²(q)` | `theorem_VII_9_2` | [`SmoothOddActions.lean`](CompactTransformationGroups/ChapterVII/SmoothOddActions.lean) |
| Theorem VII.9.3, `q = n − 1` for a smooth `ℤ₃`-action on `Sⁿ × Sⁿ` with `F ∼₃ point + S^q` | `theorem_VII_9_3` | [`SmoothOddActions.lean`](CompactTransformationGroups/ChapterVII/SmoothOddActions.lean) |
| Section VII.9, `ℤ₃` on `Sⁿ × Sⁿ`, `n = 1, 3, 7`, with `F = point + Sⁿ⁻¹` (p. 420) | `theorem_VII_9_example_algebras`, `theorem_VII_9_example_triples`, `theorem_VII_9_example_triples_smooth` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Theorem VII.10.1, circle actions on rational cohomology products of odd-dimensional spheres | `theorem_VII_10_1` | [`ProductsOfSpheres.lean`](CompactTransformationGroups/ChapterVII/ProductsOfSpheres.lean) |
| Remark before Theorem VII.10.1, `n₁ + n₂ > n_k` and `F ≠ ∅` (p. 422) | `remark_VII_10_1`, `remark_VII_10_1_fixedPoints` | [`ExamplesCircle.lean`](CompactTransformationGroups/ChapterVII/ExamplesCircle.lean) |
| Theorem VII.10.2, circle actions on integral cohomology products of odd-dimensional spheres | `theorem_VII_10_2` | [`ProductsOfSpheres.lean`](CompactTransformationGroups/ChapterVII/ProductsOfSpheres.lean) |
| Example in Section VII.10, a circle action on `S³ × S⁵ × S⁹` (p. 425) | `example_VII_10`, `example_VII_10_cohomology`, `example_VII_10_products`, `example_VII_10_products_top`, `example_VII_10_fixedPoints`, `example_VII_10_homeomorph`, `example_VII_10_exists_map` | [`ExamplesCircle.lean`](CompactTransformationGroups/ChapterVII/ExamplesCircle.lean) |
| Theorem VII.11.1, involutions on spaces with two cohomology groups that are connected by `Sqᵏ` | `theorem_VII_11_1`; the last sentence `theorem_VII_11_1_remark` | [`InvolutionsSquares.lean`](CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean) |
| Section VII.11, the fixed set of the linear involution `T_u` on a sphere | `fixedPoints_flipSphere` | [`InvolutionsSquares.lean`](CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean) |
| Theorem VII.11.2, equivariant maps `(Sᵐ⁺¹, T_u) → (Sᵐ, T_w)`, with `Sq²` on the mapping cone | `theorem_VII_11_2` | [`InvolutionsSquares.lean`](CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean) |
| Theorem VII.11.3, equivariant maps `(Sᵐ⁺³, T_u) → (Sᵐ, T_w)`, with `Sq⁴` on the mapping cone | `theorem_VII_11_3` | [`InvolutionsSquares.lean`](CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean) |
| Theorem VII.11.4, equivariant maps `(Sᵐ⁺⁷, T_u) → (Sᵐ, T_w)`, with `Sq⁸` on the mapping cone | `theorem_VII_11_4` | [`InvolutionsSquares.lean`](CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean) |
| Section VII.11, `π₁ˢ ≈ ℤ₂`, and `[φ] ≠ 0` if and only if `Sq² ≠ 0` on the mapping cone of `φ` | `firstStableStem`, `sq_two_iff_stableClass_ne_zero` | [`InvolutionsStems.lean`](CompactTransformationGroups/ChapterVII/InvolutionsStems.lean) |
| Theorem VII.11.2 with the hypothesis `0 ≠ [φ] ∈ π₁ˢ` | `theorem_VII_11_2_stem` | [`InvolutionsStems.lean`](CompactTransformationGroups/ChapterVII/InvolutionsStems.lean) |
| Theorem VII.11.3 for `[φ]` an odd multiple of a generator of `π₃ˢ`, and of the Hopf class `ν` | `theorem_VII_11_3_stem`, `theorem_VII_11_3_nu` | [`InvolutionsStems.lean`](CompactTransformationGroups/ChapterVII/InvolutionsStems.lean) |
| Theorem VII.11.4 for `[φ]` an odd multiple of a generator of `π₇ˢ`, and of the Hopf class `σ` | `theorem_VII_11_4_stem`, `theorem_VII_11_4_sigma` | [`InvolutionsStems.lean`](CompactTransformationGroups/ChapterVII/InvolutionsStems.lean) |

**Not formalized:**

* In Section VII.4 the remark that the linear actions give most of the possibilities for `F` (p.
  388), the smoothness of the action of `ℤ_p` on `Cay P²` and the exclusion of `r = 0` for smooth
  actions of `ℤ₃` (p. 390), the homeomorphism of the complement of a tubular neighborhood of the
  orbit in `S⁴` with `S² × D²` (p. 391), and in the Brieskorn example the homotopy type of `X` and
  the remark `X ≈ ℂP^{2n−1} × D²` (p. 392).
* In Section VII.8 the examples on `Sⁿ × Sᵐ` with `F ≈ ℂP³` for `5 ≤ n ≤ 8` (p. 414).
* In the example on p. 425 (Section VII.10) the remarks on `π_i(F) ⊗ ℚ` and on the Whitehead product
  `π₃ ⊗ π₅ → π₇`.
* The computations `π₃ˢ ≈ ℤ₂₄` and `π₇ˢ ≈ ℤ₂₄₀` quoted for Theorems VII.11.3 and VII.11.4 (p. 428).
* The Leray spectral sequence of `X_G^N → BG^N` (p. 370), and that the preimage `E_G^N` of the
  `N`-skeleton of the base of a universal bundle has the Čech cohomology of a point in the degrees
  `< N`; this is a hypothesis on the space `E` in `remark_VII_1_universalBundle`.
* In Exercise VII.17 the similar actions on `S²ⁿ⁺¹ × S³`, `n ≥ 2`.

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
| `S^{n−1} × Dⁿ`, `S^{n−1} × S^{n−1}`, `φ` and `Σ_k^{2n−1}` (Section I.7) | `TopComb.SigmaPiece n`, `TopComb.SigmaTorus n`, `TopComb.sigmaPhi`, `TopComb.SigmaSpace n k` | [`SigmaSpaceBasic.lean`](../../lib/TopComb/TransformationGroups/SigmaSpaceBasic.lean) |
| `Σ_k^{2n−1}` as an `O(n)`-space over `D²` (p. 55) | `TopComb.sigmaSpaceOver hn k` | [`SigmaSpaceDisk.lean`](../../lib/TopComb/TransformationGroups/SigmaSpaceDisk.lean) |
| `G`-space over `X`, equivalence over `X` (Section V.5) | `TopComb.SpaceOver σ W`, `TopComb.SpaceOver.Equivalent` | [`OrthogonalSpaceOver.lean`](../../lib/TopComb/TransformationGroups/OrthogonalSpaceOver.lean) |
| `S = (N(H) ∩ N(K))/H ⊆ N(H)/H` (Section V.6) | `TopComb.normalizerInfQuotient` | [`SecondClassificationBridge.lean`](../../lib/TopComb/TransformationGroups/SecondClassificationBridge.lean) |
| proper `G`-space over `X` (pp. 253–254) | `TopComb.IsProperTube`, `TopComb.IsProper` | [`SecondClassificationProper.lean`](../../lib/TopComb/TransformationGroups/SecondClassificationProper.lean) |
| `Y(ρ, (Q, f))` (p. 255) | `TopComb.secondClassSpaceOver` | [`SecondClassificationSpace.lean`](../../lib/TopComb/TransformationGroups/SecondClassificationSpace.lean) |
| `π₀Γ(η|B₁)`, `Φ₀`, `π₀Γ(η|B₁)/Φ₀`, `[X, B; N, S]` (Sections V.6 and V.7) | `TopComb.SectionClasses`, `TopComb.secondClassPhi0`, `TopComb.SecondClassInvariants`, `TopComb.PairClasses` | [`SecondClassificationSections.lean`](../../lib/TopComb/TransformationGroups/SecondClassificationSections.lean) |
| `π₀Homeo_X^G(Y)` and `π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ))` (Section V.7) | `TopComb.SpaceOver.SelfEquivalenceClasses`, `TopComb.ReductionAutClasses` | [`SelfEquivalenceBasic.lean`](../../lib/TopComb/TransformationGroups/SelfEquivalenceBasic.lean) |
| self-equivalences of `S^{n−1} × S^{n−1}` over `I`, `W(φ)` over `D²` (Example V.7.4) | `TopComb.halfTurnGroup n`, `TopComb.halfTurnSpaceOver hn φ` | [`HalfTurnSpace.lean`](../../lib/TopComb/TransformationGroups/HalfTurnSpace.lean) |
| `W_k^{2n−1}` as an `O(n)`-space over `D²` (p. 275) | `TopComb.OrthBrieskorn`, `TopComb.orthBrieskornSpaceOver` | [`LensSpaceBrieskornOrbit.lean`](../../lib/TopComb/TransformationGroups/LensSpaceBrieskornOrbit.lean) |
| lens space `L(k, 1)` | `TauCeti.LensSpace k ![1, 1]`, the quotient of `S³` by `ζ(a, b) = (ζa, ζb)` | TauCeti |
| compact connected Lie group that is simple (p. 29) | nonabelian, and every connected normal subgroup is `{1}` or the group; `TopComb.CompactLieStructure.IsConnectedSimple` | [`StructureFactors.lean`](../../lib/TopComb/CompactLie/StructureFactors.lean) |
| boundary `V_{n+1,2}` of `P^{2n}(A₁)`, the unit tangent sphere bundle of `Sⁿ` (Section V.8) | `TopComb.UnitTangentSphere n` | [`PlumbingOneTangent.lean`](../../lib/TopComb/TransformationGroups/PlumbingOneTangent.lean) |
| the class `c₁` of the singular bundle over `S²` (Example V.5.2) | `TopComb.clutchingDegree` | [`UnitaryOverDiskClutching.lean`](../../lib/TopComb/TransformationGroups/UnitaryOverDiskClutching.lean) |
| `S^{4n−1}` with the linear action of `U(n)` as a space over `D³` (Example V.5.2) | `TopComb.UnitarySphere m`, `TopComb.unitarySphereSpaceOver m` | [`UnitaryOverDiskChernLinear.lean`](../../lib/TopComb/TransformationGroups/UnitaryOverDiskChernLinear.lean) |
| `Sp(n)` as a group of quaternionic matrices, `Sp(n − 1)`, `Sp(n − 2)`, `D⁵` (Example V.5.2) | `TopComb.QuatUnitary`, `TopComb.quatStabOne`, `TopComb.quatStabTwo`, `TopComb.DiskFive` | [`QuaternionicGroup.lean`](../../lib/TopComb/TransformationGroups/TwoOrbitExamples/QuaternionicGroup.lean), [`QuaternionicDisk.lean`](../../lib/TopComb/TransformationGroups/TwoOrbitExamples/QuaternionicDisk.lean) |
| `Sp(n)`-spaces over `D⁵` and their class in `H⁴(S⁴; π₃(S³)) ≅ ℤ` (Example V.5.2) | `TopComb.quatDiskOrbitType`, `TopComb.quatClass` | [`QuaternionicDisk.lean`](../../lib/TopComb/TransformationGroups/TwoOrbitExamples/QuaternionicDisk.lean) |
| `S^{8n−1}` with the linear action of `Sp(n)` as a space over `D⁵` (Example V.5.2) | `TopComb.QuatPairSphere`, `TopComb.quatSphereSpaceOver` | [`QuaternionicSphere.lean`](../../lib/TopComb/TransformationGroups/TwoOrbitExamples/QuaternionicSphere.lean) |
| `P^{2n}(A_k)` and its boundary (Section V.8) | `TopComb.Plumbing n k`, `TopComb.PlumbingBoundary n k` | [`PlumbingChain.lean`](../../lib/TopComb/TransformationGroups/PlumbingChain.lean) |
| `P^{2n}(T)` and its boundary for a graph `T` with `k` vertices, `n = m + 1` (Section V.8) | `TopComb.GraphPlumbing m T`, `TopComb.GraphPlumbingBoundary m T` | [`Basic.lean`](../../lib/TopComb/TransformationGroups/PlumbingTree/Basic.lean) |
| `G`-spaces over `D^{k+1}` as in Exercise V.8, the space of a map `φ : S^k → S²` | `TopComb.OrthogonalDiskClasses`, `TopComb.DefectSpace`, `TopComb.coneClass` | [`OverHigherDisksClasses.lean`](../../lib/TopComb/TransformationGroups/OverHigherDisksClasses.lean) |
| the diagonal action of `U(n)` on `S^{4n−1}` over `D³` (Exercise V.9) | `TopComb.DiagonalSphere`, `TopComb.diagonalSpaceOver` | [`OverHigherDisksDiagonal.lean`](../../lib/TopComb/TransformationGroups/OverHigherDisksDiagonal.lean) |
| smooth `G`-vector bundle (Section VI.2) | `TopComb.IsSmoothGVectorBundle`, `TopComb.SmoothGVectorBundle` | [`GBundle.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/GBundle.lean), [`Uniqueness.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/Uniqueness.lean) |
| invariant inner product (Section VI.2) | `TopComb.IsInvariantMetric` | [`GBundle.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/GBundle.lean) |
| open and closed invariant tubular neighborhood (p. 306) | `TopComb.IsInvariantTube`, `TopComb.IsClosedInvariantTube` | [`Isotopy.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/Isotopy.lean), [`ClosedTube.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/ClosedTube.lean) |
| equivariantly isotopic tubular neighborhoods (p. 309) | `TopComb.TubeIsotopic`, `TopComb.ClosedTubeIsotopic` | [`Isotopy.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/Isotopy.lean), [`ClosedTube.lean`](../../lib/TopComb/TransformationGroups/SmoothTubes/ClosedTube.lean) |
| smooth on a subset `A` (Theorem VI.4.2) | `TopComb.IsSmoothOnSet` | [`EquivariantAverage.lean`](../../lib/TopComb/TransformationGroups/SmoothApproximation/EquivariantAverage.lean) |
| smooth maps of `G ×_K Dⁿ` (Exercise VI.15) | `TopComb.IsSmoothDiskBundleMap` | [`DiskBundleTranslation.lean`](../../lib/TopComb/TransformationGroups/SmoothApproximation/DiskBundleTranslation.lean) |
| homotopy type of a CW-complex (Theorem V.1.6) | `TauCeti.CWType` | TauCeti |
| the actions in the correspondence of Theorem V.2.1 | `TopComb.IsComplementaryAction ρ m M` | [`ComplementaryDimensionSectionUniqueness.lean`](../../lib/TopComb/TransformationGroups/ComplementaryDimensionSectionUniqueness.lean) |
| "the action is equivalent to an orthogonal action" on `Sⁿ` | `TopComb.IsOrthogonalAction G M n` | [`OrthogonalActions.lean`](../../lib/TopComb/TransformationGroups/ContractibleManifolds/OrthogonalActions.lean) |

| the orbit structure `O(n)/O(n)` on `A`, `O(n)/O(n − 1)` on `B − A`, `O(n)/O(n − 2)` on `X − B`; amenable (Section V.10) | `TopComb.knotStructure n B A`, `TopComb.IsAmenableOverManifold`, with a given collar `TopComb.BoundaryCollar.IsAmenable` | [`KnotSpaceClass.lean`](../../lib/TopComb/TransformationGroups/KnotSpaceClass.lean), [`KnotSpaceBoundary.lean`](../../lib/TopComb/TransformationGroups/KnotSpaceBoundary.lean), [`KnotSpaceAmenable.lean`](../../lib/TopComb/TransformationGroups/KnotSpaceAmenable.lean) |
| the half ball `D³₊`, the disk `B²`, the disk `D²` (Theorem V.10.4) | `TopComb.HalfBall`, `TopComb.HalfBall.cap`, `TopComb.HalfBall.flat` | [`KnotSpaceHalfBall.lean`](../../lib/TopComb/TransformationGroups/KnotSpaceHalfBall.lean) |
| the double covering `M³(Σ)` of `S³` branched at `Σ` (Theorem V.11.5) | `TopComb.IsBranchedDoubleCover` | [`KnotManifoldBranched.lean`](../../lib/TopComb/TransformationGroups/KnotManifoldBranched.lean) |
| isotopy of a smooth manifold starting at the identity (Section VI.3) | `TauCeti.Diffeotopy` | TauCeti |
| functionally structured space, the induced structure on an orbit space, `C^∞` on `ℝ₊ × ℝᵐ` (Section VI.5) | `TopComb.Whitney.FunctionalStructure`, `TopComb.Whitney.FunctionalStructure.coinduced`, `TopComb.Whitney.SmoothHalf` | [`WhitneyFunctional.lean`](../../lib/TopComb/Smooth/WhitneyFunctional.lean), [`WhitneyBorel.lean`](../../lib/TopComb/Smooth/WhitneyBorel.lean) |
| smooth special `G`-manifold (p. 326); with the assumption of p. 326 on `N(H) ∩ N(K)`; with rigid pairs `(K, H)` | `TopComb.IsSpecialManifold`, `TopComb.IsLinearSpecialManifold`, `TopComb.IsRigidSpecialManifold` | [`SpecialManifold.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/SpecialManifold.lean), [`Rigidity.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/Rigidity.lean) |
| rigid pair `(K, H)` (Theorems VI.6.2 and VI.6.3) | `TopComb.IsRigidPair` | [`Rigidity.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/Rigidity.lean) |
| `φ : M → X` induces a diffeomorphism `M/G ≅ X` (p. 327) | `TopComb.IsSmoothOrbitMap` | [`OrbitMap.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/OrbitMap.lean) |
| isotopy of collars (p. 328) | `TopComb.IsCollarIsotopy` | [`CollarIsotopiesInverse.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/CollarIsotopiesInverse.lean) |
| special topological `G`-manifold over `X` (p. 331) | `TopComb.IsRigidTopologicalSpecial` | [`TopologicalSpecial.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/TopologicalSpecial.lean) |
| the sets `ℳ^∞(G, X)` and `ℳ⁰(G, X)` (p. 331) | `TopComb.SmoothSpecialClasses`, `TopComb.TopologicalSpecialClasses` | [`SmoothClassification.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/SmoothClassification.lean) |
| `π₀Diffeo_X^G(M)` and `π₀Homeo_X^G(M)` (p. 332) | `TopComb.DiffeoOverClasses`, `TopComb.HomeoOverClasses` | [`SelfEquivalences.lean`](../../lib/TopComb/TransformationGroups/SmoothSpecial/SelfEquivalences.lean) |
| `O(n)`-knot manifold (p. 333) | `TopComb.IsKnotManifold`, `TopComb.SmoothKnotManifold` | [`Pairs.lean`](../../lib/TopComb/TransformationGroups/SmoothKnots/Pairs.lean), [`Classification.lean`](../../lib/TopComb/TransformationGroups/SmoothKnots/Classification.lean) |
| pair `(X, Σ)` (Theorem VI.7.2) | `TopComb.IsKnotPair`, `TopComb.KnotPair` | [`Pairs.lean`](../../lib/TopComb/TransformationGroups/SmoothKnots/Pairs.lean), [`Classification.lean`](../../lib/TopComb/TransformationGroups/SmoothKnots/Classification.lean) |
| `(M/G, M^G) ≅ (X, Σ)` (p. 334) | `TopComb.IsKnotOrbitMap` | [`Pairs.lean`](../../lib/TopComb/TransformationGroups/SmoothKnots/Pairs.lean) |
| `SX`, `β : K_G(SX) → R(G)`, `ε* : R(G) → K_G(X)` (Section VI.10) | `TopComb.Suspension`, `TopComb.EquivariantVectorBundle.suspensionBeta`, `TopComb.EquivariantVectorBundle.pointPullback` | [`SuspensionKTheory.lean`](../../lib/TopComb/TransformationGroups/SuspensionKTheory.lean), [`SuspensionKTheorySpace.lean`](../../lib/TopComb/TransformationGroups/SuspensionKTheorySpace.lean) |
| `Θ_x`, `Θ_x − Θ_y` (Section VI.10) | `TopComb.tangentRep`, `TopComb.tangentDifference` | [`EquivariantJoinMapsTangent.lean`](../../lib/TopComb/TransformationGroups/EquivariantJoinMapsTangent.lean), [`EquivariantJoinMapsSphere.lean`](../../lib/TopComb/TransformationGroups/EquivariantJoinMapsSphere.lean) |
| `E^{2m}` for `G = ℤ_p` | `TopComb.CyclicSkeleton` | [`EquivariantJoinMapsSkeletonAction.lean`](../../lib/TopComb/TransformationGroups/EquivariantJoinMapsSkeletonAction.lean) |
| `Map(G, e; O(N), I)`, orthogonal `G`-vector bundle structure on `X × ℝᴺ`, orthogonal equivalence (Section VI.11) | `TopComb.BasedOrthogonalMaps`, `TopComb.OrthogonalBundleStructure`, `TopComb.OrthogonalBundleStructure.Equivalent` | [`OrthogonalBundleStructures.lean`](../../lib/TopComb/TransformationGroups/OrthogonalBundleStructures.lean) |
| `Ȟⁿ(X_G, A_G)`, the limit over the spaces `X_G^N`, and the group of the whole space (p. 370) | `TopComb.BorelCech.limitCohomology`, `TopComb.BorelCech.cohomology` | [`Stages.lean`](../../lib/TopComb/BorelCech/Stages.lean), [`Definition.lean`](../../lib/TopComb/BorelCech/Definition.lean) |
| `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`, for the circle (p. 373) | `TopComb.BorelCech.TotallyNonhomologous` | [`GysinModule.lean`](../../lib/TopComb/BorelCech/GysinModule.lean) |
| `P¹ : Ȟ⁴(X; ℤ_p) → Ȟ^{2p+2}(X; ℤ_p)` (Section VII.3) | `TopComb.Cech.reducedPower`; in the ring `Ȟ^*(X; ℤ_p)` `TopComb.Cech.ringPower` | [`PowerCech.lean`](../../lib/TopComb/CechBorel/PowerCech.lean), [`PowerRing.lean`](../../lib/TopComb/CechBorel/PowerRing.lean) |
| `Ȟⁿ_G(X, A)`, the cohomology of `(X_G, A_G)`; `H^*(BG)` and its action (Section VII.1) | `TopComb.CechBorel.cohomologyIn`, `TopComb.CechBorel.cohomology`, `TopComb.CechBorel.classifyingCohomology`, `TopComb.CechBorel.act` | [`Cohomology.lean`](../../lib/TopComb/CechBorel/Cohomology.lean), [`Module.lean`](../../lib/TopComb/CechBorel/Module.lean) |
| fibre bundle pair, cohomology extension of the fibre (pp. 371–372) | `TopComb.Cech.IsFiberBundlePair`, `TopComb.Cech.IsCohomologyExtension` | [`DualityBundlePairs.lean`](../../lib/TopComb/CechBorel/DualityBundlePairs.lean), [`DualityCellular.lean`](../../lib/TopComb/CechBorel/DualityCellular.lean) |
| totally nonhomologous to zero mod `p` (Section VII.1) | `TopComb.CechBorel.TotallyNonhomologous` | [`Lifts.lean`](../../lib/TopComb/CechBorel/Lifts.lean) |
| the Steenrod squares `Sqⁱ` in Čech cohomology and in `Ȟ^*_G` (Section VII.7) | `TopComb.Cech.sq`, `TopComb.CechBorel.sq` | [`SquaresCech.lean`](../../lib/TopComb/CechBorel/SquaresCech.lean), [`Squares.lean`](../../lib/TopComb/CechBorel/Squares.lean) |
| `X ∼_p Pʰ(n)`, `X ∼_ℤ Pʰ(n)` (Sections VII.3 and VII.5) | `TopComb.Cech.IsCohomologyProjectiveSpace R X h n` | [`ProjectiveCohomologyRing.lean`](../../lib/TopComb/CechBorel/ProjectiveCohomologyRing.lean) |
| Poincaré duality pair over a field, of formal dimension `n` (p. 400) | `TopComb.Cech.IsPoincareDualityPair` | [`DualityPairs.lean`](../../lib/TopComb/CechBorel/DualityPairs.lean) |
| `X ∼ Sⁿ × Sᵐ`, `X ∼ P²(q) # −P²(q)` (Section VII.8) | `TopComb.Cech.IsCohomologySphereProduct`, `TopComb.Cech.IsCohomologyProjectiveSum` | [`DualityBases.lean`](../../lib/TopComb/CechBorel/DualityBases.lean) |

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
`|K|`. These forms are stated for simplicial actions, which the book allows by passing to the second
barycentric subdivision (p. 117). For pairs, `(|K|^G, |L|^G)` is the fixed set with the preimage of
`|L|` in it, and `(|K|/G, |L|/G)` the orbit space with the image of `|L|`; the forms for pairs are
proved on the second barycentric subdivision, where `L` becomes a full subcomplex, and the
simplicial and singular ranks of full subcomplex pairs agree
(`TopComb.Smith.rankENat_relHomology_restrictSubcomplex`).

**`X ∼_R S^{n₁} × ⋯ × S^{n_k}`, all `nᵢ` odd** (Section VII.10). `TopComb.Cech.IsOddSphereProduct R
X n`, for `n : Fin k → ℕ`: there are classes `aᵢ ∈ Ȟ^{nᵢ}(X; R)` and an isomorphism of `R`-algebras
`Λ_R(e₁, …, e_k) ≅ Ȟ^*(X; R)` with `eᵢ ↦ aᵢ`; `Λ_R` is Mathlib's `ExteriorAlgebra R (Fin k → R)`.
The oddness of the `nᵢ` is a hypothesis of the statements. Products of unit spheres have the
property over `ℤ` (`TopComb.Cech.isOddSphereProduct_spheres`). This reading is confirmed by the
maintainer.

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
`TopComb.Smith.smithDiskEquiv`. These readings are confirmed by the maintainer. The remark that
`ρ = σ` and `ρ = τ` give the same isomorphism is `remark_III_5_3`; it also states this for all
`ρ = τ^i`, `1 ≤ i ≤ p − 1`, since the exponents `i` and `p − i` alternate in the composite.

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
* The cohomology diagrams induced by (3.6) and (3.7), which the book does not display, are stated
  for the Smith sequences (7.5) of `τ^i` and `τ^j`, `1 ≤ i ≤ j ≤ p − 1` (`i < j` for (3.6)); the
  book's are `i = 1`, `j = p − 1`. `Ȟⁿ(X, A)` is formed there with the `G`-coverings
  (`diagram_III_7_3_6`, `diagram_III_7_3_7`).
* The remark after Theorem III.7.11 is stated for disks and `G` cyclic of prime order, as in the
  discussion following Theorem III.5.2. The isomorphism goes from `Ȟʳ(X^G, A^G; 𝔽_p)` to
  `Ȟⁿ(X, A; 𝔽_p)`: the maps `δ^*` of (7.5), followed by the inverse of
  `i^* : Ȟⁿ(X, A) → Ȟⁿ_ρ(X, A)`; it is the same for `ρ = σ` and `ρ = τ` (`remark_III_7_11`). For
  `r = n` it is the inverse of the restriction (`remark_III_7_11_top`).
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

**Corollary III.7.15 and Exercises III.7 and III.8.** "A canonical isomorphism `Ȟ*(X/G) ≈ Ȟ*(Y/G)`
in degrees `< n`" is formalized as: both maps `X/G ← X ×_G Y → Y/G` induce isomorphisms in degrees
`i < n`, and compact spaces are Hausdorff (`corollary_III_7_15`). The proof uses the vanishing of
`Ȟ*(X × Y, X × B)` below `n` for compact `X` and `Y` and the Vietoris–Begle theorem for the
projections of `X × Y` (`TopComb.Cech.subsingleton_cohomology_prod`,
`TopComb.Cech.isIso_cohomologyMap_fst`). In Exercise III.7 the pairs are closed and invariant, the
fixed pairs are `(X^P, X^P ∩ A)` and the orbit pairs `(X/G, π(A))` (`exercise_III_7`). In Exercise
III.8 `X` is compact Hausdorff, `X^G × B` is the image of `X^G × E` in `X ×_G E`, and the
restriction `Ȟⁱ(X ×_G E; ℤ_p) → Ȟⁱ(X^G × B; ℤ_p)` is an isomorphism for `n < i < N − 1` and an
epimorphism for `i = n` when `n < N − 1`, where the book has `n < N` (`exercise_III_8`). The case
`n = N − 1` is not formalized. The book asks for `X` paracompact in the first part of the exercise
and finitistic in the second. These readings are confirmed by the maintainer.

**Section III.8.** Theorems III.8.1 and III.8.2 are stated as printed, for paracompact Hausdorff
finitistic spaces (`theorem_III_8_1`, `theorem_III_8_2`). `ℤ_p ⊕ ℤ_p` is
`Multiplicative (ZMod p × ZMod p)`, "`G` acts freely" means that `g • x = x` only if `g = 1`, and an
abelian subgroup is a subgroup whose elements commute. An integral cohomology sphere is a space `X`
with `Ȟⁱ(X; ℤ)` free of rank `1` for `i = 0` and `i = n`, of rank `2` in degree `0` for `n = 0`, and
zero otherwise, for some `n` (`TopComb.Cech.IsIntCohomologySphere`); by the Bockstein sequence it is
a mod `p` cohomology sphere for every prime `p`. The proof of III.8.1 uses the Smith sequences (7.5)
of a subgroup `A ≅ ℤ_p` on `X` and of a complementary `B ≅ ℤ_p` on `X/A`, their naturality under
`X → X/A`, (7.6) and Theorem III.7.9, in place of Corollary III.7.14, lens spaces and the Künneth
formula; for even `n` it uses Euler characteristics (III.7.10). The remark on p. 148 is stated for
finite groups acting freely on finitistic Čech cohomology spheres of even dimension, mod `p` for
every prime `p` dividing `|G|` and integral, and is proved with Euler characteristics (III.7.10) in
place of the Lefschetz fixed point theorem (`remark_III_8_even_cech`); for compact Lie groups see
Theorem III.8.5 below. These readings are confirmed by the maintainer.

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
(`remark_III_7_15_contractible`, `remark_III_7_15_acyclic`, `remark_III_7_15_finitistic`). These
readings are confirmed by the maintainer.

**The remark on `S^∞ * K` (p. 148).** `S^∞` has the metric topology, as above, and the join
`S^∞ * K` the coarsest topology for which its coordinates are continuous. `K` is any space, and
metrizable where Čech cohomology is used. A homology `n`-sphere is an integral Čech cohomology
sphere, and `(S^∞ * K) × Sⁿ` is also shown to be homotopy equivalent to `Sⁿ`
(`remark_III_7_15_join`, `remark_III_7_15_join_prod`, `remark_III_7_15_join_finitistic`). These
readings are confirmed by the maintainer.

**Theorem III.8.5.** "Can act freely on a sphere" is read as: acts freely on a finitistic
paracompact Hausdorff space that is a mod `p` Čech cohomology `n`-sphere for every prime `p`. `S³`
is the group of unit quaternions, `N(S¹)` is the subgroup generated by `S¹` and `j`, and
"isomorphic" means isomorphic as topological groups (`theorem_III_8_5`). The proof does not use the
classification of the compact connected groups of rank one: the Lie algebra is `ℝ` or has the
quaternion brackets, the lifted adjoint representation gives `S³ ≅ G₀`, and "every automorphism of
`S³` is inner" is used in the form: each `Ad g` is `Ad h` for some `h ∈ G₀`. The remark on p. 148
for compact Lie groups is proved with Theorem III.7.10 in place of the Lefschetz fixed point
theorem, and "`ℤ₂` or trivial" is `Finite G ∧ Nat.card G ≤ 2` (`remark_III_8_even_lie`). These
readings are confirmed by the maintainer.

Theorem III.8.5 is formalized as the implication from a free action to the three groups. In the
other direction, left multiplication by unit quaternions is free on `S³`, so that `S³` and its
subgroups `S¹` and `N(S¹)` act freely on `S³` (`theorem_III_8_5_translation`). That the three groups
are pairwise not isomorphic is not stated.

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

**Section III.10 from (10.4) on.** The circle `T` acts continuously on a paracompact Hausdorff space
`X`, and the orbit space `X*` is assumed finitistic: under this hypothesis the relative Thom
isomorphism for the 2-disk bundle of the free part, which the book assumes (p. 161), holds in the
library (`TopComb.Cech.bijective_thomMap_thomClass`). Lemma III.10.4 is stated relative to a closed
invariant `A ⊆ X`, as `Ȟⁱ⁺²(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^T)` together with `Ȟᵏ(M_π, X' ∪ M_A) = 0`
for `k < 2`, where `X' = X ∪ F` and `F` is the mapping cylinder of `π` over `X^T`. The package
states that the isomorphism exists; the library isomorphism `TopComb.Cech.semifreeThomIso` is the
direct limit, over the closed neighbourhoods `N*` of `X^T`, of the Thom isomorphisms of the free
parts `π⁻¹(X* ∖ int N*)`. "Finitely many orbit types" is read as finitely many isotropy groups and
"rational coefficients" as modules over a commutative `ℚ`-algebra; the rational case is stated for
`A = ∅`. The sequences (10.5) and (10.6) are stated as exactness at each place with the maps named:
a product replaces `⊕`, the beginning of each sequence is stated separately, and the third map is
`(a, h) ↦ μ^*a − δh`; (10.5) is the case `A = ∅` of (10.6). The Euler class is that of the free part
over `B_N = X* ∖ int N*`, in `Ȟ²(B_N; R)`, and `μ^*` is identified with `a ↦ e ∪ a` on the classes
restricted from `Ȟ(X*, A* ∪ N*)` (`remark_III_10_5`). Cup products are the Alexander–Whitney
products of nerves, with `Ȟ(Y; R)` acting on `Ȟ(Y, B; M)` for a module `M` over a commutative ring
`R`; in Lemma III.10.8, `αᵏβ` is `αᵏ ∪ β` (`lemma_III_10_8`). These readings are confirmed by the
maintainer. The rational case of Lemma III.10.4 relative to a closed invariant `A`, as needed for
(10.6), is `lemma_III_10_4_rational_relative`, and (10.6) with rational coefficients is
`equation_III_10_6_rational`. The forms of `SmithGysinParacompact.lean` have no assumption on `X*`:
there the Thom isomorphism of the free part is proved for all paracompact Hausdorff spaces
(`TopComb.Cech.IsThomClass.isThom_of_free`), by a comparison of the free circle space `P` with
`E_N × P`, `E_N` the join of `N + 1` circles, and the theorem of Vietoris and Begle.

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

**The remark after Theorem III.10.12 for `(ℤ_p)ᵏ`.** Hypotheses as for Theorem III.7.11: `X` is
paracompact, Hausdorff and finitistic, and a mod `p` Čech cohomology `n`-sphere. The group is
`Fin k → Multiplicative (ZMod p)`. The numbers `r(H)` form a function on the subgroups with values
in `ℤ`, `r(H) = −1` for an empty fixed set. The subgroups of index `p` are the members of a finite
set with this condition.

**The remark after Theorem III.10.12.** The book remarks that the theorem generalizes to actions
with stationary points and does not print the formula. It is stated as `n − r₀ = ∑_H (r(H) − r₀)`,
where `Σ^{Tᵏ}` is a rational Čech cohomology `r₀`-sphere, together with `r₀ ≤ r(H) ≤ n` and
`r(H) − r₀` even; the sum is over the finite set of the `H` with `Σ^H ≠ Σ^{Tᵏ}`, the others having
`r(H) = r₀` (`remark_III_10_12`). For `r₀ = −1` it is Theorem III.10.12. This reading is confirmed
by the maintainer.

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

**Exercise III.2.** The exercise describes a derivation of Theorem III.5.1 from Theorem III.5.2, and
similarly for Theorem III.7.11. These theorems are formalized with other proofs, and the derivation
is not stated separately. These readings are confirmed by the maintainer.

**Exercise III.3.** In the mod `p` part `r < n`: for `r = n` the trivial action on a sphere gives
`K/G = K`, whose top homology is `𝔽_p`. The case `r = −1` is `K^G = ∅`, and "`≅ 𝔽_p`" and "`= 0`"
are stated as rank `1` and rank `0` (`exercise_III_3`). In the integral part `r` is an integer,
`−1 ≤ r ≤ n`, whose existence is part of the conclusion; for `n = 0` and even `n − r` the two groups
`ℤ` lie in the same degree, and that `n − r` is even if and only if `G` acts trivially on
`H_n(K; ℤ)` is stated for every prime `p` (`exercise_III_3_integral`). The restatement in cohomology
is for finitistic spaces in Čech cohomology, where the groups `ℤ_p` occur in the degrees
`r + 3, r + 5, …` (`exercise_III_3_cohomology`, `exercise_III_3_cohomology_integral`). These
readings are confirmed by the maintainer.

**Exercise III.4.** The coefficients are any commutative ring, the action is regular, and "`G`
acts freely on the simplices of `K` not in `L`" means that `h` fixes such a simplex only if
`h = 1` (`exercise_III_4`). These readings are confirmed by the maintainer.

**Exercise III.5.** An edge `(u, v)` is a pair of vertices of a common simplex, `u = v` allowed,
as in the book's use of `(v, v)` on p. 116 (`exercise_III_5`, `TopComb.Smith.EdgeCondition`). These
readings are confirmed by the maintainer.

**Exercises III.1, III.6, III.9 and III.13.** In Exercise III.1, "`H(K; ℤ)` finitely generated" is
read as: each `H_i(K; ℤ)` is finitely generated (`exercise_III_1`); the generalization to finitistic
spaces is stated for closed invariant pairs, with "finitely generated" meaning finitely generated in
each degree and zero in large degrees (`exercise_III_1_cech`). In Exercises III.1 and III.9 `X` is
paracompact Hausdorff, as in the book's definition of finitistic. In Exercise III.13 `χ` is taken in
mod `p` Čech cohomology; it equals the integral Euler characteristic of `X`
(`TopComb.Cech.gradedEulerChar_eq_intEulerChar`). In Exercise III.6 regularity is not assumed, local
finiteness is used only for the existence of a minimal invariant subcovering, and `K(𝒰)/G ≅ K(𝒰_G)`
is a bijection of vertices that matches faces (`exercise_III_6`). These readings are confirmed by
the maintainer.

In Exercise III.13 the ranks of `Ȟⁱ(X; ℤ_p)` are finite and vanish for large `i`, and by Theorem
III.7.10 the same holds for `X^G`, so that `χ(X^G)` is a finite sum (`theorem_III_7_10`).

**Exercise III.11.** The exercise is stated for odd `n` (`exercise_III_11`). For even `n` the group
can act nontrivially on `Ȟⁿ`: for the antipodal action of `ℤ₂` on `S²`, `H¹(ℤ₂; ℤ) = 0` and
`H⁴(ℤ₂; ℤ) ≅ ℤ₂`. `exercise_III_11_coefficients` is the isomorphism `Hⁱ(G; Ȟⁿ(S; ℤ)) ≅ Hⁱ⁺ⁿ⁺¹(G; ℤ)`
for all `n > 0`. The proof is dimension shifting along a complex of germs of cochains in place of
the Gysin sequences of the hint. These readings are confirmed by the maintainer.

**Exercises III.10 and III.12.** In Exercise III.10 the mod `p` cohomology sphere of dimension `−1`
is the empty set (`exercise_III_10`). In Exercise III.12 the unit quaternions are `unitary ℍ[ℝ]`,
`X` is paracompact Hausdorff, and the orbit space `X*` is finitistic, as for the circle in (10.5)
and (10.6). The sequence is stated in Čech cohomology as exactness at every place, in the degrees
below `3`, where the summand with shifted degree is absent, and in the degrees `i + 3`
(`exercise_III_12`, `exercise_III_12_pair`). These readings are confirmed by the maintainer.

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

**Singular forms in Chapter IV.** Corollary IV.1.5 and Theorems IV.2.6 and IV.7.2 are stated in Čech
cohomology and also with the book's hypotheses in singular cohomology (`corollary_IV_1_5_singular`,
`corollary_IV_1_5_mod_singular`, `theorem_IV_2_6_singular`, `theorem_IV_7_2_singular`), with
`TopComb.Cech.IsSingularAcyclic`, `TopComb.Cech.IsSingularIntCohomologySphere` and
`TopComb.Cech.IsSingularModCohomologyDisk`. The singular forms follow from the Čech forms, because
Čech and singular cohomology agree on second countable manifolds, on the fixed sets of locally
smooth actions on them and on their retracts. In them `M` is second countable, in Corollary IV.1.5
in place of paracompact, and lies in the lowest universe. These readings are confirmed by the
maintainer.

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

**Theorem IV.4.4, Corollary IV.4.5 and Exercise IV.10.** The condition `H₁(−; ℤ₂) = 0` is stated as
`Ȟ¹(−; ℤ₂) = 0`, and as printed, in singular homology, in the theorems with the suffix `_singular`.
The manifold with boundary `M* − C*`, of dimension `n − d = k + 1`, is orientable when its interior
is; for `n = d` it is discrete by Theorem IV.4.3. `M/G` is connected, as throughout Section IV.4. In
Exercise IV.10 the set `E` is nonempty and `M/G` is connected, and "`n − dim E` is even" is stated
for the covering dimension `e = dim E ≤ n`. The proof of Theorem IV.4.4 follows double coverings of
`M − C` across charts adapted to the orbit-type strata, in place of the fundamental group and the
exact sequence of a triple; the proof of Exercise IV.10 uses the determinants of the slice
representations. These readings are confirmed by the maintainer.

**Theorem IV.4.6 and Corollary IV.4.7.** `C*` is the union of the components `D` of the sets
`M*_(L)` with `dim D + d + 4 ≤ n`. As in Theorem IV.4.4, `H₁(−; ℤ₂) = 0` is stated as `Ȟ¹(−; ℤ₂) =
0`, and as printed in `theorem_IV_4_6_singular`; `M* − C*` is a manifold with boundary of dimension
`n − d = k + 1` and orientable when its interior is, and a discrete space for `n = d`; `M/G` is
connected. The proof excludes the projective plane as an orbit space of a slice sphere by Theorem
IV.4.4 and principal `ℤ`-bundles, in place of the list of the surfaces with `H₁(−; ℚ) = 0`. These
readings are confirmed by the maintainer.

**Section IV.5.** `G` is a compact Lie group acting locally smoothly on an `n`-manifold `M` with
`M*` connected, as in Section IV.3, and `H` is a principal isotropy group. A maximal torus `T` of
`H` is `TopComb.IsMaximalTorusOf H T`: `T ≤ H`, and `T` is a maximal torus of `H` (TauCeti's
`IsMaximalTorus`, a maximal compact connected commutative subgroup). `M₀^T` is
`TopComb.principalFixedComponents G H T M`, the union of the components of `M^T` that meet `M_(H)`;
the natural map is a homeomorphism `e` with `e(N(T)(x)) = G(x)`, and a set of principal orbits is
the set of orbits of points on principal orbits (`theorem_IV_5_2`). The rank of a subgroup `K` is
`TopComb.lieRank K`, the largest covering dimension of a torus in `K`. The inequality of Theorem
IV.5.3 is stated as `dim M^{T′} + d + rank G ≤ n + rank H` (`theorem_IV_5_3`). For a rational
homology `n`-sphere with `M^{T′} = ∅` (the book's `dim ∅ = −1`) it is stated as
`d + rank G ≤ n + 1 + rank H`, where a rational homology `n`-sphere is a compact manifold that is a
rational Čech cohomology `n`-sphere (`theorem_IV_5_3_sphere`). This form is confirmed by the
maintainer. The proof of Theorem IV.5.3 runs by induction over orthogonal representations and
reduces to linear slices, and for spheres it applies Borel's formula (Theorem III.10.12) at a point
fixed by a subtorus of codimension one, in place of the reduction through `N(T)/T`. Corollary IV.5.4
is stated for connected `G` (`corollary_IV_5_4`, `corollary_IV_5_4_manifold`): for `G = T² ⋊ ℤ₂`,
with `ℤ₂` exchanging the two circle factors, and `H = S¹ × 1`, the group `G` acts effectively on
`G/H` and `dim G/H = 1 < 3 = rank G + rank H`. This restriction is confirmed by the maintainer. The
step of its proof that an effective action is effective on `G/H` is `corollary_IV_5_4_faithfulSMul`.

**Section IV.6 and Theorem IV.7.3.** Spheres are Čech cohomology spheres. Theorem IV.6.1 assumes `G
≠ 1`, since the trivial group is neither transitive nor one of the listed groups. The manifold `M`
is second countable; it is compact, since `Hₙ(M; ℚ) = 0` for a noncompact connected `n`-manifold.
The proof writes `M` as `(G/H × P)/K₀`, with `P` a component of `M^H` and `K₀` the identity
component of `N(H)/H`, and compares Gysin sequences. In Corollary IV.6.3 the orbit space is
connected, "precisely two types of orbits in some neighborhood of `G(x)`" means that all
sufficiently small neighbourhoods of `G(x)` meet exactly two orbit types
(`TopComb.HasTwoOrbitTypesNear`), and "`M*` is a manifold with boundary `M*_(K)` near `x*`" is
stated for an open neighbourhood of `x*` in `M*`. In Theorem IV.7.3 "`C` consists of exactly one
orbit `G(x)`" is `C ⊆ G(x)`, with `C` the orbit of `x` under the identity component of `G`, since
`C` is connected and `G(x)` need not be connected; so `C = G(x)` if `G` is connected, and `C = {x}`
if `G(x)` is singular. The dimension `d` is the covering dimension of `G/K`, `K` a principal
isotropy group. These readings are confirmed by the maintainer.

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
* Theorem IV.8.5: "acyclic over the integers" is stated in Čech cohomology (`theorem_IV_8_5`) and in
  singular cohomology (`theorem_IV_8_5_singular`). An orthogonal action is the action of a
  continuous homomorphism `ρ : G → O(n)` on `ℝⁿ`. The proof labels the surface `M*` by the orbit
  types and shows, from the Mayer–Vietoris sequence of two invariant closed sets that meet around an
  orbit, that it is an open cone with constant labels on the open rays; this replaces the
  connectedness of `B* ∪ E*` and the reduction to finite groups. This reading is confirmed by the
  maintainer.
* Theorem IV.8.6: `H₁(M; ℤ) = 0` is stated as `Ȟ¹(M; ℤ_p) = 0` for all prime numbers `p`
  (`theorem_IV_8_6`) and as printed (`theorem_IV_8_6_singular`). The 2-disk is the closed unit disk
  of `ℂ`, and its unit circle corresponds to `B*`. The proof excludes exceptional orbits by
  principal `ℤ_p`-bundles over `M` made from a function `M* → S¹` that winds once around the
  exceptional orbit, in place of duality and mapping cylinders. This reading is confirmed by the
  maintainer.
* Theorem IV.8.7 (i) is stated for all `d`, and without the hypotheses that `M` is compact and
  orientable, which its proof does not use (`theorem_IV_8_7_i`). The proof follows a loop in a
  special exceptional orbit along which the double cover dual to the special exceptional orbits is
  not trivial, and whose square is homotopic to a loop in a principal orbit, in place of arcs in
  `M*` and duality. This form is confirmed by the maintainer.
* Theorem IV.8.7 (ii) is stated without the hypothesis that `M` is orientable, which its proof does
  not use (`theorem_IV_8_7_ii`). The number `kᵢ` of sheets of `P → Qᵢ` is the index of a principal
  isotropy group in the isotropy group of a point of `Qᵢ`, and the finiteness of the set of
  exceptional orbits is part of the conclusion. The proof does not cut `M*` along arcs and does not
  use duality: the kernel of `H₁(M; ℤ) → H₁(M*; ℤ)` is generated by the classes of loops in the
  exceptional orbits, since a principal bundle over `M` with a discrete abelian group that is
  trivial on these loops is the pull-back of a bundle over `M*`; principal `ℤ/kᵢ`-bundles show that
  these classes generate `⨁ ℤ/kᵢ`; and `H₁(M*; ℤ)` is free, since `M*` is a retract of the
  complement of a point in its double. These readings are confirmed by the maintainer.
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
`(S¹)ʳ` with Haar measure gives an equivariant map `M → G`, and with it the product. These readings
are confirmed by the maintainer.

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

**Exercises IV.3 and IV.6.** In Exercise IV.3 the circle is the unit sphere of `ℝ²`, and "equivalent
to an orthogonal action" is an equivariant homeomorphism onto the unit circle of an orthogonal
representation. "Cyclic or dihedral" is stated for effective actions; the group of order two and the
Klein four-group are the dihedral groups `D₁` and `D₂`. Local smoothness is not used
(`exercise_IV_3`). In Exercise IV.6 orientability and finite type have the Čech forms of Theorem
IV.10.4 (`exercise_IV_6`). These readings are confirmed by the maintainer.

**Exercises IV.2, IV.8, IV.12 and IV.13.** In Exercise IV.2 the action is effective: a factor that
acts trivially makes `dim G` arbitrarily large; `r ≤ n` is part of the statement (`exercise_IV_2`).
In Exercise IV.8 the dimension of the orbits is the covering dimension of `SO(3)/H`, and the
singular orbits are counted as points of the orbit space (`exercise_IV_8`). Exercise IV.12 is stated
for `k ≥ 1` and connected `M/G`: for `k = 0` the reflection `x ↦ −x` of `ℝ³` has an isolated
stationary point; `H₁(M; ℤ₂) = 0` is stated in Čech cohomology and, in `exercise_IV_12_singular`, as
printed. In Exercise IV.13 "connected" includes nonempty (`exercise_IV_13`). These readings are
confirmed by the maintainer.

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
embedding `∂M × I → M` onto a neighbourhood of `∂M` (`theorem_V_1_5`). These readings are confirmed
by the maintainer.

**Theorem V.1.6.** The manifold is a paracompact Hausdorff space with charts to `ℝⁿ`, or a manifold
with boundary in the sense of `TopComb.IsManifoldWithBoundaryOfDim`; it need not be connected. "Has
the homotopy type of a CW-complex" is TauCeti's `CWType`. The proof uses the nerve of a cover by
balls in place of a triangulation of `ℝⁿ`. These readings are confirmed by the maintainer.

**Theorem V.2.1.** The theorem is stated in integral Čech cohomology: `M` is a compact `n`-manifold
that is an integral Čech cohomology `n`-sphere, `G` a compact Lie group acting locally smoothly with
principal isotropy group `H`, and `d` the covering dimension of `G/H`. "`dim M^G = n − d − 1`" is
read as: some point of `M^G` has a neighbourhood in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`, and
`n − d − 1 ≥ 1` (`theorem_V_2_1_b`). The Čech form with `n − d − 1 ≥ 1` is confirmed by the
maintainer. Part (a) is stated with one continuous representation `ρ : G → O(d + 1)` for all
nonfixed orbits: each is principal and has a homeomorphism onto the unit sphere of `ℝᵈ⁺¹` carrying
the action to `ρ` (`theorem_V_2_1_a`). These readings are confirmed by the maintainer.

**Theorem V.2.1(c), (d).** The hypotheses are those of parts (a) and (b), with spaces in the lowest
universe. "Acyclic" is `TopComb.Cech.IsAcyclic`, and the boundary `M^G` of `M*` is its image under
the orbit map. The cross section is a continuous `s : M* → M` with `π ∘ s = id` and values in `M^H`.
The proof of (c) uses the Leray–Hirsch theorem over all fields in place of the Gysin sequence. These
readings are confirmed by the maintainer.

**Theorem V.2.1, the correspondence.** The given orthogonal action is a continuous homomorphism
`ρ : G → O(d + 1)` that is transitive on `Sᵈ`, `m = n − d − 1 ≥ 1`, and the acyclic manifolds with
boundary are compact. The bijection is stated by its parts, without the classes themselves. For
existence the space `{(w, x) | ‖w‖ = φ(x)} ⊆ ℝᵈ⁺¹ × X`, with `φ⁻¹(0) = ∂X`, takes the place of
`∂(Dᵈ⁺¹ × X)`. These readings are confirmed by the maintainer.

**Theorem V.2.1 for `n − d − 1 = 0`.** `dim M^G = 0` is read as: some fixed point is isolated in
`M^G`. Then `M^G` is a pair of points, `M*` is an arc, and `M` is equivariantly the unit sphere of
`ℝᵈ⁺¹ × ℝ` with an orthogonal action on `ℝᵈ⁺¹`; the proof uses the arc of orbits in place of the
Gysin sequence. `M` is simply connected exactly for `d ≥ 1`; for `d = 0` it is a circle with a
reflection (`theorem_V_2_1_zero_simplyConnected`). So the last assertion of the theorem, that `M` is
simply connected if and only if `M*` is, is stated for `d ≥ 1` in this case: for `ℤ₂` acting on `S¹`
by a reflection, `M*` is an arc and `M` is not simply connected. This reading is confirmed by the
maintainer.

**Corollaries V.2.2 and V.2.3.** A homotopy `n`-sphere is a compact `n`-manifold homotopy equivalent
to `Sⁿ`. As in Theorem V.2.1, `dim M^G = n − d − 1` is read as: some fixed point has a neighbourhood
in `M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`; the value `n − d − 1 = 0` is included. The group `G` and the
spaces are in the lowest universe. The characterization of balls is proved in the library from the
topological Poincaré theorem in dimension `k ≥ 5` (for the double of the manifold) and the
generalized Schoenflies theorem, and from the classifications of 1-manifolds and compact surfaces
for `k = 1, 2`. For the last assertion of Corollary V.2.2 the `(n + 1)`-dimensional action is
constructed directly from `M*` and the representation `ρ ⊕ 1`; its fixed point set is the double of
`M*`, and it is orthogonal by the first two assertions. Corollary V.2.3 is stated for `n ≥ 2` and
for locally smooth actions, as in the rest of the section. The rotation is `z ↦ zᵏ` for some `k ≥
1`, and `k = 1` if the action is effective. The balls of p. 232 have dimension `k ≥ 1`. These
readings are confirmed by the maintainer.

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
`H` the stabilizers of the last basis vector and of the last two (`remark_V_4_3`). These readings
are confirmed by the maintainer.

**Section V.4: the Straightening Lemma.** `Homeo_I^G(M_π)` is the subgroup of `M_π ≃ₜ M_π` of
equivariant homeomorphisms commuting with the height `M_π → I`, with the topology induced from the
compact-open topology of `C(M_π, M_π)`; the identification with the topology of uniform convergence
is not stated. The base of `M_π` is glued at height `1`, so the book's `t` is `1 − height`.
`[N(H) ∩ N(K)]/H` is the image of the action of `N(H) ∩ N(K)` by right translations, whose kernel is
`H`, and the map from the quotient is a closed embedding (`remark_V_4_monomorphism`); Lemma V.4.1
states that this image is a strong deformation retract (`lemma_V_4_1`). In the proof, the tube about
`[N(H) ∩ N(K)]/H` in `N(H)/H` is replaced by a deformation of all of `G/H` inside an orthogonal
neighbourhood retract, and Dowker's insertion theorem by an explicit continuous function. For
`S(π)`, `π` is `R_a : gH ↦ g a⁻¹ K` and `K' = a⁻¹ K a` (`remark_V_4_1_general`). These readings are
confirmed by the maintainer.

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
group and `X` hereditarily paracompact, as Theorem II.7.1 does (`section_V_5_homotopy_invariance`).
These readings are confirmed by the maintainer.

**Theorem V.5.1.** The book composes maps from left to right (p. 248) and writes `μ'ψ'` and `ψθ`;
here they are `ψ' ∘ μ|` and `θ ∘ ψ`. The set `π₀Γ(μ)` and the action `Θ₀` are not formed as such:
the theorem states that every `W` is equivalent to some `W(ρ, σ, ψ)` (`theorem_V_5_1_surjective`),
and that `W(ψ) ≅ W(ψ')` exactly when `ψ' ∘ μ|` is equivariantly homotopic over `B` to `θ ∘ ψ` for
self-equivalences `μ` and `θ` (`theorem_V_5_1_equivalent_iff`). Injectivity is proved with the
retraction of the mapping cylinder in place of Theorem V.3.3 and Corollary V.4.1. `B` is connected,
or a union of clopen connected pieces with the orbit types constant on each piece
(`theorem_V_5_1_surjective_pieces`). `X` need not be Hausdorff. That `W(ρ, σ, ψ)` has the bundles
`ρ` and `σ`, up to equivalence, is a separate theorem (`theorem_V_5_1_bundles`). These readings are
confirmed by the maintainer.

**Example V.5.2.** `n = m + 2`, `U(n)` is the group of unitary matrices indexed by two basis vectors
and `m` others, and the spaces are Hausdorff. The class `c₁(σ)` is read as the clutching degree of
the principal `S¹`-bundle of `σ` over the two closed hemispheres of `S²`; its sign relative to the
Chern class is not fixed, and the classification does not depend on it
(`example_V_5_2_classification`). These readings are confirmed by the maintainer. The linear action
has the class `1` for the orbit map `(2 Re ⟨u, v⟩, −2 Im ⟨u, v⟩, |u|² − |v|²)`. Homology spheres are
integral Čech cohomology spheres.

**Example V.5.2, further statements.** The spaces `W` are Hausdorff `U(n)`-spaces in `Type`,
`n = m + 2`. "Manifold with locally smooth action" is: compact Hausdorff, locally homeomorphic to
`ℝ^{4n−1}`, and `TopComb.IsLocallySmooth`; it is proved by comparing `W` over a neighborhood of a
point of `S²` with the linear action, in place of the linear tube `M_π`. `T` is the torus of the
matrices `diag(1, z₂, …, z_n)`; that it is maximal in `U(n − 1)` is not part of the statements.
`W^T → S²` is a principal bundle in the sense of equivariant charts, and "associated with `σ`" is
the statement that `(g, w) ↦ g w` identifies `U(n)/U(n − 1) ×_{S¹} W^T` with the singular part
(`example_V_5_2_torus_bundle`). Homology spheres are integral Čech cohomology spheres. The
normalizer quotient `N(H)/H ≅ U(2)` is stated for `U(n)` with rows `0, …, n − 1`.

**Example V.5.2 for `Sp(n)`.** `Sp(n)` is the group of the `n × n` matrices `A` over `ℍ` with
`A* A = A A* = 1`, acting on columns, `n = m + 2`, and `D⁵` is the unit ball of `ℍ × ℝ`. The class
of `σ` in `H⁴(S⁴; π₃(S³)) ≅ ℤ` is read as the degree of the clutching function `S³ → S³` of the
singular bundle over the two hemispheres of `S⁴`; its sign is a convention, normalized by the value
`1` on the linear action with the orbit map `(2 v* u, |u|² − |v|²)`. The torus `T` consists of the
matrices `diag(1, z₂, …, z_n)` with `z_i ∈ S¹ ⊆ ℂ ⊆ ℍ`. "Up to reflection of `D⁵`" is: a homology
sphere `W` is equivalent over `D⁵` to the linear action or to its image under `(z, t) ↦ (z, −t)`;
both are the linear action as `Sp(n)`-spaces.

**Section V.6: the objects of the second classification.** `S` is the image of `N(H) ∩ N(K)` in
`N = N(H)/H` (`TopComb.normalizerInfQuotient`), identified with `S(π)`
(`TopComb.isHomeomorph_normalizerInfQuotientEquiv`), and `S\N` is read as `N ⧸ S`. A `G`-space over
`X` is proper when the Tube Theorem holds for it with the canonical projection `π : G/H → G/K`:
there are a Hausdorff principal `S`-bundle `Q → B` and an equivalence of `M_π ×_S Q` with the part
over the collar (`TopComb.IsProper`); "`(G/K)^H` connected implies proper" is proved for connected
`B` with `I × B` hereditarily paracompact (`TopComb.isProperTube_of_isPreconnected`). `Y(ρ, (Q, f))`
is built as a space `W(ρ, σ, ψ)`, and its form as a union of `E(ρ)` and `M_π ×_S Q` is an
equivalence over the collar (`TopComb.secondClassTubeHomeomorph`). `π₀Γ(η|B₁)` is the set of
sections of `η|B₁ = (N ⧸ S) ×_N P|B₁` up to homotopy through sections, `Φ₀` is the image of the
automorphisms of `P` over `X₁` acting by restriction, and the right translations of `Φ₀` are written
as a left action through inverses (`TopComb.SecondClassInvariants`); `TopComb.secondClassPhi0` is
the group of the restrictions to `P|B₁` of the automorphisms of `P`. These readings are confirmed by
the maintainer.

**Theorem V.6.1, Corollary V.6.2 and Example V.6.3.** In Theorem V.6.1 and Corollary V.6.2 `B` need
not be connected; `X` is Hausdorff and hereditarily paracompact, `P` is Hausdorff, and `G`, `B`,
`X`, `P` and the `G`-spaces lie in one universe. Injectivity in Theorem V.6.1 is proved by deforming
an equivalence along the tube with Theorem V.3.3(b) (`theorem_V_6_1`). These readings are confirmed
by the maintainer.

In Corollary V.6.2 the regular bundle `ρ` is fixed: the book classifies all proper `G`-spaces over
`X`, whose regular bundles are trivial because `X₁` is contractible. The correspondence is named:
for every trivialization `e : N × X₁ ≅ P` and every `S`-reduction `f : Q → P|B₁`, the class of the
map `B → N ⧸ S` with value `n⁻¹ S` at the image of `q`, where `f(q) = e(n, x)`, goes to the class of
`Y(ρ, (Q, f))`. A trivialization exists and every map `B → N ⧸ S` arises in this way, so that the
statement determines the correspondence (`corollary_V_6_2`). The inverse `n⁻¹` comes from reading
`S\N` as `N ⧸ S`.

The first half of Example V.6.3 is stated for any `G ⊃ K ⊃ H` for which `N ⧸ S` is a circle on which
each element of `N` acts by a rotation or a reflection, some element by a reflection, and for a
boundary `B` with a homeomorphism `B ≈ S¹`; the class of `Y(ρ, (Q, f))` goes to the absolute value
of the degree of the map `S¹ ≈ B → N ⧸ S ≈ S¹` of `f` (`example_V_6_3`). For `G = O(n)`,
`K = O(n − 1)`, `H = O(n − 2)`, `n ≥ 2`, and `X = D²` with the collar `(z, t) ↦ (1 − t/4) z`, these
hypotheses are proved: `N ⧸ S ≈ S¹` sends the class of `A` to `(a + ib)²`, where
`A e₀ = a e₀ + b e₁` (`example_V_6_3_orthogonal`). The second half is stated as: the `Σ_k^{2n−1}`
exhaust the `O(n)`-spaces over `D²`, distinct `k ∈ ℤ₊` give inequivalent spaces, and `Σ_k^{2n−1}` is
equivalent over `D²` to `Σ_{|k|}^{2n−1}`, for `O(n)`-spaces in `Type` (`example_V_6_3_sigma`); it is
proved through Example V.7.4 and the homology of the fixed sets of `O(n − 2)`, in place of
pull-backs and Smith theory. The value of the invariant of Corollary V.6.2 on `Σ_k^{2n−1}` is
`example_V_6_3_sigma_invariant`.

**Example V.6.3, further statements.** The bijection with `ℤ₊` of `example_V_6_3_sigma_invariant` is
described on the spaces `Y(ρ, (Q, f))` as in `example_V_6_3_orthogonal`, and it has the value `|k|`
on every proper `O(n)`-space over `D²` built from `Σ_k^{2n−1}`, `k ∈ ℤ`. The value is computed from
a cross section of `Σ_k^{2n−1}` over `D²`, in place of the pull-back argument; the pull-back
`f_k^* Σ_j^{2n−1} ≅ Σ_{jk}^{2n−1}` is a separate statement, for `k ≥ 1` and `j ∈ ℤ`
(`example_V_6_3_pullback`). `ℤ_k` acts as the group of the `k`-th roots of unity in `S¹`
(`example_V_6_3_cyclic`), and the assertion on its fixed set is for `k ≥ 2`.

**Theorem V.6.4.** `Y` is a Hausdorff `O(n)`-space over `D²`, in `Type`, with continuous action,
`H = O(n − 2)` is the subgroup fixing `e₀` and `e₁`, `ℤ_k` is `ZMod k`, so that `ℤ_0 = ℤ`, and
homology is integral singular homology (`theorem_V_6_4`). `Σ_k^3 ≈ L(k, 1)` (pp. 53 and 260) is
proved by identifying `φ^k` on `S¹ × S¹` with the linear map `[[k + 1, −k], [k, 1 − k]]` of the
boundary tori of two solid tori (`sigmaSpace_three_lensSpace`). These readings are confirmed by the
maintainer.

**Section V.7.** In Theorem V.7.1 `X` is Hausdorff and hereditarily paracompact, as for Theorem
V.5.1, and `P` and `Q` are Hausdorff; injectivity is proved by a relative form of Theorem V.3.3(b)
over `B × I × I` (`theorem_V_7_1`). In Proposition V.7.2 "`ρ` trivial" is given by a trivialization
`e : N × X₁ ≅ P`, `τ(b) = S n` means `e(n, b) ∈ f(Q)`, and the fibre of the `S`-subbundle is the set
of right translations `m` with `f(Q_b) m ⊆ f(Q_b)` (`proposition_V_7_2`). Corollary V.7.3 has two
forms, both with `[X₁, B₁; N, S]` for `[X, B; N, S]`. In the first, `ρ` is trivial through `e` with
`e(1, b) ∈ f(Q)` for all `b`, which is the case of constant `τ`, and `X` need not be contractible
(`corollary_V_7_3`). In the second, `X` is contractible and the map `B → N ⧸ S` of `f` has the class
of the constant map in `[B, N ⧸ S]/π₀(N)`; by Corollary V.6.2 there is an equivalence `θ` over `X`
from a space `Y(ρ, (Q', f'))` with constant `τ` to `Y(ρ, (Q, f))`, and the bijection sends `k` to
the conjugate by `θ` of the self-equivalence of the first form (`corollary_V_7_3_contractible`).
These readings are confirmed by the maintainer.

**Example V.7.4.** `W(φ)` is the union of two copies of `S^{n−1} × Dⁿ` along a self-equivalence `φ`
of `S^{n−1} × S^{n−1}` over `I` (`TopComb.halfTurnSpaceOver`). The class of `φ` in `[I, ∂I; N,
S]/π₀(S)² ≅ π₁(O(2), O(1) × O(1), e)/ℤ₂ ≅ ℤ₊` is encoded by its number of half turns up to sign: on
the cross section over `I`, `φ` acts by a path `t ↦ R(θ(t)) diag(1, ±1)` in `O(2)`, and the number
of half turns is `(θ(1) − θ(0))/π` (`TopComb.halfTurnCount`); the classification is proved with this
count in place of Corollary V.7.3. The theorem also states that such paths `θ` exist for every `φ`
and that `θ(1) − θ(0)` is `π` times the number of half turns for each of them. An `O(n)`-space over
`D²` is a Hausdorff `O(n)`-space with continuous action. That the `O(n)`-space over a half of `D²`
is unique, which the book takes from Corollary V.6.2, is proved for each half from the Tube Theorem
and the triviality of principal bundles over `I` (`example_V_7_4`). These readings are confirmed by
the maintainer.

**Example V.7.4 over the arc.** An `O(n)`-space over `I` is a Hausdorff `O(n)`-space with the orbit
types `O(n)/O(n − 1)` over the ends and `O(n)/O(n − 2)` between them (`example_V_7_4_interval`). The
classes of self-equivalences are taken modulo homotopy through self-equivalences over `I`, and
correspond to the homotopy classes of maps of pairs `(I, ∂I) → (O(2), O(1) × O(1))`
(`example_V_7_4_interval_selfEquivalences`).

**Theorem V.8.1.** `P^{2n}(A_k)` is the quotient of `k` copies of the tangent disk bundle of `Sⁿ` by
the identification `(x, y) ~ (y, x)` of the parts over the disk about `−x₀` in the copy `i` and the
disk about `x₀` in the copy `i + 1`; the disks are `{a ≤ −4/5}` and `{a ≥ 4/5}` in the coordinate
`a` along `x₀`. Its boundary is the set of the points all of whose representatives are unit vectors;
that this is the boundary of a manifold is not formalized. For `k = 1` it is the unit tangent sphere
bundle, the space of orthonormal pairs in `ℝⁿ⁺¹` (`plumbing_boundary_one`). The theorem holds for
all `n`, and the form over `D²` is stated for `n ≥ 2`. The proof compares the gluing maps of the two
spaces; for `k = 1` and `n ≥ 2` there is also a proof through the Brieskorn variety and Theorem
V.9.2 (`theorem_V_8_1_one`); this form is confirmed by the maintainer.

**Section V.8, plumbing according to a tree.** `P^{2n}(T)`, `n ≥ 1`, is constructed for every finite
simple graph `T` with the vertices `0, …, k − 1`: a quotient of `k` copies of the tangent disk
bundle of `Sⁿ`, in which the copies `v` and `w` of the ends of an edge are identified by
`(x, y) ~ (y, x)` over the disk about the `w`-th centre in the copy `v` and the disk about the
`v`-th centre in the copy `w`. The `j`-th centre is `(cos(πj/k), sin(πj/k), 0)` on the circle of the
fixed points of `O(n − 1)` (`plumbing_tree`). Bredon remarks on p. 269 that the order of the
plumbings around this circle has to be specified; here it is the order of the numbers of the
vertices, and the statements hold for every numbering. `P^{2n}(T)` is a topological manifold with
boundary; no smooth structure is constructed (`plumbing_tree_manifold`). The manifold statements,
the action of `O(n − 1)` and the closed boundary (`plumbing_tree_boundary`) hold for every finite
simple graph and `n ≥ 1`, the fixed points of a reflection (`plumbing_tree_fixedPoints`) for every
finite simple graph and `n ≥ 2`. For a tree, `∂P^{2n}(T)` is simply connected for `n ≥ 3`
(`plumbing_tree_simplyConnected`), and the groups of `P^{2n}(T)` are computed for `n ≥ 1` in
integral Čech cohomology instead of homology: `Hⁿ` is free with one generator for each vertex,
detected by the restrictions to the copies, `H⁰ = ℤ`, and the other groups vanish
(`plumbing_tree_cohomology`).

**The matrix of a plumbing.** For a tree, `P^{2n}(T)` is simply connected for `n ≥ 2`
(`plumbing_tree_simplyConnectedSpace`). The matrix of p. 271 is stated as the matrix of the map
`Hⁿ(P, ∂P) → Hⁿ(P)` for `n ≥ 2`, in bases with one element for each vertex: the class of a generator
of `Hⁿ(E, S)` in the copy `v`, extended by zero, and the class that restricts to a generator of
`Hⁿ(E)` on the copy `w` and to `0` on the others, each up to a sign (`plumbing_tree_matrix`). For
`n` even it has the entries `2`, `1` and `0`; for `n` odd it is skew-symmetric, with the entry `1`
in the place `(v, w)` of an edge with `v < w`. The signs are chosen for each tree; along a tree
every distribution of signs on the edges can be reached. The kernel and the cokernel of this matrix
are the groups `H^{n−1}(∂P)` and `Hⁿ(∂P)`, `n ≥ 2` (`plumbing_tree_boundary_cohomology`); Bredon
states the exact sequence in homology. `∂P` is an integral Čech cohomology sphere if and only if the
determinant is `±1` (`plumbing_tree_determinant`). For `E₈` the determinant is `1`; the statements
hold for `n` odd as well, where the skew-symmetric matrix also has determinant `1`, while Bredon
takes `n` even (`plumbing_eEight`). For `n ≥ 3` the boundary is homeomorphic to `S^{2n−1}` as a
topological manifold (`plumbing_eEight_sphere`).

**Section V.9.** `W_a` is the Brieskorn variety `Σ(a) = {z ∈ ℂⁿ⁺¹ : ∑ z_j^{a_j} = 0, ‖z‖ = 1}`, with
`a_j > 0`. Lemma V.9.1 is stated as printed for `n ≥ 2`: `A z = A Re z + i A Im z` is the matrix
action, and `z ↦ (∑ |z_j|², ∑ z_j²)` induces a homeomorphism of `ℂⁿ/O(n)` onto `{(r, μ) : |μ| ≤ r}`
(`lemma_V_9_1`). In Theorem V.9.4 the homology of `W_a` is replaced by its Čech cohomology,
`a₀ β = 0` for `β ∈ Ȟⁱ(W_a; ℤ)`, `0 < i < 2n − 1` (`theorem_V_9_4`), and Corollary V.9.5 is stated
in Čech form: with two exponents prime to all others, `W_a` is an integral Čech cohomology
`(2n − 1)`-sphere; that `W_a` is a manifold is not formalized (`corollary_V_9_5`). The proofs use
the transfer of the action of `ℤ_{a_k}` on one coordinate, with orbit space a round sphere, and the
action of `S¹`, which makes every element act by a map homotopic to the identity. These readings are
confirmed by the maintainer.

**Example V.7.5.** `n ≥ 2`, and `k ≠ 0` as printed. "Up to homotopy" and "isotopic" mean homotopic
through self-equivalences (over `D²`, for those over `D²`) or through homeomorphisms. A
homeomorphism of `D²` preserves orientation if its restriction to `S¹` has degree `1`, and one of
`Σ_k^{2n−1}` preserves or reverses orientation if it acts on `Ȟ^{2n−1}(Σ_k^{2n−1}; ℤ) ≅ ℤ` by `1` or
by `−1` (`TopComb.Cech.ActsBy`). The self-equivalences over `D²` are determined through their
rotation angles on the canonical cross section, in place of sections of `Map^G(ρ, ρ)`
(`example_V_7_5_overDisk`). The isotopy of a homeomorphism of `D²` to the identity is proved with
the Alexander trick, and the reflection is `z ↦ z̄` (`example_V_7_5_reflection`). The sign `(−1)ⁿ`
of `ψ` with the interchange is computed on an open subset `S^{n−1} × ℝⁿ`, where up to homotopy the
map is `(x, u) ↦ (x, −u)` (`example_V_7_5_orientation`). These readings are confirmed by the
maintainer.

**Theorem V.9.2, Corollary V.9.3 and Exercise V.4.** Theorem V.9.2 is stated for `k ≥ 1`, as an
equivalence of `O(n)`-spaces and over `D²` (`theorem_V_9_2`); `W_k^{2n−1}` is an `O(n)`-space over
`D²` with the orbit types read off from Lemma V.9.1 (`brieskorn_spaceOver_disk`). Of Corollary V.9.3
the case `n = 3`, `W_k^5 ≈ S⁵` for odd `k`, is formalized through Exercise V.2
(`corollary_V_9_3_three`), and the last assertion `W_k^3 ≈ L(k, 1)` for `k ≥ 1`
(`corollary_V_9_3_lensSpace`). `L(k, 1)` is TauCeti's `LensSpace k ![1, 1]`, the quotient of `S³` by
`ζ(a, b) = (ζa, ζb)`, and homeomorphisms are stated as `Nonempty (X ≃ₜ Y)`. In Exercise V.4
`O(n − 1) ⊆ O(n)` is the isotropy group `1 ⊕ B` of `e₀`, `Sⁿ` is the unit sphere of
`ℂ × ℝⁿ⁻¹ = ℝ² × ℝⁿ⁻¹` with `O(n − 1)` acting on the last factor (`exercise_V_4_brieskorn`), the
points of `W_0^{2n−1}` are the triples `(z₀, x, y)` with `zⱼ = xⱼ + i yⱼ`, and `O(n)` acts by
`(z₀, Ax, Ay)` (`exercise_V_4_sigma`). These readings are confirmed by the maintainer.

**Corollary V.9.3, Theorem V.11.4 and remarks on homotopy spheres.** Corollary V.9.3 is stated for
`n ≥ 2` and `k ≥ 1`, with integral singular homology (`corollary_V_9_3`). The homeomorphism with
`S^{2n−1}` uses the topological Poincaré theorem in the dimension `2n − 1 ≥ 5`; for `n = 3` it is
also proved with Exercise V.2 (`corollary_V_9_3_three`). Theorem V.11.4 is stated for a submanifold
`Σ` with at most one wild point, for all `k ≥ 1` (`theorem_V_11_4_one_wild_point`), and also
separately for `Σ` without wild points (`theorem_V_11_4_locally_flat`), with a proof from the
topological Poincaré theorem; as in Theorem V.11.2, "integral cohomology sphere" refers to Čech
cohomology and `k ≥ 1`. The book also allows finitely many wild points for `k = 1`. As in the book,
the complement of the point of `M` over the wild point is contractible and simply connected at
infinity. For the homeomorphism of this complement with `ℝ^{2n+k}` the book quotes a theorem of
Siebenmann; the proof here covers the complement by an open cell and a neighborhood of infinity,
with the engulfing theorem of Newman. In Section I.7 (p. 52) and in the remarks on p. 272 the
homeomorphisms with `S^{4m+1}` are stated for all `m ≥ 0`, and those on `∂P^{2n}(A_k)` for `k ≥ 1`
(`remark_I_7_homeomorphic_sphere`, `remark_V_8_1_homology`, `remark_V_8_1_sphere`). The forms
`k ≥ 1` of Corollary V.9.3, "at most one wild point" of Theorem V.11.4 and `m ≥ 0` of the remarks
are confirmed by the maintainer.

**Exercise V.1.** `D³ × S¹` is the product of the closed unit ball of `ℝ³` with the circle, with the
radial collar whose complement is `X₁ = {‖y‖ ≤ 3/4} × S¹`, and `O(n − 1)` and `O(n − 2)` are the
isotropy groups of `e₀` and of `e₀, e₁`, so that `n ≥ 2`. "`ρ` trivial" means that the part over
`X₁` is equivalent over `X₁` to a product with `O(n)/O(n − 2)`, and "`σ` trivial" that the part over
`S² × S¹` is equivalent to a product with `O(n)/O(n − 1)`. "Precisely four" is stated for the four
spaces `Y(ρ, τ₀)`, `Y(ρ, τ₁)`, `Y(P₁, τ₊)`, `Y(P₁, τ₋)`: no two of them are equivalent, every space
is equivalent to one of them, and each is characterized by the triviality or nontriviality of `ρ`
and `σ` (`exercise_V_1`). The principal bundle `P₁` of the nontrivial `ρ` is
`{(x, k) ∈ X₁ × N : sign k = 1}`, on which the elements of `N ≈ O(2)` of sign `−1` act on `X₁` by
`(y, z) ↦ (y, −z)`. That `π₀Γ(η|B₁)` is infinite is stated for the trivial `ρ`
(`exercise_V_1_infinite`); for the nontrivial one it has exactly two elements
(`exercise_V_1_twisted_card`). These readings are confirmed by the maintainer.

**Exercises V.2 and V.7.** Exercise V.2 is stated for `SO(3)`: "linear" means equivariantly
homeomorphic to the unit sphere of an orthogonal representation, here `S⁵ ⊆ ℝ³ × ℝ³` with the
diagonal action. The equivalences `Σ_k^5 ≈ Σ_{k+2}^5` of `SO(3)`-spaces are given by explicit
equivariant maps (`exercise_V_2`). In Exercise V.7, `O(n) ⊆ O(n + 1)` is the isotropy group of `e₀`,
and `Sⁿ × S^{2n−1}` is the product of the unit spheres of `ℝⁿ⁺¹` and `ℝ²ⁿ` (`exercise_V_7`). These
readings are confirmed by the maintainer.

**Exercise V.6.** `X` is a compact contractible second countable manifold with boundary `B`, `Σ ⊆ B`
is a closed locally flat submanifold, nonempty, of dimension `k = m − 4` for `U(n)` and `k = m − 6`
for `Sp(n)`, and an integral Čech cohomology sphere. Orientations and charts of `B` and `Σ` are part
of the data, as in Theorem V.10.3. Locally flat means that near each point of `Σ` there are
coordinates `ℝᵏ × ℝ^{d+1}` of `B` in which `Σ` is `ℝᵏ × 0`, `d = 2` or `4`
(`TopComb.IsLocallyFlatOfCodim`). The number `n ≥ 2` is written `n = r + 2`. The uniqueness is
stated in the following form: for equivalence over `X` there are exactly two locally smooth spaces
with the given isotropy types, and they are exchanged by the change of orientation. The spaces with
these isotropy types are classified by maps `B − Σ → S^d`, the locally smooth ones are those of
degree `±1` on a sphere `S^d` linking `Σ`, and the two degrees are exchanged by a reflection of
`S^d`. For `U(n)` the two spaces are also exchanged by the complex conjugation of the group, so that
there is one space up to homeomorphisms over `X` that are equivariant along an automorphism of
`U(n)`. These readings and the statement with exactly two classes are confirmed by the maintainer.

**Exercise V.3.** As in Theorem V.10.2, `D^m` is the unit ball of `ℝᵐ`, `m = k + 3`, and `A` is a
closed subset of `S^{m−1}` which is a `k`-manifold in the induced topology. "Nonorientable" is the
absence of a homological orientation: a choice of a generator of the local homology at every point,
compatible with transport along paths. "Locally smooth" is the existence of a linear slice at every
point; the proof uses only the slices at the points over `A` (`exercise_V_3_orientable`).

**Exercise V.5.** The spaces are given as sets of points `(z₀, z) ∈ ℂ × ℂⁿ`, and the statements give
an identification of the orbit space with `D³₊` for a set `A` of `k` interior points of `B²`, so
that the theorem on `(D³₊, B², A)` applies. The first example is stated for `k ≥ 1`; for `k = 0` the
space is `{1 + z₁² + ⋯ + zₙ² = 0, |z₀|² + ⋯ + |zₙ|² ≤ 2}`, a member of the explicit family. "Another
characterization of `Σ_k^{2n−1}`" is read as: `Σ_δ^{2n−1}` is the `O(n)`-space over `D²` for which
`δ` is the least number of fixed points of a locally smooth space over `D³₊` which it bounds. For
the plumbing `P^{2n}(A_{k−1})`, `k ≥ 2`, the orbit map onto `D³₊` is written explicitly in three
invariants of a tangent vector of `Sⁿ` that agree on the identified points; `A` is the image of the
`k` fixed points, and the part over `D²` is the boundary of the plumbing (`exercise_V_5_plumbing`).

**Exercise V.8.** The exercise is stated with `n = r + 1`. An `O(n + 1)`-space over `D^{k+1}` is a
Hausdorff one with a homeomorphism of its orbit space to `D^{k+1}` carrying the orbit types to the
prescribed ones, and the classification is up to equivalence over `D^{k+1}`. A map `φ : S^k → S²`
corresponds to the space of the pairs `(x, M)` with `MᵀM = 1 − v vᵀ`, `v = |x| φ(x/|x|)`. For
`k = 2`, `ℤ₊` is the set of the integers `|deg φ| ≥ 0`. The equivalence of the two twisted products
is an equivariant homeomorphism over `D^{k+1}` (`exercise_V_8`). These readings are confirmed by the
maintainer.

**Exercise V.9.** The one-one correspondence with `π₃(U(2)) ≅ ℤ` is stated for the `U(n)`-spaces
over `D³` with orbit type `U(n)/U(n − 1)` over `S²` and `U(n)/U(n − 2)` inside whose invariant
`[τ]*` is trivial, the case of Corollary V.7.3 (`exercise_V_9_trivial_invariant`); such spaces exist
for every `n ≥ 2` (`exercise_V_9_trivial_invariant_exists`). For the diagonal action on `S^{4n−1}`
the formal statement is that every self-equivalence over `D³` is homotopic to the identity through
self-equivalences over `D³`, together with the orbit types and the bijection of `π₃(U(2))` with
`[D³, S²; U(2), U(1) × U(1)]` (`exercise_V_9_diagonal`). So for the diagonal action the set of
classes has one element, and the correspondence with `ℤ` is that for trivial `[τ]*`. These readings
are confirmed by the maintainer.

**Proposition V.10.1.** "`G`-space over `X`" is read as a `G`-space `W` with a homeomorphism
`W/G ≈ X` carrying the orbit structure of `W/G` to the given one on `X`, and equivalence as an
equivariant homeomorphism commuting with the projections. `X` is locally compact Hausdorff, all
`G`-spaces are Hausdorff, `W`, `W'`, `Y` and `X` lie in one universe, and the set `F` of points of
`X` of type `G/G` is closed. The one-one correspondence is stated as an equivalence (deletion of the
fixed set preserves and reflects equivalence) together with surjectivity (every `G`-space over
`X − F` arises by deletion). `G` is a compact Lie group as printed; only its compactness is used
(`proposition_V_10_1`). These readings are confirmed by the maintainer.

**Theorems V.10.2–V.10.4 and V.11.1.** `X` is a compact contractible second countable manifold with
boundary `B` in the sense of `TopComb.IsManifoldWithBoundaryOfDim` (the theorems with the suffix
`_manifold`); the theorems without the suffix are stated for a given collar of `B`. The orientations
of `B` and `A` are compatible choices of generators of the local homology groups. In Theorem V.10.3
orientations and charts of `B` and `A` are part of the data; the book does not mention them, they
always exist, and the conclusions do not depend on them. That `A` is locally flat is a condition in
`B`: near the point there are coordinates `ℝᵏ × ℂ` of `B` in which `A` is `ℝᵏ × 0`
(`TopComb.IsLocallyFlatAt`); the book uses a half disk in `X`, which a collar of `B` provides. The
invariants `γ_α` are the values of the classifying map `B − A → S¹` on the meridians of `A`, and the
action is amenable if they are `±1`. "Exactly `N` classes" means that there are `N` such spaces and
that each such space is equivalent over `X` to exactly one of them; in Theorem V.10.2 `A` is
nonempty for this. "Equivalent as `O(n)`-spaces" is proved in the form of an equivalence over a
homeomorphism of `X`. In Theorem V.10.4 "locally smooth" is `TopComb.IsLocallySmoothWithBoundary`
with boundary the part over `D²`, that is, with linear slices `ℝᵐ × [0, ∞)` there. Theorem V.11.1 is
proved for `Σ` not necessarily connected and also over all compact contractible manifolds. The
proofs classify the spaces by the families of Gram matrices of pairs of vectors in place of
Corollary V.6.2, and the proof of Theorem V.11.1 constructs a section of the universal covering in
place of the theorem of Van Kampen. These readings are confirmed by the maintainer.

**Theorems V.11.2 and V.11.5.** `Σ ⊂ S^{k+2}` is as in Theorem V.11.1, and `M^{2n+k}(Σ)` is any
amenable `O(n)`-space over `D^{k+3}` with the orbit structure of Section V.10. Cohomology is Čech
cohomology throughout, also where the book writes singular cohomology. In Theorem V.11.2 `k ≥ 1`;
the connectedness of `Σ` is not a hypothesis, since a cohomology `k`-sphere is connected for `k ≥ 1`
(`theorem_V_11_2_mod_two`, `theorem_V_11_2_integral`). In Theorem V.11.5 "tame" is read as "locally
flat at every point", and the knot is given with a homeomorphism to the circle. The space `M³(Σ)` is
any compact space with a map to `S³` that is a connected two-sheeted covering off `Σ` and has one
point over each point of `Σ`; there is such a space, a closed 3-manifold, and it is unique over `S³`
(`theorem_V_11_5_branched_covering`). The group `Ȟ^{2n+1}(M; ℤ) ≅ ℤ` is also computed
(`theorem_V_11_5`). The proofs show that the complement of a linear disk around a point of `Σ` is
acyclic, respectively compute its cohomology from that of `M³(Σ)`, by the exact sequences of the
strata; the Gysin sequences, Poincaré duality on `M` and the Smith–Gysin sequence of the book are
not used. These readings are confirmed by the maintainer.

**The remarks on Theorem V.11.5.** Finiteness of `Hⁿ⁺¹` is shown for all `n ≥ 2` from the vanishing
of the cohomology mod 2, which also gives that the order is odd. The knot is locally flat, as in
`theorem_V_11_5`.

**Theorem V.11.3.** The theorem is stated for every compact Hausdorff finitistic `O(n)`-space `M`,
`n ≥ 2`, whose isotropy groups are conjugate to `O(n)`, `O(n − 1)` or `O(n − 2)` (the stabilizers of
the first one or two basis vectors), in place of the spaces `M^{2n+k}(Σ)` of Section V.11. A
cohomology `(−1)`-sphere is the empty set. In the integral case for even `n` the groups
`Ȟⁱ(M^{O(n)}; ℤ)` are assumed finitely generated, as in Theorem III.10.2. The proof applies Smith
theory to the cyclic subgroups generated by `−1` and, for `n = 2m`, by a rotation of prime order `p`
without fixed vectors; under the isotropy hypothesis both have the fixed set `M^{O(n)}`
(`theorem_V_11_3`). These readings are confirmed by the maintainer.

**Sections VI.1 and VI.2, orbits and tubular neighborhoods.** Manifolds are Hausdorff with a
countable base and without boundary; for Theorem VI.2.1 the base is Hausdorff and `σ`-compact, and
Theorem VI.1.2 needs no countability condition. Theorem VI.1.2 is stated in two forms: for every Lie
group `α_x` is an injective immersion, and for compact `G` it is also a homeomorphism onto the orbit
(`theorem_VI_1_2`, `theorem_VI_1_2_isEmbedding`). A smooth `G`-vector bundle is a smooth real vector
bundle with a smooth action of `G` on the total space that is linear between the fibres. A closed
invariant submanifold `A` of `M` is the closed image of an equivariant smooth embedding of a
`G`-manifold, so its components have the same dimension. In Corollary VI.2.5 the parts of `M_(H)`
can have different dimensions: `M_(H)` is a locally closed subset that is a submanifold near each of
its points, and the bundle over the orbit space is stated for the open and closed parts of `M_(H)`
on which the normal representation is constant, which cover `M_(H)`. In Theorem VI.2.6 the isotopy
is independent of `t` for `t ≤ 1/3` and `t ≥ 2/3`; for closed tubular neighborhoods it is the
restriction of an isotopy of open ones, and the bundle equivalence preserves the inner products. In
place of the polar decomposition of matrices the proof uses the canonical isometry between two inner
products on a vector space. These readings are confirmed by the maintainer.

**Lemmas VI.1.1, VI.2.3 and VI.11.7, Corollary VI.2.4 and Section VI.3.** A compact Lie group is
`LieGroup I ∞ G` as in Section 0.6, and a smooth action on a Hausdorff manifold without boundary is
`ContMDiffSMul`. An isotopy starting at the identity is a diffeotopy (`TauCeti.Diffeotopy`),
independent of `t` near `0` and near `1`. An isotopy `φ` that starts at a diffeomorphism `f` is
written `φ_t = Φ_t ∘ f` with a diffeotopy `Φ`. In Theorem VI.3.1 the averaged vector field is not
integrated directly: the flow of its difference from the given field, which has compact support, is
composed with the isotopy (`theorem_VI_3_1`). In Corollary VI.3.2 the isotopy between nearby fixed
points is constructed in a linear chart (`corollary_VI_3_2`). Lemma VI.1.1 holds for actions of
class `C¹`, and Lemma VI.11.7 over every integral domain of characteristic zero (`lemma_VI_1_1`,
`lemma_VI_11_7`). These readings are confirmed by the maintainer.

**Section VI.6.** In the definition of the smooth special `G`-manifolds (p. 326) the condition "At
most two orbit types in the vicinity of each orbit, and the conditions above about each nonprincipal
orbit" is formalized as: near every orbit the orbit type is constant and
`dim M + dim G_x = dim G + m + 1`, or the orbit has a tube `G ×_K (ℝⁿ × ℝᵐ)` with `K` transitive on
the unit sphere of `ℝⁿ`, `n ≥ 1`, and trivial on `ℝᵐ`. The number `m` is fixed for the whole
manifold. For the elements of `ℳ^∞(G, X)` the orbit type over the interior of `X` is constant, since
the book speaks of the principal orbit type `G/H`. For the special topological `G`-manifolds (p.
331), as in the book, the orbit type is constant over `X - B` and over each component of `B`, and
every nonprincipal orbit has a neighbourhood with the structure of a smooth special `G`-manifold.
That the nonprincipal orbits are the orbits over `B` is a field of the definition. The space is
Hausdorff with a countable base. The assumption of p. 326 on `N(H) ∩ N(K)` is expressed as a
condition on the unit sphere of the slice (`condition_VI_6_iff`).

**Theorem VI.6.1.** The isotopy `F` of collars is constant in `t` near `0` and near `1`, as are the
isotopies in Section VI.3; the covering isotopy then has this property too. A second form has no
such condition, for an isotopy that is defined for the times in an open set containing `[0, 1]`. The
collar induced by the tubular neighborhood `τ` is given by the equation `φ(τ(v)) = F_0(‖v‖², π(v))`.
The proof integrates an equivariant vector field on an open subset of `ℝ × M`, where the book
extends the isotopy step by step over coordinate neighborhoods.

**Theorems VI.6.2 and VI.6.3.** The statements have the hypothesis that the pairs `(K, H)` of a
singular isotropy group and the principal isotropy group in it are rigid (`TopComb.IsRigidPair`):
two representations of `K` that are transitive on the unit spheres, with unit vectors of the same
isotropy group `H`, are related by a linear isometry that maps the one vector to the other. The
proof compares the slices of two special `G`-manifolds, and this is what is used. It implies the
assumption of p. 326, and is proved for `(O(n), O(n-1))`, the case of Section VI.7. Theorem VI.6.4
has only the assumption of p. 326. The uniqueness in Theorem VI.6.3 is stated for two smooth special
`G`-manifolds with an equivariant homeomorphism over `X`, and gives an equivariant diffeomorphism
isotopic to it over `X`. The proof smooths equivariant maps over `X` directly.

**Section VI.7.** An `O(n)`-knot manifold is a compact smooth `O(n)`-manifold `M` of dimension
`2n + k` whose orbits are fixed points, spheres `O(n)/O(n - 1)` or principal orbits `O(n)/O(n - 2)`.
Its orbit space is, as a topological space, a contractible manifold with boundary, the boundary
consists of the singular orbits, and `M^G` is a nonempty connected orientable `k`-manifold. The
smooth structure of `M/G` is not part of the definition; it is constructed as on p. 334
(`theorem_VI_7_2_pair`). In Theorem VI.7.2 the submanifold `Σ` is nonempty and `dim X = k + 3` is at
least 4: for `X = D³` and `Σ` a point there is no knot manifold, by Theorem V.10.3 (p. 286). The
correspondence is stated as a bijection between the classes of knot manifolds up to equivariant
diffeomorphism and the classes of pairs up to diffeomorphism of pairs, which is characterized by
`(M/G, M^G) ≅ (X, Σ)`. The group `O(n)` carries any smooth structure without boundary that makes it
a Lie group. In Lemma VI.7.1 the normal bundle is given by an arbitrary equivariant open tubular
neighbourhood with an invariant inner product, and the trivialization is an isometry on the fibres.

**Section VI.7, orientations** (p. 337). Orientations are given by the positive frames of the
tangent spaces. The orientation of `Σ` is given as an orientation of the fixed point set `M^G`,
which the orbit map carries onto `Σ`, and the orientation of `S^{k+2}` by that of the orbit space.
The map of the orbit spaces that is induced by an equivariant diffeomorphism need not be smooth at
`Σ`; its effect on orientations is read at the points where the orbit map is a submersion. The
statements hold for all pairs `(X, Σ)` of Theorem VI.7.2, not only for `X = D^{k+3}`. That
`O(n)/O(n-2)`, `n` odd, has no self-equivalence that reverses the orientation is not a separate
statement; its use on the page is contained in `remark_VI_7_orientation_odd`. These readings are
confirmed by the maintainer.

**Section VI.7, manifolds over the half disk.** The submanifold `W ⊂ B` transverse to `∂B` is a
closed subset that is locally flat in `B`, with half space charts at the points of `∂B`
(`TopComb.IsProperlyFlat`), and its orientation is a homological orientation of `W - ∂B`. The
manifold `M(W)` is a topological `O(n)`-manifold with boundary, locally smooth in the sense of
Theorem V.10.4, and equivalences are equivariant homeomorphisms. The boundary `∂M(W)` is a locally
smooth `O(n)`-space over `D^{k+3}` with the orbit types given by `∂W`. By Theorem V.10.2 there are
`2^{r-1}` classes of these over `D^{k+3}` if `k ≥ 1` and `∂W` has `r` components, so `∂M(W) ≈ M(∂W)`
is stated for connected orientable `∂W`; for `k = 0` it is stated with an equivalence over a
homeomorphism of `D³`. Acyclicity is that of Čech cohomology.

**Lemma VI.8.1.** Mod 2 cohomology is Čech cohomology, and "has the mod 2 cohomology of" means that
the groups are isomorphic in every degree; that the restrictions from `F` to `F₀` and to `F₁` are
isomorphisms is part of the statement. The case `k = −1` is the case of an empty fixed set, as in
Theorem III.7.11. The statement includes that `F` is a manifold with boundary `F₀ ∪ F₁` of dimension
`k + 1`, with the same `k`; it is orientable when its interior is `ℤ`-orientable, as in Theorem
IV.4.4. The proof of the orientability uses cohomology with integral coefficients for all `k ≥ 0`,
in place of the universal coefficient theorem for `k ≠ 1` and the classification of surfaces for `k
= 1`. The library version is for finite 2-groups acting by `C¹` maps. These readings are confirmed
by the maintainer.

**Theorem VI.8.2.** An object is a smooth involution of the unit sphere `Sⁿ` with a nonempty fixed
point set, an orientation of `Sⁿ` and an orientation of the fixed point set as a manifold of
dimension `k`; orientations are given by the positive frames of the tangent spaces. `L`-equivalence
is given by a smooth involution of `Sⁿ × [0, 1]` that preserves the ends, with orientations for
which a positive frame of either object, preceded by a vector in the direction of `[0, 1]`, is
positive; this expresses the induced orientations of p. 339 and the minus sign there. The theorem is
proved for all `0 < k < n`; the page assumes `n ≥ 5` and uses the h-cobordism theorem. The condition
for zero is that the involution is equivalent to the restriction of a smooth involution of `Dⁿ⁺¹`,
by an equivariant diffeomorphism of `Sⁿ` that preserves the orientations. For `n = 6` and `k = 5`
the equivalence is needed: if `h` is a diffeomorphism of `S⁶` for which `D⁷ ∪_h D⁷` is an exotic
sphere and `L` is a reflection, then `h⁻¹Lh` is equivalent to `L` and represents zero, and an
extension of it to `D⁷` would give an involution of the exotic sphere that exchanges two
contractible halves, so that this sphere would be the standard one by the h-cobordism theorem. This
example is not formalized. The proof of the theorem constructs the involutions of `Sⁿ × [0, 1]` and
of `Dⁿ⁺¹` directly. These readings are confirmed by the maintainer.

**The groups `Θₖⁿ` (p. 340).** An object is a compact smooth manifold of dimension `n` that is
homotopy equivalent to `Sⁿ`, with a smooth involution whose fixed point set is nonempty, an
orientation of the manifold and an orientation of the fixed point set as a manifold of dimension
`k`. `L`-equivalence is given by a smooth involution of the product of the first manifold with
`[0, 1]`, with orientations as for Theorem VI.8.2; its end at 1 is equivalent to the second object.
A connected sum is given by an equivariant diffeomorphism with the manifold glued from the
complements of two points along invariant charts; the relation holds for each choice of charts. The
manifolds belong to one universe of types, and the set of classes to the next one. The class of an
object is zero if and only if the object is equivalent to an involution of `Sⁿ` that extends to a
smooth involution of `Dⁿ⁺¹`. In place of the exact sequence of the page, the homomorphism
`Φₖⁿ → Θₖⁿ` is shown to be one-to-one, with the classes of manifolds diffeomorphic to `Sⁿ` as image.

**Lemma VI.8.5.** The manifold `M` is closed, not empty and of dimension `4n − 1`, and it need not
be connected. A normal field of the fixed point set `M^T` is a smooth vector field `ξ` on `M` with
`dT(ξ) = −ξ` on `M^T`; only its values on `M^T` are used. In condition (c) the involution of the
compact manifold `W` preserves the class of the orientation of `W`; the page says this for `M`, and
it makes the form `(a, b) ↦ a · Tb` symmetric also on the closed components of `W`. The groups
`H_{4k−4n}` of (a) and of part (1) are those of the union of the components of one dimension; there
is no condition for `k < n`. The number `Sgn(T, W)` is the index of the form
`(a, b) ↦ ⟨a ∪ T^* b, [W]⟩` on `H²ⁿ(W, ∂W; ℝ)`.

The intersection of `W^T` with its shifted copy `W^T(ξ₁)` is the set of the zeros of an extension
`ξ₁` of `ξ` that is transverse to zero on `W^T`. Its part of dimension `4p`, `p = k − n`, is a
closed manifold with an integral orientation class, for which `T_yW` is oriented as the sum of the
tangent space of this part and of two copies of the normal space of `W^T` with the same orientation.
The index is the sum of the indices of these parts.

The proof of the page uses the `G`-signature theorem and Hirzebruch's index theorem. Here the
difference `Index(W^T · W^T, ξ) − Sgn(T, W)` is computed from `M` alone: a function `f` on `W` with
`f ∘ T = −f` whose critical zeros on `W^T` are the zeros of `ξ₁` cuts the form of `W` into the form
of these zeros and a form at the boundary. In part (1) the zeros represent an element of finite
order in a bordism group over `W^T`, so that their index is zero. In part (2) the field is changed
in a collar of `∂W`, in place of the manifold `M × I` of the page.

**Theorems VI.8.3, VI.8.4 and VI.8.6.** The statements hold for each group structure on the set
`Θₖⁿ` in which the class of a connected sum is the sum of the classes;
`remark_VI_8_homotopy_spheres` gives such a structure, and the condition determines it. The page
does not name the orientations of the Brieskorn manifold and of the fixed point set: the statements
say that orientations exist, and the statements on the order hold for all of them. That the
Brieskorn manifolds are homeomorphic to spheres is part of the statements. In Theorem VI.8.6 the
range `1 ≤ k ≤ 2n − 1`, in which the formula of the page changes the sign of at least one of the
coordinates `z₁, …, z_{2n−1}`, is a hypothesis. The cases `k = 2n − 1`, which is Theorem VI.8.4 with
`2n − 1` in place of `k`, and `k < n` are also separate statements.

The proof of Theorem VI.8.3 differs from the one on the page, which uses the invariant of Eells and
Kuiper and its formula for manifolds with boundary. Here the same numbers are computed on a closed
manifold. Suppose that the `m`-fold connected sum of the involution represents zero, so that it is
the end of a smooth involution of `ℝ^{4n+2}`. The fixed point set `F` of this involution, which has
the mod 2 cohomology of a point, and the boundary connected sum `P` of `m` fibres of
`z₀³ + z₁² + ⋯ + z²_{2k}` have the same end, and they form a closed manifold `C` of dimension `4k`
with the index `±2m`. All rational characteristic classes of `C` in the degrees between 0 and `4k`
are zero, since `P` is parallelizable and the relative cohomology of `(C, P)` vanishes below the
degree `4k`. The normal bundle of `C` in a euclidean space has a real spinor bundle, because the
cohomology of `(C, P)` mod 2 vanishes in the degrees 1 and 2. The class of this bundle in the
K-theory of a sphere shows that the index of `C` is `2^{2k+1}(2^{2k−1} − 1) a` with an integer `a`,
and `a` is even for odd `k`, because the complexification of a real vector bundle over `S^{8j+4}`
is, up to a trivial bundle, twice an element. This gives `m = 2^{2k}(2^{2k−1} − 1)|a|`.

The proof of Theorem VI.8.4 differs from the one on the page, which uses the classification of
`O(n)`-knot manifolds and the Eells–Kuiper invariant. Suppose that an iterated connected sum of the
involution represents zero, so that it is the end of a smooth involution of a euclidean space. The
coordinate `z_k`, whose zero set is the fixed point set, extends to a complex function whose zero
set is the fixed point set of this involution. Its values on a ray through the origin of `ℂ` give
the pages. The rational cohomology classes in the middle degree of a page of the sum that extend
over the page of the euclidean space form a subspace that is invariant under the monodromy and
isotropic for a pairing; it is zero only if the page has no cohomology in this degree. For the
exponents `(3, 5, 2, …, 2)` and `(3, 2, …, 2)` the monodromy is a sum of copies of one map without
proper invariant subspaces and the pairing is the sum of the corresponding copies of one form, so
that an invariant isotropic subspace is zero; but the pages do have cohomology in this degree.

The proof of Theorem VI.8.6 for `k < n` also differs from the one on the page, which uses the
Eells–Kuiper invariant. Suppose that an iterated connected sum of the involution is the end of a
smooth involution `J` of `ℝ⁴ⁿ`. The real part of the coordinate `z_{2n−1}` changes its sign under
the involution. Since the fixed point set of `J` has dimension `2k < 2n`, this function extends to a
smooth function on `ℝ⁴ⁿ` that changes its sign under `J` and is regular at its zeros. The rational
cohomology classes of degree `2n − 1` of the half `Re z_{2n−1} ≥ 0` of the sum that extend over the
corresponding half of `ℝ⁴ⁿ` are isotropic for the form `(x, y) ↦ δ(x ∪ T^* y)`, and by duality they
are zero only if this half has no cohomology in this degree. For the Brieskorn sphere the form is
definite, and definite forms add under connected sums.

For `n < k ≤ 2n − 1` the proof of Theorem VI.8.6 compares, as in Lemma VI.8.5, the index of a
self-intersection manifold with an index at the boundary, but it does so on a euclidean space in
place of the plumbed manifold `P⁴ⁿ(E₈)`, and it does not use the signature theorem for involutions.
Suppose again that an iterated connected sum is the end of a smooth involution `J` of `ℝ⁴ⁿ`. The
function `Re z_{2n−1}` extends to a function `f` with `f ∘ J = −f` for which the derivative of `f`
in the directions normal to the fixed point set `F` of `J` is transverse to zero on `F`; its zero
set `Y` is the self-intersection of `F`. The form `(x, y) ↦ ⟨x ∪ J^* y, [ℝ⁴ⁿ]⟩` on the classes
relative to the end is zero. Cutting along `f = 0` gives its index as the sum of the index of `Y`
and of the index of the definite form at the end. The set `Y` represents an element of finite order
of a bordism group over `F`, since `F` has the rational homology of a point, so that its index is
zero. The index at the end is not zero.

**Theorem VI.9.1.** The disk `Dⁿ` is the closed unit ball of `ℝⁿ` as a smooth manifold with
boundary, and the fixed point set is the image of a smooth embedding of the closed unit ball of
`ℝᵏ`, `k ≥ 1`; one fixed point (`k = 0`) is a separate statement. That the interior and the boundary
of `Dᵏ` lie in the interior and in the boundary of `Dⁿ` follows from the action and is not assumed.
The case `k = n - 2`, for which the page refers to 6.3 and V.6.2, is included. The equivalence is a
diffeomorphism of the closed ball, smooth up to the boundary. These readings are confirmed by the
maintainer.

**Corollaries VI.9.2 and VI.9.3.** The homotopy sphere is a compact smooth manifold `M` that is
homotopy equivalent to `Sⁿ`, and the action is supposed to be not trivial. The twisted `k`-sphere is
given by two smooth embeddings of the closed unit ball of `ℝᵏ`, `k ≥ 1`, whose images meet exactly
in the images of the boundary sphere; two fixed points (`k = 0`) are a separate statement. In
Corollary VI.9.2 the equivalence with `D_kⁿ ∪_φ D_kⁿ` is stated by two equivariant smooth embeddings
of `D_kⁿ`, `n = 2r + k`, that cover `M` and are glued by an equivariant diffeomorphism `φ` of the
boundary sphere. In Corollary VI.9.3 the orthogonal action is that on the unit sphere of
`ℂʳ × ℝᵏ⁺¹`, the boundary of `D_{k+1}ⁿ⁺¹`, and the exceptional point is a fixed point. The proof of
Corollary VI.9.3 identifies the complement of a fixed point with `ℂʳ × ℝᵏ` by an equivariant
diffeomorphism, in place of the extension by coning. These readings are confirmed by the maintainer.

**Theorem VI.9.4.** The homotopy sphere is a closed smooth manifold `S` of dimension `m`,
`m + 1 = 4n`, that is homotopy equivalent to `Sᵐ`. That the index is an invariant of the action is
stated for two homotopy spheres `S` and `S'` with an equivariant diffeomorphism that preserves the
orientations, and for compact manifolds `W` and `W'` with `∂W = S` and `∂W' = S'`;
`theorem_VI_9_4_of_eq` is the case of the identity of `S`. `W` need not be connected, and `S` is
identified with `∂W` by an equivariant smooth embedding. An orientation of `W` is a class in
`H_{4n}(W, ∂W; ℤ)` that is a generator at each interior point, and its boundary is the fundamental
class of `S`. Parallelizable means that the tangent bundle is trivial, with no condition on the
action. The index is that of the form `(a, b) ↦ ⟨a ∪ b, [W]⟩` on `H²ⁿ(W, ∂W; ℝ)`. The proof does not
use Pontriagin classes. In place of the theorem of Atiyah and Hirzebruch for spin manifolds, the
library proves its case for almost parallelizable manifolds by localization at the fixed points in
the cohomology of finite stages of the Borel construction. In place of Hirzebruch's formula for the
index, it uses that a closed manifold with a stably trivial tangent bundle has index 0, for the
connected sum of two copies of `Y = W ∪ −W'`.

**Corollaries VI.9.5 and VI.9.6.** The infinite family of actions is a sequence of smooth actions on
the unit sphere of `ℝ⁴ⁿ` with its standard smooth structure, and the fixed point set of each of them
is the image of a smooth embedding of the unit sphere of `ℝ⁴ᵏ`. Distinct means that there is no
equivariant diffeomorphism between two of the actions, also none that reverses the orientation, and
also none up to the automorphism `c ↦ c⁻¹` of the circle. In place of the equivariant connected sums
of the manifold `P⁴ⁿ(E₈)` with boundary the library uses, for `j ≥ 1`, the compact fibre of the
polynomial `x³ + y^{6j−1} + z₁² + ⋯ + z²_{2n−1}`, which has the index `8j`. That a multiple gives
the standard sphere is proved in this form: there is `s ≥ 1` such that a homotopy sphere of
dimension `4n − 1`, `n ≥ 2`, that bounds a compact connected parallelizable manifold with an index
divisible by `s` is diffeomorphic to the sphere. The number `s` is not computed, so the numbers 992
and 6944 of the page do not appear.

In Corollary VI.9.6 a differentiable structure is a smooth atlas on the topological manifold `M`,
and `M` is connected. The manifold is the union of a fibre of dimension 12, whose fixed point set
has dimension 8, and the cone over its boundary; the circle action near the vertex is the cone of
the action on the boundary, and Corollary VI.9.3 shows that it is locally smooth. The proof is the
alternative one of the page: the complement of the vertex is homotopy equivalent to a wedge of
spheres of dimension six, and `π₅(SO) = 0`, so its tangent bundle is stably trivial for every
differentiable structure, and the index of `M` is zero if there is a nontrivial smooth circle
action.

**Section VI.10.** `K_G(X)` is the Grothendieck group of the `G`-vector bundles over `X`, real or
complex, and `R(G)` is `K_G` of a point. The kernels of p. 357 are stated for `K_G(E^{2n−1})`, which
is `K(E^{2n−1}/G)` since the action is free (p. 354; this isomorphism is not part of the
statements); `E^{2n−1}` is the unit sphere of `ℂⁿ` with the action `g z = χ(g) z` for a homomorphism
`χ : G → S¹` that is bijective for the circle group and injective for a cyclic group. The ring
structure of `R(G)` is given by the isomorphisms of groups with `ℤ[t, t⁻¹]` and `ℤ[t]/(1 − tᵖ)`. For
the skeleton `E^{2n−2}` of `ℤ_p` the library proves the inclusion of the kernel in the ideal of `(1
− t)ⁿ`, which is what Theorem VI.10.3 uses. The proof of Proposition VI.10.1 uses a family of
idempotents in place of glueing over the two cones. These readings are confirmed by the maintainer.

**Theorems VI.10.2, VI.10.3, VI.11.8 and Corollaries VI.10.4, VI.11.4, VI.11.5.** The group is `ℤ_p`
or `S¹`, a compact Lie group with a homomorphism `χ : G → S¹` that is injective for the finite group
and bijective for the circle group. The forms of Theorem VI.10.2 in `Representations.lean` are for
these groups. The skeletons of `E_G` are the unit sphere `E^{2n−1}` of `ℂⁿ`, which is also
`E^{2n−2}` for `S¹`, and, for `ℤ_p`, the set `E^{2m}` of the points `(w, v)` of the unit sphere of
`ℂ × ℂᵐ` for which `w` is a nonnegative multiple of a value of `χ`. For `ℤ_p` the groups
`Hⁱ(B_G; π_i(M))` are the group cohomology of `G` with coefficients in `π_i(M, x)`, `i ≥ 2`; for
`S¹` the hypothesis is `π_i(M) = 0` for even `i`, see p. 357, and `M` is connected instead of simply
connected. That these spaces are skeletons of a complex `E_G` is not formalized. In Theorem VI.11.8
it is assumed that `M` is connected; the book does not state this, and for two copies of `ℂ` with
the actions `t` and `t²` the points `x`, `y` in different components have `Θ_x − Θ_y = t − t²`.
Divisibility is that of the corresponding elements of `ℤ[t]/(1 − tᵖ)` and `ℤ[t, t⁻¹]`. The dimension
of the fixed point set at `x` is the dimension of `(T_x M)^G`; `remark_VI_10_4_chart` gives a chart
at `x` that maps the fixed points to this space. The equivariant maps in the proof of Theorem
VI.10.2 are constructed cell by cell. The proof of the first half of Corollary VI.11.4 uses the
invariance of `Θ_x − Θ_y` under `t ↦ t⁻¹` in place of Theorem VI.11.3. These readings are confirmed
by the maintainer.

**Theorem VI.10.2 for compact Lie groups.** `E_G` is a contractible free `G`-complex `E` with
finitely many cells in every dimension (`remark_VI_10_universal_complex`), and `E_G^(m)` is its
skeleton of dimension `m`. The groups `Hⁱ(B_G; π_i(M))`, `i ≥ 2`, are the cohomology groups of the
cellular chains of `E/G₀`, a complex of modules over the group ring of `G/G₀`, with coefficients in
`π_i(M, x)`, on which `g` acts by the translation `z ↦ g z`. For a finite group they are the groups
`Hⁱ(G; π_i(M))` (`remark_VI_10_2_finite`). There is no condition for `i = 1`, since `M` is simply
connected. The theorem is stated for `KO_G` and, for the complexifications, for `KU_G`;
`theorem_VI_10_2_skeletons` gives it for the skeletons of all free `G`-complexes. These readings are
confirmed by the maintainer. In the example of `ℤ₅` it is assumed that `π_i(M) = 0` for `i ≤ 4`.

**Theorem VI.11.6.** The encodings are those of Corollary VI.11.4. `Φ(n)` is
`TauCeti.adamsCliffordExp n`. The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`, for which the book refers to the
known groups `KO(Pⁿ)`, is computed in the library (`theorem_VI_11_6_kernel`); it is described by its
image in `R(ℤ₂) = ℤ[t]/(1 − t²)`. The proof compares two representations with isomorphic bundles
over `Sⁿ` by the index bundles of a family over the product with `ℂP³`, which gives an induction in
steps of four, and it uses neither the real periodicity theorem nor the homotopy groups of `O(N)`.
That multiples of `2^{Φ(n)}(1 − t)` are in the kernel follows from the theorem of Hurwitz and Radon.
The theorem is also stated for the dimensions of the fixed point set at `x` and `y`.

**Lemma VI.11.2, Theorem VI.11.3 and the second halves of VI.11.4, VI.11.5 and VI.11.8.** Theorem
VI.11.3 is stated for elements `x` of `KO_G(SE)`. For `k = 2n` the hypothesis is that the image of
`x` in `KO(SE)` is the sum of an element of `p KO(SE)` and of a multiple of the class of the trivial
line bundle; for `x` in the reduced group this is the condition that `x` is in the kernel of `ψ_p`.
For `k = 2n + 1` there is no condition on `x`, by Lemma VI.11.2. The conclusion is the divisibility
of the complexification of `β(x)` by `(1 − t)^{μ(k)}` in `R(G)`. The `k`-skeleton of the manifold
`M` in the corollaries and in Theorem VI.11.8 is the skeleton of a CW-structure of the Hausdorff
space `M`. The proof of Theorem VI.11.3 uses an extension of isomorphisms of bundles over the
skeletons and a transfer in place of obstruction theory, and Lemma VI.11.2 is proved by a gluing
argument in place of the computation of the invariants of the reduced group. In Exercise VI.13 the
spheres have positive dimension, so that the product is connected, and the dimension of a component
of the fixed point set is that of the space of fixed tangent vectors. These readings are confirmed
by the maintainer.

**Proposition VI.11.1 and Exercise VI.14.** `Map(G, e; O(N), I)` has the compact-open topology and
the action `(gθ)(h) = θ(hg) θ(g)⁻¹` of p. 359. An orthogonal `G`-vector bundle structure on `X × ℝᴺ`
over `X` is a continuous action of `G` on `X × ℝᴺ` by which `g` maps `{x} × ℝᴺ` orthogonally to
`{gx} × ℝᴺ`; it makes the product bundle an equivariant vector bundle. The one-one correspondence is
stated as unique existence in both directions, and naturality as compatibility with pull-backs. `G`
is a compact group (`proposition_VI_11_1`, `exercise_VI_14`). These readings are confirmed by the
maintainer.

**Section VI.4, equivariant embeddings and approximation.** Manifolds are Hausdorff with a countable
base and without boundary. In Theorem VI.4.2 the degree of approximation is a positive continuous
function `ε` on `M`, and a map is smooth on the closed set `A` if near every point of `A` some
smooth map agrees with it on `A`. In Corollary VI.4.3 a smooth homotopy is smooth on the manifold
with boundary `[0, 1] × M`. The embedding of `G ×_H V` in a representation is obtained from a smooth
left inverse in place of the computation of the differential, and invariant cut-off functions take
the place of small tubes. These readings are confirmed by the maintainer.

**Exercise VI.8.** `G` is a group of odd prime order `p` with an injective character, and
`Θ_x − Θ_y` is the class of its complexification in `ℤ[t]/(1 − tᵖ)`. The formula
`Θ_x − Θ_y = pʰ(2 − η)` is stated for `n − h(p − 1) ≤ 1`, which includes all `n` for `p = 3`
(`exercise_VI_8_two_sub`). For all `n` the difference is `ρ + ρ̄` with `ρ = pʰ(1 − t)^{r+1}`,
`r = n − h(p − 1)` (`exercise_VI_8`); the consequences `a − b = 2pʰ` and that Corollary VI.11.5 is
best possible hold for all `n` (`exercise_VI_8_best_possible`, for `n ≥ 1`). For `p = 5` and
`n = 3`, Theorem VI.10.3 gives divisibility by `(1 − t)³`, which `2 − η` does not have
(`exercise_VI_8_example`).

**Exercise VI.10.** The Stiefel manifold `V_{n,2}` has the smooth structure of the level set
`⟨v₀, v₀⟩ = ⟨v₁, v₁⟩ = 1`, `⟨v₀, v₁⟩ = 0` in `(ℝⁿ)²`; the statement is also given for every manifold
diffeomorphic to it (`exercise_VI_10`, `exercise_VI_10_diffeomorph`).

**Exercises VI.11–VI.13.** In Exercise VI.11 the manifold `SU(n)` is given by charts of the
topological group with values in a vector space for which it is a Lie group; such charts exist
(`exercise_VI_11_charts`), and the statement holds for each choice. In Exercise VI.12 the connected
sums of copies of `S⁴ × S⁴` are the class of smooth manifolds generated from `S⁴ × S⁴` by
diffeomorphisms and connected sums along smooth balls, and "isolated fixed points" means that the
fixed point set is discrete. In Exercise VI.13 the fixed point set is homeomorphic to the disjoint
union `S¹ + S⁵`, and the dimensions 1 and 5 are those of the spaces of fixed tangent vectors at
points of the two components.

**Exercise VI.15.** `v₀` is any unit vector. A map of `G ×_K Dⁿ` to itself is smooth if near every
point it is the restriction of a smooth map of a neighborhood in the manifold `G ×_K ℝⁿ`. The
statement on smoothness is for the translation by each `s ∈ N(H) ∩ N(K)`, and an orthogonal map of
the sphere is the restriction of a linear isometry of `ℝⁿ`. These readings are confirmed by the
maintainer.

**Section VI.5.** "`C^∞` on `ℝ₊ × ℝᵐ`" is the book's local extendability to smooth functions on
`ℝ × ℝᵐ`; it is equivalent to `ContDiffOn` on the closed half-space
(`TopComb.Whitney.smoothHalf_iff_contDiffOn`). A functionally structured space assigns to every open
set a subalgebra of the continuous real functions, stable under restriction and local, and on the
orbit space `f` is smooth if and only if `f ∘ π` is. In Corollaries VI.5.3 and VI.5.4 `n ≥ 1`, as
for `n = 0` the map `(‖x‖², y)` is not onto `ℝ₊ × ℝᵐ`; that the orbit space is a smooth manifold
with boundary is not stated. A diffeomorphism of `ℝ₊ × ℝᵐ` is a pair of mutually inverse functions
preserving `ℝ₊ × ℝᵐ` and smooth on it. In Exercises VI.1 and VI.2 `ℤ₂` is `ℤˣ` acting on `ℝ`, and
`ℝ₊` is the half-space `ℝ₊ × ℝ⁰`. These readings are confirmed by the maintainer.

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

**Theorem 0.6.9.** A simple group is read as on p. 29: nonabelian, with no nontrivial proper
connected normal subgroup. The factors `G₁, …, G_k` are a family of closed connected normal
subgroups indexed by `Fin k`, characterized as exactly the normal subgroups of `G` that are simple
in this sense; `T₀` is the identity component of the centre, and `K` is the kernel of the
multiplication homomorphism `φ : T₀ × G₁ × ⋯ × G_k → G`. The isomorphism is the isomorphism of
topological groups induced by `φ`, and the decomposition of the Lie algebra on p. 29 is stated
separately (`theorem_0_6_9`, `theorem_0_6_9_lieAlgebra`). The sentence on p. 29 that every simple
normal subgroup is one of the `Gᵢ` is proved for all normal subgroups, closed or not. These readings
are confirmed by the maintainer.

**Theorem 0.6.10.** A compact connected Lie group is semisimple when the identity component `T₀` of
its centre is trivial (p. 30), written `connectedComponentIn (Subgroup.center G : Set G) 1 = {1}`
(`theorem_0_6_10`); this holds exactly when the centre is finite
(`TopComb.SemisimpleCover.finite_center_iff`), and the finite-centre form is stated as well
(`theorem_0_6_10_finite_center`). `G` is a `LieGroup I ∞ G` on a finite-dimensional model, and the
universal covering group is TauCeti's `UniversalCover (1 : G)`. The proof does not use de Rham's
theorem: the kernel `π₁(G)` of `G̃ → G` is a finitely generated commutative group, every
homomorphism `π₁(G) → ℤ` extends by Haar averaging over `G` to a continuous homomorphism `G̃ → ℝ`,
and a nonzero one would give a nontrivial continuous homomorphism `G → S¹`, which a compact
connected Lie group with finite centre does not have, as its Lie algebra has trivial centre. These
readings are confirmed by the maintainer.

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

**Section I.7.** `Σ_k^{2n−1}` is the adjunction space of two copies of `S^{n−1} × Dⁿ` in which a
point `a` of `S^{n−1} × S^{n−1}` in the first copy is identified with `φ^k(a)` in the second
(`TopComb.SigmaSpace n k`), and `φ^k` is the `k`-th power in the group of self-homeomorphisms;
`Sⁿ ⊆ ℝ × ℝⁿ`, with `O(n) ⊆ O(n + 1)` acting on the last `n` coordinates. The orbit space `D²` is
parametrized through the cross section `(*) × D²₊ = {e₀} × span(e₀, e₁)₊`, with coordinate
`⟪x, y⟫ + i√(|y|² − ⟪x, y⟫²)`: the first copy goes onto the lower half disk and the second onto the
upper, by `a + bi ↦ a ∓ i√(1 − a² − b²)`, the arc `(S^{n−1} × S^{n−1})/O(n)` goes to the diameter,
and `∂D²` carries the orbit type `O(n)/O(n − 1)` (`remark_I_7_orbitSpace`). "Conjugate to
`O(n − 1)`" is read as equality of orbit types with `TopComb.orthogonalStabilizer n 1`.
`F(H, Dⁿ) = Dʳ` is read with `Dʳ` spanned by the first `r` coordinates, and
`F(H, Σ_k^{2n−1}) = Σ_k^{2r−1}` as: the induced map `Σ_k^{2r−1} → Σ_k^{2n−1}` is injective with
image the fixed set, and a homeomorphism onto it (`remark_I_7_fixed`). These readings are confirmed
by the maintainer.

**Section I.7, the homology of `Σ_k^{2n−1}`.** Homology is singular homology with integral
coefficients. The matrix of `φ_*` is obtained from the additivity of maps out of `S^{n−1} × S^{n−1}`
in degree `n − 1`: `θ_x(x) = x` shows that the two partial degrees of `θ` have the sum 1, and the
degree in the second variable is `(−1)^{n−1}`. "Not equivalent to an orthogonal action" means that
there is no equivariant homeomorphism with the unit sphere of an orthogonal representation, of any
dimension, and without continuity of the representation. It is stated for all `n ≥ 2` and `k`: the
action is orthogonal if and only if `k = ±1`. The restrictions are to the subgroups `O(r)` and
`SO(r)` acting on the last `r` coordinates. This reading is confirmed by the maintainer.

The parts of Section I.7 that are not formalized are listed under Chapter I. That `Σ_k^{2n−1}` and
`S^{n−1} × Dⁿ` have the same isotropy groups is stated in both directions, the second copy of
`S^{n−1} × Dⁿ` supplying every isotropy group (`remark_I_7_isotropy`).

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

**Exercise I.2(v).** The equality `(A ∪ B)' = A' ∪ B'` is formalized as the inclusion
`A' ∪ B' ⊆ (A ∪ B)'` (`exercise_I_2_union`); for the symmetric group of `{0, 1, 2}`,
`({0} ∪ {1})' ≠ {0}' ∪ {1}'` (`exercise_I_2_union_example`). "Closure operator" is read as monotone,
extensive and idempotent (`exercise_I_2`). These readings are confirmed by the maintainer.

**Exercises I.2 and I.4.** The clause "when `G` acts nontrivially" of Exercise I.2 is not a
hypothesis: the statements formalized here hold for every action. In Exercise I.4 the closed sets
are generated by the sets `{t | t ≤ type(G/H)}` for all subgroups `H` of `G`, closed or not. The
order of the book (p. 42), in which `type(G/H) ≥ type(G/K)` when `H` is conjugate to a subgroup of
`K`, is the reverse of the order of `TopComb.OrbitType` (`exercise_I_4`). These readings are
confirmed by the maintainer.

**Exercises I.1, I.12, II.7 and II.9.** The statements are made for any normal subgroup, or any
subgroups, of a topological group; the closedness and compactness in the printed hypotheses are not
used. These readings are confirmed by the maintainer.

**Exercise I.13.** An equivalent metric is a metric with the same topology. The example for the
second part is `ℤˣ = {±1}` acting on `(0, ∞)` by `x ↦ x^{±1}` (`exercise_I_13_part2`). These
readings are confirmed by the maintainer.

**Exercises I.3, I.6 and I.7.** Exercise I.3 is stated for `n ≥ 2` and for every homeomorphism of
the orbit space with `D²` (`exercise_I_3`). In Exercise I.6 `K` has finitely many vertices, so that
one number of subdivisions serves all simplices, and `L` is arbitrary; polyhedra have the weak
topology, and a simplicial approximation `φ` of `f` satisfies: `|φ|(x)` lies in the carrier of
`f(x)` (`exercise_I_6`). In Exercise I.7 the representation is the space of symmetric `3 × 3`
matrices of trace zero under conjugation and the map is `x ↦ x² − (tr(x²)/3) I`, an explicit formula
in place of the extension from a cross section; the degree is defined by local homology
(`exercise_I_7`). These readings are confirmed by the maintainer.

**Theorem I.8.2.** The statement assumes `r > 1`; the space is compact Hausdorff, acyclic in
integral Čech cohomology and of covering dimension at most `3`, and the homeomorphism has order
exactly `r` and no fixed point. The equivariant map `S³ → S³` of degree `0` is obtained from the
equivariant Hopf theorem in place of the join construction (`theorem_I_8_2`). These readings are
confirmed by the maintainer.

**Theorems I.8.1, I.8.3 and I.8.4.** A finite complex is a finite simplicial complex, given as an
abstract simplicial complex on a finite set with its realization; the complex without vertices is
included, and the case of the empty fixed point set is also stated separately. "`n` large" is an
explicit bound in Theorems I.8.1 and I.8.3 and the existence of a bound in Theorem I.8.4. In Theorem
I.8.1 the icosahedral group is the alternating group on five letters and `Dⁿ` is the closed unit
ball of `ℝⁿ`; the group is finite, so the action is continuous when each of its transformations is.
In Theorem I.8.3 `r > 1` is assumed, as in Theorem I.8.2, and the period is the exact order of the
homeomorphism. The proofs do not use regular neighborhoods: for Theorems I.8.3 and I.8.4 the space
is the telescope of an equivariant open embedding of an open subset of euclidean space, which is a
euclidean space by Brown's theorem on increasing unions of open cells; for Theorem I.8.1 the disk is
a sublevel set of a proper function on the product of an open subset of the boundary of a simplex
and a vector space, and it is a disk by the generalized Schoenflies theorem. The acyclic complex of
Theorem I.8.1 is the complex of the six pentagons in the complete graph on five letters, and its
homology is computed directly. In Theorem I.8.4 the null-homotopic equivariant map of a
representation sphere is found with the congruences for the degrees of equivariant maps.

**Exercise II.1.** "`n` bounds the order of each element" is stated as `0 < orderOf c ≤ n` at every
base point, with `n` the number of connected components of the orbit (`exercise_II_1`). These
readings are confirmed by the maintainer.

**Exercises II.4 and II.5.** In Exercise II.4, "`G ×_N X^T → X` is a fiber bundle with fiber
`H/(N ∩ H)`" is read as: the map is onto and every point of `X` lies in the base of a chart with
that fiber (`exercise_II_4`). In Exercise II.5, `ξ` and `η` are the bundles associated with
principal `N(H)/H`- and `N(K)/K`-bundles `P` and `Q` over `B`, `Δ` is the fibre product of `P` and
`Q` over `B`, and the correspondence of the equivariant maps `ξ → η` over `B` with the cross
sections of `M_ap^G(ξ, η)` is a bijection (`exercise_II_5`). These readings are confirmed by the
maintainer.

In Exercise II.5 the group acting on the fibre is `N(H)/H × N(K)/K` itself; the book makes its
action effective, which changes the group and not the bundle.

**Exercise II.6.** The dimension is the covering dimension, assumed `≤ n`, and `ℤ₂` is `{1, −1}`
(`exercise_II_6`). These readings are confirmed by the maintainer.

**Exercise II.8.** The last sentence, a second derivation of Theorem II.2.7, describes a proof and
is not formalized. These readings are confirmed by the maintainer.

**The remark after Corollary II.10.2.** "Depends only on `dim X/G` and on the orbit types" is read
as: for `n : ℕ` and a type `Σ = (H₁, …, H_k)` of closed, mutually nonconjugate subgroups there is
one continuous `ρ : G →* O(m)` in which every separable metric `G`-space of type `Σ` with
`dim X/G ≤ n` embeds equivariantly (`remark_II_10_2`). This reading is confirmed by the maintainer.

**Section VII.1: the cohomology of `X_G`.** For finite groups the groups `Ȟ^*(X_G, A_G)` are defined
as limits over the coverings of `X` that are invariant under `G`, with a combinatorial model of
`EG`, and not as the Čech cohomology of the spaces `X ×_G E_G^N`. In (1.2) and (1.3) the action of
`H^*(BG)` on `Ȟ^*(X*, A* ∪ F)` is the one given by Proposition VII.1.1. In Theorem VII.1.6 (b) the
degeneration of the spectral sequence is replaced by the condition that every class of
`Ȟ^*(X, A; ℤ_p)` is the restriction of a class of `Ȟ_G^*(X, A; ℤ_p)`; the spectral sequence is not
formalized. The proofs use the class `t ∈ H²(BG; ℤ_p)` and Gysin sequences in its place. These
readings are confirmed by the maintainer.

**Section VII.1: the definition of p. 370.** The book defines `Ȟⁿ(X_G)` as the limit of the groups
`Ȟⁿ(X_G^N)`, `X_G^N = X ×_G E_G^N`, over the skeleta of a universal bundle whose base is a CW
complex with finite skeleta, and leaves open whether this is the Čech cohomology of the whole space
`X_G`. Here `E_G` is Milnor's join of copies of `G`, and `E_G^N` the join of `N + 1` copies. For
every topological group and every closed invariant pair the limit is reached for `N > n` and agrees
with the Čech cohomology of `(EG ×_G X, EG ×_G A)`; the library takes the latter as definition
(`TopComb.BorelCech.cohomology`). For a finite group and a paracompact Hausdorff space both agree
with the groups of the invariant coverings (`remark_VII_1_finite`). The spaces are written
`E ×_G X`, the orbit space of the diagonal action on `E × X`.
These readings are confirmed by the maintainer.

**Section VII.1: the universal bundle.** Milnor's join gives the groups `Ȟⁿ_G(X, A; M)`. Another
universal bundle is represented by a compact Hausdorff space `E` with a free action of the compact
group `G` and with the Čech cohomology of a point, with coefficients in `M`, in the degrees `< N`.
The book uses the preimage `E_G^N` of the `N`-skeleton of the base; that it has this property is not
proved. The isomorphism `Ȟⁿ(E ×_G X, E ×_G A; M) ≅ Ȟⁿ_G(X, A; M)` for `n < N` is given by the
projections of `E × X`. `X` is paracompact and Hausdorff, `G` and the spaces lie in the lowest
universe.

**Sections VII.1 and VII.6 for the circle.** Rational coefficients are modules over a commutative
`ℚ`-algebra, and in Theorems VII.1.6 and VII.6.1 vector spaces over a field of characteristic zero;
Lemmas VII.6.2 and VII.6.3 are stated for every field and without a condition on `X*`. Proposition
VII.1.1 and the sequences (1.2) and (1.3) (`proposition_VII_1_1_circle`, `equation_VII_1_2_circle`,
`equation_VII_1_3_circle`) are stated for paracompact Hausdorff `X`; as in the book, the proof uses
the theorem of Vietoris and Begle (`TopComb.Cech.vietorisBegle_bijective`). In Theorems VII.1.5 and
VII.1.6 (`theorem_VII_1_5_circle`, `theorem_VII_1_6_circle`) it is not used that `X` is finitistic
and that the number of orbit types is finite, and in Theorem VII.6.1 (`theorem_VII_6_1_circle`) it
is not used that `X` is finitistic. In Theorem VII.1.6 (b) the degeneration of the spectral sequence
is expressed as for groups of prime order. The space `X` lies in the lowest universe. These readings
are confirmed by the maintainer.

**Theorem VII.1.4.** A finite CW complex is a Hausdorff space with a finite `Topology.CWComplex`
structure on the whole space, and paracompact spaces are Hausdorff. The local trivializations of a
fibre bundle pair carry `Y′` to `U × A`; no structure group is required. `Ȟ^*` is the direct sum of
the groups `Ȟⁱ`. The proof removes the cells of the base in the order of decreasing dimension and
uses the exact sequences of triples in place of the Mayer–Vietoris sequence. These readings are
confirmed by the maintainer.

**Theorem VII.2.2.** The space `X` is finitistic; the book states the theorem for finite-dimensional
spaces and mentions the more general form on p. 378. No finiteness of the ranks is assumed, and the
sums have values in `ℕ ∪ {∞}`. The proof compares lengths in the two Gysin sequences with integral
coefficients in place of the spectral sequence. This reading is confirmed by the maintainer.

**Sections VII.2, VII.3 and VII.5.** "`G = ℤ_p`" is a group of order `p` that acts by
homeomorphisms, and the spaces with an action are paracompact Hausdorff spaces. `X ∼_p Pʰ(n)` means
that there is an isomorphism of graded rings `ℤ_p[a]/(aʰ⁺¹) ≅ Ȟ^*(X; ℤ_p)` with `deg a = n ≥ 1`, and
`X ∼_ℤ Pʰ(n)` is the same over `ℤ`. For an acyclic component (`hᵢ = 0`) the number `nᵢ` is not
determined by the ring; the last assertion of Theorem VII.3.1 is stated for `hᵢ ≥ 1`, as in Theorem
VII.5.1. In Theorem VII.5.1 the circle acts with finitely many orbit types; the proof shows with
Floyd's congruence for the Euler characteristic at a large prime that `F` is nonempty, in place of
the integral spectral sequence. The book gives the proof of Theorem VII.3.2 for `n = 4`; here one
argument with the total Steenrod square covers all `n ≥ 1`. In Theorem VII.3.3 `F ∼₂ RPʰ` is
`F ∼₂ Pʰ(1)`, and its first assertion is proved also for `h ≥ 1` and without an action; the proof
identifies `Sq¹` with the Bockstein map of `0 → ℤ₂ → ℤ₄ → ℤ₂ → 0` and uses coefficients `ℤ₄` twisted
by the sign of the involution. These readings are confirmed by the maintainer.

**Theorems VII.3.4–VII.3.6, Corollary VII.3.7 and Theorem VII.5.2.** `X ∼_p ℚPʰ` is `X ∼_p Pʰ(4)`
and `X ∼_p ℂPʰ` is `X ∼_p Pʰ(2)`; an acyclic component is one of type `P⁰(2)`. The reduced powers
`Pⁱ` are constructed for odd `p` on classes of even degree, which covers `P¹` on `Ȟ⁴`. In Theorem
VII.3.4 `X = ℚPʰ` is a homeomorphism of `X` with the quaternionic projective space, and `X ∼_p ℚPʰ`
is a hypothesis in all three cases, as in the book. The proofs compare coefficients of polynomials
over `ℤ_p` in the equation for `P¹` in the equivariant cohomology ring, and the Adem relation `P¹P¹
= 2P²` is not used. That `P¹` does not vanish on `Ȟ⁴(ℚPʰ; ℤ_p)` for `h ≥ (p + 1)/2` is proved with a
linear action whose fixed point set has `(p + 1)/2` components. The first statement of Corollary
VII.3.7 and the first two statements of Theorem VII.5.2 are proved for all `h`. These readings are
confirmed by the maintainer.

The last statement of Theorem VII.5.2 is stated for `h ≥ 3`, or `h = 2` and `P¹(a) = ± 2 a²` for a
generator `a` of `Ȟ⁴(X; ℤ₃)`, the hypothesis of Corollary VII.3.7, which the proof uses; the book
has `h ≥ 2`. For example, let `X` be the mapping cone of the Hopf construction `S⁷ → S⁴` of
`S³ × S³ → S³`, `(x, y) ↦ x² y x⁻¹`, with the action of `S¹ ⊂ S³` by conjugation. Then `X ∼_ℤ ℚP²`,
the fixed set is `ℂP²`, `P¹(a) = 0`, and the restriction `Ȟ⁴(X; ℤ) → Ȟ⁴(ℂP²; ℤ)` is multiplication
by `± 3`, so it has cokernel `ℤ₃`. This example is checked by hand and is not part of the
formalization. That `X/S¹` is finitistic is not needed for this statement. This form of the
statement is confirmed by the maintainer.

**Propositions VII.5.3, VII.5.4, VII.5.6 and Theorem VII.5.5.** The space `X ∼_ℤ Pʰ(n)`, `n` even,
lies in the lowest universe. The class `α ∈ Ȟⁿ(X_{S¹}; ℤ)` is any class that restricts to a
generator of `Ȟⁿ(X; ℤ)`; it is unique up to an integral multiple of `t^{n/2}`. The integer `cᵢ` is
the coefficient of the restriction `cᵢ t^{n/2}` of `α` to a point of the component `Fᵢ`. In
Proposition VII.5.3 it is not used that the number of orbit types is finite and that `X/S¹` is
finitistic, and for the monomorphism of Proposition VII.5.4 it is not used that `X/S¹` is
finitistic. The normal representation `∑ η^{mᵢ}` at a fixed point of a locally smooth action is the
one of a linear chart (`TopComb.BorelCech.HasNormalRepresentation`), and such a chart exists at
every fixed point (`TopComb.BorelCech.exists_hasNormalRepresentation`). In place of the equivariant
class of an invariant disk the proof of Theorem VII.5.5 compares, for all prime powers `q`, the
number of the `mᵢ` divisible by `q` with the dimension of the fixed set of `ℤ_q`, by means of
Proposition VII.5.3 for prime powers. In Proposition VII.5.6 the component `Fⱼ` can be chosen
different from `F₀`; the proof uses the same congruences in place of the degree of a map `S² → X`,
and it includes that the component `N` of the fixed set of `ℤ_{mᵢ}` is orientable. In the ring
isomorphism of Proposition VII.5.4 the book prints the factors `(α − cᵢ t)^{hᵢ+1}`. Since `α` has
degree `n`, `t` has degree 2 and the integer `cᵢ` is defined by `cᵢ t^{n/2}` (p. 395), they are read
as `(α − cᵢ t^{n/2})^{hᵢ+1}`, which for `n = 2` is the printed formula; an example with `n = 4` is
`S⁴ ⊂ ℂ² ⊕ ℝ` with `S¹` acting on `ℂ²`. The isomorphism takes `t` to `t` and the variable to `α`
(`proposition_VII_5_4_ring`). These readings are confirmed by the maintainer.

**Section VII.7.** Theorem VII.7.1 is stated for Hausdorff spaces, not only for paracompact ones;
the products `tⁿ⁻ⁱ ⊗ Sqⁱ(a|F)` are read in `Ȟ^*_G(F; ℤ₂)`. Corollary VII.7.2 is stated without the
spectral sequence: `a · T^*a` is invariant and lies in the image of `Ȟ_G^{2n}(X; ℤ₂) → Ȟ²ⁿ(X; ℤ₂)`,
and this image consists of the permanent cocycles. Theorem VII.7.4 is proved with the Gysin sequence
and the transfer in place of the spectral sequence. Corollary VII.7.5 is stated for `n ≥ 1`: the
space `S⁰ × S⁰` of four points has a free involution with `T^* ≠ 1`. These readings are confirmed by
the maintainer.

**Sections VII.6 and VII.8.** A Poincaré duality pair `(X, A)` over a field consists of a space `X`
and a closed subset `A` with `Ȟⁱ(X)` of finite dimension for all `i` and zero for `i > n`,
`Ȟⁱ(X, A) = 0` for `i > n`, `Ȟⁿ(X, A)` of dimension one, and nondegenerate products
`Ȟⁱ(X) × Ȟʲ(X, A) → Ȟⁿ(X, A)`, `i + j = n`; that `X` is finitistic is a separate hypothesis, which
Lemmas VII.6.2 and VII.6.3 do not need. The proofs use that `Ȟ_G^*(X, A; ℤ_p)` is free over
`H^*(BG; ℤ_p)` in place of the spectral sequence. In Theorem VII.8.1 the cohomology rings are
described by generators and bases, and a disjoint union is a decomposition into open and closed
subsets. The values `q = 1, 2, 4, 8` in the cases (2), (3) and (4) are in `theorem_VII_8_1_degrees`;
`theorem_VII_8_1` has the condition `q ≥ 1` in their place. They follow from
`degree_of_square_ne_zero`, which holds for every space `F`. In place of a citation of the theorem
of Adams the proof maps the nerves of open coverings of `F` to the mapping cone of a self-map of
`S^q` with finite homotopy groups below the degree `2q − 1`, and uses the theorem on maps
`S^{2q-1} → S^q` of Hopf invariant one. These readings are confirmed by the maintainer.

**Theorem VII.9.1.** The theorem is stated for `0 < m`. For `n = m = 0` the space `S⁰ × S⁰` has four
points, and `ℤ₃` can permute three of them, so that `F` is one point; this hypothesis is confirmed
by the maintainer. The assumption that `Ȟ^*(X; ℤ)` is finitely generated, which the book makes for
convenience, is not used. The relations `X ∼_p Sⁿ × Sᵐ`, `F ∼_p S^q × S^r` and `F ∼_p Pʰ(q)` are
expressed by generators and bases of the cohomology rings, as in Theorem VII.8.1; spheres and points
are described by the ranks of the cohomology groups, and a disjoint union is a decomposition into
two open and closed subsets. The proof uses the Gysin sequences of `X → X_G` in place of the
spectral sequence, and for `n` odd and `m` even the product of `X` with a sphere with a free action.
The last assertion is in `theorem_VII_9_1_spheres`. That finite generation is not assumed is
confirmed by the maintainer as well.

**Theorem VII.9.1, last assertion.** `theorem_VII_9_1_spheres` is the theorem for the product
`Sⁿ × Sᵐ` of the unit spheres of `ℝⁿ⁺¹` and `ℝᵐ⁺¹` and any continuous action, with `n = m = 1`, `3`
or `7` in the cases (6) and (7). The theorem on maps of Hopf invariant one is proved in the form
that is needed here: a map `Sⁿ × Sⁿ → Sⁿ`, `n` odd, with two odd degrees exists for `n = 1`, `3` and
`7` only. The proof is the one of Adams and Atiyah with the operations `ψ²` and `ψ³` in complex
K-theory.

**Theorems VII.9.2 and VII.9.3.** A smooth `ℤ₃`-action is a smooth action of a discrete Lie group
`G` with `Nat.card G = 3` on the product of the unit spheres of Euclidean spaces, and
`F ∼₃ point + Y` is expressed as in Theorem VII.9.1 by an open and closed subset `D` of `F`, with
`q ≥ 1` for `P²(q)`. In Theorem VII.9.3 the book excludes three isolated fixed points by the order
of the class of a free action in the bordism group `Ω_*(ℤ₃)` (Conner and Floyd). The proof here uses
equivariant K-theory: if `ℤ₃` acts smoothly on a closed connected `2m`-manifold `M` with isolated
fixed points and `TM ⊕ ℂ` has a continuous frame, then there are signs `ε(x)` at the fixed points
`x` with `3ᵐ ∣ (∑ ε(x))²` (`TopComb.StableFrame.exists_signs_isolated_fixedPoints`). The values
`n = 1, 3, 7` are obtained in the proof.

**Theorems VII.10.1 and VII.10.2.** In Theorem VII.10.1 it is not used that `X` is finitistic and
that the number of orbit types is finite. In Theorem VII.10.2 "finitely many orbit types" is the
condition that the set of isotropy groups is finite, and "finite type" is the condition that the
groups `Ȟᵐ(F(ℤ_{pⁱ}, X); ℤ)` are finitely generated. Spaces are Hausdorff. The numbers `rᵢ` and `nᵢ`
are compared index by index. The proof of Theorem VII.10.2 follows the book in the comparison of
ranks and in the induction over the groups `ℤ_{pⁱ}`. In place of the two spectral sequences of p.
424 the induction step uses the equivariant cohomology of the circle with coefficients `ℤ_p` and the
action `z^p * x = z x` of the circle on `F(ℤ_p, Y)`: the classes of the generators restrict to sums
of products of odd-dimensional classes of `F(ℤ_p, Y)` with classes of `Bℤ_p`. For the step from the
primes to the integers the classes `uᵢ` are chosen as a basis modulo decomposable classes; that they
are exterior generators is checked modulo every prime. The space `X` lies in the lowest universe.
These readings are confirmed by the maintainer.

**Section VII.8, `SU(3)/SO(3)`** (p. 414). `SO(3)` is the subgroup of the real matrices in `SU(3)`,
and the involution is `A SO(3) ↦ Ā SO(3)`. The relation `∼₂` is expressed as in Theorem VII.8.1. The
page states the example without a proof; the proof here uses the homeomorphism of `SU(3)/SO(3)` with
the space of the symmetric matrices in `SU(3)`, a parametrization of this space by the mapping
cylinder of the Hopf map `S³ → S²` times an interval, and the inequality for the ranks of the
cohomology of the fixed point set.

**Theorems VII.8.3 and VII.8.4.** The spheres are the unit spheres with their standard smooth
structures, and `∼₂` is expressed as in Theorem VII.8.1. Theorem VII.8.4 is stated for all `n ≤ m`.
For `n = 1` the product is not simply connected; there the case `k = 1` of Theorem VI.11.6 for
connected manifolds is used (`TopComb.exists_traceHom_tangentDifference_of_pathConnected`). In the
proof of Theorem VII.8.3 the isolated fixed point is not removed: the classes of `Sⁿ × Sᵐ` in the
Borel construction are restricted to the component `P²(q)`. It is not used that `q` is 1, 2, 4 or 8.

**Section VII.4.** The Cayley projective plane and the spaces `X_n` are the mapping cones of the
Hopf constructions `S(V ⊕ V) → S(V ⊕ ℝ)`, `(a, b) ↦ (2 B(a, b), |b|² - |a|²)`, of the product of
Cayley numbers and of the map `(x, y) ↦ |x| θ_{x/|x|}(y)`; the sphere `S(V ⊕ V)` is the join and
`S(V ⊕ ℝ)` the suspension of the unit sphere of `V`. The Hopf invariant `c` is expressed by `x² = c
y` for a basis `1, x, y` of `Ȟ^*(X; R)`; its sign depends on the choice of `y`. For `n` odd the
relation `X_n ∼_p Sⁿ ∨ S²ⁿ` is stated by such a basis and the vanishing of all products of classes
of positive degree, over every commutative ring `R`. For the remark on the actions of `ℤ₃` on `Cay
P²` with `F = point + Sʳ` (p. 390) the statement is `r = 0` or `r = 6`, for all continuous actions;
the exclusion of `r = 0` for smooth actions is not included, and neither is the smoothness of the
action with `F = point + S⁶`. The action of the Cayley numbers `ω` with `ωᵖ = 1` is treated for
every odd `p`. These readings are confirmed by the maintainer.

**Section VII.4, linear actions on projective spaces** (p. 388). The actions are given by their
formulas on the unit vectors, and the kernel is not factored out. The fixed point sets, which the
book leaves to the reader, are stated for every finite subgroup `ℤ_m` of the circle, `m ≥ 1`, and
for the circle: they are topological sums of projective spaces, indexed by the residues modulo `m`
of the weights (for `ℚPʰ` up to sign). This reading is confirmed by the maintainer.

**Section VII.4, the action on `S⁴`** (p. 391). `S⁴` is the unit sphere of `ℂ² ⊕ ℝ` with
`z (w₁, w₂, t) = (zᵖ w₁, z^q w₂, t)`, for all relatively prime `p, q ≥ 2`, and the orbit `A` of
`(1, 1)` is the orbit of `(1/√2, 1/√2, 0)`. In place of the complement of an open tubular
neighborhood of `A`, which is `S² × D²`, the statement is about the open complement `X = S⁴ − A`: it
has the integral cohomology of `S²`. The degrees of the inclusions of `F(ℤ_p)` and `F(ℤ_q)` are the
factors `q` and `p` of the restrictions `Ȟ²(X; ℤ) → Ȟ²(F; ℤ)`. The proof uses a map `X → S²` in
place of linking numbers. This reading is confirmed by the maintainer.

**Section VII.4, the Brieskorn example** (pp. 391–392). For distinct primes `p`, `q` and `n ≥ 1` the
space `X = (W − U)/S¹` is shown to have the integral Čech cohomology ring `ℤ[x]/(x²ⁿ)` of
`ℂP^{2n−1}`; its homotopy type is not treated. `U` is any open set that contains the fixed circle
`K`, is invariant under `S¹` and `ℤ_p`, does not meet `W_q^{4n−1}`, and has a homeomorphism with
`S¹ × ℝ⁴ⁿ` taking `K` to `S¹ × 0`; the set `{|z|² < |v|^q}` is one. The generator `y` of `Ȟ²ⁿ(F; ℤ)`
is chosen with `xⁿ = q y`.

**Remark before Theorem VII.10.1 (p. 422).** The statement holds for paracompact Hausdorff `X`; that
the number of orbit types is finite and that `X` is finitistic are not used. "`X/S¹` finitistic" is
used only for the conclusion on `F`. `k ≥ 2` is assumed, since the condition names `n₁` and `n₂`.

**Example on p. 425.** The action is given by a formula: over `b ∈ S³ × S⁵` the circle rotates the
plane of `ℝ¹⁰` spanned by `(φ(b), 0)` and the last basis vector. This is the unit sphere bundle of
`φ^*(τ ⊕ ε)` in the trivialization of `τ ⊕ ε`, with the rotations of weight one on `ε`. "Degree 1"
is the condition that `φ^*` is bijective on `Ȟ⁸( ; ℤ)` (degree `± 1`); the statements hold for every
such map, and such maps exist. The ranks are computed from the Mayer–Vietoris sequence of the two
sets `± ⟨w, φ(b)⟩ ≥ 0` in place of the spectral sequence of the bundle. The book's condition of
Theorem VII.10.1 is shown to be necessary in the form: `X` is not totally nonhomologous to zero, and
`F` is not a rational cohomology product of odd-dimensional spheres with any number of factors. This
reading is confirmed by the maintainer.

**Theorem VII.8.2 and Section VII.11.** Theorem VII.8.2 is stated for the cohomology rings of
Theorem VII.8.1; the remark that `q` is 1, 2, 4 or 8 is `degree_of_square_ne_zero`. In Theorem
VII.11.1 the number `k` is arbitrary, and the last sentence is stated for a fixed point set whose
cohomology is concentrated in any single degree. In Theorems VII.11.2–VII.11.4 the condition on the
class `[φ]` in the stable stem of dimension 1, 3 or 7 is expressed by the condition that `Sq²`,
`Sq⁴` or `Sq⁸` is nonzero on the mapping cone of `φ : Sᵐ⁺ᵏ⁻¹ → Sᵐ`, and the conclusions on the map
`φ^G` of the fixed point sets in Theorems VII.11.3 and VII.11.4 are expressed in the same way by
`Sq²` and `Sq⁴`. The degree of `φ^G` in Theorem VII.11.2 is the integer by which it acts on
`Ȟᵈ(Sᵈ; ℤ)`, `d = m − w`. Involutions without fixed points are included. The proofs use the mapping
cylinder of `φ` relative to its source, and no relations between compositions of the squares. These
readings are confirmed by the maintainer.

**Section VII.11, stable stems.** In `theorem_VII_11_2_stem`, `theorem_VII_11_3_stem`,
`theorem_VII_11_4_stem` and `exercise_VII_7_stem` the condition on `φ` is that of the book, for the
class `[φ]` in the stable stem `TauCeti.stableStem`. The class of a map without a condition on base
points is that of a freely homotopic pointed map; for maps into `S⁰` and `S¹` it is `0`. A generator
is an element whose multiples are the whole group; the orders 24 and 240 are not used, and it is not
proved that `π₃ˢ` and `π₇ˢ` have a generator. For this reason the theorems are also stated for the
odd multiples of the classes `ν` and `σ` of the Hopf constructions of the quaternions and of the
Cayley numbers, and the conclusion of Theorem VII.11.4 on `[φ^G]` is that it is not divisible by two
and is an odd multiple of every generator of `π₃ˢ`. In Exercise VII.7 the conclusion is for the same
generator as the hypothesis. This reading is confirmed by the maintainer.

**Exercises for Chapter VII.** Exercise VII.1 is stated for `Cay P²`
(`exercise_VII_1_cayley_plane`), and for the spaces `X ∼₅ P²(8)` with `P¹ ≠ 0` on `Ȟ⁸(X; ℤ₅)`, the
two properties that the proof uses (`exercise_VII_1`). In Exercise VII.5 the condition `n ≤ m` is
not used. In Exercise VII.7 the condition on the classes `[φ]` and `[φ^G]` is expressed by
`Sqʳ⁺¹ ≠ 0` on the mapping cones, as in Theorems VII.11.2–VII.11.4. In Exercise VII.11 the additive
isomorphisms are expressed by the ranks. Exercise VII.15 is stated for semifree actions which have a
fixed point if `n` is odd: `S¹ ≅ S¹/{±1}` acts freely on `ℝP²ᵐ⁺¹` (`exercise_VII_15_free`). In
Exercise VII.16 the involution preserves the orientation; for involutions that reverse it the form
is skew symmetric with `⟨x, x⟩ = 0` (`exercise_VII_16_reversing`). The form is written on
`Ȟ²ⁿ(M; ℤ)` as `ε(x ∪ T^*y)` for every additive `ε : Ȟ⁴ⁿ(M; ℤ) → ℤ` with `ε T^* = ε`, for example
the evaluation on the fundamental class; by Poincaré duality this is the form on `H₂ₙ(M; ℤ)`.

**Exercise VII.14.** `U(1) ⊂ U(3)` is the group of the matrices `diag(z, 1, 1)`. The fixed set is
parametrized by `(l, q) ↦ diag(l, l⁻¹, 1) diag(1, B_q)`, and `u`, `v` are classes of `S¹ × S³`.

**Exercise VII.17.** The extended action is a structure (`BorelCech.TwistedProduct.Extension`): a
homeomorphism `X ≅ Z × S³` with `Z ≅ S⁵`, and an equivariant embedding of `S³ × S³` that preserves
the factor `S³`, such that the action is free outside its image. One such action is constructed; the
statements on `α` and `β` and on product actions hold for all of them. The classes `α`, `β`, `u`,
`v` are absolute classes, not classes relative to a fixed point `x` or `x_G`; their degrees are odd
and `H^*(BG; ℤ)` is zero in odd degrees. "Not equivalent to an obvious product action" is proved for
all products of two circle actions on spaces homeomorphic to `S⁵` and `S³`, by the cup product
`u ∪ v` in place of the structure of the product actions. This reading is confirmed by the
maintainer.

**Exercises VII.8, VII.9 and VII.13.** `X ∼_p Lᵐ` is expressed by a class `a ∈ Ȟ¹(X; ℤ_p)` such that
`a` and `b = β_p(a)` satisfy the relations `a² = 0`, `bⁿ⁺¹ = 0` (and `a bⁿ = 0` for `m = 2n`) and
the products `bʲ`, `a bʲ` that are not zero by these relations are a basis of `Ȟ^*(X; ℤ_p)`. The
components of the fixed point set are also shown to be open and closed in it. In Exercises VII.8 and
VII.9 the space lies in the lowest universe. In Exercise VII.13 the group `H³(S³ × S⁵; ℤ)` is the
Čech cohomology group.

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
| Exercise 1 of Chapter I, `(X/N)/(G/N) ≈ X/G` (p. 67) | `exercise_I_1` | [`ChapterIExercises.lean`](CompactTransformationGroups/ChapterIExercises.lean) |
| Exercise 2 of Chapter I, the closure operator `A ↦ X^{G_A}` (p. 67) | `exercise_I_2`, `exercise_I_2_union`, `exercise_I_2_union_example` | [`ChapterIExercises.lean`](CompactTransformationGroups/ChapterIExercises.lean) |
| Exercise 4 of Chapter I, a topology on the orbit types for which the orbit structure is continuous (p. 68) | `exercise_I_4` | [`ChapterIExercises.lean`](CompactTransformationGroups/ChapterIExercises.lean) |
| Exercise 3 of Chapter I, the orbit types of `Σ_k^{2n−1}` over the boundary and the interior of `D²` (p. 68) | `exercise_I_3` | [`ChapterIExercisesMore.lean`](CompactTransformationGroups/ChapterIExercisesMore.lean) |
| Exercise 6 of Chapter I, the Equivariant Simplicial Approximation Theorem (p. 68) | `exercise_I_6` | [`ChapterIExercisesMore.lean`](CompactTransformationGroups/ChapterIExercisesMore.lean) |
| Exercise 7 of Chapter I, a proper `SO(3)`-map of `ℝ⁵` of degree `0` (p. 69) | `exercise_I_7` | [`ChapterIExercisesMore.lean`](CompactTransformationGroups/ChapterIExercisesMore.lean) |
| Exercise 9 of Chapter I, invariant neighbourhoods of orbits (p. 69) | `exercise_I_9` | [`ChapterIExercises.lean`](CompactTransformationGroups/ChapterIExercises.lean) |
| Exercise 12 of Chapter I, `(G/K)^H ≅ Map^G(G/H, G/K)` (p. 69) | `exercise_I_12` | [`ChapterIExercises.lean`](CompactTransformationGroups/ChapterIExercises.lean) |
| Exercise 13 of Chapter I, invariant metrics (p. 69) | `exercise_I_13_part1`, `exercise_I_13_part2` | [`ChapterIExercises.lean`](CompactTransformationGroups/ChapterIExercises.lean) |
| Exercise 3 of Chapter II, `dim X/G ≤ dim X` for finitely many orbit types (p. 112; used for Theorem II.10.1) | `exercise_II_3` | [`ChapterIIExercises.lean`](CompactTransformationGroups/ChapterIIExercises.lean) |
| Exercise 1 of Chapter II, the number of components of an orbit bounds the orders in `π₁(X/G)` (p. 112) | `exercise_II_1` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
| Exercise 4 of Chapter II, `G ×_{N(T)} X^T → X` is a bundle and `X^T/N(T) ≈ X/G` (p. 112) | `exercise_II_4` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
| Exercise 5 of Chapter II, equivariant maps `ξ → η` over `B` as cross sections of `M_ap^G(ξ, η)` (p. 113) | `exercise_II_5` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
| Exercise 6 of Chapter II, equivariant embeddings of spaces with involution (p. 113) | `exercise_II_6` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
| Exercise 7 of Chapter II, `H\X` as an associated bundle (p. 113) | `exercise_II_7` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
| Exercise 8 of Chapter II, maps over `W`, over `B` and into `Map(A, A′)` (p. 113) | `exercise_II_8_part1`, `exercise_II_8_part2`, `exercise_II_8_part3` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
| Exercise 9 of Chapter II, `G ×_H X ≅ (G/H) × X` (p. 113) | `exercise_II_9` | [`ChapterIIExercisesMore.lean`](CompactTransformationGroups/ChapterIIExercisesMore.lean) |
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
| Theorem III.4.3 in singular homology, for pairs `(|K|, |L|)` (p. 127) | `theorem_III_4_3_realization_pair` | [`TopologicalFormsPairs.lean`](CompactTransformationGroups/ChapterIII/TopologicalFormsPairs.lean) |
| Theorem III.5.1 in singular homology (p. 129) | `theorem_III_5_1_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| Theorem III.5.2 in singular homology, for `L = ∅` (pp. 130–131) | `theorem_III_5_2_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| Theorem III.5.2 in singular homology, for pairs `(|K|, |L|)` (p. 130) | `theorem_III_5_2_realization_pair` | [`TopologicalFormsPairs.lean`](CompactTransformationGroups/ChapterIII/TopologicalFormsPairs.lean) |
| Theorem III.5.4 in singular homology (p. 131) | `theorem_III_5_4_realization` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| A finite `p`-group acting simplicially on a finite-dimensional complex with mod `p` acyclic realization has a fixed point (p. 131) | `exists_fixedPoint_of_isPGroup` | [`TopologicalForms.lean`](CompactTransformationGroups/ChapterIII/TopologicalForms.lean) |
| The subgroups `S¹`, `N(S¹)` and `S³` of the unit quaternions act freely on `S³` by left multiplication (used with Theorem III.8.5, p. 153) | `theorem_III_8_5_translation` | [`RankOne.lean`](CompactTransformationGroups/ChapterIII/RankOne.lean) |
| Theorem III.8.1 for finite-dimensional regular complexes, in simplicial homology (p. 148) | `theorem_III_8_1_complex` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Theorem III.8.2 for finite-dimensional regular complexes, in simplicial homology (p. 149) | `theorem_III_8_2_complex` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Theorem III.8.1 for finite-dimensional simplicial complexes, in singular homology (p. 148) | `theorem_III_8_1_singular` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Theorem III.8.2 for finite-dimensional simplicial complexes, in singular homology (p. 149) | `theorem_III_8_2_singular` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| The remark on p. 148 for finite groups and even `n`: only groups of order at most `2` act freely on an integral homology `n`-sphere | `remark_III_8_even` | [`Section8.lean`](CompactTransformationGroups/ChapterIII/Section8.lean) |
| Exercise 3 of Chapter III, mod `p` part: the homology of `K/G` for a homology sphere `K` (p. 167) | `exercise_III_3` | [`Exercises.lean`](CompactTransformationGroups/ChapterIII/Exercises.lean) |
| Exercise 3 of Chapter III, integral homology of `K/G` and the parity of `n − r` (p. 167) | `exercise_III_3_integral` | [`ExercisesQuaternion.lean`](CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean) |
| Exercise 3 of Chapter III, mod `p` part in Čech cohomology for finitistic spaces (p. 167) | `exercise_III_3_cohomology` | [`ExercisesQuaternion.lean`](CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean) |
| Exercise 3 of Chapter III, integral part and parity in Čech cohomology for finitistic spaces (p. 167) | `exercise_III_3_cohomology_integral` | [`ExercisesQuaternion.lean`](CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean) |
| Exercise 4 of Chapter III, exactness of 3.1 for free cyclic actions (p. 167) | `exercise_III_4` | [`Exercises.lean`](CompactTransformationGroups/ChapterIII/Exercises.lean) |
| Exercise 5 of Chapter III, the edge condition (p. 167) | `exercise_III_5` | [`Exercises.lean`](CompactTransformationGroups/ChapterIII/Exercises.lean) |
| Exercise 1 of Chapter III, finite generation of `H(K/G; ℤ)` (p. 166) | `exercise_III_1` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIII/ExercisesMore.lean) |
| Exercise 1 of Chapter III, the generalization to finitistic spaces in Čech cohomology (p. 166) | `exercise_III_1_cech` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIII/ExercisesMore.lean) |
| Exercise 6 of Chapter III, minimal invariant subcoverings and `K(𝒰)/G ≅ K(𝒰_G)` (p. 167) | `exercise_III_6` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIII/ExercisesMore.lean) |
| Exercise 7 of Chapter III, Corollary III.7.14 for closed invariant pairs (p. 167) | `exercise_III_7` | [`ProductOrbits.lean`](CompactTransformationGroups/ChapterIII/ProductOrbits.lean) |
| Exercise 8 of Chapter III, the projection `(X × E, X^G × E) → (X, X^G)` on orbit spaces (p. 168) | `exercise_III_8` | [`ProductOrbits.lean`](CompactTransformationGroups/ChapterIII/ProductOrbits.lean) |
| Exercise 9 of Chapter III, `Ȟⁱ(X/G, A/G; ℤ) = 0` for `i > n` (p. 168) | `exercise_III_9` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIII/ExercisesMore.lean) |
| Exercise 10 of Chapter III, `ℤ_p ⊕ ℤ_p` does not act semifreely on a sphere with a sphere of smaller dimension as fixed set (p. 168) | `exercise_III_10` | [`ExercisesQuaternion.lean`](CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean) |
| Exercise 11 of Chapter III for odd `n`: a finite group that acts freely on a compact integral cohomology `n`-sphere has periodic cohomology of period `n + 1` (p. 168) | `exercise_III_11`, `exercise_III_11_coefficients` | [`ExercisesCohomology.lean`](CompactTransformationGroups/ChapterIII/ExercisesCohomology.lean) |
| Exercise 12 of Chapter III, the Smith–Gysin sequence of a semifree action of the unit quaternions (p. 169) | `exercise_III_12` | [`ExercisesQuaternion.lean`](CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean) |
| Exercise 12 of Chapter III for pairs `(X, A)` (p. 169) | `exercise_III_12_pair` | [`ExercisesQuaternion.lean`](CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean) |
| Exercise 13 of Chapter III, `χ(X) = χ(X^G)` for `ℤ_p` acting trivially on `Ȟ*(X; ℤ)` (p. 169) | `exercise_III_13` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIII/ExercisesMore.lean) |
| The homology `H(K, L)` does not depend on the vertex order | `homology_vertexOrder_independent` | [`Section2.lean`](CompactTransformationGroups/ChapterIII/Section2.lean) |
| Exercise 2 of Chapter II, an orthogonal action has finitely many orbit types (p. 112; used for Proposition IV.1.2) | `exercise_II_2` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Exercise 1 of Chapter IV for effective actions: the principal isotropy group of a compact abelian Lie group is trivial (p. 222) | `exercise_IV_1` | [`PrincipalOrbits.lean`](CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean) |
| Exercise 2 of Chapter IV for effective actions: `dim G ≤ (n − r)(n − r + 1)/2`, `r = rank G − rank H` (p. 222) | `exercise_IV_2`, `exercise_IV_2_euclideanSpace` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIV/ExercisesMore.lean) |
| Exercise 3 of Chapter IV, finite groups acting on the circle (p. 222) | `exercise_IV_3` | [`Exercises.lean`](CompactTransformationGroups/ChapterIV/Exercises.lean) |
| Exercise 6 of Chapter IV, a compact set touching every component of `B ∪ E` (p. 222) | `exercise_IV_6` | [`Exercises.lean`](CompactTransformationGroups/ChapterIV/Exercises.lean) |
| Exercise 8 of Chapter IV, `SO(3)` on `S⁴` with principal orbits of dimension 3 (p. 222) | `exercise_IV_8` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIV/ExercisesMore.lean) |
| Exercise 10 of Chapter IV, `n − dim E` is even (p. 223) | `exercise_IV_10`, `exercise_IV_10_singular` | [`OrientableOrbits.lean`](CompactTransformationGroups/ChapterIV/OrientableOrbits.lean) |
| Exercise 12 of Chapter IV, principal orbits `S²ᵏ`, `k ≥ 1` (p. 223) | `exercise_IV_12`, `exercise_IV_12_singular` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIV/ExercisesMore.lean) |
| Exercise 13 of Chapter IV, `Q^T` is connected for every orbit `Q` (p. 223) | `exercise_IV_13`, `exercise_IV_13_euclideanSpace` | [`ExercisesMore.lean`](CompactTransformationGroups/ChapterIV/ExercisesMore.lean) |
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
| Čech and singular cohomology agree on second countable manifolds (used for the singular forms in Chapter IV) | `TopComb.Cech.isIso_cechToSingular_of_chartedSpace` | [`ManifoldSingularIso.lean`](../../lib/TopComb/Cech/ManifoldSingularIso.lean) |
| A reflection of `ℝⁿ` acts by `−1` on `Ȟⁿ(ℝⁿ⁺, ∞; M)` | `TopComb.Cech.cohomologyMap_coordReflection_eq_neg` | [`OrientationReflection.lean`](../../lib/TopComb/Cech/OrientationReflection.lean) |
| A compact manifold that is an integral Čech cohomology `n`-sphere, `n ≥ 2`, minus a point is acyclic (used for Theorem V.2.1) | `TopComb.Cech.isAcyclic_compl_singleton` | [`PuncturedManifold.lean`](../../lib/TopComb/Cech/PuncturedManifold.lean) |
| A principal bundle with equivariant charts over a paracompact Hausdorff base is numerable (used for Theorem V.3.3) | `TopComb.Dold.isNumerablePrincipal_of_paracompact` | [`NumerableCharts.lean`](../../lib/TopComb/TransformationGroups/NumerableCharts.lean) |
| `Homeo_I^G(M_π)/S(π)` is contractible and `Homeo_I^G(M_π) → Homeo_I^G(M_π)/S(π)` has a section (p. 242; used for Theorem V.4.2) | `TopComb.contractibleSpace_straighteningSubgroup_quotient`, `TopComb.exists_section_straighteningSubgroup_quotient` | [`StraighteningQuotient.lean`](../../lib/TopComb/TransformationGroups/StraighteningQuotient.lean) |
| The principal `T`-bundle of a bundle with structure group `T` (p. 243; used for Theorem V.4.2) | `TopComb.hasEquivariantCharts_frameBundle`, `TopComb.frameEquiv` | [`FrameBundle.lean`](../../lib/TopComb/TransformationGroups/FrameBundle.lean) |
| Exercise 1 of Chapter V, there are precisely four `O(n)`-spaces over `D³ × S¹`, distinguished by the triviality of `ρ` and `σ` (p. 293) | `exercise_V_1` | [`ExerciseOne.lean`](CompactTransformationGroups/ChapterV/ExerciseOne.lean) |
| Exercise 1 of Chapter V, the `O(n)`-spaces over `D³ × S¹` with trivial `ρ` (p. 293) | `exercise_V_1_regularBundleTrivial` | [`ExerciseOne.lean`](CompactTransformationGroups/ChapterV/ExerciseOne.lean) |
| Exercise 1 of Chapter V, `π₀Γ(η\|B₁)` is infinite for trivial `ρ` (p. 293) | `exercise_V_1_infinite` | [`ExerciseOne.lean`](CompactTransformationGroups/ChapterV/ExerciseOne.lean) |
| Exercise 1 of Chapter V, `π₀Γ(η\|B₁)` has two elements for nontrivial `ρ` (p. 293) | `exercise_V_1_twisted_card` | [`ExerciseOne.lean`](CompactTransformationGroups/ChapterV/ExerciseOne.lean) |
| Exercise 2 of Chapter V for `SO(3)`: `Σ_k^5` with odd `k` is the linear sphere `S⁵` (p. 294) | `exercise_V_2` | [`SpecialOrthogonal.lean`](CompactTransformationGroups/ChapterV/SpecialOrthogonal.lean) |
| Exercise 3 of Chapter V, no locally smooth `O(n)`-space over `D^m` for a nonorientable `A^{m−3}` (p. 294) | `exercise_V_3`, `exercise_V_3_manifold`, `exercise_V_3_orientable` | [`ExercisesKnotSpaces.lean`](CompactTransformationGroups/ChapterV/ExercisesKnotSpaces.lean) |
| Exercise 4 of Chapter V, `W_0^{2n−1} ≈ O(n) ×_{O(n−1)} Sⁿ` (p. 294) | `exercise_V_4_brieskorn` | [`LensSpaces.lean`](CompactTransformationGroups/ChapterV/LensSpaces.lean) |
| Exercise 4 of Chapter V, `W_0^{2n−1} ≈ S^{n−1} × Sⁿ ≈ Σ_0^{2n−1}` (p. 294) | `exercise_V_4_sigma` | [`ExercisesSigma.lean`](CompactTransformationGroups/ChapterV/ExercisesSigma.lean) |
| Exercise 5 of Chapter V: the remarks after Theorem V.10.4 (pp. 286, 294) | `exercise_V_5_characterization`, `exercise_V_5_quadric`, `exercise_V_5_examples`, `exercise_V_5_zero` | [`ExercisesHalfBall.lean`](CompactTransformationGroups/ChapterV/ExercisesHalfBall.lean) |
| Exercise 5 of Chapter V: the plumbing `P^{2n}(A_{k−1})` over `D³₊` (pp. 286, 294) | `exercise_V_5_plumbing` | [`PlumbingOrbits.lean`](CompactTransformationGroups/ChapterV/PlumbingOrbits.lean) |
| Exercise 6 of Chapter V, `U(n)`-spaces over a contractible `X^m` with fixed point set a homology sphere `Σ^{m−4}`, and `Sp(n)`-spaces with `Σ^{m−6}` (p. 294; see "Differences from the book") | `exercise_V_6_unitary`, `exercise_V_6_symplectic` | [`ExerciseUnitary.lean`](CompactTransformationGroups/ChapterV/ExerciseUnitary.lean) |
| Exercise 7 of Chapter V, `O(n + 1) ×_{O(n)} Σ_k^{2n−1}` and `Sⁿ × S^{2n−1}` (p. 295) | `exercise_V_7` | [`SpecialOrthogonal.lean`](CompactTransformationGroups/ChapterV/SpecialOrthogonal.lean) |
| Exercise 8 of Chapter V, the `O(n + 1)`-spaces over `D^{k+1}` with orbit types `O(n + 1)/O(n − 1)` over `S^k` and `O(n + 1)/O(n − 2)` inside, classified by `π_k(S²)`, `k ≥ 3`, and by `ℤ₊`, `k = 2` (p. 295) | `exercise_V_8` | [`OverDisks.lean`](CompactTransformationGroups/ChapterV/OverDisks.lean) |
| Exercise 9 of Chapter V, self-equivalences over `D³` of `U(n)`-spaces with trivial invariant `[τ]*`, classified by `π₃(U(2)) ≅ ℤ` (p. 295) | `exercise_V_9_trivial_invariant`, `exercise_V_9_trivial_invariant_exists` | [`OverDisks.lean`](CompactTransformationGroups/ChapterV/OverDisks.lean) |
| Exercise 9 of Chapter V, the diagonal action of `U(n)` on `S^{4n−1}` (p. 295; see "Differences from the book") | `exercise_V_9_diagonal` | [`OverDisks.lean`](CompactTransformationGroups/ChapterV/OverDisks.lean) |
| Exercise 1 of Chapter VI, the structures on `ℝ/ℤ₂` for which the action is natural (p. 366) | `exercise_VI_1` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| Exercise 2 of Chapter VI, the structures on `ℝ/ℤ₂` whose diffeomorphisms lift (p. 366) | `exercise_VI_2` | [`FunctionalStructures.lean`](CompactTransformationGroups/ChapterVI/FunctionalStructures.lean) |
| Exercise 8 of Chapter VI, smooth actions of `ℤ_p` on `S²ⁿ × S^N` with `Θ_x − Θ_y = pʰ((1 − t)^{r+1} + (1 − t⁻¹)^{r+1})`, `r = n − h(p − 1)`, and `a − b = 2pʰ` (p. 367) | `exercise_VI_8` | [`ExercisesCyclic.lean`](CompactTransformationGroups/ChapterVI/ExercisesCyclic.lean) |
| Exercise 8 of Chapter VI, `Θ_x − Θ_y = pʰ(2 − η)` for `n − h(p − 1) ≤ 1` (p. 367) | `exercise_VI_8_two_sub` | [`ExercisesCyclic.lean`](CompactTransformationGroups/ChapterVI/ExercisesCyclic.lean) |
| Exercise 8 of Chapter VI, Corollary VI.11.5 is best possible (p. 367) | `exercise_VI_8_best_possible` | [`ExercisesCyclic.lean`](CompactTransformationGroups/ChapterVI/ExercisesCyclic.lean) |
| An example for Exercise 8 of Chapter VI: `p = 5`, `n = 3` (p. 367) | `exercise_VI_8_example` | [`ExercisesCyclic.lean`](CompactTransformationGroups/ChapterVI/ExercisesCyclic.lean) |
| Exercise 9 of Chapter VI, the representations of `ℤ₃` at the fixed points on `S⁸ × S⁸` are equivalent (p. 367) | `exercise_VI_9` | [`ExercisesStable.lean`](CompactTransformationGroups/ChapterVI/ExercisesStable.lean) |
| Exercise 10 of Chapter VI, involutions on `V_{n,2}` with an isolated fixed point, `n ≥ 10` (p. 367) | `exercise_VI_10`, `exercise_VI_10_diffeomorph` | [`ExercisesStiefel.lean`](CompactTransformationGroups/ChapterVI/ExercisesStiefel.lean) |
| Exercise 11 of Chapter VI, `ℤ₃` on `SU(n)`, `n ≠ 3, 5` (p. 367) | `exercise_VI_11`, `exercise_VI_11_charts`, `exercise_VI_11_general` | [`ExercisesRepresentations.lean`](CompactTransformationGroups/ChapterVI/ExercisesRepresentations.lean) |
| Exercise 12 of Chapter VI, `ℤ₅` on connected sums of copies of `S⁴ × S⁴` (p. 367) | `exercise_VI_12`, `exercise_VI_12_of_isNConnected` | [`ExercisesRepresentations.lean`](CompactTransformationGroups/ChapterVI/ExercisesRepresentations.lean) |
| Exercise 13 of Chapter VI, first statement: semifree `S¹`-actions on products of spheres (p. 367) | `exercise_VI_13_part1` | [`ExercisesStable.lean`](CompactTransformationGroups/ChapterVI/ExercisesStable.lean) |
| Exercise 13 of Chapter VI, second statement: a semifree `S¹`-action on `S² × S⁵` with fixed set `S¹ + S⁵` (p. 367) | `exercise_VI_13_part2` | [`ExercisesRepresentations.lean`](CompactTransformationGroups/ChapterVI/ExercisesRepresentations.lean) |
| Exercise 14 of Chapter VI, `θ` and `θ'` give orthogonally equivalent structures if and only if `θ'(x)(g) = φ(gx) θ(x)(g) φ(x)⁻¹` (p. 368) | `exercise_VI_14` | [`BundleStructures.lean`](CompactTransformationGroups/ChapterVI/BundleStructures.lean) |
| Exercise 15 of Chapter VI, the right translations of `G ×_K Dⁿ` (p. 368) | `exercise_VI_15` | [`Approximation.lean`](CompactTransformationGroups/ChapterVI/Approximation.lean) |
| Exercise 1 of Chapter VII, for `X ∼₅ P²(8)` with `P¹ ≠ 0` on `Ȟ⁸`, the fixed set of `ℤ₅` has at most two components (p. 428) | `exercise_VII_1` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 1 of Chapter VII, `ℤ₅` on `Cay P²`: at most two components (p. 428) | `exercise_VII_1_cayley_plane` | [`Examples.lean`](CompactTransformationGroups/ChapterVII/Examples.lean) |
| Exercise 2 of Chapter VII, `ℤ₃` on `X ∼₃ ℚP²` with `F ∼₃ ℂP²` and `P¹ = 0`: the restriction in degree 4 is zero (p. 428) | `exercise_VII_2` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 3 of Chapter VII, a semifree `S¹`-action on a space with the cohomology ring of `S⁴ ∨ S⁶` and `F ≈ ℂP²` (p. 429) | `exercise_VII_3` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 4 of Chapter VII, `ℤ_p` on `X ∼_p ℚPʰ` with `(p + 1)/2` components: one of them is `∼_p ℚPᵏ` (p. 429) | `exercise_VII_4` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 5 of Chapter VII, involutions on `X ∼₂ Sⁿ × Sᵐ` with `F ∼₂ P³(q)`: the bounds on `n` and `m` (p. 429) | `exercise_VII_5` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 6 of Chapter VII, involutions on products of `2k` spheres `Sⁿ` whose invariants in `Hⁿ` have rank `k` (p. 429) | `exercise_VII_6` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 7 of Chapter VII, the map `φ^G` of the fixed point sets in Theorems VII.11.2–VII.11.4 for few signs (p. 429) | `exercise_VII_7` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 7 of Chapter VII for `[φ]` an odd multiple of a generator of `π_rˢ`, `r = 1, 3, 7` (p. 429) | `exercise_VII_7_stem` | [`InvolutionsStems.lean`](CompactTransformationGroups/ChapterVII/InvolutionsStems.lean) |
| Exercise 8 of Chapter VII, `ℤ_p`-actions on `X ∼_p L²ⁿ⁺¹`: `F` is empty or has at most `p` components `∼_p L^{2k_i+1}` (p. 429) | `exercise_VII_8` | [`ExercisesLensSpaces.lean`](CompactTransformationGroups/ChapterVII/ExercisesLensSpaces.lean) |
| Example for Exercise 8 of Chapter VII: the lens spaces and the orbit spaces `S²ⁿ⁺¹/G` of free actions are `∼_p L²ⁿ⁺¹` | `example_VII_8_lens`, `example_VII_8_orbits` | [`ExamplesLensSpaces.lean`](CompactTransformationGroups/ChapterVII/ExamplesLensSpaces.lean) |
| Exercise 9 of Chapter VII, `ℤ_p`-actions on `X ∼_p L²ⁿ` (p. 429) | `exercise_VII_9` | [`ExercisesLensSpaces.lean`](CompactTransformationGroups/ChapterVII/ExercisesLensSpaces.lean) |
| Exercise 10 of Chapter VII, `ℤ₃` on `X ∼₃ Cay P²` with disconnected fixed set (p. 429) | `exercise_VII_10` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 11 of Chapter VII, involutions and the squares `Sqʳ`, `Sqᵏ` for the cohomology of `Sⁿ ∨ Sⁿ⁺ᵏ` and `S^q ∨ S^{q+r}` (p. 429) | `exercise_VII_11` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 12 of Chapter VII, an involution on `X ∼_ℤ S³ ∨ S⁵` with `F ≈ ℂP²`, and the homotopy type of `X` (p. 430) | `exercise_VII_12`, `exercise_VII_12_homotopy_type` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 13 of Chapter VII, involutions on `S³ × S⁵` with `F ≈ ℝP³` act nontrivially on `H³(S³ × S⁵; ℤ)` (p. 430) | `exercise_VII_13` | [`ExercisesLensSpaces.lean`](CompactTransformationGroups/ChapterVII/ExercisesLensSpaces.lean) |
| Exercise 14 of Chapter VII, the circle on `SU(3)` by conjugation (p. 430) | `exercise_VII_14`, `exercise_VII_14_fixedPoints` | [`ExamplesCircle.lean`](CompactTransformationGroups/ChapterVII/ExamplesCircle.lean) |
| Exercise 15 of Chapter VII, semifree `S¹`-actions on `ℝPⁿ` with a fixed point are trivial; a free action on `ℝP²ᵐ⁺¹` (p. 430) | `exercise_VII_15`, `exercise_VII_15_free` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 16 of Chapter VII, the form `x · T^*y` of a free involution `T` on a closed `4n`-manifold is symmetric and even (p. 430) | `exercise_VII_16`, `exercise_VII_16_reversing` | [`Exercises.lean`](CompactTransformationGroups/ChapterVII/Exercises.lean) |
| Exercise 17 of Chapter VII, in part, a circle action on `S⁵ × S³` (p. 430) | `exercise_VII_17`, `exercise_VII_17_action`, `exercise_VII_17_extension`, `exercise_VII_17_not_product`, `exercise_VII_17_product_threeSphere` | [`ExamplesCircle.lean`](CompactTransformationGroups/ChapterVII/ExamplesCircle.lean) |

In the topological forms of Section III.4 and III.5 the vertex type `V` is in `Type`, the universe
of Mathlib's singular homology; the simplicial statements allow any universe.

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
CompactTransformationGroups/Chapter0Section6Structure.lean   0.6.9: compact connected Lie groups
CompactTransformationGroups/Chapter0Section6Weyl.lean        0.6.10: Weyl's theorem
CompactTransformationGroups/ChapterI.lean                    Chapter I, Sections 1–4, Exercises
CompactTransformationGroups/ChapterIExercises.lean           Chapter I: Exercises 1, 2, 4, 9, 12, 13
CompactTransformationGroups/ChapterIExercisesMore.lean       Chapter I: Exercises 3, 6, 7
CompactTransformationGroups/ChapterISigmaSpaces.lean         Section I.7: the spaces Σ_k
CompactTransformationGroups/ChapterISigmaHomology.lean       Section I.7: homology of Σ_k, actions
CompactTransformationGroups/ChapterIAcyclic.lean             I.8.2: an acyclic space
CompactTransformationGroups/ChapterIEuclideanActions.lean    I.8.1, I.8.3, I.8.4: disks and `ℝⁿ`
CompactTransformationGroups/ChapterISection9.lean            Section I.9: covering actions
CompactTransformationGroups/ChapterII.lean                   Chapter II, Sections 2–4
CompactTransformationGroups/ChapterIIBundles.lean            Chapter II: fiber bundles
CompactTransformationGroups/ChapterIIExercises.lean          Chapter II: Exercise 3
CompactTransformationGroups/ChapterIIExercisesMore.lean      Chapter II: Exercises 1, 4–9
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
CompactTransformationGroups/ChapterIII/ProductOrbits.lean    III.7.15, Exercises III.7, III.8
CompactTransformationGroups/ChapterIII/CechFreeActions.lean  III.8.1, III.8.2: free actions
CompactTransformationGroups/ChapterIII/Newman.lean           III.9.1–III.9.7: Newman's theorem
CompactTransformationGroups/ChapterIII/ToralActions.lean     III.10.1–III.10.3: toral actions
CompactTransformationGroups/ChapterIII/SmithGysin.lean       III.10.4, (10.5), (10.6): Smith–Gysin
CompactTransformationGroups/ChapterIII/CupPowers.lean        III.10.8: powers of classes
CompactTransformationGroups/ChapterIII/SmithGysinParacompact.lean III.10.4, (10.5), (10.6) for
                                                             paracompact spaces
CompactTransformationGroups/ChapterIII/SmithGysinApplications.lean III.10.7, III.10.9–III.10.14
CompactTransformationGroups/ChapterIII/BorelFormula.lean     III.10.12: Borel's formula
CompactTransformationGroups/ChapterIII/ElementaryBorelFormula.lean p. 165: the formula for (ℤ_p)ᵏ
CompactTransformationGroups/ChapterIII/SmithRemarks.lean     Remarks on (5.3), III.7, (10.6), III.10.12
CompactTransformationGroups/ChapterIII/Section8.lean         Section III.8: free actions on spheres
CompactTransformationGroups/ChapterIII/FreeInvolutions.lean  III.8.3, III.8.4: free involutions
CompactTransformationGroups/ChapterIII/RankOne.lean          III.8.5: Lie groups acting on spheres
CompactTransformationGroups/ChapterIII/InfiniteSphereJoin.lean p. 148: the spaces S^∞ * K
CompactTransformationGroups/ChapterIII/Exercises.lean        Chapter III: Exercises 3–5
CompactTransformationGroups/ChapterIII/ExercisesMore.lean    Chapter III: Exercises 1, 6, 9, 13
CompactTransformationGroups/ChapterIII/ExercisesCohomology.lean Exercise III.11
CompactTransformationGroups/ChapterIII/ExercisesQuaternion.lean Chapter III: Exercises 3, 10, 12
CompactTransformationGroups/ChapterIII/TopologicalForms.lean the forms in singular homology
CompactTransformationGroups/ChapterIII/TopologicalFormsPairs.lean the forms for pairs
CompactTransformationGroups/ChapterIV/LocallySmooth.lean     Section IV.1, IV.5.1, IV.9.1
CompactTransformationGroups/ChapterIV/ToralOrbitTypes.lean   IV.1.3–IV.1.5: toral actions
CompactTransformationGroups/ChapterIV/FixedPointSets.lean    IV.2.1–IV.2.5: maps of prime period
CompactTransformationGroups/ChapterIV/PrincipalOrbits.lean   IV.3.1, IV.3.2, Exercises II.2, IV.1
CompactTransformationGroups/ChapterIV/Strata.lean            IV.3.3–IV.3.8: dimensions of strata
CompactTransformationGroups/ChapterIV/OrientationOrbits.lean IV.3.9, IV.3.11: orientability
CompactTransformationGroups/ChapterIV/OrientationRemark.lean the remark after IV.3.9 over ℤ
CompactTransformationGroups/ChapterIV/TopDegree.lean         IV.2.6, IV.3.12: top-degree cohomology
CompactTransformationGroups/ChapterIV/ManifoldPart.lean      IV.4.1–IV.4.3: the orbit space M*
CompactTransformationGroups/ChapterIV/OrientableOrbits.lean  IV.4.4, IV.4.5, Exercise IV.10
CompactTransformationGroups/ChapterIV/FinitePrincipalIsotropy.lean IV.5.2–IV.5.4: reduction
CompactTransformationGroups/ChapterIV/NonprincipalOrbits.lean IV.7.1, IV.7.2: nonprincipal orbits
CompactTransformationGroups/ChapterIV/SingularForms.lean     IV.1.5, IV.2.6, IV.7.2 in singular cohomology
CompactTransformationGroups/ChapterIV/OneOrbitTypeSpheres.lean IV.6.1–IV.6.3, IV.7.3: one orbit type
CompactTransformationGroups/ChapterIV/CodimensionOne.lean    IV.8.1: codimension one
CompactTransformationGroups/ChapterIV/CodimensionOneCompact.lean IV.8.2: mapping cylinders
CompactTransformationGroups/ChapterIV/CodimensionTwo.lean    IV.8.3: codimension two
CompactTransformationGroups/ChapterIV/CodimensionTwoCorners.lean IV.8.4: corners of ∂M*
CompactTransformationGroups/ChapterIV/SurfaceOrbitSpaces.lean IV.4.6, IV.4.7, IV.8.5–IV.8.7
CompactTransformationGroups/ChapterIV/ActionsOnTori.lean     IV.9.2–IV.9.5: actions on tori
CompactTransformationGroups/ChapterIV/OrbitTypeFiniteness.lean IV.10.1–IV.10.5: orbit types
CompactTransformationGroups/ChapterIV/Exercises.lean         Exercises IV.3 and IV.6
CompactTransformationGroups/ChapterIV/ExercisesMore.lean     Exercises IV.2, IV.8, IV.12, IV.13
CompactTransformationGroups/ChapterV/Collaring.lean          V.1.1–V.1.5: collaring
CompactTransformationGroups/ChapterV/ComplementaryDimension.lean V.2.1: complementary dimension
CompactTransformationGroups/ChapterV/CWType.lean             V.1.6, V.2.1(c), (d), correspondence
CompactTransformationGroups/ChapterV/Reductions.lean         V.3.1, V.3.2, V.4.3: reductions
CompactTransformationGroups/ChapterV/ReductionHomotopy.lean  V.3.3: homotopies of reductions
CompactTransformationGroups/ChapterV/Straightening.lean      V.4.1: the Straightening Lemma
CompactTransformationGroups/ChapterV/TubeTheorem.lean        V.4.2, Section V.5: the Tube Theorem
CompactTransformationGroups/ChapterV/FirstClassification.lean V.5.1: the First Classification Theorem
CompactTransformationGroups/ChapterV/SecondClassification.lean V.6.1–V.6.3: the second one
CompactTransformationGroups/ChapterV/TwoOrbitExamples.lean   V.5.2, V.6.3: U(n), Sp(n) and O(n) over disks
CompactTransformationGroups/ChapterV/Remarks.lean            V.2.1 for n − d − 1 = 0, V.7.4, V.11.5
CompactTransformationGroups/ChapterV/SelfEquivalences.lean   V.7.1–V.7.3: self-equivalences
CompactTransformationGroups/ChapterV/HalfTurns.lean          V.7.4: half turns
CompactTransformationGroups/ChapterV/LensClassification.lean V.6.3, V.6.4, V.9.2: O(n)-spaces over D²
CompactTransformationGroups/ChapterV/SigmaSelfEquivalences.lean V.7.5: self-equivalences of Σ_k
CompactTransformationGroups/ChapterV/LensSpaces.lean         V.9.3, Exercise V.4: lens spaces
CompactTransformationGroups/ChapterV/ExercisesSigma.lean     Exercise V.4: W_0 and Σ_0
CompactTransformationGroups/ChapterV/Brieskorn.lean          V.9.1, V.9.4, V.9.5: Brieskorn varieties
CompactTransformationGroups/ChapterV/OrthogonalSpaces.lean   V.10.1, V.11.3: O(n)-spaces
CompactTransformationGroups/ChapterV/KnotSpaces.lean         V.10.2–V.10.4, V.11.1: three orbit types
CompactTransformationGroups/ChapterV/KnotManifolds.lean      V.11.2, V.11.5: cohomology of knot manifolds
CompactTransformationGroups/ChapterV/HomotopySpheres.lean    V.9.3, V.11.4 without wild points, p. 52
CompactTransformationGroups/ChapterV/WildPoints.lean         V.11.4 with at most one wild point
CompactTransformationGroups/ChapterV/LinearActions.lean      V.2.2, V.2.3, balls of p. 232
CompactTransformationGroups/ChapterV/PlumbingOne.lean        V.8.1 for k = 1, Example V.5.2
CompactTransformationGroups/ChapterV/Plumbing.lean           V.8.1: plumbing; Example V.5.2
CompactTransformationGroups/ChapterV/PlumbingTrees.lean      Section V.8: plumbing along trees
CompactTransformationGroups/ChapterV/SpecialOrthogonal.lean  Exercises V.2, V.7, V.9.3 for n = 3
CompactTransformationGroups/ChapterV/ExerciseOne.lean        Exercise V.1
CompactTransformationGroups/ChapterV/ExercisesKnotSpaces.lean Exercise V.3
CompactTransformationGroups/ChapterV/ExercisesHalfBall.lean  Exercise V.5
CompactTransformationGroups/ChapterV/PlumbingOrbits.lean     Exercise V.5: the plumbing over D³₊
CompactTransformationGroups/ChapterV/ExerciseUnitary.lean    Exercise V.6: U(n) and Sp(n)
CompactTransformationGroups/ChapterV/OverDisks.lean          Exercises V.8, V.9: over D^{k+1}
CompactTransformationGroups/ChapterVI/Isotopies.lean         Sections VI.1–VI.3, VI.11.7
CompactTransformationGroups/ChapterVI/Tubes.lean             Sections VI.1, VI.2: orbits, tubes
CompactTransformationGroups/ChapterVI/Approximation.lean     Section VI.4, Exercise VI.15
CompactTransformationGroups/ChapterVI/FunctionalStructures.lean Section VI.5
CompactTransformationGroups/ChapterVI/SpecialManifolds.lean         VI.6.2–VI.6.4
CompactTransformationGroups/ChapterVI/SpecialManifoldCollars.lean   VI.6.1
CompactTransformationGroups/ChapterVI/KnotManifolds.lean            VI.7.1, VI.7.2
CompactTransformationGroups/ChapterVI/KnotOrientations.lean   orientations in Section VI.7
CompactTransformationGroups/ChapterVI/BundleStructures.lean  VI.11.1, Exercise VI.14
CompactTransformationGroups/ChapterVI/KTheory.lean           VI.10.1 and kernels in K-theory
CompactTransformationGroups/ChapterVI/Representations.lean  VI.10.2–VI.10.4, VI.11.4, VI.11.5, VI.11.8
CompactTransformationGroups/ChapterVI/RepresentationsLie.lean VI.10.2 for compact Lie groups
CompactTransformationGroups/ChapterVI/RealBundles.lean      VI.11.6: smooth involutions
CompactTransformationGroups/ChapterVI/RepresentationsStable.lean VI.11.2, VI.11.3, second halves of VI.11.4, 11.5, 11.8
CompactTransformationGroups/ChapterVI/ExercisesStable.lean Exercises VI.9 and VI.13 (first statement)
CompactTransformationGroups/ChapterVI/ExercisesCyclic.lean Exercise VI.8
CompactTransformationGroups/ChapterVI/ExercisesStiefel.lean Exercise VI.10
CompactTransformationGroups/ChapterVI/ExercisesRepresentations.lean Exercises VI.11–VI.13
CompactTransformationGroups/ChapterVI/Involutions.lean       VI.8.1
CompactTransformationGroups/ChapterVI/InvolutionGroups.lean   VI.8.2
CompactTransformationGroups/ChapterVI/HalfDisk.lean         p. 336: manifolds over the half disk
CompactTransformationGroups/ChapterVI/HomotopySphereInvolutions.lean the groups of p. 340
CompactTransformationGroups/ChapterVI/SelfIntersections.lean VI.8.5
CompactTransformationGroups/ChapterVI/InvolutionsAllCodimensions.lean VI.8.6
CompactTransformationGroups/ChapterVI/InvolutionsHighCodimension.lean VI.8.6 for k < n
CompactTransformationGroups/ChapterVI/InvolutionsInfiniteOrder.lean VI.8.4, VI.8.3 and VI.8.6 in part
CompactTransformationGroups/ChapterVI/InvolutionsDivisibility.lean VI.8.3
CompactTransformationGroups/ChapterVI/SemifreeDisks.lean      VI.9.1
CompactTransformationGroups/ChapterVI/SemifreeSpheres.lean    VI.9.2, VI.9.3
CompactTransformationGroups/ChapterVI/IndexOfFillings.lean    VI.9.4
CompactTransformationGroups/ChapterVI/SemifreeCorollaries.lean VI.9.5, VI.9.6
CompactTransformationGroups/ChapterVII/BorelConstruction.lean Section VII.1: the definition of Ȟ(X_G)
CompactTransformationGroups/ChapterVII/BrieskornExample.lean Section VII.4: the example of p. 392
CompactTransformationGroups/ChapterVII/CechBorel.lean        Section VII.1 for groups of prime order
CompactTransformationGroups/ChapterVII/UniversalBundles.lean p. 370: other universal bundles
CompactTransformationGroups/ChapterVII/CircleActions.lean    VII.1 and VII.6 for the circle group
CompactTransformationGroups/ChapterVII/CircleProjectiveSpaces.lean VII.5.3–VII.5.6
CompactTransformationGroups/ChapterVII/OddPrimes.lean        VII.2.2, VII.9.1: groups of odd prime order
CompactTransformationGroups/ChapterVII/HopfInvariant.lean    VII.9.1 for products of unit spheres
CompactTransformationGroups/ChapterVII/SmoothOddActions.lean VII.9.2, VII.9.3: smooth `ℤ₃`-actions
CompactTransformationGroups/ChapterVII/ProductsOfSpheres.lean VII.10.1, VII.10.2
CompactTransformationGroups/ChapterVII/ExamplesCircle.lean   Section VII.10, Exercises VII.14, VII.17
CompactTransformationGroups/ChapterVII/ProjectiveSpaces.lean VII.2.1, VII.3.1–VII.3.3, VII.5.1
CompactTransformationGroups/ChapterVII/QuaternionicSpaces.lean VII.3.4–VII.3.7, VII.5.2
CompactTransformationGroups/ChapterVII/DualitySpaces.lean    VII.1.4, VII.6.1–VII.6.3, VII.8.1
CompactTransformationGroups/ChapterVII/ProductInvolutions.lean VII.8.1 with `q = 1, 2, 4, 8`
CompactTransformationGroups/ChapterVII/Involutions.lean      Section VII.7: a theorem on involutions
CompactTransformationGroups/ChapterVII/InvolutionsSquares.lean VII.8.2, VII.11.1–VII.11.4
CompactTransformationGroups/ChapterVII/InvolutionsStems.lean  VII.11.2–VII.11.4, stable stems
CompactTransformationGroups/ChapterVII/Exercises.lean        Exercises VII.1–VII.7, 10–12, 15 and 16
CompactTransformationGroups/ChapterVII/ExercisesLensSpaces.lean Exercises VII.8, VII.9 and VII.13
CompactTransformationGroups/ChapterVII/ExamplesLensSpaces.lean  lens spaces, for Exercise VII.8
CompactTransformationGroups/ChapterVII/Examples.lean           Section VII.4, `Cay P²`, `X_n`
CompactTransformationGroups/ChapterVII/ExamplesLinear.lean     VII.4: linear actions; VII.8: examples
CompactTransformationGroups/ChapterVII/SmoothInvolutions.lean VII.8.3, VII.8.4: smooth involutions
CompactTransformationGroups/ChapterVII/SpecialUnitaryQuotient.lean VII.8: `SU(3)/SO(3)`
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
