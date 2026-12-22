# Transformation Groups

> T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, Walter de Gruyter,
> Berlin and New York, 1987; ISBN 3-11-009745-1.

Results of the book, stated in the book's form and named by its numbering with Roman chapter
numerals (`theorem_II_4_11` is Theorem (4.11) of Chapter II); general results are in the shared
library. The formalization covers parts of Chapters I–IV, as listed section by section below.

Every result is proved without `sorry` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Results

### Chapter I

Chapter I, Section 1: 17 of 24 numbered items, and Exercise 14 of (1.25); the definitions (1.1),
(1.2), (1.7)–(1.9) and (1.17) are Mathlib's notions (see the module documentation of
`Section1.lean`).
Chapter I, Section 2: 6 of 32 numbered items ((2.13) for the real spheres).
Chapter I, Section 3: 24 of 24 numbered items.
Chapter I, Section 4: 11 of 13 numbered items; the definitions (4.1) and (4.2) are the restricted
action and `TopComb.TwistedProduct`.
Chapter I, Section 5: 8 of 17 numbered items.
Chapter I, Section 6: 7 of 17 numbered items.
Chapter I, Section 7: 4 of 4 numbered items, and Exercises 1 and 3 (first part) of (7.5).
Chapter I, Section 8: 22 of 22 numbered items ((8.8) in part), including (8.13) and (8.15) for
compact Lie groups, and the classification on pp. 59–60 in part.
Chapter I, Section 10 covers 13 of 13 numbered items ((10.12) in part), with the topological
hypotheses and the scope of the Borel comparison described below.
Chapter I, Section 11: 43 of 43 numbered items ((11.2) the anti-isomorphism, (11.3), (11.10)
and (11.16) in part; (11.26)–(11.29) and (11.41)–(11.43) for the reduced groups `K̃₁` and
`W̃h` in place of `K₁` and `Wh`).

| Book | Lean | File |
| --- | --- | --- |
| (1.3) Example | `example_I_1_3` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.4) Example | `example_I_1_4` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.5) Example | `example_I_1_5` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.6) Proposition | `proposition_I_1_6` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.10) Definition of `X_{>H}` | `fixedSetGT` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.11) | `display_I_1_11` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.12) | `display_I_1_12` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.13) | `display_I_1_13` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.14)(i) Proposition | `proposition_I_1_14_i` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.14)(ii) Proposition, `R_a` | `proposition_I_1_14_ii` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.14)(iii) Proposition | `proposition_I_1_14_iii` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.14)(iv) Proposition | `proposition_I_1_14_iv` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.15) Proposition | `proposition_I_1_15` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.16) | `display_I_1_16` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.18)(i) | `display_I_1_18_i` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.18)(ii) | `display_I_1_18_ii` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.18)(iii) | `display_I_1_18_iii` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.18)(iv) | `display_I_1_18_iv` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.19) | `display_I_1_19` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.20) | `display_I_1_20` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.21)(i) Proposition | `proposition_I_1_21_i` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.21)(ii) Proposition | `proposition_I_1_21_ii` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.22) Proposition | `proposition_I_1_22` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.23) | `display_I_1_23` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.25) Exercise 14 | `exercise_I_1_25_14` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (2.6), invariant inner products | `display_I_2_6` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.6), `S(V)^H` is a sphere | `display_I_2_6_sphere` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.6) Theorem (Mostow–Palais), "if" | `theorem_I_2_6` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.6) Theorem (Mostow–Palais), "only if" | `theorem_I_2_6_only_if` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.13), spheres `Sⁿ ≅ O(n + 1)/O(n)` | `display_I_2_13` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.9), the universal covering | `display_I_2_9_i` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.9), coverings as `X̃/H` | `display_I_2_9_ii` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.9), coverings and `π₁`-sets | `display_I_2_9_iii` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.9), free actions with disjoint translates | `display_I_2_9_iv` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.12), invariant Riemannian metrics | `display_I_2_12` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.18) Proposition 1 | `proposition_I_2_18_1` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (3.1) Proposition | `proposition_I_3_1` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.2) Lemma | `lemma_I_3_2` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.3) Proposition | `proposition_I_3_3` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.4) Proposition | `proposition_I_3_4` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.5) Proposition | `proposition_I_3_5` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.6) Proposition | `proposition_I_3_6` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.7) Proposition | `proposition_I_3_7` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.8) Proposition | `proposition_I_3_8` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.9) Proposition | `proposition_I_3_9` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.10) Proposition | `proposition_I_3_10` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.11) Proposition | `proposition_I_3_11` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.12) Proposition | `proposition_I_3_12` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.13) | `display_I_3_13` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.14) | `display_I_3_14` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.15) | `display_I_3_15` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.16) | `display_I_3_16` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.17) | `display_I_3_17` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.18) Proposition | `proposition_I_3_18` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.19) Proposition | `proposition_I_3_19` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.20) Proposition | `proposition_I_3_20` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.21) Proposition | `proposition_I_3_21` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.22) Corollary | `corollary_I_3_22` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.23) Proposition | `proposition_I_3_23` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (3.24) Corollary | `corollary_I_3_24` | [`Section3.lean`](TomDieck/ChapterI/Section3.lean) |
| (4.3) Proposition | `proposition_I_4_3` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.4) Proposition, case (i) | `proposition_I_4_4` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.4) Proposition, case (ii) | `proposition_I_4_4_ii` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.5) Proposition | `proposition_I_4_5` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.6) | `display_I_4_6` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.7) | `display_I_4_7` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.8) Definition, smash products and `G₊ ∧_H X` | `definition_I_4_8` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.9) Proposition | `proposition_I_4_9` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.10) Definition, coinduction | `definition_I_4_10` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.11) Proposition | `proposition_I_4_11` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.12) Example | `example_I_4_12` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.13) Base change for multiplicative pushforward | `display_I_4_13` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (5.2) Proposition | `proposition_I_5_2`, `proposition_I_5_2_unique` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.3) Proposition | `proposition_I_5_3` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.5) Theorem | `theorem_I_5_5` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.7) Theorem | `theorem_I_5_7` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.9) Theorem | `theorem_I_5_9` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.10) Proposition | `proposition_I_5_10` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.11) Theorem | `theorem_I_5_11` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.14) Theorem | `theorem_I_5_14` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (6.1) Definition | `familyPart` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.2) Proposition | `proposition_I_6_2` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.3) | `display_I_6_3` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.4), (6.5) Definition, `𝔉`-numerable `G`-spaces | `TopComb.IsFamilyNumerable`, `definition_I_6_5` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.9) Lemma (Dold) | `lemma_I_6_9` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.12) Lemma | `lemma_I_6_12` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (7.1) Definition, admissible pairs | `TopComb.IsAdmissible` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.2) Proposition | `proposition_I_7_2` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.3) Proposition | `proposition_I_7_3` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.4) Proposition | `proposition_I_7_4` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.5) Exercise 1 | `exercise_I_7_5_1` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.5) Exercise 3, first part | `exercise_I_7_5_3` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (8.1), (8.2) Definition, principal bundles | `TopComb.HasEquivariantCharts` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.3) Proposition | `proposition_I_8_3` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.4) Proposition | `proposition_I_8_4` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.5) | `display_I_8_5` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.6) Proposition | `proposition_I_8_6` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.7) Twisted bundles and the semidirect product | `definition_I_8_7` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.8) Example, Real bundles | `example_I_8_8` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| p. 57, local objects as graph quotients | `localObject_graph` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.9) Lemma, graph bundles | `lemma_I_8_9` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.10) Proposition, local triviality | `proposition_I_8_10` | [`Section8.lean`](TomDieck/ChapterI/Section8.lean) |
| (8.11) Universal projection | `display_I_8_11` | [`Section8Join.lean`](TomDieck/ChapterI/Section8Join.lean) |
| (8.12) Theorem, numerability and universal property | `theorem_I_8_12_i`, `theorem_I_8_12_ii` | [`Section8Join.lean`](TomDieck/ChapterI/Section8Join.lean) |
| (8.13) Proposition, transport | `proposition_I_8_13`, `proposition_I_8_13_discrete`, `proposition_I_8_13_finite` | [`Section8Transport.lean`](TomDieck/ChapterI/Section8Transport.lean) |
| (8.14) Dold’s subdivision lemma | `lemma_I_8_14`, `lemma_I_8_14_invariant` | [`Section8Refinement.lean`](TomDieck/ChapterI/Section8Refinement.lean) |
| (8.15) Homotopy theorem | `theorem_I_8_15`, `theorem_I_8_15_discrete`, `theorem_I_8_15_finite` | [`Section8Transport.lean`](TomDieck/ChapterI/Section8Transport.lean) |
| pp. 59–60, classification | `classification_I_8` | [`Section8Transport.lean`](TomDieck/ChapterI/Section8Transport.lean) |
| (8.15.1) Comparison of classifying spaces and Borel constructions | `proposition_I_8_15_1` | [`Section8Universal.lean`](TomDieck/ChapterI/Section8Universal.lean) |
| (8.16) Homotopy equivalences of associated bundles | `proposition_I_8_16`, `proposition_I_8_16_partition`, `proposition_I_8_16_paracompact` | [`Section8Dold.lean`](TomDieck/ChapterI/Section8Dold.lean) |
| (8.17) Quotient bundle and comparison square | `proposition_I_8_17_quotient`, `proposition_I_8_17` | [`Section8Universal.lean`](TomDieck/ChapterI/Section8Universal.lean) |
| (8.18) Equivariant homotopy equivalences | `proposition_I_8_18_i`, `proposition_I_8_18_ii`, `proposition_I_8_18_iii` | [`Section8Universal.lean`](TomDieck/ChapterI/Section8Universal.lean) |
| (8.19) Comparison of natural transformations and equivalences | `proposition_I_8_19`, `proposition_I_8_19_restrict`, `proposition_I_8_19_evaluation`, `proposition_I_8_19_natural` | [`Section8Comparison.lean`](TomDieck/ChapterI/Section8Comparison.lean) |
| (8.19) Classes over BG, fibre criterion and homotopy invariance | `proposition_I_8_19_over`, `proposition_I_8_19_fiber`, `proposition_I_8_19_invariance` | [`Section8Comparison.lean`](TomDieck/ChapterI/Section8Comparison.lean) |
| (8.20) The Borel homomorphism for abelian structure group | `display_I_8_20_geometric`, `alpha_I_8_20`, `display_I_8_20` | [`Section8Abelian.lean`](TomDieck/ChapterI/Section8Abelian.lean) |
| (8.20) Description by classifying maps | `display_I_8_20_classifying`, `display_I_8_20_comparison` | [`Section8Abelian.lean`](TomDieck/ChapterI/Section8Abelian.lean) |
| (8.21) Lashof–May–Segal isomorphism | `theorem_I_8_21`, `isomorphism_I_8_21` | [`Section8Lashof.lean`](TomDieck/ChapterI/Section8Lashof.lean) |
| (8.21) Geometric formula and descent of bundles | `theorem_I_8_21_geometric`, `theorem_I_8_21_descent` | [`Section8Lashof.lean`](TomDieck/ChapterI/Section8Lashof.lean) |
| (8.21) Numerable bundles and classifying maps on arbitrary bases | `theorem_I_8_21_numerable`, `theorem_I_8_21_classifying` | [`Section8Lashof.lean`](TomDieck/ChapterI/Section8Lashof.lean) |
| (10.1) Definition, `Or(G)` | `definition_I_10_1` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.2) Definition, `Or(G, X)` | `definition_I_10_2` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.3) Definition, `π₀(G, X)` | `definition_I_10_3` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.4) Definition, `Tr(G, X)` | `definition_I_10_4` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.5) Definition, `Tr₀(G, X)` | `definition_I_10_5` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.6) Definition, `Q₀(G, X)` | `definition_I_10_6` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.7) Equivariant fundamental category, composition and isomorphisms | `definition_I_10_7` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.7) Fundamental groupoids over an orbit and the underlying space | `definition_I_10_7_groupoid`, `definition_I_10_7_underlying` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.7) Full projection to the component category | `definition_I_10_7_components` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.8) Automorphism extension, covering homomorphism and discrete kernel | `display_I_10_8`, `display_I_10_8_topology` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.9) Discrete equivariant fundamental category | `definition_I_10_9` | [`Section11Admissible.lean`](TomDieck/ChapterI/Section11Admissible.lean) |
| (10.10) Exact sequence of discrete fundamental automorphisms | `display_I_10_10` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.11) Borel fibration and its fibre | `display_I_10_11` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.12) Discrete fundamental automorphisms as Borel loops | `proposition_I_10_12` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.13) Contravariant universal covering functor and endpoint projection | `definition_I_10_13`, `definition_I_10_13_covering` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (11.1) Example | `example_I_11_1` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.2) Example, the anti-isomorphism | `example_I_11_2` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.3) Example, in part | `example_I_11_3` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.4) Example | `example_I_11_4` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.5) Definition | `definition_I_11_5` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.6) Definition, tensor product | `definition_I_11_6` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.7) | `display_I_11_7` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.8) Definition, restriction | `definition_I_11_8` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.9) Definition, induction | `definition_I_11_9` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.10) Example, group induction | `example_I_11_10` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.11) Proposition | `proposition_I_11_11` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.12) Definition, free modules | `definition_I_11_12` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.13) Definition, projective modules | `definition_I_11_13` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.14) | `display_I_11_14` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.15) | `display_I_11_15` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.16)(i) Proposition, first part | `proposition_I_11_16_i` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.16) Diagonal isomorphism and preservation properties | `proposition_I_11_16_i_diagonal`, `proposition_I_11_16_ii` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.17) Modules of finite type | `display_I_11_17` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.18) Splitting theorem | `theorem_I_11_18`, `theorem_I_11_18_finite` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.19) Cokernel sequence | `display_I_11_19` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.20) Split sequence at a maximal object | `display_I_11_20` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.21) Decomposition of the free summands | `display_I_11_21`, `display_I_11_21_generators` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.22) Projective modules and cokernels | `proposition_I_11_22` | [`Section11Splitting.lean`](TomDieck/ChapterI/Section11Splitting.lean) |
| (11.23)–(11.25) Projective, free and reduced K₀ | `definition_I_11_23`, `definition_I_11_24`, `definition_I_11_25` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.26)–(11.28) K₁ and the Whitehead and identity quotients (the reduced groups) | `definition_I_11_26`, `definition_I_11_27`, `definition_I_11_28` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.29) Splitting of all seven groups | `proposition_I_11_29` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.30) Extension and external tensor product | `display_I_11_30`, `display_I_11_30_generators` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.31) Exact sequence of modules | `display_I_11_31`, `display_I_11_31_exact` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.31) Natural isomorphism for splitting and its action on classes | `display_I_11_31_splitting`, `display_I_11_31_classes` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.32) Generators of the singular part | `display_I_11_32` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.33), (11.34) Extension and splitting under induction | `display_I_11_33`, `display_I_11_34` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.35), (11.36) Irreducible arrows and restricted representables | `definition_I_11_35`, `lemma_I_11_36` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.37) Restriction of extensions and projectives | `display_I_11_37`, `display_I_11_37_projective` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.38) Admissibility and bases of irreducible arrows | `definition_I_11_38` | [`Section11Restriction.lean`](TomDieck/ChapterI/Section11Restriction.lean) |
| (11.39)(i) Preservation of finite free modules over every commutative ring | `proposition_I_11_39_i` | [`Section11Restriction.lean`](TomDieck/ChapterI/Section11Restriction.lean) |
| (11.39)(i) Criteria over a fixed ring | `proposition_I_11_39_i_integral`, `proposition_I_11_39_i_finite`, `proposition_I_11_39_i_based` | [`Section11Restriction.lean`](TomDieck/ChapterI/Section11Restriction.lean) |
| (11.39)(ii) Restriction of a representable | `proposition_I_11_39_ii` | [`Section11Restriction.lean`](TomDieck/ChapterI/Section11Restriction.lean) |
| (11.38) Equivalence of module and orbit definitions over a fixed ring | `definition_I_11_38_fixed` | [`Section11Fixed.lean`](TomDieck/ChapterI/Section11Fixed.lean) |
| (11.39)(i) Fixed nonzero coefficient ring and arbitrary linear bases | `proposition_I_11_39_i_fixed`, `proposition_I_11_39_i_module` | [`Section11Fixed.lean`](TomDieck/ChapterI/Section11Fixed.lean) |
| (11.40)(i) Admissibility of change of groups in equal dimensions | `proposition_I_11_40_i` | [`Section11Admissible.lean`](TomDieck/ChapterI/Section11Admissible.lean) |
| (11.40)(ii) Index by restricted orbits and fixed-space paths | `proposition_I_11_40_ii` | [`Section11Admissible.lean`](TomDieck/ChapterI/Section11Admissible.lean) |
| (11.41), (11.43) Induction in splitting coordinates | `display_I_11_41`, `proposition_I_11_43_induction` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.42) Restriction on all seven K-groups | `display_I_11_42` | [`Section11Restriction.lean`](TomDieck/ChapterI/Section11Restriction.lean) |
| (11.43) Restriction matrix and its entries | `proposition_I_11_43_restriction`, `proposition_I_11_43_restriction_entry` | [`Section11Restriction.lean`](TomDieck/ChapterI/Section11Restriction.lean) |

Chapter I, Section 2, item (2.18) (the Burnside ring of a finite group): the definition, the
marks and Proposition 2 (Proposition 1 is in the table above).

| Book | Lean | File |
| --- | --- | --- |
| (2.18) Definition of `A(G)`, Grothendieck ring of finite `G`-sets | `definition_I_2_18` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |
| (2.18) `A(G)` is free on the `[G/H]` | `definition_I_2_18_basis` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |
| (2.18) the marks `φ_H` | `display_I_2_18` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |
| (2.18) Proposition 2, the mark homomorphism is injective | `proposition_I_2_18_2` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |

### Chapter II

Chapter II, Section 1: 16 of 16 numbered items ((1.1)–(1.16)) and Exercises 1.17.1–2,
1.17.3 in part and 1.17.5–7. The definitions of Section 1 are in the shared library (`lib/TopComb/GCW/`,
design in `GCW/Basic.lean`): `G`-cofibrations
`TopComb.IsGCofibration` (p. 96), attaching equivariant cells `TopComb.GCellAttachment` (p. 97),
relative `G`-complexes `TopComb.RelGCWComplex` with skeleta `skeleton n` (p. 98), subcomplexes
`TopComb.RelGCWComplex.IsSubcomplex` (p. 99), cellular actions `TopComb.IsCellularAction`
(p. 101).

| Result | Lean | File |
| --- | --- | --- |
| (1.1) Proposition | `proposition_II_1_1` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.2) Proposition | `proposition_II_1_2` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.3) Display: attaching equivariant cells | `display_II_1_3` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.3) Display, p. 97: `G`-maps `G/H × Dⁿ → X` and maps `Dⁿ → X^H` | `display_II_1_3_adjoint` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.4) Display | `display_II_1_4` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.5) Proposition | `proposition_II_1_5` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.6) Proposition (i) | `proposition_II_1_6_i` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.6) Proposition (ii) | `proposition_II_1_6_ii` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.6) Proposition (iii) | `proposition_II_1_6_iii` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.6) Proposition (iv) | `proposition_II_1_6_iv` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.7) Proposition | `proposition_II_1_7` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.8) Example | `example_II_1_8` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.9) Example | `example_II_1_9` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.10) Proposition | `proposition_II_1_10` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.11) Proposition | `proposition_II_1_11` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.12) Proposition | `proposition_II_1_12` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.13) Proposition | `proposition_II_1_13` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.14) Proposition | `proposition_II_1_14` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.15) Proposition | `proposition_II_1_15` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.16) Proposition | `proposition_II_1_16` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.17) Exercise 1 | `exercise_II_1_17_1` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.17) Exercise 2 | `exercise_II_1_17_2` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| (1.17) Exercise 3, cofibration and neighbourhood retraction | `exercise_II_1_17_3` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (1.17) Exercise 5 | `exercise_II_1_17_5` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.17) Exercise 6 | `exercise_II_1_17_6` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |
| (1.17) Exercise 7 | `exercise_II_1_17_7` | [`Section1.lean`](TomDieck/ChapterII/Section1.lean) |

Chapter II, Section 2: 5 of 10 numbered items ((2.1), (2.4)–(2.7)) and Exercise 2.11.1 (the case
of one cell). The definitions of Section 2 are in the shared library: `n`-connected pairs
`TopComb.IsNConnectedPair` (p. 104), `ν`-equivalences `TopComb.IsNuEquivalence` and the cellular
dimension `TopComb.RelGCWComplex.DimLE`, `DimLT` (p. 106), `G`-homotopy sets
`TopComb.GHomotopySet` with `f_* = GHomotopySet.mapRight f`.

| Result | Lean | File |
| --- | --- | --- |
| (2.1) Theorem | `theorem_II_2_1` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.4) Lemma | `lemma_II_2_4` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.5) Proposition | `proposition_II_2_5` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.6) Proposition | `proposition_II_2_6` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.7) Proposition | `proposition_II_2_7` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.11) Exercise 1 | `exercise_II_2_11_1` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |

Chapter II, Section 3: 20 of 20 numbered items ((3.11) in part), including (3.1)–(3.5) for
compact locally path-connected groups. The products in (3.6)–(3.7) allow arbitrary pairs and
triples.
The cellular suspension and the obstruction and classification results use discrete
groups, with the latter results for `n ≥ 2` and
`(n − 1)`-connected `Y`. The definitions are in the shared library
(`lib/TopComb/GCW/`): the classical
CW structure of a relative `G`-complex of a discrete group `TopComb.RelGCWComplex.toRelCWComplex`,
the cellular chains `TopComb.RelGCWComplex.cellularChains` (p. 111), the cochains
`cellularCochains` and the groups `𝔥ⁿ_G(X, A; M)` `cellularCohomology` (p. 112), the maps
`cellularCohomologyMap` of (3.5), and the obstruction cochain
`TopComb.RelGCWComplex.obstructionCochain` (p. 115) of a `G`-map on a skeleton
(`RelGCWComplex.SkeletonGMap`) with values in the representation `TopComb.homologyRep` on `Hₙ(Y)`.

| Result | Lean | File |
| --- | --- | --- |
| (3.1) Display | `display_II_3_1` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.2) Display | `display_II_3_2` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.3) Display | `display_II_3_3` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.3) Display, p. 113: the canonical basis | `display_II_3_3_basis` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.3) Display, p. 113: free chain groups | `display_II_3_3_free` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.3) Display, p. 113: cochains as functions on cells | `display_II_3_3_cochains` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.3) Display, p. 113: vanishing above the dimension | `display_II_3_3_vanishing` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.5) Display | `display_II_3_5` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.1)–(3.3) Skeletal chains, cochains and cohomology for the component group | `display_II_3_1_components`, `display_II_3_2_components`, `display_II_3_3_components` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| (3.4) Orbit complex and freeness off the base | `display_II_3_4_skeleta`, `display_II_3_4_free` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| (3.4) Chain isomorphism induced by projection | `display_II_3_4_chains`, `display_II_3_4_projection` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| (3.4) Pullback of cochains and comparison of cohomology groups | `display_II_3_4_cochains`, `display_II_3_4`, `display_II_3_4_inv` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| p. 113, translated disk generators and the cellular basis | `display_II_3_4_generator`, `display_II_3_4_basis` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| p. 113, free chain modules, cochains on cells and vanishing | `display_II_3_4_free_module`, `display_II_3_4_functions`, `display_II_3_4_vanishing` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| (3.5) Pullback for component group coefficients | `display_II_3_5_components` | [`Section3Quotient.lean`](TomDieck/ChapterII/Section3Quotient.lean) |
| (3.6) External product of pairs, projection and naturality | `display_II_3_6_projection`, `display_II_3_6_naturality` | [`Section3Products.lean`](TomDieck/ChapterII/Section3Products.lean) |
| (3.6) Boundary on chains and in the union of the two faces | `display_II_3_6_chains`, `display_II_3_6_boundary` | [`Section3Products.lean`](TomDieck/ChapterII/Section3Products.lean) |
| (3.6) Product boundary diagram modulo the intersection | `display_II_3_6_pairs` | [`Section3Products.lean`](TomDieck/ChapterII/Section3Products.lean) |
| (3.6) Absolute boundary when one class lifts from the ambient space | `display_II_3_6_left`, `display_II_3_6_right` | [`Section3Products.lean`](TomDieck/ChapterII/Section3Products.lean) |
| (3.7) Connecting map of the product triple for an arbitrary first pair | `display_II_3_7_triples` | [`Section3Products.lean`](TomDieck/ChapterII/Section3Products.lean) |
| (3.6) Display, on chains | `display_II_3_6` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.6) Display, on absolute classes | `display_II_3_6_homology` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.7) Display | `display_II_3_7` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.8) Identification of the prism map and the external product isomorphism | `display_II_3_8_prism`, `display_II_3_8_product_iso` | [`Section3ProductSuspension.lean`](TomDieck/ChapterII/Section3ProductSuspension.lean) |
| (3.8) Cellular interval product and its boundary diagram | `display_II_3_8_product`, `display_II_3_8_product_d` | [`Section3ProductSuspension.lean`](TomDieck/ChapterII/Section3ProductSuspension.lean) |
| (3.8) Display | `display_II_3_8` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.8) Display, p. 114: the suspension isomorphism `σ_z` | `display_II_3_8_suspension` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.8) Signed equivariant chain isomorphisms | `display_II_3_8_signed` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.9) Suspension in equivariant cellular cohomology | `display_II_3_9` | [`Section3Suspension.lean`](TomDieck/ChapterII/Section3Suspension.lean) |
| (3.9) The inducing cochain map and the suspension isomorphism | `display_II_3_9_iso`, `display_II_3_9_cochain` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.10) Obstruction on the restriction image | `theorem_II_3_10_wellDefined`, `theorem_II_3_10_restrict` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| (3.10) Naturality in both variables | `theorem_II_3_10_precomp`, `theorem_II_3_10_postcomp` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| (3.10) Exactness for zero cellular boundary | `theorem_II_3_10_exact_of_d_eq_zero` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| (3.10) Exactness for arbitrary cellular boundary | `theorem_II_3_10_apply`, `theorem_II_3_10`, `theorem_II_3_10_classes`, `theorem_II_3_10_representative` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.11) Display, p. 116: cellular description | `display_II_3_11` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.11) Display, p. 116: vanishing for extendable maps | `display_II_3_11_extends` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.11) Display, p. 116: naturality in `Y` | `display_II_3_11_naturality` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.11) Display, p. 116: naturality in `(X, A)` | `display_II_3_11_naturality_complex` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.11) Display, pp. 115–116: exactness | `display_II_3_11_exact` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.12) Lemma | `lemma_II_3_12` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| p. 117, difference via the suspension isomorphism | `difference_II_3_suspension` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| (3.13) Identity, concatenation and reversal | `proposition_II_3_13_refl`, `proposition_II_3_13_trans`, `proposition_II_3_13_symm` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| (3.13) Evaluation on a cell and realization with prescribed lower homotopy | `difference_II_3_cell`, `proposition_II_3_13_realization`, `proposition_II_3_13_constant` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.14) Coboundary of the difference cochain | `lemma_II_3_14` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| (3.15) Extension and relative homotopy | `proposition_II_3_15_extension`, `proposition_II_3_15_rel`, `proposition_II_3_15_homotopy` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| p. 119, exactness for the primary obstruction | `primary_II_3_exact` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.16) Identity, concatenation and reversal of the difference class | `proposition_II_3_16_refl`, `proposition_II_3_16_trans`, `proposition_II_3_16_symm` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.16) Naturality and independence of the continuation | `proposition_II_3_16_precomp`, `proposition_II_3_16_postcomp`, `proposition_II_3_16_base` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.16) Vanishing and realization | `proposition_II_3_16_zero`, `proposition_II_3_16_realization` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| (3.17) Classification of relative homotopy classes | `theorem_II_3_17`, `theorem_II_3_17_apply`, `theorem_II_3_17_image` | [`Section3Realization.lean`](TomDieck/ChapterII/Section3Realization.lean) |
| p. 119, primary obstruction | `primary_II_3_homotopy`, `primary_II_3_extension` | [`Section3Difference.lean`](TomDieck/ChapterII/Section3Difference.lean) |
| p. 121, characterization of the fundamental class | `fundamentalClass_II_3_evaluation`, `fundamentalClass_II_3_unique` | [`Section3Fundamental.lean`](TomDieck/ChapterII/Section3Fundamental.lean) |
| (3.18) Cellular and singular cohomology, primary obstruction | `comparison_II_3_18`, `proposition_II_3_18` | [`Section3Fundamental.lean`](TomDieck/ChapterII/Section3Fundamental.lean) |
| (3.18) Extension criterion in singular cohomology | `proposition_II_3_18_extension` | [`Section3Fundamental.lean`](TomDieck/ChapterII/Section3Fundamental.lean) |
| (3.19) Pullback formula in both sign conventions | `display_II_3_19`, `display_II_3_19_difference` | [`Section3Fundamental.lean`](TomDieck/ChapterII/Section3Fundamental.lean) |
| (3.20) Homotopy detected by the fundamental class and by degree | `display_II_3_20_fundamental`, `display_II_3_20` | [`Section3Fundamental.lean`](TomDieck/ChapterII/Section3Fundamental.lean) |

Chapter II, Section 4: 1 of 20 numbered items ((4.5)).

| Result | Lean | File |
| --- | --- | --- |
| (4.5) Lemma (i) | `lemma_II_4_5_i` | [`Section4.lean`](TomDieck/ChapterII/Section4.lean) |
| (4.5) Lemma (ii) | `lemma_II_4_5_ii` | [`Section4.lean`](TomDieck/ChapterII/Section4.lean) |

Chapter II, Section 5 covers 9 of 18 numbered items ((5.7) in part, the division step;
(5.9), (5.11) and (5.12) conditional on the character equation (5.3), the hypothesis
`DegreeEquation`).
The integrality statement in (5.10) has the hypotheses described below.

| Result | Lean | File |
| --- | --- | --- |
| (5.4) Alternating exterior sum and its character | `definition_II_5_4`, `character_II_5_4` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.5) Multiplicativity for direct sums and the individual exterior powers | `display_II_5_5`, `display_II_5_5_coeff` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.5) Virtual exterior operations and restriction | `display_II_5_5_virtual`, `display_II_5_5_restriction` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.7) Nonvanishing on the moving part and division in the character equation | `display_II_5_7_nonzero`, `display_II_5_7_division` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| II §5, p. 135: `Σ_g a(g) = \|G\| dim a^G` | `unnumbered_II_5_p135_character_sum` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.8) Display | `display_II_5_8` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.8) Average and cyclic subgroup sum for virtual characters | `display_II_5_8_virtual` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.9), (5.11) Exact multiple of the group order from the character equation | `display_II_5_9_of_equation` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.10) Lemma, `n(V − W, C)` is rational | `lemma_II_5_10_rat` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.10) Lemma, integrality | `lemma_II_5_10_int` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.10) Lemma, `n(V − W, 1) = 1` | `lemma_II_5_10_trivial` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.10) Moving representations, rationality and the trivial subgroup | `lemma_II_5_10_rep_rat`, `lemma_II_5_10_rep_trivial` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.10) Integrality for equal fixed dimensions on all subgroups of `C` | `lemma_II_5_10_rep_int` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.11) Integral degree congruence from the character equation for equal fixed dimensions | `remark_II_5_11_of_equation` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.12) Modulus `2^(l+1)` from the character equation and zero underlying degree | `example_II_5_12_of_equation` | [`Section5Exterior.lean`](TomDieck/ChapterII/Section5Exterior.lean) |
| (5.16) Real torus representations from fixed dimensions | `proposition_II_5_16`, `proposition_II_5_16_iso` | [`Section5Torus.lean`](TomDieck/ChapterII/Section5Torus.lean) |
| (5.16) Finite subgroups suffice | `proposition_II_5_16_finite` | [`Section5Torus.lean`](TomDieck/ChapterII/Section5Torus.lean) |

Chapter II, Section 6: 2 of 14 numbered items. Section 8: 1 of 12. Section 9: 7 of 15 (for finite
groups `G`, the book's standing assumption from (9.2) on).

| Book | Lean | File |
| --- | --- | --- |
| (6.1) Lemma | `lemma_II_6_1` | [`Section6.lean`](TomDieck/ChapterII/Section6.lean) |
| (6.10) Display | `display_II_6_10` | [`Section6.lean`](TomDieck/ChapterII/Section6.lean) |
| (8.6) Proposition | `proposition_II_8_6` | [`Section8.lean`](TomDieck/ChapterII/Section8.lean) |
| (9.2) the Mackey axiom | `definition_II_9_2` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.3) additivity of Mackey functors | `definition_II_9_3` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.8) Example, `Abb(S/G, K)` | `example_II_9_8` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.10) `p_* p^!` is multiplication by the order of `G` | `display_II_9_10` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.11) `p^! p_* = Σ_g l_g*` | `display_II_9_11` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.12) `Im p^! ⊆ H_*(X, A)^G` | `display_II_9_12` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.13) Proposition | `proposition_II_9_13`, `proposition_II_9_13_cohomology` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |

Chapter II, Section 10 covers 7 of 27 numbered items ((10.2), (10.3) and (10.9) in part) and
Exercise 3 of (10.28). The count includes (10.2) without equivariant triangulation, the
subgroup values in (10.3), and the linear cases of (10.9) and (10.12)–(10.14).

| Result | Lean | File |
| --- | --- | --- |
| (10.1) Homotopy representations and the two conventions | `definition_II_10_1_generalized`, `definition_II_10_1`, `definition_II_10_1_finite`, `definition_II_10_1_geometric` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.2) Orbit types, fixed spheres and covering dimensions | `example_II_10_2` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.3) Dimension function and its invariance | `definition_II_10_3`, `definition_II_10_3_conjugate`, `definition_II_10_3_homotopy` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.9) The dimension homomorphism on RO(G) | `display_II_10_9_linear`, `display_II_10_9_linear_of` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.12) Equality of comparable fixed spaces for linear spheres | `proposition_II_10_12_linear` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.13) Closed subgroup generated by equal-dimension overgroups | `proposition_II_10_13_linear` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.14) Largest overgroup and its realization as a stabilizer | `proposition_II_10_14_linear`, `proposition_II_10_14_isotropy` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.28), Exercise 3, the two isotropy conditions | `exercise_II_10_28_3_v`, `exercise_II_10_28_3_vi` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |

### Chapter III

**Setting.** The book's spaces in Chapter III are finite-dimensional `G`-complexes of finite orbit
type, with a "suitable" cohomology (p. 177). The formalization uses the following settings.

* the theorems of P. A. Smith and their relatives ((4.10), (4.16)(i), (4.21)–(4.23), (4.30),
  (6.7), (6.12) and the statements of p. 207) are stated for **finitistic paracompact Hausdorff
  `G`-spaces with Čech cohomology** (`TopComb.Cech.Finitistic`, `TopComb.Cech.cohomology`), the
  setting of Bredon, *Introduction to Compact Transformation Groups*, III.6–III.10, whose proofs
  are in the shared library; a finite-dimensional `G`-complex is such a space (Exercise 3.15.2
  of the book uses the same setting);
* Borel cohomology ((1.1)–(1.16), (2.4), (3.4), (4.1), (4.4)) is **singular cohomology of the Borel
  construction `EG ×_G X` for a discrete group `G`** over Milnor's `EG` (the vendored PaperLib's
  `AlgebraicTopology.borelSpace`), for arbitrary `G`-spaces. The Euler class and degree formulas
  (4.24)–(4.29) use this theory for `G = ℤ/p` with the sphere and localization hypotheses below.
* For (4.18)–(4.19) we use the circle Borel construction of an invariant pair with
  singular cohomology. In the torus case of (4.40) we use rational Čech cohomology.

The regular simplicial `G`-complexes of the Bredon package (III.1–III.5) are not used: the
finitistic setting contains them and has the circle and torus cases ((4.10), (4.22), (4.23),
(4.30), (6.7) for `p = 0`).

Chapter III, Section 1: 16 of 18 numbered items (for discrete `G`; (1.5) in part).
Chapter III, Section 2: 3 of 6 numbered items, and the cohomology of `Bℤ/m` (p. 186).
Chapter III, Section 3: 11 of 14 numbered items, including the Borel case of (3.10),
the finite-prime cases of (3.13)–(3.14), and parts of Exercises 1 and 2 of (3.15).
Chapter III, Section 4: 44 of 44 numbered items, counting the restricted and conditional
versions below: (4.11)–(4.15) for `p ≠ 0`; (4.19) for single spaces when `p ≠ 0`;
(4.24)–(4.29) and (4.36) for finite primes; (4.34) conditional on the stated properties of
the coefficient algebra and a cohomology extension of the fibre; (4.37)–(4.39) in algebraic
models; (4.40) in part, conditional on polynomial and Euler ideal hypotheses for elementary
abelian groups and unconditional for tori over `ℚ` and for linear spheres; (4.44) with the
cellular Euler class. We also treat two unnumbered statements on free actions on p. 207.
Chapter III, Section 5: 14 of 16 numbered items, and Exercises 1 (in the cases of (5.11))
and 2 of (5.17). The count excludes the two linear consequences of (5.16).
Chapter III, Section 6: 6 of 16 numbered items.

| Result | Lean | File |
| --- | --- | --- |
| (1.1) Display, the bundle `X_G → BG` | `display_III_1_1` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.2) Display, `H*_G(X) = H*(EG ×_G X)` | `display_III_1_2` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.3) Display, functoriality and `G`-homotopy invariance | `display_III_1_3` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.4) Display, the exact sequence of a pair | `display_III_1_4` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.5) Display, the `H*(BG)`-module structure, in part | `display_III_1_5` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.6) Display, the restriction `res^G_K` | `display_III_1_6` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.7) Display, `res(xy) = res(x) res(y)` | `display_III_1_7` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.8) Display, `res^G_L = res^K_L res^G_K` | `display_III_1_8` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.9) Display, induction `H*_G(G ×_K X) ≅ H*_K(X)` | `display_III_1_9` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.10) Display, the Thom isomorphism | `display_III_1_10` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.11) Display, free actions | `display_III_1_11` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.12) Definition, cohomology extension of the fibre | `IsCohomologyExtensionOfFiber`, `definition_III_1_12` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.13) Display, the map `φ_t` | `lerayHirschMap`, `display_III_1_13` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.14) Proposition, the Leray–Hirsch theorem | `proposition_III_1_14` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.15) Display, cohomology extensions of the fibre | `display_III_1_15` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.16) Display, trivial action on `H*(X)` | `display_III_1_16` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (2.4) Lemma | `lemma_III_2_4` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.5) Theorem | `theorem_III_2_5`, `theorem_III_2_5_two` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.6) Display, `Q(4k)` in `S³` | `display_III_2_6` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (3.1) Proposition | `proposition_III_3_1_exact`, `proposition_III_3_1_ker`, `proposition_III_3_1_iii` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.2) Definition, finite `S`-type, and the family `𝔉(S)` (p. 190) | `definition_III_3_2` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.3) Theorem | `theorem_III_3_3` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.2)–(3.3) Numerable covers of bounded order | `definition_III_3_2_numerable`, `theorem_III_3_3_numerable` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.4) Lemma | `lemma_III_3_4` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.5) Definition, tautness | `definition_III_3_5` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.6) Theorem, the localization theorem | `theorem_III_3_6` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.7) Excision before localization | `display_III_3_7` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.8) Tautness and localization of bounded-dimensional relative complexes | `taut_III_3_8`, `theorem_III_3_8`, `theorem_III_3_8_finite` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.10) Euler class obstruction for complex representations | `proposition_III_3_10` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.13)–(3.14) Elementary abelian groups, localization and fixed points | `theorem_III_3_13`, `proposition_III_3_14` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.15) Exercises 1–2, finitistic spaces | `exercise_III_3_15_1`, `exercise_III_3_15_2` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (4.1) Display | `display_III_4_1` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.2) Theorem | `theorem_III_4_2` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.3) Cup product by the degree-two class | `display_III_4_3` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.4) Display, the Gysin sequence | `display_III_4_4` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.5) Display | `display_III_4_5` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.6) Lemma, rotation quotients | `lemma_III_4_6_cyclic`, `lemma_III_4_6_circle` | [`Section4Torus.lean`](TomDieck/ChapterIII/Section4Torus.lean) |
| (4.7) Lemma, periodicity | `lemma_III_4_7` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.8) Proposition, localization | `proposition_III_4_8` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.9) Proposition, restriction to fixed points | `proposition_III_4_9` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.10) Proposition | `proposition_III_4_10`, `proposition_III_4_10_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.10) Vanishing via Borel cohomology | `proposition_III_4_10_borel` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.11) The prime cyclic case | `convention_III_4_11` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.12) Generators in every degree | `display_III_4_12`, `display_III_4_12_two` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.13) Evaluation on total cohomology | `display_III_4_13` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.14) Extension to the localization | `display_III_4_14` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.15) Specialization to fixed points | `display_III_4_15` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.15) Evaluation on generators and naturality | `display_III_4_15_apply`, `display_III_4_15_natural` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.15) Graded specialization | `display_III_4_15_projections`, `display_III_4_15_graded` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.16) Proposition, part (i) | `proposition_III_4_16_i` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.16) Betti numbers, stable dimension and restriction to the fibre | `proposition_III_4_16_i_borel`, `proposition_III_4_16_stable`, `proposition_III_4_16_tnhz` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.16) Invariant bound, edge map and collapse criterion | `proposition_III_4_16_invariants`, `unnumbered_III_4_16_edge`, `proposition_III_4_16_collapse` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.17) Outer dimension bound | `display_III_4_17_outer` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.17) The two inequalities through invariant cohomology | `display_III_4_17_invariants`, `display_III_4_17` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.18) Circle Borel dimension bound in each parity, single spaces | `display_III_4_18`, `display_III_4_18_sum` | [`Section4Circle.lean`](TomDieck/ChapterIII/Section4Circle.lean) |
| (4.18) Circle Borel dimension bound for pairs, including the invariant term | `display_III_4_18_pair`, `display_III_4_18_pair_sum` | [`Section4CircleRelative.lean`](TomDieck/ChapterIII/Section4CircleRelative.lean) |
| (4.19) Parity count for fixed pairs and trivial circle actions | `display_III_4_19_circle_pair`, `display_III_4_19_circle_trivial` | [`Section4CircleRelative.lean`](TomDieck/ChapterIII/Section4CircleRelative.lean) |
| (4.19) Display | `display_III_4_19` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.20) Leray–Hirsch isomorphisms and total cohomology | `proposition_III_4_20` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.20) Grading and naturality under maps preserving the lifts | `proposition_III_4_20_graded`, `proposition_III_4_20_natural` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.21) Definition | `definition_III_4_21_disk`, `definition_III_4_21_sphere` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.22) Theorem | `theorem_III_4_22`, `theorem_III_4_22_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.23) Theorem | `theorem_III_4_23`, `theorem_III_4_23_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.24) Restriction for equal sphere dimensions | `proposition_III_4_24` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.25) Thom and Euler classes in reduced and relative cohomology | `display_III_4_25`, `display_III_4_25_relative` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.25)–(4.26) Relative lift and nonvanishing for the empty fixed sphere | `display_III_4_25_free`, `lemma_III_4_26_free` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.26) Nonvanishing for a nonempty fixed sphere | `lemma_III_4_26` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.27) Degrees and pullback of the relative Thom class | `display_III_4_27`, `display_III_4_27_relative` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.28) Degree formula for nonempty and empty fixed spheres | `display_III_4_28`, `display_III_4_28_free` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.29) Nonvanishing and equality for equal Euler classes | `display_III_4_29`, `display_III_4_29_congruence` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.29) Empty fixed sphere, finite `S`-type or compact Hausdorff target | `display_III_4_29_free`, `display_III_4_29_compact` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.30) Remark | `remark_III_4_30`, `remark_III_4_30_torus` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.31) Parity for a cyclic group of order four | `proposition_III_4_31` | [`Section4PGroup.lean`](TomDieck/ChapterIII/Section4PGroup.lean) |
| (4.32) Quaternion actions and the central fixed sphere | `singular_set_III_4_32`, `proposition_III_4_32`, `proposition_III_4_32_empty` | [`Section4Quaternion.lean`](TomDieck/ChapterIII/Section4Quaternion.lean) |
| (4.33) Localization at the central fixed subpair | `display_III_4_33`, `display_III_4_33_pair` | [`Section4Quaternion.lean`](TomDieck/ChapterIII/Section4Quaternion.lean) |
| (4.34) Specialization modulo four, single spaces with fiber extensions | `display_III_4_34`, `display_III_4_34_graded`, `display_III_4_34_trivial` | [`Section4Quaternion.lean`](TomDieck/ChapterIII/Section4Quaternion.lean) |
| (4.35) Fixed sphere dimensions and defining forms | `definition_III_4_35_dimension`, `fixed_dimensions_III_4_35`, `linear_III_4_35` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.35) Integer dimension of a rational Čech fixed sphere | `definition_III_4_35_torus` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.36) Character products and polynomial denominators | `denominators_III_4_36` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.36) Subgroup localization on spaces, pairs and bounded-dimensional complexes | `family_III_4_36`, `display_III_4_36_absolute`, `display_III_4_36`, `display_III_4_36_cells` | [`Section4Subgroup.lean`](TomDieck/ChapterIII/Section4Subgroup.lean) |
| (4.37) Polynomial and nilpotent parts in the exterior algebra | `display_III_4_37` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.38) Factorization from global vanishing | `lemma_III_4_38` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.39) Localized Euler quotient | `lemma_III_4_39` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Borel's formula from localized Euler quotients | `theorem_III_4_40_algebra` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Finite-prime reductions with principal Euler ideals | `theorem_III_4_40_gysin`, `theorem_III_4_40_restriction`, `theorem_III_4_40_sum` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Rational Čech spheres without torus fixed points | `theorem_III_4_40_torus`, `theorem_III_4_40_subtori` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Borel's formula for a torus with nonempty stationary sphere | `theorem_III_4_40_torus_fixed` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) Principal ideals and multiplicities in the weight polynomial | `theorem_III_4_40_torus_factors`, `theorem_III_4_40_torus_irreducible` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) All connected subgroups and compact rational Čech spheres | `theorem_III_4_40_torus_connected`, `theorem_III_4_40_torus_compact` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) Real representation realizing the shifted dimensions on connected subgroups | `theorem_III_4_40_torus_linear`, `theorem_III_4_40_torus_compact_linear` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) Linear spheres in every rank | `theorem_III_4_40_linear` | [`Section4Subgroup.lean`](TomDieck/ChapterIII/Section4Subgroup.lean) |
| (4.41) Semifree actions of `ℤ/p × ℤ/p` | `proposition_III_4_41` | [`Section4PGroup.lean`](TomDieck/ChapterIII/Section4PGroup.lean) |
| (4.42) Semifree action with fixed inclusion of degree one | `remark_III_4_42`, `deformation_III_4_42`, `inclusion_III_4_42` | [`Section4Semifree.lean`](TomDieck/ChapterIII/Section4Semifree.lean) |
| (4.43) Classification of `p`-groups and application to free actions | `proposition_III_4_43`, `cyclic_or_quaternion_III_4_43_of_free` | [`Section4PGroup.lean`](TomDieck/ChapterIII/Section4PGroup.lean) |
| (4.43) Both directions of the classification | `proposition_III_4_43_iff` | [`Section5NormalPlane.lean`](TomDieck/ChapterIII/Section5NormalPlane.lean) |
| p. 208 Orientation character and the order-two exception for finite free complexes | `orientation_III_4_44`, `orientation_III_4_44_preserved`, `orientation_III_4_44_order` | [`Section4Periodicity.lean`](TomDieck/ChapterIII/Section4Periodicity.lean) |
| (4.44) Tate cup periodicity for oriented integral homology and cohomology spheres | `proposition_III_4_44_tate`, `proposition_III_4_44` | [`Section4Periodicity.lean`](TomDieck/ChapterIII/Section4Periodicity.lean) |
| (4.44) Positive group and classifying-space cohomology and the Euler generator | `periodicity_III_4_44`, `basePeriodicity_III_4_44`, `proposition_III_4_44_generator` | [`Section4Periodicity.lean`](TomDieck/ChapterIII/Section4Periodicity.lean) |
| (5.1) Borel–Smith functions and monotonicity | `definition_III_5_1`, `definition_III_5_1_monotone` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.2) Rank and the nilpotence criterion | `proposition_III_5_2_i`, `proposition_III_5_2_ii` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.3) Lemma | `lemma_III_5_3` | [`Section5.lean`](TomDieck/ChapterIII/Section5.lean) |
| p. 211, real representation dimensions are Borel–Smith | `dim_III_5`, `dimensions_III_5_borelSmith` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.4) Integral realization for abelian groups and a common multiple for nilpotent groups | `theorem_III_5_4_abelian`, `theorem_III_5_4_multiple` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.4) Integral realization for every finite nilpotent group | `theorem_III_5_4` | [`Section5Realization.lean`](TomDieck/ChapterIII/Section5Realization.lean) |
| (5.5) Möbius formula for fixed dimensions | `lemma_III_5_5` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.6) Display | `display_III_5_6` | [`Section5.lean`](TomDieck/ChapterIII/Section5.lean) |
| (5.7) Detection by cyclic subgroups and the rank bound | `display_III_5_7` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| pp. 212–213, Adams operations on virtual and simple representations | `adams_III_5`, `adams_III_5_automorphism`, `adams_III_5_simple`, `adams_III_5_galois` | [`Section5Adams.lean`](TomDieck/ChapterIII/Section5Adams.lean) |
| (5.8) Adams differences in the kernel of Dim | `lemma_III_5_8` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.8) Invariance under coprime Adams operations | `lemma_III_5_8_adams` | [`Section5Adams.lean`](TomDieck/ChapterIII/Section5Adams.lean) |
| (5.9) Integral kernel and generating differences | `proposition_III_5_9`, `proposition_III_5_9_generators`, `proposition_III_5_9_complex` | [`Section5Adams.lean`](TomDieck/ChapterIII/Section5Adams.lean) |
| (5.9) Equality of simple dimension tables and Adams orbits | `proposition_III_5_9_simple` | [`Section5Adams.lean`](TomDieck/ChapterIII/Section5Adams.lean) |
| (5.10) Rank of the group of dimension functions | `proposition_III_5_10` | [`Section5Dimensions.lean`](TomDieck/ChapterIII/Section5Dimensions.lean) |
| (5.10) Number of irreducible Adams orbits | `proposition_III_5_10_adams` | [`Section5Adams.lean`](TomDieck/ChapterIII/Section5Adams.lean) |
| (5.11) Classification without a normal elementary abelian plane | `proposition_III_5_11` | [`Section5NormalPlane.lean`](TomDieck/ChapterIII/Section5NormalPlane.lean) |
| (5.4), (5.14) Degrees in the cyclic, quaternion and semidihedral cases | `finrank_III_5_4_cyclic_odd`, `finrank_III_5_14_cyclic`, `finrank_III_5_4_quaternion_cases`, `finrank_III_5_14_quaternion_cases` | [`Section5NormalPlane.lean`](TomDieck/ChapterIII/Section5NormalPlane.lean) |
| (5.12) Induction from a centralizer and separation of summands | `proposition_III_5_12`, `proposition_III_5_12_sum` | [`Section5Realization.lean`](TomDieck/ChapterIII/Section5Realization.lean) |
| (5.13) Realization by actual real representations | `theorem_III_5_13` | [`Section5Realization.lean`](TomDieck/ChapterIII/Section5Realization.lean) |
| (5.14) Realization by virtual and actual complex representations | `theorem_III_5_14_i`, `theorem_III_5_14_ii` | [`Section5Realization.lean`](TomDieck/ChapterIII/Section5Realization.lean) |
| (5.16) Injectivity on RO(T) and rigidity of linear spheres | `theorem_III_5_16_dim`, `theorem_III_5_16_linear` | [`Section5Linear.lean`](TomDieck/ChapterIII/Section5Linear.lean) |
| (5.17), Exercise 1 in the noncyclic cases of (5.11), Galois conjugacy | `exercise_III_5_17_1` | [`Section5Realization.lean`](TomDieck/ChapterIII/Section5Realization.lean) |
| (5.17), Exercises 1 and 2, fixed dimensions and an index-two quaternion subgroup | `dimension_III_5_17_1`, `exercise_III_5_17_2` | [`Section5NormalPlane.lean`](TomDieck/ChapterIII/Section5NormalPlane.lean) |
| (6.7) Theorem | `theorem_III_6_7_i`, `theorem_III_6_7_ii` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.10) Display | `display_III_6_10` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.11) Lemma | `lemma_III_6_11` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.12) Theorem | `theorem_III_6_12` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.13) Theorem | `theorem_III_6_13` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.14) Corollary | `corollary_III_6_14` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |

### Chapter IV

The items of Chapter IV are formalized for finite groups `G` (see "Differences from the book"),
except (4.11) and (4.13)(i) for compact totally disconnected Hausdorff spaces and the Cartan
subgroup definitions and finiteness theorem (10.18)–(10.19) for compact Lie groups.

Chapter IV, Section 1: 6 of 33 numbered items ((1.28)–(1.33), Lück's functorial additive
invariants). Section 2: 10 of 21 and Exercise 5 of (2.22). Section 4: 14 of 14. Section 5: 7 of 10.
Section 7: 3 of 8. Section 8: 13 of 13. Section 9: 12 of 12. Section 10: 21 of 21 ((10.3),
(10.16), (10.17), (10.20) and (10.21) in part), counting the algebraic family model in (10.3),
(10.16), (10.17) and the restricted forms of (10.20)–(10.21).

| Book | Lean | File |
| --- | --- | --- |
| (1.28) admissible categories of `G`-spaces | `TopComb.GSpaceCat.Admissible` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.29) functorial additive invariants | `TopComb.FunctorialAdditiveInvariant`, `definition_IV_1_29` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.30) Proposition | `proposition_IV_1_30` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.31) Proposition, existence of a universal invariant | `proposition_IV_1_31` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.32) the external pairing | `display_IV_1_32` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.33) the internal pairing; the restriction formula (p. 239) | `display_IV_1_33`, `display_IV_1_33_restriction` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (2.1) the marks `φ_H` | `display_IV_2_1` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.2) Proposition, basis and orbit decomposition | `proposition_IV_2_2` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.5) Proposition (Schwänzl) | `proposition_IV_2_5` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.7), (2.8) Permutation characters and rational linearization | `display_IV_2_7`, `display_IV_2_8` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (2.12) restriction | `display_IV_2_12` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.13) fixed points `A(G) → A(WH)` | `display_IV_2_13` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.14) Proposition, induction `A(H) → A(G)` | `proposition_IV_2_14` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.16) Proposition, multiplicative induction `A(K) → A(G)` | `proposition_IV_2_16` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.18) Proposition, `X ↦ X/L` | `proposition_IV_2_18` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.22), Exercise 5, the character formula | `exercise_IV_2_22_5` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (4.1) the prime ideals `q(H, p)` | `display_IV_4_1` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.2) Theorem, all prime ideals | `theorem_IV_4_2` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.3) `[G/H]x = φ_H(x)[G/H] + …` | `display_IV_4_3` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.4) Proposition, homomorphisms into domains | `proposition_IV_4_4` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.5) Proposition (i), (ii), (iii) | `proposition_IV_4_5_i`, `proposition_IV_4_5_ii`, `proposition_IV_4_5_iii` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.6) Proposition, `φ : A(G) → C(G)` injective | `proposition_IV_4_6` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.7) Proposition | `proposition_IV_4_7` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.8) Proposition | `proposition_IV_4_8` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.9) `ς : Φ(G) → Spec A(G)₀`, bijective | `display_IV_4_9` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.10) `φ : A(G)₀ → C(Φ(G), ℚ)` | `display_IV_4_10` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.11) `F : Φ(G) → Spec C(Φ(G), ℚ)` | `display_IV_4_11` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.12) `Spec φ ∘ F = ς` | `display_IV_4_12` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.13) Proposition (i), (ii), (iii) | `proposition_IV_4_13_i`, `proposition_IV_4_13_ii`, `proposition_IV_4_13_iii` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (4.14) Proposition, the basis `x_H` of `C(G)` | `proposition_IV_4_14` | [`Section4.lean`](TomDieck/ChapterIV/Section4.lean) |
| (5.1) orthogonality | `display_IV_5_1` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.2) `Σ_g φ_⟨g⟩(x) ≡ 0 mod \|G\|` | `display_IV_5_2` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.3) `Σ_(H) \|H*\| \|G/NH\| φ_H(x) ≡ 0 mod \|G\|` | `display_IV_5_3` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.4) the congruence for `NH/H` on `X^H` | `display_IV_5_4` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.5) `Σ n(H, K) φ_K(x) ≡ 0 mod \|NH/H\|`, `n(H, H) = 1` | `display_IV_5_5` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.7) Theorem (Dress) | `theorem_IV_5_7` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.10) Proposition, the Möbius congruence | `proposition_IV_5_10` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (7.1) Proposition | `proposition_IV_7_1` | [`Section7.lean`](TomDieck/ChapterIV/Section7.lean) |
| (7.6) Proposition | `proposition_IV_7_6` | [`Section7.lean`](TomDieck/ChapterIV/Section7.lean) |
| (7.7) Proposition (Dress) | `proposition_IV_7_7` | [`Section7.lean`](TomDieck/ChapterIV/Section7.lean) |
| (8.1) composition in `Ω(G)` is bilinear | `display_IV_8_1` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.2) the composite of spans is the pullback | `display_IV_8_2` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.3) the composite as `pr₁₃_*(pr₁₂^* a · pr₂₃^* b)` | `display_IV_8_3` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.4) Proposition, the basis of spans `G/H ← G/L → G/K` | `proposition_IV_8_4` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.5) transfer morphisms, a contravariant functor | `display_IV_8_5` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.6) ordinary morphisms, a covariant functor; spans as `α^! ≫ β` | `display_IV_8_6` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.7) the transfer `α^!` | `display_IV_8_7` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.8) Remark, the duality `Ω(G) ≅ Ω(G)ᵒᵖ` | `remark_IV_8_8` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.9) pairings of Mackey functors | `definition_IV_8_9` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.10) Proposition, the universal Green functor; `U(G/H) ≅ A(H)` | `proposition_IV_8_10`, `proposition_IV_8_10_iso` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.11) Proposition, `δ` is a ring homomorphism | `proposition_IV_8_11` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.12) Proposition, every Mackey functor is a `U`-module | `proposition_IV_8_12` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.13) Proposition, the natural transformation `h` | `proposition_IV_8_13` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (9.1) the induction map `p(Σ)`, projective systems | `definition_IV_9_1` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.2) the restriction map `i(Σ)`, injective systems | `definition_IV_9_2` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.3) the induction maps `p(Σ, G/H)` | `definition_IV_9_3` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.4) the restriction maps `i(Σ, G/H)` | `definition_IV_9_4` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.5) Proposition | `proposition_IV_9_5` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.6) Proposition, the defect set | `proposition_IV_9_6` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.7) Proposition | `proposition_IV_9_7` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.8) Proposition | `proposition_IV_9_8` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.9) Corollary | `corollary_IV_9_9` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.10) Theorem | `theorem_IV_9_10` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.11) Proposition, `p`-hyperelementary defining groups | `proposition_IV_9_11` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.12) Theorem, hyperelementary induction | `theorem_IV_9_12` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (10.1) Linearity of restriction | `display_IV_10_1` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.2) Transfer after restriction | `display_IV_10_2` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.3) Localized algebraic family quotients | `proposition_IV_10_3_familyModule` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.4) Augmented complexes | `display_IV_10_4` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.5) Projections and base change | `display_IV_10_5` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.6) Exactness after localization | `proposition_IV_10_6` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.7) Stable elements | `display_IV_10_7` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.8) Proposition (i), (ii) | `proposition_IV_10_8_i`, `proposition_IV_10_8_ii` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.9) Corollary | `corollary_IV_10_9` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.10) Proposition | `proposition_IV_10_10` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| p. 289 the families `F_H`, `F₀H`, `F'_H`; the ideals `A(G; F)`, `A(G; F₁, F₂)` | `TopComb.BurnsideRing.subconjFamily`, `TopComb.BurnsideRing.primeFamily`, `TopComb.BurnsideRing.familyIdeal`, `TopComb.BurnsideRing.FamilyQuotient` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.11) Proposition, `A(H; F_H, F'_H) ≅ A(H/H_p)` | `proposition_IV_10_11` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.12) Proposition | `proposition_IV_10_12` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.13) Proposition | `proposition_IV_10_13` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.14) Idempotents and localized family quotients | `display_IV_10_14` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.15) Proposition, splitting into stable elements | `proposition_IV_10_15` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |
| (10.16) Natural restriction to a stable summand | `display_IV_10_16` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.17) Localization, transfer section and product decomposition | `proposition_IV_10_17_i`, `proposition_IV_10_17_ii`, `proposition_IV_10_17_iii` | [`Section10Mackey.lean`](TomDieck/ChapterIV/Section10Mackey.lean) |
| (10.18) Cartan and p-regular subgroups for finite groups | `definition_IV_10_18` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.19) Finiteness of Cartan classes for compact Lie groups | `proposition_IV_10_19`, `proposition_IV_10_19_finite`, `proposition_IV_10_19_central`, `proposition_IV_10_19_connected` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.20) Support of the representation ring | `proposition_IV_10_20`, `proposition_IV_10_20_zero` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.21) Splitting in degree zero, naturality and support | `corollary_IV_10_21_module`, `corollary_IV_10_21`, `corollary_IV_10_21_natural`, `corollary_IV_10_21_factor` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.21) Compact Hausdorff G-spaces, splitting and naturality | `corollary_IV_10_21_continuous`, `corollary_IV_10_21_continuous_natural` | [`Section10Continuous.lean`](TomDieck/ChapterIV/Section10Continuous.lean) |
| (10.21) Local vector bundles, comparison with equivariant retracts and the K⁰ ring | `atlas_retract_IV_10_21`, `retract_atlas_IV_10_21`, `bundle_equivalence_IV_10_21`, `bundle_ring_IV_10_21` | [`Section10Bundle.lean`](TomDieck/ChapterIV/Section10Bundle.lean) |
| (10.21) Equivariant embedding, retraction and continuity on vector bundle total spaces | `vector_bundle_retract_IV_10_21`, `vector_bundle_maps_IV_10_21` | [`Section10Bundle.lean`](TomDieck/ChapterIV/Section10Bundle.lean) |
| (10.21) Splitting, naturality and homotopy invariance for locally trivial bundles | `corollary_IV_10_21_local`, `corollary_IV_10_21_local_natural`, `homotopy_IV_10_21_local` | [`Section10Bundle.lean`](TomDieck/ChapterIV/Section10Bundle.lean) |
| (10.21) Continuous bundle model, finite averaging, normal form, comparison and homotopy invariance | `averaging_IV_10_21`, `normal_form_IV_10_21`, `comparison_IV_10_21`, `homotopy_IV_10_21` | [`Section10Continuous.lean`](TomDieck/ChapterIV/Section10Continuous.lean) |

## Differences from the book

### Chapter I

**Chapter I, (1.14)(iv), p. 5.** The printed condition for `R_a = R_b` reads `a b⁻¹ ∈ K`. With
`R_a(g H) = g a K` as in (ii), `R_a = R_b` holds exactly when `a K = b K`, that is `a⁻¹ b ∈ K`, and
`proposition_I_1_14_iv` states this form. The printed condition is the one for the convention
`g H ↦ g a⁻¹ K` used by Bredon (and by `TopComb.homogeneousMap`). This reading is confirmed by the
maintainer. Kind: encoding.

**Chapter I, (1.21) and (1.22), p. 7.** `Homeo(X)` is `TopComb.CompactOpenHomeo X`, the group
`X ≃ₜ X` with the topology induced from `C(X, X)`. In (1.21)(i) the converse is stated for an
action by homeomorphisms (`ContinuousConstSMul`), which is the setting in which `ρ̂` takes values in
`Homeo(X)`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (1.22), p. 7.** Continuity of `f ↦ f⁻¹` is proved through the subbasic sets of the
compact-open topology (`f⁻¹(K) ⊆ U` exactly when `f(X ∖ U) ⊆ X ∖ K`), not through the uniform
structure of (1.23) used in the book's proof; the statement is the book's. This encoding is
confirmed by the maintainer. Kind: encoding.

**Chapter I, (2.6), p. 12.** The invariant inner product is stated in linear coordinates: a linear
isomorphism `V ≅ ℝⁿ` in which every `g` acts orthogonally. For `S(V)^H` the action is a linear
isometric action on a finite-dimensional inner product space (`TopComb.IsLinearIsometricAction`
with additivity), and "is a sphere" is a homeomorphism onto the unit sphere of `ℝᵏ`,
`k = dim V^H`. The two directions of the Mostow–Palais theorem are two statements; in the
direction "only if" the representation is `ℝᵐ` with `ρ : G → O(m)`, and the dimension bound is
`dim X ≤ m`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (2.9), p. 14.** The space `X` is path connected, locally path connected and
semilocally simply connected (so that the universal covering exists), the coverings in the second
part are path connected, and the equivalence of categories is TauCeti's
`CoveringSpace.fiberActionEquivalence`. In the fourth part freeness is not assumed: it follows from
the condition `U ∩ g U = ∅` for `g ≠ e`. This encoding is confirmed by the maintainer. Kind:
encoding.

**Chapter I, (3.8), p. 25.** Stated for every subgroup `H` of a topological group `G`; the book
assumes `G` compact and `H` closed. `X^H` is the subtype of points fixed by `H`, and `C_G(G/H, X)`
is `EquivariantMap G (G ⧸ H) X` with the subspace topology of `C(G/H, X)`. This version is confirmed
by the maintainer. Kind: stronger.

**Chapter I, (3.12), p. 26.** "Paracompact" is read as paracompact Hausdorff, and `G` need not be
Hausdorff. A numeration is a partition of unity subordinate to the cover in the sense
`tsupport ⊆ U_j`. This reading is confirmed by the maintainer. Kind: encoding.

**Chapter I, (4.4)(ii), p. 33.** A local section is a map `s : G/H → G` continuous on an open
neighbourhood `U` of `eH` with `s(u) H = u` on `U` (`HasLocalSection H`). This encoding is confirmed
by the maintainer. Kind: encoding.

**Chapter I, (4.5), p. 33.** The pull-back square is the standard pull-back `C = A ×_B D`
(`TopComb.fiberProduct`), and `p^* f_* X ≅ F_* P^* X` is a `G`-homeomorphism over `D` from `X ×_B D`
to `X ×_A C`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (4.6), p. 34.** Stated for a discrete group `G` (the book: finite `G`). The `L`-space
`X_g` is `DoubleCosetSpace H K g X`, and the decomposition of `res_K (G ×_H X)` is stated as: the
maps `K ×_L X_g → G ×_H X` are open embeddings onto the classes over `K g H`, and the images for
different double cosets are disjoint. This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (4.10) and (4.11), p. 35.** `m_H^G X` is `TopComb.Coinduced H X` with the topology of
pointwise convergence (for an open subgroup of finite index this is the product topology of
`|G/H|` copies of `X` described in the book). The bijection (4.11) is stated for every subgroup `H`
and its naturality, which follows from the formulas, is not stated separately; continuity of the
`G`-action is proved for open `H`. This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (5.2), pp. 38–39.** The manifold `M` is boundaryless and modelled on a
finite-dimensional space, `G` is a finite-dimensional Lie group, and uniqueness is stated as: for
any smooth structure on `M/G` making `M → M/G` a submersion, the identity of `M/G` is smooth in both
directions. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.4), (6.5), p. 47.** The partition of unity `(t_j)` is subordinate in the sense
`t_j⁻¹ ]0, 1] ⊆ U_j`, as in (6.9) and (6.12), and the `U_j` are `G`-subspaces
(`SubMulAction`). The statement on pull-backs along `G`-maps (`definition_I_6_5`) is for spaces in
one universe. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.9), p. 48.** A partition of unity that is not necessarily point-finite is a
family of continuous `π_j ≥ 0` with `Σ_j π_j(x) = 1` as an unconditional sum (`HasSum`). One `ρ`
serves for every group under which the `π_j` are invariant. This encoding is confirmed by the
maintainer. Kind: encoding.

**Chapter I, (6.12), pp. 48–49.** The partition of unity `(t_b)` is locally finite (as in its use
in (6.13)), the numeration `(v_n)` is indexed by `n ∈ ℕ` with `v_0 = 0`, and it is subordinate in
the sense `v_n⁻¹(]0, 1]) ⊆ U_n`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (2.18) Proposition 1, p. 19.** Stated and proved for every group, where the book
assumes `G` finite. This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (3.1)(i), p. 22.** `A B` is open for every `A ⊆ G` and open `B`; the book assumes `A`
open as well. This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (3.11), p. 26.** The representation space `V` is given in a basis: a continuous
homomorphism `ρ : G → GL(n, ℝ)` acting on `ℝⁿ`. This encoding is confirmed by the maintainer. Kind:
encoding.

**Chapter I, (3.19)(iii), p. 28.** The homeomorphism `G/G_x → G x` is stated as: the map `G/G_x → X`
is a closed embedding whose image is the orbit. This encoding is confirmed by the maintainer. Kind:
encoding.

**Chapter I, (3.20), p. 28.** The map `φ : C → G`, `(x, g x) ↦ g`, is the first component of the
inverse of `θ` on its image `C`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (3.21), p. 28.** "Relatively compact" is read as "has compact closure". This reading is
confirmed by the maintainer. Kind: encoding.

**Chapter I, (3.23)(ii), p. 29.** Every neighbourhood `U` with the properties of (i) has
`U/G_x → X/G` an open embedding. This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (4.3), p. 32.** The bijection is given with its formulas in both directions;
naturality in `X` and `Y`, which follows from the formulas, is not stated separately. This version
is confirmed by the maintainer. Kind: weaker.

**Chapter I, (4.8), p. 34.** A pointed `G`-space is a `G`-space `X` with a point `x₀` and the
hypothesis `∀ g, g x₀ = x₀`; `Z₊` is `Z ⊕ Unit`. `G₊ ∧_H X`, which the book defines as the orbit
space of `H` acting on `G₊ ∧ X` by `(g, x) ↦ (g h⁻¹, h x)`, is the induced space `G ×_H X` with the
subspace `G ×_H {x₀}` collapsed to a point (`TopComb.PointedInduced x₀`); both are quotients of
`G × X` by the same identifications. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (4.9), pp. 34–35.** The bijection is stated without assuming `G` locally compact
(the assumption makes `G₊ ∧_H X` a `G`-space with continuous action, (4.8)); naturality, which
follows from the formulas, is not stated separately. This version is confirmed by the maintainer.
Kind: stronger.

**Chapter I, (4.12), p. 36.** The statement is algebraic: `m_H^G V` with its vector space and
`G`-representation structure is Mathlib's coinduced representation `Representation.coind`; the
topology of (4.10) is not part of it. This version is confirmed by the maintainer. Kind: weaker.

**Chapter I, (4.13), p. 36 (reading and encoding).** The multiplicative pushforward over
`b` is the product of the fibres `Xₐ` indexed by `φ(a) = b`. The identity in (4.13) is a
natural equivariant homeomorphism over `D` for the pullback `A ×_B D`. The discrete sets
`A` and `D` are finite. The proof also applies to infinite discrete `B`.
This reading is confirmed by the maintainer.

**Chapter I, (5.3), p. 39.** The homogeneous space is the left coset space `G ⧸ K` with the left
action of `G`, where the book writes `K \ G`. This reading is confirmed by the maintainer. Kind:
encoding.

**Chapter I, (5.7), p. 40.** A tube is an equivariant open embedding `G ×_{G_x} S → X` onto an
invariant neighbourhood of the orbit (`TopComb.IsTube`), from which the book's tube (an open
invariant set with a `G`-map to `G/G_x`) is obtained through the projection `G ×_{G_x} S → G/G_x`.
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (5.11) and (5.14), p. 42.** Smooth `G`-manifolds are boundaryless, Hausdorff and
second countable; the statements are proved through the locally smooth theory of Bredon, Chapter IV,
in the shared library. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.1), p. 46.** A family is closed under conjugation in the form "`K = g⁻¹ H g` and
`H ∈ 𝔉` imply `K ∈ 𝔉`"; closed and open families quantify over closed subgroups. This encoding is
confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.2), p. 46.** Stated for Hausdorff `X` without assuming `G` compact (the standing
assumption of Section 6). This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (7.1), p. 51.** The pull-back `X ×_{X/G} M(X, Y)` is `TopComb.Pullback q`, the
space of pairs `(m, x)` with `q m = G x`, and `(X, Y)` is admissible when the canonical map
`I(X, Y) → TopComb.Pullback q`, `(x, y) ↦ (G (x, y), x)`, is a homeomorphism. This encoding is
confirmed by the maintainer. Kind: encoding.

**Chapter I, (7.4), pp. 52–53.** Stated for a compact group `G` and Hausdorff `G`-spaces `X` and
`Y`. The `G`-maps on `X(𝔉)` and `X(𝔉')` and the `N H`-maps on `X(𝔉')^H` are functions on `X`
continuous and equivariant on these sets; `N H`-maps take the place of `N H/H`-maps (`H` acts
trivially on both fixed sets). The family `𝔉'` is written out as
`𝔉 ∪ {K closed | g H g⁻¹ ⊆ K for some g}` (`TopComb.familyAdjoin`), with
`isClosedFamily_familyAdjoin` and `familyAdjoin_subset` showing that it is the smallest closed
family containing `𝔉` and `H`. The bijection is stated as three parts: restriction, existence and
uniqueness of extensions. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (7.5) Exercise 1, p. 53.** Stated for any space `T` with trivial action in place of
`I`; the compatibility of `M(X × T, Y) ≅ M(X, Y) × T` with the projections is stated through the
coordinates `(X × T)/G → X/G` and `(X × T)/G → T`. This encoding is confirmed by the maintainer.
Kind: encoding.

**Chapter I, (7.5) Exercise 3, p. 53.** Admissibility and `I(X, Y) = X × Y` are stated; that
`q : M(X, Y) → X/G` is a fibre bundle with fibre `Y` and structure group `G` is not. This version is
confirmed by the maintainer. Kind: weaker.

**Chapter I, Section 8, pp. 54–56.** The structure group acts on principal bundles from the left
(a right action `e g` is the left action `g⁻¹ e`), and `C(E) = {(x, g x)}`, `τ_E(x, g x) = g`. A
principal bundle is `TopComb.HasEquivariantCharts`: charts `G × U ≅ p⁻¹(U)` with
`φ(g k, u) = g φ(k, u)`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (8.4), p. 55.** Only `Y` is assumed free; the book assumes `X` and `Y` free. This
version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (8.7)–(8.10), pp. 56–58 (encoding).** With the left action convention the
semidirect product is written `G ⋊[α] Γ`. Its element `(g, γ)` acts by `g • (γ • x)`. The
stabilizer over the identity coset is the graph with first coordinate `t(λ)⁻¹` for the
crossed map `t`. Example (8.8) gives the criterion for a specified involution on a unitary
principal bundle to induce the Real structure `[v,x] ↦ [v̄, τ x]` on its associated bundle;
that every Real bundle arises in this way is not stated. Lemma (8.9) assumes the subgroup `Λ`
closed, and (8.10) a Hausdorff space, as in (5.7).
This encoding is confirmed by the maintainer.

**Chapter I, (8.11)–(8.12), pp. 58–59 (encoding).** The join uses the disjoint union of the
homogeneous graph models. Its weights are continuous and its labels are continuous where their
weights are positive. Numerability uses a countable invariant locally finite partition of unity
with equivariant maps on the positive sets. The library reduces partitions with arbitrary
index sets to this form. The uniqueness in (8.12) is a homotopy through bundle maps, including
the covered maps on the bases.
This encoding is confirmed by the maintainer.

**Chapter I, (8.13) and (8.15), pp. 59–60 (scope and reading).** For numerable bundles the
acting group `Γ` and the structure group `G` are compact Lie groups. There is no separation
or paracompactness assumption on the parameter space `Y`. For discrete `G`, covering maps
give both statements without numerability. For finite discrete `Γ`, local triviality suffices
for arbitrary topological `G` when `Y` is T₁ and `Y/Γ` is paracompact Hausdorff. The homotopy
in (8.15) is a `Γ`-map `Y × I → B`. `classification_I_8` states the equivalence between
isomorphism of pullbacks and equivariant homotopy of their classifying maps. That every bundle
is such a pullback is the library lemma `exists_iso_join_pullback`; it is not part of the book
declaration.
This reading is confirmed by the maintainer.

**Chapter I, (8.14), p. 59 (subdivision convention).** With `r = m + 1` the intervals are
`[(k − L)/r, (k + 1 + L)/r] ∩ [0,1]` for `0 ≤ k < r`. The result allows any prescribed
nonnegative integer `L`, including ordinary closed subdivisions at `L = 0`.
This version is confirmed by the maintainer.

**Chapter I, (8.15.1)–(8.18), pp. 60–62.** Milnor’s countable join models `EG`. A
numerable principal space admits an equivariant map to `EG`. For (8.15.1) and the comparison
square in (8.17), `Γ` is compact, `G` is Hausdorff and the twist is trivial. In
`proposition_I_8_17` the square expresses `id ×_Γ k ≃ J ∘ [l,k′] ∘ r`, where `r` maps the
Borel construction of the free space to its orbit space. In (8.16), the right action on
the principal space is written as a left action by inverses. A numeration can have any index set. Only
the forward map of the ordinary homotopy equivalence must be equivariant. The induced map
has a fibrewise homotopy inverse. The results of (8.18) use the diagonal action on products
with `EG`.
This convention is confirmed by the maintainer.

**Chapter I, (8.19)–(8.20), pp. 62–65.** Write `P X = EG ×_G X` and `Q X = X/G`.
The comparison in (8.19) uses natural transformations from equivariant homotopy classes
into `N` to ordinary homotopy classes from `P X` to `M`. These must be bijective on
numerable principal spaces. Restriction to these spaces and passage to `Q X` gives the
second set. The third consists of classes of maps `u : P N → M` for which `(p_N, u)`
is a homotopy equivalence to `BG × M`. The library also gives the equivalent forms
over `BG` and by fibre homotopy equivalences. This reconstruction from the named maps
follows the printed diagram on p. 63 and is confirmed by the maintainer. The group, test spaces and representing
spaces lie in one universe.

**I(8.20), pp. 64–65, group law.** In (8.20) the twist is trivial, `A` is abelian and the group law is multiplicative:
classes are multiplied through the product of their coordinates. On classifying maps
this law is induced by some multiplication and inversion of `B(G, A)`; these maps are
not identified with `B(m)` and `B(i)`.
Local bundle data modulo changes of trivialization represent isomorphism classes.
The Borel homomorphism sends the class of `E` to that of `EG ×_G E`. For compact Lie
groups `G` and `A` we obtain the map on numerable classes and its description by a
classifying map, including the formula using the inverse comparison of (8.15.1).
This convention is confirmed by the maintainer.

**Theorem I(8.21), p. 65.** For compact Lie groups `G` and `A` with `A` abelian, the
Lashof–May–Segal isomorphism identifies all equivariant principal `A`-bundle classes
over a `G`-complex `X` with ordinary bundle classes over `EG ×_G X`. The proof establishes
that both bases are paracompact Hausdorff. The geometric descent statement gives an
`A`-equivariant homeomorphism over the Borel construction. For numerable bundles and for
homotopy classes of classifying maps, the comparison is bijective on every `G`-space.
The library also proves the all-bundles version for compact Hausdorff `G`, compact
abelian Lie `A` and paracompact Hausdorff `X`.
This version is confirmed by the maintainer.

**Chapter I, (10.1)–(10.6), pp. 72–74.** Stated for a topological group `G`, where the book assumes
`G` compact Lie; objects are indexed by closed subgroups. This version is confirmed by the
maintainer. Kind: stronger.

**Chapter I, (10.1)–(10.5), pp. 72–73.** The sentence of (10.1) on the category of Hausdorff
transitive `G`-spaces and the statements that endomorphisms are automorphisms in (10.3)–(10.5) are
not included; the automorphism groups in (10.2) and (10.4) are described elementwise. This version
is confirmed by the maintainer. Kind: weaker.

**Chapter I, (10.3) and (10.5), p. 73.** Components of fixed sets are path components (`π₀` is
`ZerothHomotopy`), and the condition `g c ⊃ d` of (10.5) is stated as: `g⁻¹ y(eK)` and `x(eH)` lie
in one path component of `X^H`. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (10.6), p. 74.** The printed condition for `g₁`, `g₂` to induce the same
homomorphism `h ↦ g_i h g_i⁻¹` reads `g₁ g₂⁻¹ ∈ C(H)`; `definition_I_10_6` states it as
`g₂⁻¹ g₁ ∈ C(H)`, the condition for this convention (the printed one belongs to the convention
`h ↦ g_i⁻¹ h g_i`). This reading is confirmed by the maintainer. Kind: encoding.

**Chapter I, Section 11.A, pp. 77–81.** The ring `R` and the small categories are in one
universe. An `RΓ`-`RΛ`-bimodule is a functor `Γ ⥤ (Λᵒᵖ ⥤ ModuleCat R)`, the book's identification
`[Γ × Λᵒᵖ, R-Mod] = [Γ, [Λᵒᵖ, R-Mod]]`. This encoding is confirmed by the maintainer. Kind:
encoding.

**Chapter I, (11.2), p. 78.** Stated for a closed subgroup of a compact group, where the book
takes a finite group; only the anti-isomorphism `N H/H → Aut(G/H)` is stated, the passage to modules
being (11.1). This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (11.3), p. 78.** Stated for a discrete group `G` (the book: `G = ℤ/p`): the right
translations make `M(G)` a left `R G`-module and `M(G/G) → M(G)` lands in `M(G)^G`; that these data
determine the module (an equivalence of categories) is not stated. This version is confirmed by the
maintainer. Kind: weaker.

**Chapter I, (11.7), p. 79.** The isomorphism is given with its formula; its naturality, which
follows from the formula, is not stated separately. This version is confirmed by the maintainer.
Kind: weaker.

**Chapter I, (11.10), p. 80 (encoding).** For `φ : G → H`, inversion converts a right
module into a left representation. The comparison with Mathlib's coinvariants model of
induction sends the generator `m ⊗ h` of `M ⊗_{RG} RH` to the class of `h ⊗ m`. Only the
induction part is stated; the restriction formula `(m, g) ↦ m F(g)` is the library
isomorphism `groupRestrictionIso`.
This encoding is confirmed by the maintainer.

**Chapter I, (11.11)(i), p. 80.** Induction and restriction preserve all colimits, in particular
direct sums. This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (11.12), pp. 80–81.** Freeness is stated for the modules `⊕_b R Hom(?, t(b))` and
`R Hom(?, y)` through their universal property; the characterization of finitely generated modules
as quotients of finitely generated free modules is not included. This version is confirmed by the
maintainer. Kind: weaker.

**Chapter I, Section 11.B, pp. 81–83.** A right `R[x]`-module, `R[x] = R Aut(x)`, is a right
module over the full subcategory `Γ_x` on `x` (whose morphisms are the automorphisms of `x` in an
EI-category), and `E_x` is induction along `Γ_x → Γ`, the description on p. 83. In (11.14) the first
case is stated for `y` not isomorphic to `x`. This encoding is confirmed by the maintainer. Kind:
encoding.

**Chapter I, (11.16), pp. 82–83.** Of (i), the statement `S_y E_x = 0` for non-isomorphic `x`
and `y` is stated; this version is confirmed by the maintainer. The diagonal isomorphism
`S_x E_x ≅ id` is stated for `y = x` only, and in (ii) compatibility with direct sums is read
as additivity (finite sums). Kind: weaker.

**Chapter I, (11.16)–(11.22), pp. 82–85.** The category is a small EI-category over a
commutative coefficient ring. The diagonal isomorphism `S_x E_x ≅ id` is natural. Finite
type allows arbitrary multiplicities at finitely many objects. For a projective module of
finite type, (11.18) gives the decomposition over any system of representatives and a finite
one over the classes of generating objects. The splitting is an existence statement.
This version is confirmed by the maintainer.

**Chapter I, (11.23)–(11.29), (11.33)–(11.37), (11.41), pp. 85–91.**
The seven groups use a commutative coefficient ring and small categories. In (11.29)
the category is EI and the summands are computed on full one-object subcategories.
The two unreduced K₀ groups are compared with `TauCeti.SplitK0`.
The Whitehead quotient in (11.27) uses both signs. In (11.33) the printed `S_x(A)` for an
`R[x]`-module `A` is read as `A`: on the one-object category of `x` every arrow is invertible,
so the splitting functor is the identity there.
This reading is confirmed by the maintainer.

**Chapter I, (11.26)–(11.29), (11.41)–(11.43), pp. 85–91 (version).** The composition
relation used for K₁ is `[g f] = [f] + [g]`; it omits the printed term `[id(F)]`, so
the classes of identities vanish (`EIKGroup.cls_identity`). With the printed relation the
assignment `(F, f) ↦ [F]` splits off a copy of `K₀(RΓ, free)`. Hence `categoryKOne` and
`categoryWhitehead` are the reduced groups `K̃₁(RΓ)` and `W̃h(RΓ)` of (11.28), and the
identity quotients of (11.28) are quotients by the trivial subgroup. The statements of
(11.29) and (11.41)–(11.43) for K₁ and Wh concern these reduced groups. This version is
confirmed by the maintainer.

**Chapter I, (11.30)–(11.32), pp. 87–88.** The external tensor product of right
modules on two small categories is evaluated objectwise on the product category.
The isomorphism for extension is natural in both inputs. In (11.31) we read `j` as the
sum of the maps induced by inclusion of the singular part in each factor, tensored
with the identity on the other factor. Its source is a binary direct sum, represented
by a product. Its image is the singular part of the tensor product, generated by
pairs of arrows with at least one non-isomorphism. For EI-categories the exact sequence
respects the actions at the pair and gives the natural isomorphism for splitting.
This reading is confirmed by the maintainer.

**Chapter I, (11.38)–(11.39), pp. 89–90.** For small categories with an EI source
and one nonzero commutative coefficient ring, `TopComb.KAdmissibleOver` uses finite
support up to isomorphism, finitely generated free modules of irreducible arrows,
and unique factorization through irreducible arrows up to isomorphism. We prove
its equivalence to `TopComb.KAdmissible`, which uses finite orbit sets and free
actions on the arrows. Restriction preserves finitely generated free modules
exactly under these conditions, including for infinite automorphism groups and
arbitrary linear bases. To compare ordinary and stabilizer-weighted orbit counts
in positive characteristic, we lift the matrix entries to a polynomial ring over
the integers and apply the Krull intersection theorem. In (11.39)(ii) the orbit
set at each source representative indexes the summands.
This convention is confirmed by the maintainer.

**Chapter I, (10.7)–(10.13), pp. 74–76.** We use compact topological groups and
compact-open spaces of equivariant maps from homogeneous spaces by closed subgroups.
The inclusion of the underlying fundamental groupoid assumes the identity is closed.
The algebraic sequences require no local connectivity assumptions. For the topological
group extension in (10.8) and the covering assertion in (10.13), we assume the mapping
space is locally path connected and semilocally simply connected. The path-class
cover is based at the indicated point and has image its path component. For (10.11)
and (10.12) we use the full mapping space as fibre, based at the indicated map, and
the opposite group to encode right precomposition. In Milnor's join model the proof
identifies the fundamental group maps of the fibre inclusion and projection with
the corresponding arrows of (10.10). It does not separately identify a degree-two
connecting homomorphism.
This encoding is confirmed by the maintainer.

**Chapter I, (10.9) and (11.40), pp. 75 and 90–91.** We use paths in compact-open
equivariant mapping spaces and endpoint-relative homotopy classes. The relation in
(10.9) concatenates with the endpoint path traced by a varying orbit map. For (11.40)
the groups may be compact topological groups charted on real normed spaces of equal
finite dimension. Invariance of domain makes the subgroup open. The proof also applies
to any closed finite-index subgroup of a compact group. It identifies the subgroup
category with its description in ambient homogeneous coordinates and counts each
restricted orbit once if it contains a point with the required stabilizer and path
in the fixed space.
This convention is confirmed by the maintainer.

**Chapter I, (11.42)–(11.43), p. 91.** For small EI-categories, restriction along
an admissible functor acts on all seven K-groups. For the Whitehead quotients the
proof uses signed permutations of orbit bases. We express both diagrams of (11.43)
as matrix formulas in splitting coordinates. The restriction entry at `(x, y)` tensors
a generator at `y` with the irreducible-arrow bimodule and applies its automorphism
on the first factor. The source of `j` in (11.31) and the diagrams of (11.43) are
readings of pp. 87 and 91; these readings are confirmed by the maintainer.

**Display I(2.13)** (weaker; encoding). Of the examples of (2.13) only the real spheres are
stated. `O(n + 1)` is `Matrix.orthogonalGroup (Fin (n + 1)) ℝ` acting on `ℝⁿ⁺¹ =
EuclideanSpace ℝ (Fin (n + 1))` by matrices; the book's `O(n)`, "an isotropy group of a unit
vector", is the isotropy group of the first unit vector `e₀`, with an isomorphism to
`Matrix.orthogonalGroup (Fin n) ℝ` (the lower right block); the isomorphism of `O(n + 1)`-spaces is
an equivariant homeomorphism `O(n + 1)/O(n + 1)_{e₀} ≅ Sⁿ` induced by `A ↦ A e₀`. The complex
spheres `U(n + 1)/U(n)`, Stiefel, Grassmann and flag manifolds are not stated.
This version is confirmed by the maintainer.

### Chapter II

**Chapter II, Section 1: relative `G`-complexes in an ambient space** (encoding). A relative
`G`-complex is a pair of subsets `(C, D)` of an ambient `G`-space whose skeleta, and `C` itself,
are closed in the ambient space, and whose colimit topology is stated with ambient closed sets
(`TopComb.RelGCWComplex`); the book's `(X, A)` is `(univ, A)`, for which the conditions are the
book's. The skeleta are indexed as in Mathlib, `skeletonLT n = X_{n-1}`, with the book's `X_n`
as `skeleton n`. The filtration is data; the cells are a proposition (`IsGCellAttachment`), as in
the book; a presentation is chosen when cells are used. This setting is confirmed by the maintainer.

**Chapter II, Section 1: cells and homotopies** (encoding). The disk `Dⁿ` is the cube
`[-1, 1]ⁿ` (the closed unit ball of the sup norm, as in Mathlib's CW complexes). A cell
`G/H × Dⁿ` is given by its closed isotropy group `H` and the map `Dⁿ → X^H` adjoint to its
characteristic map (the correspondence of p. 97 is `display_II_1_3_adjoint`), and the pushout
condition of (1.3) tests closedness on `G × Dⁿ` instead of `G/H × Dⁿ` (equivalent, `G → G/H` being
an open quotient map). In (1.3) the attaching maps are given in the same adjoint form, with `G`,
`A` and the index set in one universe. Homotopies are maps `I × X → Y`, and the homotopies of the
cells in (1.5) are given in adjoint form `I × Dⁿ → Y^{H_j}`; the condition that they map into a
subspace `B` of `Y` on the boundary is omitted, being implied by the relative condition. This
encoding is confirmed by the maintainer.

**Proposition II(1.1)** (encoding). "`(F, f)` is a relative homeomorphism" is read as: `F` maps
`X ∖ A` by an open embedding onto the complement of `J(Y)`, and `Y ∪_f X` carries the final topology
for `F` and `J`. This reading is confirmed by the maintainer.

**`G`-cofibrations, p. 96** (encoding). The test spaces are the `G`-spaces (continuous action) in
the universe of `X`, and the homotopy on `A` is a function on `I × X` of which only the values on
`I × A` matter. This encoding is confirmed by the maintainer.

**Display II(1.4), Proposition II(1.6)(i)** (stronger). `G` is any topological group (the book's
standing hypothesis is local compactness); the base `A` is assumed closed, as it is in the book's
setting by (1.1). This version is confirmed by the maintainer.

**Proposition II(1.6)(iv)** (stronger). The compact set lies in the union of `A` with finitely many
open cells. This version is confirmed by the maintainer.

**Example II(1.9)** (restricted). The intersection is stated for a nonempty family; the library form
`TopComb.RelGCWComplex.IsSubcomplex.iInter` covers every family, intersecting with `(C, D)`. This
restriction is confirmed by the maintainer.

**Proposition II(1.10)** (encoding). The union of `A_q` with the new closed cells is written
`A_q ∪ (X ∖ A)`, the same set since the attaching maps land in `A_{n-1}`. The library form
`TopComb.RelGCWComplex.attachCells` allows a relative `G`-complex `(A, D)` (stronger). This encoding
is confirmed by the maintainer.

**Proposition II(1.11), Exercise II.1.17.1** (encoding). `X/A` is `TopComb.Collapse`, collapsing
`A` to a point, with a new point when `A` is empty (the convention `X/∅ = X⁺`), and `X_n/A_n` is
the image of `X_n` in `X/A` together with the base point. The continuity of the action on `X/A` uses
that `G` is locally compact. This encoding is confirmed by the maintainer.

**Proposition II(1.12)** (encoding). The closed family is given by its two closure properties
(conjugation, larger subgroups); "`A(𝔉)` closed in `A`" is read as closed in `X`, the same since `A`
is closed. This reading is confirmed by the maintainer.

**Proposition II(1.13)** (encoding). `G ×_H Y` is `TopComb.TwistedProduct H Y`, the quotient of
`G × Y` by `(g h, y) ∼ (g, h y)`, for a closed subgroup `H` of a locally compact group `G`; for a
subset `S ⊆ Y`, `G ×_H S` is the set of classes `[g, s]`, `s ∈ S`. The cells `G ×_H E` are stated
for the presentation of the skeleta induced by the chosen cells of `Y`, with the same index set.
This encoding is confirmed by the maintainer.

**Proposition II(1.14)** (encoding). `WH = NH/H` (`NormalizerQuotient H`) acts on the space `X^H`
(`TopComb.weylAction`), and `X^H` is a `WH`-complex in this space. The library form
`TopComb.RelGCWComplex.fixedPoints` is a relative `NH`-complex inside `X`, for compact groups in
which `NH` has finitely many orbits on each `(G/K)^H`. This encoding is confirmed by the maintainer.

**Exercise II.1.17.5** (restricted). Stated for a group `H` acting on `X` and `Y` (for a subgroup
`H ⊆ G`, the restricted actions), with `A` closed, `f` continuous and the fixed point sets `X^H`,
`Y^H` closed (as they are in Hausdorff spaces). `Y^H ∪_{f^H} X^H` is the attaching space of `X^H`
along `f^H : A ∩ X^H → Y^H`, and "is obtained from" is read as: the canonical map to `(Y ∪_f X)^H`
is a homeomorphism. This restriction is confirmed by the maintainer.

**Exercise II.1.17.6** (restricted). Stated for the pushouts that attach an `H`-space `X` to `Y`
along an equivariant `f : A → Y`, `A ⊆ X` invariant (the pushouts of Section II.1), for a closed
subgroup `H` of a locally compact group `G`: `G ×_H (Y ∪_f X)` is `G`-homeomorphic to
`(G ×_H Y) ∪_{G ×_H f} (G ×_H X)`, compatibly with the maps from `G ×_H X` and `G ×_H Y`. This
restriction is confirmed by the maintainer.

**Proposition II(1.15)** (restricted). The cellular action is required to carry each open cell
onto an open cell of the same dimension (the book's condition (i) says "an open cell"; for a
homeomorphism the dimension is preserved by invariance of domain), and `X` is Hausdorff (CW
complexes in Mathlib are subsets of a Hausdorff space for these results). This reading is confirmed
by the maintainer.

**Proposition II(1.16)** (stronger). Stated for relative `G`-complexes. This version is confirmed by
the maintainer.

**Chapter II, Section 2: groups** (stronger). `G` is any topological group in (2.1) and (2.4)–(2.7)
(the book's proofs pass through fixed point sets with (1.14), for compact Lie groups); `H` in
(2.4) is any subgroup. Homotopies are parametrized as `I × X`; in (2.5) the maps `h` and `k` are
functions on `I × X` and `X`, continuous and equivariant on `X × 0 ∪ A × I` and `A`. This version is
confirmed by the maintainer.

**Chapter II, Section 2: connectivity** (encoding). An `n`-connected pair is defined by the
condition on maps `(Dᵠ, S^{q-1}) → (Y, B)`, `q ≤ n`, that the book states as equivalent on p. 104;
an `n`-connected map is one that is `n`-connected in the sense of homotopy groups (TauCeti's
`ContinuousMap.IsNConnected`: `π_0` onto and `π_q` injective for `q < n`, onto for `q ≤ n`), the
characterization on pp. 104–105. A `ν`-equivalence asks this of `f^H` for the closed subgroups
`H`, and `Dim(X, A) ≤ ν` (`< ν`) asks that every point of an open `n`-cell have an isotropy group
`H` with `n ≤ ν(H)` (`n < ν(H)`); `ν` need not be invariant under conjugation. This encoding is
confirmed by the maintainer.

**Theorem II(2.1)** (encoding). "`H_1` cellular" is `H_1(X_n) ⊆ Y_n` for all `n`; `Y` may be a
relative `G`-complex in the library form `TopComb.RelGCWComplex.exists_cellular_homotopy`. This
encoding is confirmed by the maintainer.

**Proposition II(2.6)** (encoding). `[X, Y]_G` is the quotient of the `G`-maps by `G`-homotopy
(`TopComb.GHomotopySet`), and the two claims are stated as implications from `Dim X ≤ ν` and
`Dim X < ν`. This encoding is confirmed by the maintainer.

**Proposition II(2.7)** (stronger). The hypothesis is asked for the closed subgroups `H`; a
`G`-homotopy equivalence is a `G`-map `g : Z → Y` with `g f` and `f g` `G`-homotopic to the
identities. This version is confirmed by the maintainer.

**Exercise II.2.11.1** (restricted). The non-equivariant (2.5) is stated for one cell
`(Dᵠ, S^{q-1})`, `q ≤ n`, the case used in the proof of (2.5). This restriction is confirmed by the
maintainer.

**Exercise II.1.17.2 and II(3.1)–(3.5), pp. 103, 111–113.** For a compact group
acting on a Hausdorff space, the full orbit pair has a relative CW structure with
skeleta the images of the original skeleta. For (3.1)–(3.5) we allow compact locally
path-connected groups, including compact Lie groups. We form the chains of the
original pair from `Hₙ(Xₙ, Xₙ₋₁; ℤ)`. Translation acts through `G/G₀` by homotopy
invariance. Excision and iterated suspension identify each chain group with the
free abelian group on the path components of the family of disk labels `∐ⱼ G/Hⱼ`.
Projection to `X/G₀` preserves these labels up to path components and induces the
chain isomorphism in (3.4). Its pullback on cohomology is the inverse comparison.
The comparison allows arbitrary isotropy. For an action free off the base the
quotient action is free off its base, and cochains are functions on the original
equivariant cells. The library works over any commutative ring and allows an open
path-connected normal subgroup with Hausdorff orbit space.
This version is confirmed by the maintainer.

**Exercise II.1.17.3, p. 103.** The base of a relative `G`-complex is a
`G`-cofibration and a retract of an invariant open neighbourhood. This part uses
the homotopy extension property with no finiteness or separation hypothesis.
Normality and the strong deformation retraction onto the base within a single
open neighbourhood are still open.
This convention is confirmed by the maintainer.

**Chapter II, Section 3, later results (restricted).** The product formulas (3.6)–(3.7)
and the interval product of (3.8) are stated for spaces, without a group. From the
cellular suspension of (3.8)–(3.9) on, `G` is a discrete group (the book: a compact Lie
group), so `G₀ = 1` and the coefficients are `ℤG`-modules (`Rep ℤ G`). We state freeness
and connectivity hypotheses at the individual results. This restriction to discrete groups
is confirmed by the maintainer.

**Chapter II, Section 3: cellular chains** (encoding). The cellular chains are those of the
classical CW structure with the ordinary cells `(j, gH_j)` and the same skeleta
(`TopComb.RelGCWComplex.toRelCWComplex`, `coe_skeletonLT_toRelCWComplex`); `Cₙ(X, A)` is the
relative singular homology of the classical skeletal pair, which (3.1) identifies with
`(Xₙ, Xₙ₋₁)`. A cellular map in (3.5) is an equivariant map `C → C'` carrying each skeleton into the
corresponding skeleton (`RelGCWComplex.CellularGMap`); (3.5) is stated as the formula of the
induced map of cochains. "Vanishing above the cellular dimension" (p. 113) is stated for each
dimension without cells. These readings are confirmed by the maintainer.

**Displays II(3.6)–(3.7), pp. 113–114.** For arbitrary subsets `A ⊆ X` and
`B ⊆ Y`, set `D = A × Y ∪ X × B`. The singular shuffle product descends to
`H_p(X, A; R) ⊗ H_q(Y, B; S) → H_{p+q}(X × Y, D; R ⊗ S)`. Coefficients belong
to an abelian monoidal category where the tensor product is additive and
preserves coproducts and coequalizers in each variable, for example modules
over a commutative ring. In `H(D)` the signed sum of the two face products
represents the boundary. In `H(D, A × B)` the terms give separate classes
`∂x × y` and `(−1)ᵖ x × ∂y`, included from the faces. For `F ⊆ B`,
(3.7) uses the connecting map of `(X × Y, D, A × Y ∪ X × F)`, giving
`(−1)ᵖ x × ∂y` by inclusion from `(X, A) × (B, F)`. No excision hypothesis
on the faces is needed.
This convention is confirmed by the maintainer.

**Display II(3.8), p. 114.** For spaces in `Type` and the monoidal
coefficients of the product formulas, multiplication by the class of the
identity path of the interval agrees on relative homology with the prism
suspension. We take the first coefficient to be the tensor unit and use
the left unitor to identify the product coefficient with the second
coefficient. The identity path has boundary the top vertex minus the bottom
vertex. Modulo the bottom and sides, the boundary of its product induces
the inclusion of the top face. The connecting map of this triple is an
isomorphism, which determines the map on homology. For discrete groups,
the underlying map of the equivariant cellular suspension is therefore the
external product followed by inclusion into the skeletal pair.
This convention is confirmed by the maintainer.

**II(3.8)–(3.9), p. 114, signs.** In the interval case the prism operator gives `∂(z × c) = i₁ c − i₀ c − z × ∂c`.
The comparison with the shuffle product is on homology and cellular chains.
For discrete `G`, the signed map `(-1)ⁿ i_* σ_z` is an equivariant isomorphism of
cellular chains commuting with differentials. Precomposition with its inverse
gives (3.9) for coefficients in a representation of `G` over a commutative ring.
This convention is confirmed by the maintainer.

**Display II(3.11) and Lemma II(3.12)** (weaker; encoding). The obstruction cochain is
`h_* ∂ : Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Y)` with values in the representation `Hₙ(Y; ℤ)`, the homological form
of the book's `h_* ∂ ρ⁻¹` with values in `πₙ Y` (they agree through the Hurewicz isomorphism for
`(n − 1)`-connected `n`-simple `Y`). The `G`-map `h : Xₙ → Y` is a map on the subspace `Xₙ`
(`RelGCWComplex.SkeletonGMap`), not a homotopy class. The exactness in (3.11) is stated with the
restrictions of the next paragraph; the cellular description on p. 116 is stated with the
attaching map
of an ordinary cell and the generator of `Hₙ(Sⁿ)`. These readings are confirmed by the maintainer.

**Display II(3.11), exactness** (restricted). The exactness of (3.11), `h` extends over `Xₙ₊₁` if
and only if `c^{n+1}(h) = 0`, is stated for `n ≥ 2`, a target `Y` with `πₖ(Y, y₀) = 0` for `k < n`
(so `Y` is `(n − 1)`-connected, and `Hₙ(Y)` is `πₙ Y` by the Hurewicz theorem), and a complex whose
`(n + 1)`-cells are free (the book assumes free action on `X ∖ A` throughout); `n` is written
`m + 2`. The book's (3.11) is for `n ≥ 1` and path-connected `n`-simple `Y`. The extension is a
`G`-map on `Xₙ₊₁` restricting to `h` on `Xₙ`. Naturality in the complex is stated for cellular
`G`-maps `f : (X', A') → (X, A)` as `c^{n+1}(h f) = c^{n+1}(h) ∘ f_♯`.
This version is confirmed by the maintainer.

**II(3.10), (3.13)–(3.17), pp. 115–120.** The cochains use `Hₙ(Y; ℤ)`. The obstruction
class is well defined on the restriction image, natural in both variables and zero on further
restrictions. For the converse in (3.10) we assume `n ≥ 2`, a nonempty `(n − 1)`-connected
target and free `n`- and `(n + 1)`-cells. The cellular boundary is arbitrary. On free `n`-cells,
one can realize any difference cochain while keeping the lower homotopy prescribed.
This uses the Hurewicz theorem on a disk followed by homotopy extension. The difference cochain uses an
arbitrary homotopy on the lower skeleton. With `∂z = [1] − [0]` it is the negative pullback of
the cylinder obstruction, that is, the cochain of p. 117 with the opposite sign, so
`δd = c(h₀) − c(h₁)` as printed in (3.14). `difference_II_3_suspension` applies to maps defined
on the whole of `∂I × X`, so both end maps extend over `X`. For (3.15) we assume
free relative cells and a nonempty target connected through degree `n − 1`. The primary
obstruction is invariant under homotopies of the base map. Its vanishing is equivalent to
extension to the `(n + 1)`-skeleton. With these same hypotheses, (3.16) gives a difference
class for two extendable maps with a prescribed homotopy on the base. It vanishes exactly
when this homotopy extends between them on the `n`-skeleton. In (3.17) a chosen reference
map identifies relative homotopy classes with degree-`n` cohomology in dimension at most
`n`. With higher cells we classify relative homotopy classes on the `n`-skeleton that
extend to the next skeleton. In (3.16) and (3.17) the class is the difference
normalized as in (3.14), which is `(−1)ⁿ⁺¹` times the printed `σ⁻¹γ(F)`; none of these
statements depends on the sign. In (3.13)(iv) and (3.16)(iv) the end map of the prescribed
homotopy is the restriction of a given `G`-map on `Xₙ`, and the realized map agrees with
that map on `Xₙ₋₁`.
This version is confirmed by the maintainer.

**II(3.18)–(3.20), p. 121.** For `n ≥ 2` and an `(n − 1)`-connected target,
`TopComb.Fundamental.fundamentalClass` is the unique class in `Hⁿ(Y; πₙ(Y, y))`
whose Kronecker evaluation is the inverse Hurewicz isomorphism. For a relative
`G`-complex with trivial group, an isomorphism of coefficient groups gives an additive
equivalence between cellular and singular cohomology on the entire pair in degrees at
least two. For discrete groups we forget the action before evaluating in ordinary singular
cohomology. With free relative cells the primary obstruction maps to `δ(f^*ι)`. In the
ordinary case its vanishing is equivalent to extension over the `(n + 1)`-skeleton.
This convention is confirmed by the maintainer.

**II(3.19)–(3.20), p. 121, normalization.** For (3.19) the two maps on the whole complex come with a homotopy on the
`(n − 1)`-skeleton. In absolute cohomology the signed suspension of (3.9) gives
`(−1)ⁿ (f₁^*ι − f₀^*ι)`. The difference normalized as in (3.14) gives `f₀^*ι − f₁^*ι`.
In (3.20) ordinary maps from a CW complex of dimension at most `n` are homotopic
exactly when their pullbacks of `ι` agree. Choosing `πₙ(Y, y) ≅ ℤ` gives degree in
`Hⁿ(X; ℤ)`. No finiteness condition on the number of cells is needed.
This convention is confirmed by the maintainer.

**Lemma II(4.5)** (encoding). A `ℤW`-module is an abelian group with a distributive action of the
finite group `W`; `Hom` and `Hom_W` are the additive and the equivariant additive maps. In (ii) the
free `ℤW`-module is given by a `ℤ`-basis indexed by `W × ι` on which `W` acts by left multiplication
on the first index. Part (i) is stated pointwise. This encoding is confirmed by the maintainer.

**II(5.4)–(5.5), (5.7)–(5.12), pp. 134–136.** We use the continuous
representation ring of any compact group. The character of the alternating
exterior sum is `det(1 − ρ(g))`. Character injectivity proves (5.5) in the
ring itself. On virtual classes we use formal power series. Evaluation of a
quotient at `g` is independent of its presentation when the denominator is
nonzero. This holds for the moving summands of the restrictions to the
closure of the powers of `g`, giving the division step of (5.7).
This version is confirmed by the maintainer.

**II(5.10), p. 136, integrality.** For finite groups, `number V W C` computes `n(V − W, C)` directly from these
moving summands. The proof of (5.10) uses products of coprime Adams transforms
for rationality. Equality of fixed dimensions for all `D ≤ C` implies
integrality by divisibility of the exterior classes on `C`, without a choice
of character exponents or a matching of summands. The printed hypothesis
`dim V_C ≤ dim W_C` alone does not give integrality; see the example under
Lemma II(5.10) below.
This version is confirmed by the maintainer.

**II(5.9), (5.11) and (5.12), pp. 135–136, conditional.** The degree congruences use `DegreeEquation`, the character identity (5.3)
after substituting (5.6). Given this identity we obtain (5.9), the exact
quotient in (5.11), and the modulus of (5.12) for zero underlying degree and
`l` additional moving complex dimensions. Deriving the identity from an
equivariant sphere map via Bott periodicity remains open.
This version is confirmed by the maintainer.

**Display II(5.8)** (encoding). `a` is a class function `G → ℂ` (the book: an element of `R(G)`,
viewed as a character; stronger). The sum runs over all conjugacy classes `(C)` of subgroups,
with a chosen representative `C`; the classes of noncyclic subgroups contribute `0`, since they
have no generators. `|G| |NC|⁻¹` is the quotient `|G| / |NC|` in `ℂ`. The equation
`Σ_g a(g) = |G| dim a^G` before (5.8) is stated for the character of a finite-dimensional complex
representation. This encoding is confirmed by the maintainer.

**Lemma II(5.10)** (restricted; encoding). The cyclic group `C` of order `c` is given through a
primitive `c`-th root of unity `ζ` (any one; the values of the characters at a generator `γ`) and
the summands `V_i`, `W_j` of `V_C`, `W_C` through exponents, `V_i(γ) = ζ^{a i}`, with `c ∤ a i`
(nontrivial); `n(V − W, C)` is the sum over `k ∈ (ℤ/c)ˣ` of
`∏_j (1 − ζ^{k b j}) / ∏_i (1 − ζ^{k a i})` (`TopComb.degreeSum`). The rationality and the value
`1` for the trivial group are as printed. The integrality is stated under the hypothesis that each
`V_i` has a power `W_{σ i}` among the `W_j`, for an injective `σ`; this implies
`dim V_C ≤ dim W_C`, and it holds when `dim V^D = dim W^D` for all subgroups `D ⊆ C`, the case in
which (5.10) is applied in (5.14). With the hypothesis `dim V_C ≤ dim W_C` alone the sum need not be
an integer: for `C = ℤ/6`, `V_C` the character of order `2` and `W_C` one of order `3`,
`n(V − W, C) = (1 − ω)/2 + (1 − ω̄)/2 = 3/2` (`ω = e^{2πi/3}`). This reading is confirmed by the
maintainer.

**II(5.16), p. 137.** The real representations may be continuous representations
of any compact connected abelian group. We compare their fixed dimensions on closed
subgroups. A torus needs only the finite subgroups. The proof counts the complex
weights trivial on each subgroup by Haar integration. Inverting these counts on the
finite set of kernels recovers the multiplicities up to complex conjugation, which
determines the real character.
This version is confirmed by the maintainer.

**Display II(6.10)** (stronger; encoding). `G` is any group acting on `A` by homeomorphisms and `H`
any subgroup (the book: `G` finite). `Top_H(G, B)` is `TopComb.Coinduced H B` with the topology of
pointwise convergence (for finite `G` the product topology), pointed by the constant map at the
base point of `B`, which is fixed by `H`; the base point of `A` is fixed by `G`. `[X, Y]^G_0` is the
set of pointed `G`-maps up to homotopy through pointed `G`-maps (`TopComb.PointedGHomotopySet`). The
bijection is stated with the formula `a ↦ (g ↦ f(g a))` for the image of the class of `f`. This
version is confirmed by the maintainer.

**II(6.1) (stronger).** The lemma is stated for complex `G`-modules of a compact Lie group; it is
proved for finite-dimensional complex representations of any monoid `G`, with no topology on `G`.
"`G`-homotopic as isomorphisms" is a continuous `H : I × U → V` from `f₀` to `f₁` with every
`H(t, -)` a `G`-equivariant linear isomorphism. This version is confirmed by the maintainer.

**II(8.6): `G`-ENRs and `G`-modules (encoding).** `G` is a compact topological group. A `G`-ENR
is `TopComb.IsOrthogonalNeighborhoodRetract G X` (an equivariant retract of an invariant open set
of a continuous orthogonal representation on some `ℝᵐ`), and the `G`-module `W` is a continuous
orthogonal representation `ρ' : G → O(k)` on `ℝᵏ`; the book's `G`-modules in §8 are complex
representations. The conclusion gives the invariant open neighbourhood and the equivariant
retraction onto `i X` explicitly. This encoding is confirmed by the maintainer.

**II(9.10)–(9.13): simplicial complexes and coefficient rings (restricted).** The `G`-complexes
`(X, A)` are regular simplicial `G`-complexes `(K, L)` (`TopComb.Smith.IsRegularAction`) with
simplicial homology, and the coefficient group `K` is a commutative ring `R` (homology with
coefficients in `R`); in (9.13), "multiplication by `|G|` is an isomorphism on `K`" is
`IsUnit (|G| : R)`. The transfer `p^!` is the chain-level transfer of Bredon III.2 (the
elementary derivation the book recommends on p. 166), not the Mackey structure (9.6) of Bredon
homology, which is not formalized. The cohomology form of (9.13) (p. 166, "analogous dual results")
is `proposition_II_9_13_cohomology`. This restriction is confirmed by the maintainer.

**II(9.13): "inverse isomorphisms" (encoding).** The statement gives that `p_*` on
`H_*(X, A)^G` and `p^!` into `H_*(X, A)^G` are bijective, with `p_* p^! = |G|` and
`p^! p_* = |G|` on the invariants (`(9.10)` and the line before (9.13)), so that `p_*` and
`|G|⁻¹ p^!` are mutually inverse. This encoding is confirmed by the maintainer.

**II(9.8) (encoding).** `M(S) = Abb(S/G, K)` is the group of functions on
`MulAction.orbitRel.Quotient G S.V`; the quotient `|C| / |f C|` is natural-number division, exact
because every fibre of `C → f C` has `|C| / |f C|` points. This encoding is confirmed by the
maintainer.

**II(10.1)–(10.3), pp. 168–169.** The generalized definition uses conditions
(i)–(iii). `HomotopyRep.Geometric` adds the covering dimension condition (iv),
as on p. 171. `HomotopyRep.Ordinary` also imposes (v) and (vi). We write `d H`
for the index in `X^H ≃ S^{d(H)−1}`, including `d H = 0` for the empty fixed space.
The signed dimension on p. 171 is `HomotopyRep.sphereDim d H = d H − 1`.
The dimension function is specified on closed subgroups and proved invariant under
conjugacy and equivariant homotopy equivalence. We do not impose a topology on
the conjugacy classes. For a compact Lie group acting on a linear sphere we prove
(ii)–(iv). Condition (v) holds for linear spheres of any group. We prove (vi)
for finite groups in Exercise 3 of (10.28); the exercise's remark that these properties
need not hold for non-finite groups concerns (vi).
This version is confirmed by the maintainer.

**II(10.9), (10.12)–(10.14), pp. 170–172.** We take the dimension homomorphism
on the real representation ring. On linear spheres equality of dimensions for
comparable subgroups gives equality of the fixed sets. Their pointwise stabilizer
in the representation is the largest overgroup preserving this dimension.
Its realization as a stabilizer on the sphere assumes a nonzero fixed subspace
and finitely many stabilizers in the representation.
This convention is confirmed by the maintainer.

### Chapter III

**Chapter III: the setting of the Smith theorems (encoding).** (4.10), (4.16)(i), (4.21)–(4.23),
(4.30), (6.7), (6.12) and the statements of p. 207 are stated for finitistic paracompact Hausdorff
`G`-spaces with Čech cohomology instead of finite-dimensional `G`-complexes of finite orbit type
with singular cohomology (see "Setting" under Chapter III). A `K`-cohomology sphere or disk (4.21)
is defined by the ranks of Čech cohomology with coefficients `K = 𝔽_p` or `ℚ`; the sphere of
dimension `r = −1` is the empty set. This setting is confirmed by the maintainer.

**Chapter III, Section 1: discrete groups and single spaces (restricted).** (1.1)–(1.16) are stated
for a discrete group `G` (the book: a compact Lie group) and, except (1.4), for single `G`-spaces
(the book: pairs `(X, A)`). In (1.4), `A` is a `G`-invariant subset of `X`, and the statement
includes that `A_G` is a subspace of `X_G`. (1.8) is stated for `L` a subgroup of `K`, with
`res^G_L` the restriction along the composite inclusion `L → K → G`. (1.11) assumes a free action
whose orbit map is a quotient covering map (the book: a numerable free `G`-space), takes
coefficients in a field, and does not include the comparison of the module structures with the
classifying map `X/G → BG`. (1.15) assumes `H*(X)` free in each degree and gives the extension
degree by degree. (1.12) and (1.13) take coefficients in a commutative ring `k` (the book: a
principal ideal domain `R`), and `φ_t` is stated on each summand `Hᵖ(BG) ⊗ H^q(X)` of the graded
tensor product. The Künneth formula for trivial actions (p. 180) is stated for a finite group `G`
and a field `k` as the bijectivity of `⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`; the
statement that it is an isomorphism of `H*(BG)`-algebras is not included. This setting is confirmed
by the maintainer.

**(1.9) (restricted).** For a discrete group `G` and coefficients in a field `k` (the module
property for every `k`-module `M`); `G ×_K X` is `TopComb.TwistedProduct K X`. The isomorphism
`H*_G(G ×_K X; k) ≅ H*_K(X; k)` is the pullback along `EK ×_K X → EG ×_G (G ×_K X)`,
`[e, x] ↦ [e, [1, x]]`, the composite of the book's homeomorphism `EG ×_K X ≅ EG ×_G (G ×_K X)`
with the map `EK ×_K X → EG ×_K X` that identifies `EG` as a model of `EK`; the latter induces
isomorphisms because both are Cartan–Borel projections of `EG ×_K (EK × X)` with contractible
fibres.
This version is confirmed by the maintainer.

**(1.10) (restricted).** For a discrete group `G`, a complex representation `V` of dimension
`n ≥ 1` (any linear action on a finite-dimensional complex vector space; the book: a unitary
representation) and coefficients a module over a field. The pair is `(V × X, V₀ × X)`,
`V₀ = V ∖ {0}`, in place of the disc and sphere pair `(DV × X, SV × X)`, and the degree is written
`dim_ℝ V`, with `dim_ℝ V = 2n` as part of the statement. The statement is the existence of a class
`t` for which `a ↦ pr^*a ⌣ t` is bijective in every degree; `t` is a Thom class of the complex
vector bundle `EG ×_G (V × X) → X_G` with its canonical orientation. The proof does not use finite
skeleta of `EG`: the Thom isomorphism holds over every finite union of trivializing sets by
Mayer–Vietoris, and over a field cohomology of the directed union `X_G` of these sets is the limit
of their cohomology. This restriction is confirmed by the maintainer.

**(1.5) (weaker).** Only the `H*(BG)`-module structure of `H*_G(X, A)` is stated, for a
`G`-invariant subset `A`: `x y = p_X^*(x) ⌣ y`, the unit of `H⁰(BG; k)` acts as the identity, and
`x (x' y) = (x x') y`. The product pairing `H*_G(X, A) ⊗ H*_G(X, B) → H*_G(X, A ∪ B)` for a triad
is not stated.
This version is confirmed by the maintainer.

**(1.14) (restricted).** For a discrete group `G`, coefficients in a field `k` (the book: a
principal ideal domain `R`) and a single `G`-space `X` (the book: a pair `(X, A)`); the hypothesis
is that `H^q(X; k)` is finite dimensional in each degree (the book: `H*(X, A)` finitely generated
free). The statement is the bijectivity of `⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`,
`u ⊗ v ↦ p_X^*(u) ⌣ t(v)`, in every degree `n`. The proof does not use finite skeleta of `EG`: the
bundle `X_G → BG` is a product over the sheets of the covering `EG → BG`, the Leray–Hirsch map is
bijective over every finite union of such sets by Mayer–Vietoris, and over a field cohomology of
`BG` and of `X_G` is the limit over these finite unions.
This version is confirmed by the maintainer.

**(2.4) (encoding).** `t` is any nonzero class of `H²(Bℤ/p; 𝔽_p)` (a one-dimensional space), not
the reduction of the first Chern class; the lemma is stated for every prime `p`, with the product
`t ⌣ x`. This encoding is confirmed by the maintainer.

**(2.5) (encoding).** The ring structure is stated by generators: for any nonzero `t ∈ H²` and
`s ∈ H¹`, `H²ⁱ` is spanned by `tⁱ ≠ 0` and `H²ⁱ⁺¹` by `tⁱ ⌣ s ≠ 0`, and `s ⌣ s = 0`
(`p ≠ 2`); for `p = 2`, `Hⁿ` is spanned by `sⁿ ≠ 0` for the nonzero `s ∈ H¹`. These determine
the products, so this is `ℤ/p[t] ⊗ Λ[s]` resp. `ℤ/2[s]`; an isomorphism of graded rings is not
stated. This encoding is confirmed by the maintainer.

**(2.6) (encoding).** `Q(4k)` is Mathlib's `QuaternionGroup k` (`k ≥ 1`) with `x = a 1`,
`y = xa 0`; the statement gives the relations `xᵏ = y²`, `x y x = y`, the order `2k` of `x`, the
order `4k` of `Q` and the normal form `xᵐ yⁿ`, not that these relations present the group. The
embedding sends `x` to `e^{πi/k}`, an element of order `2k`, as required by `xᵏ = y² = j² = −1`
(the printed formula reads `e^{2πi/k}`). The parenthetical remark that the embedding is a faithful
irreducible representation is not included. This reading is confirmed by the maintainer.

**(3.1) (restricted).** Stated over a commutative ring `R` (the book: the graded ring
`H*(BG)` acting through a central multiplicative set); in (iii) the colimits are direct limits of
directed systems of modules. This restriction is confirmed by the maintainer.

**(3.4) (restricted).** The classes have one common degree. This restriction is confirmed by the
maintainer.

**(3.2), (3.3) (restricted).** For a discrete group `G` and `S` a multiplicative set of homogeneous
classes of `H*(BG; k)` over a commutative ring `k` (containing `1` and closed under cup products),
acting on `H*_G(X; M)` by `s y = p_X^*(s) ⌣ y`. `𝔉(S)` uses `H*(BG) → H*_G(G/H)` with `G/H`
discrete. A space of finite `S`-type has a finite open invariant cover `(U j)` with equivariant maps
`U j → G/H j`, `H j ∈ 𝔉(S)` (the book: a numerable finite-dimensional `G`-cover with finitely
many `H j`, which the proof of (3.3) reduces to a finite cover by I(6.12)). (3.3) is stated as the
existence of one `s ∈ S` annihilating every class of `H*_G(X; M)`, which gives `S⁻¹H*_G(X) = 0`.
This version is confirmed by the maintainer.

**III(3.2)–(3.3), pp. 190–191, numerable versions.** For a discrete group, `𝔉(S)` uses the maps
`H*(BG) → H*_G(G/H)` with discrete orbits. The numerable version uses a
partition of unity of bounded order on the orbit space and finitely many target
orbits. Open sets in the same disjoint family with a common target admit a single
equivariant map to that orbit. This gives a finite invariant open cover and a
single denominator that kills every cohomology class. For finite groups on
paracompact Hausdorff spaces we prove equivalence of the two cover conditions.
This version is confirmed by the maintainer.

**(3.5), (3.6) (encoding).** Tautness (3.5) is stated in the absolute form: the canonical map
`colim_V H*_G(V; M) → H*_G(A; M)` over the open invariant neighbourhoods `V` of `A` is bijective,
written elementwise (every class of `A` extends to some `V`; a class of `V` vanishing on `A`
vanishes on a smaller `V'`); the book uses `colim_V H*_G(X, V) → H*_G(X, A)`. The isomorphism
`S⁻¹H*_G(X) ≅ S⁻¹H*_G(A)` of (3.6) is stated elementwise (`TopComb.IsBorelLocalIso`): the kernel of
`H*_G(X; M) → H*_G(A; M)` is `S`-torsion, and for every class `y` of `A` some `s y`, `s ∈ S`, lies
in the image; for central `S` this is the bijectivity of the localized map. (3.6) is stated for a
discrete group `G` with the hypotheses of (3.2), (3.3); the proof replaces the excision (3.7) by a
relative cup product (injectivity) and a Mayer–Vietoris extension (surjectivity) on the open cover
of `X_G` by `V_G` and `(X ∖ A)_G`.
This encoding is confirmed by the maintainer.

**III(3.7)–(3.8) and Exercises 1–2 of (3.15), pp. 192–197.** Excision is an
isomorphism before localization. We prove localization for bounded-dimensional
relative complexes of discrete groups with finitely many isotropy labels.
Neither the number of cells nor the size of the base is bounded. For finite
groups we also treat finitistic paracompact Hausdorff spaces with taut closed
subspaces. We apply the orbit-cover argument on closed subsets away from each
neighbourhood of the subspace. Finitisticity of the complement is unnecessary.
Of Exercise 1 we prove the step used for Exercise 2: a finitistic orbit space with all
isotropy groups in `𝔉(S)` gives finite `S`-type. The printed criteria for
`G`-finitisticity are not stated.
This convention is confirmed by the maintainer.

**III(3.10), p. 194.** We use singular Borel cohomology over a field and finite-dimensional
complex representations of discrete groups. The graph of a nowhere-zero equivariant
map splits the projection from the punctured representation times the space. This
makes the Euler class vanish for every relative input class, in particular a Thom class.
This version is confirmed by the maintainer.

**III(3.13)–(3.14), p. 196.** We invert products of character classes for finite
elementary abelian groups, on finitistic paracompact Hausdorff spaces. The localization
theorem (3.13) assumes that the fixed set `X^G` is Borel taut. The fixed-point, section
and injectivity criteria of (3.14) need no tautness assumption.
This convention is confirmed by the maintainer.

**(4.1) (encoding).** "`H*(BH; M) = 0`" is read as the vanishing of the reduced cohomology,
`Hⁱ(BH; M) = 0` for `i > 0`. This reading is confirmed by the maintainer.

**(4.2) (restricted).** For `G = ℤ/p`, coefficients an `𝔽_p`-module `M`, and `S` the
multiplicative set generated by a nonzero `t ∈ H²(BG; 𝔽_p)` (the book: `G = ℤ/m`, any abelian
group `M`, `t` the reduction of a generator of `H²(BS¹; ℤ)`). The statement is `𝔉(S) = {1}`, so
`FX = X^G`, and the localization isomorphism of (3.6) for `X^G ⊆ X`, for a Hausdorff `G`-space `X`
with `X^G` taut and `X ∖ X^G` of finite `S`-type (the book: pairs of finite-dimensional
`G`-complexes of finite orbit type).
This version is confirmed by the maintainer.

**(4.4) (restricted).** For a discrete group `G` and any complex representation `V` with
`dim_ℝ V = r ≥ 2` (the book: `G ⊆ S¹`, `V = ℂ`, `r = 2`), with coefficients a module over a field,
`V₀ = V ∖ {0}` in place of the unit sphere `SV`, and the Euler class `e ∈ Hʳ_G(X; k)` of the
bundle `EG ×_G (V × X) → X_G` (the restriction of the Thom class of (1.10) to the zero section) in
place of `t ∈ H²(BG)` acting through `p_X^*`; the identification `e = p_X^* t` is not included. The
map `H^{r+1}_G(X × SV) → H^r_G(X)` is the connecting map of the pair `(V × X, V₀ × X)` followed by
the inverse of the Thom isomorphism; exactness is stated at `Hᵖ_G(X)` and at `Hᵖ⁺ʳ_G(X)` (the
library also has exactness at `Hᵖ⁺ʳ_G(X × V₀)`). This restriction is confirmed by the maintainer.

**(4.5) (restricted).** For `G = ℤ/m` only (the book: also `G = S¹`), for a locally compact
Hausdorff `G`-space `X`, with coefficients in a field. This restriction is confirmed by the
maintainer.

**(4.6) (encoding).** With singular cohomology and constant coefficients, vanishing on
`X` above degree `n` gives vanishing on `(X × S¹)/G` above degree `n + 1` for `G = ℤ/m`
and above degree `n` for the circle. The finite case uses a mapping torus presentation.
This encoding is confirmed by the maintainer.

**(4.3), (4.7)–(4.9) (restricted, encoding).** These statements use single spaces, `G = ℤ/p`
and coefficients in `𝔽_p`. Multiplication by any nonzero `t ∈ H²(BG)` is left cup product
by its pullback to `X_G`. The degree-`r` part of localization is the direct limit along these
maps starting in degree `r`. As in (4.2), (4.9) assumes a Hausdorff space, tautness of the
fixed point set and finite `S`-type of its complement for `S` the powers of `t`.
This version is confirmed by the maintainer.

**(4.10)–(4.17), (4.20), cyclic Borel cohomology.** These versions concern single spaces
with `G = ℤ/p` and `K = 𝔽_p`. For restriction to fixed points we use the tautness and
finite-type hypotheses of (4.9). The evaluation `η` sends the degree-two generator to one.
It sends the degree-one generator to zero for odd primes and to one at two. Total cohomology
is the direct sum over the degrees. The quotient by the balancing relations gives the
specialization in (4.15). On a homogeneous class the map restricts to the fixed points
and evaluates the `BG` factor. It is natural and linear, graded by parity at odd primes
and trivially graded at two. The multiplicative structure on the specialized algebra is open.
This convention is confirmed by the maintainer.

**(4.16), equality criteria.** Under bounded, degreewise finite-dimensional cohomology, equality in (4.16)(i) is
equivalent to maximal dimension in all degrees above the bound, to surjectivity onto the
fibre, and to trivial action on cohomology together with degeneration at the second page.
For the last criterion we construct the pages and differentials using the periodic cyclic
resolution on cochains of `EG × X`. The initial edge is the invariant subspace and the
limiting edge is the image of pullback along the covering. The comparison with a separate
Serre spectral sequence is open. In (4.17) each Borel Betti number is bounded by the sum
of the invariant dimensions, in turn bounded by the ordinary Betti sum. In (4.20) the
degreewise Leray–Hirsch maps give a graded linear comparison of total ordinary cohomology,
natural for equivariant maps preserving the chosen lifts.
This convention is confirmed by the maintainer.

**III(4.18)–(4.19), p. 201, circle case.** We use singular cohomology over
any field and form both Borel spaces using Milnor’s countable join.
For (4.18) we assume degreewise finite-dimensional ordinary relative
cohomology of `(X,A)`. Neither absolute cohomology group needs to be finite
dimensional, and `A` can be any invariant subspace. We compare the Thom
sequences of the associated complex line over the two Borel spaces.
The kernel of restriction in degree `n` and the cokernel in degree
`n − 1` together account for the relative group in degree `n`. A path in
the circle gives a homotopy of pairs, so the invariant and ordinary upper
bounds agree. For (4.19) the projection to the fixed pair splits the two
Thom sequences compatibly, giving equality under the same finiteness
assumption on the fixed pair.
This convention is confirmed by the maintainer.

**(4.19) (restricted).** For `p ≠ 0` and single spaces (`A = ∅`); the formula
`dim Hᵏ_G(F) = ∑_{i ≤ k} dim Hⁱ(F)` is stated in every degree `k`, for any space `F` with the
trivial action and `Hⁱ(F; 𝔽_p)` finite-dimensional for `i ≤ k`. This restriction is confirmed by the
maintainer.

**(4.10) (restricted).** For `G = ℤ/p` with coefficients an `𝔽_p`-module, and for `G = S¹` with
coefficients a module over a `ℚ`-algebra, where `F = X^G`. This restriction is confirmed by the
maintainer.

**(4.16)(i) (stronger).** For `G = ℤ/p`: the inequality holds in `ℕ∞` without the finiteness
hypothesis. This version is confirmed by the maintainer.

**(4.22), (4.23) (stronger).** For `p ≠ 0` they are stated for a finite `p`-group (the book:
`ℤ/p`), which also gives (4.30). For `p = 0` the circle acts with finitely many orbit types and a
finitistic orbit space; (4.30) for tori uses `TopComb.Cech.TorusFinitistic`. This version is
confirmed by the maintainer.

**III(4.24)–(4.29), pp. 203–204.** These results use singular cohomology over
`𝔽_p` for `G = ℤ/p`, with `p` prime. For a nonempty fixed set,
`TopComb.BorelEuler.SphereAction` assumes a Hausdorff space, the cohomology sphere
conditions on both `X` and `X^G`, Borel tautness of `X^G` and finite `S`-type of its
complement for the powers of a nonzero degree-two class. The fixed sphere condition
here is a hypothesis independent of the Čech cohomology theorem (4.23). When `r = n`,
restriction to the fixed set is an isomorphism in every degree.
This version is confirmed by the maintainer.

**III(4.24)–(4.29), pp. 203–204, reduced cohomology.** Reduced ordinary cohomology quotients out constants in degree zero. Reduced Borel
cohomology quotients out the image of `H*(BG)`. This includes a fixed zero-sphere. For the relative Thom classes
in degrees `n + 1` and `r + 1` we model the fibrewise cone by the mapping cylinder of
`X_G → BG` relative to `X_G`. With chosen orientations and matching dimensions for
source and target, (4.28) gives `d(f^G) e(Y) = d(f) e(X)` in `Hⁿ⁻ʳ(BG)`. Nonvanishing
of the Euler classes gives the equivalence of nonzero degrees, and equal oriented
Euler classes give equal degrees.
This convention is confirmed by the maintainer.

**III(4.28)–(4.29), p. 204, empty fixed set.** For `r = −1` we read the fixed degree as one; this convention in (4.28)–(4.29) is
confirmed by the maintainer.
The transgression in the periodic resolution gives the class in `Hⁿ⁺¹(BG)` and a
relative lift exists on the cone pair. Finite `S`-type of the target suffices for
nonvanishing of the ordinary degree. This holds in particular for a compact Hausdorff
target with empty fixed set.

**(4.31), (4.41), (4.43), pp. 204–207.** The topological statements use mod `p` Čech
cohomology of finitistic paracompact Hausdorff spaces. In `proposition_III_4_31`, the
involution is specified by a subgroup of order two, and the empty fixed set gives the
condition that `n` is odd. In `proposition_III_4_41`, semifreeness means that a point
fixed by any nonidentity element is fixed by the whole group. The conclusion is stated
as equality of cohomology sphere dimensions. In (4.43) the group is finite. Both directions are
in `proposition_III_4_43_iff`. The isomorphism with Mathlib’s
`QuaternionGroup (2 ^ (k + 1))` gives order `2 ^ (k + 3)`. The free-action corollary uses
only the coefficient field of the acting `p`-group.
This version is confirmed by the maintainer.

**III(4.32)–(4.34), pp. 204–205.** We use mod-two singular cohomology of
finitistic paracompact Hausdorff spaces. In (4.32) the fixed sphere is
`X^C` for the central subgroup of order two, which fixes the entire singular
set. For a nonempty fixed sphere we assume Borel tautness for the action of
`C`. The empty case gives `4 ∣ n + 1`. The proof compares cochain operators
for a quaternion subgroup of order eight with those of its central involution,
so it needs no quaternion cohomology ring calculation. In (4.33) we localize
at powers of any degree-four class, including for closed invariant pairs,
assuming Borel tautness of the central fixed spaces for the full group.
In (4.34) we prove the graded linear equivalence for single spaces with
degreewise finite-dimensional cohomology of `X^C` and a cohomology extension
of the fiber for its residual action. A trivial residual action supplies this
extension. We construct the evaluation from degree-zero rank one, four-periodicity
and nilpotence off degrees divisible by four. These ring properties remain
hypotheses.
This convention is confirmed by the maintainer.

**III(4.35)–(4.40), pp. 205–206.** For a finite elementary abelian group
the dimension function uses mod `p` Čech cohomology, with value `−1` on empty fixed sets. Character products in
singular cohomology and their polynomials give the same denominator tests.
(4.37)–(4.39) are proved in the polynomial and polynomial–exterior models.
For prime `p`, singular localization gives (4.40) under explicit hypotheses on a
finitistic paracompact Hausdorff space. These include tautness, a graded polynomial
projection on `H*(BG)`, and principal Euler ideals for the Borel projection kernels
when `X^G` is empty or for the extendible multiples of a fixed class otherwise.
Identifying their generators' degrees with fixed dimension differences remains an
input.
This version is confirmed by the maintainer.

**III(4.35) and (4.40), pp. 205–206.** For a torus acting on a compact
Hausdorff rational Čech sphere we assume finitely many isotropy groups.
The stationary set may be empty, with dimension `−1`. For a nonempty
stationary sphere of dimension `r`, the orbit space of a suitable circle
relative to that sphere has rank one in degrees `r+1, r+3, …, n−1`.
The fixed-set rank theorem and relative Mayer–Vietoris give the dimension
sum. In circle coordinates the proof also applies to paracompact Hausdorff
spaces with finitistic subtorus orbit spaces. Half the dimension rises give
the multiplicities in a product of primitive linear forms. The comparison
with a topological Euler class remains open. A continuous real representation
realizes the shifted fixed dimensions on every connected subgroup. This
calculation makes no claim for disconnected subgroups.
This version is confirmed by the maintainer.

**III(4.36) and (4.40), pp. 205–206.** Restriction to the `H`-fixed pair
inverts products of character classes nonzero on `H`. An orbit belongs
to the vanishing family exactly when its stabilizer does not contain `H`. We give the
relative result for closed invariant pairs of finitistic paracompact
Hausdorff spaces with both fixed sets taut, and for bounded-dimensional
equivariant CW spaces and subspaces without separate tautness assumptions.
For real representation spheres the dimension formula holds in all ranks
directly from the cyclic quotient expansion, including fixed spheres of
dimension `−1`.
This version is confirmed by the maintainer.

**III(4.42), p. 207.** We construct a nontrivial semifree action of
`ℤ/p × ℤ/p` in every dimension `n ≥ 0`. The product of `Sⁿ` with a union of
coordinate intervals indexed by the group is compact Hausdorff of covering
dimension at most `n + 1`. Its fixed sphere is an equivariant deformation
retract. Both are mod-`p` Čech cohomology `n`-spheres. Using projection to the
sphere factor for both orientations gives integral degree one on the fixed
inclusion. This realizes a nonzero degree modulo `p`. The construction does not
prescribe arbitrary degrees or supply an equivariant CW structure.
This version is confirmed by the maintainer.

**III(4.44), p. 208.** We write `n > 0` for the sphere dimension and
`d = n + 1` for the period. The integral homology sphere version uses a
finite-dimensional free `G`-CW structure. The integral cohomology sphere
version assumes finitely generated homology, automatic for finite complexes.
The orientation character calculation uses a finite complex. Successive
connecting maps of the cellular chains define the Euler class. Right cup
product by this class gives periodicity in every Tate degree with arbitrary
integral coefficient representations. Comparison with `BG` gives additive
isomorphisms in positive degrees and a generator of order `|G|` in degree
`d`. Identification with the Euler class of the spherical fibration and
compatibility with the singular cup product remain open.
This version is confirmed by the maintainer.

**III(5.1)–(5.10), pp. 210–214.** Borel–Smith functions are conjugacy-invariant
integer tables on subgroups. We impose the plane relation and the odd-prime, cyclic
order-four and generalized quaternion divisibilities. We read the monotonicity condition
in (5.1)(iv) as nonnegativity and decrease along normal inclusions with `p`-group quotient,
since the printed "`K/H` is a `p`-group" presupposes `H` normal in `K`. This reading is
confirmed by the maintainer. In (5.2) we prove equality of the rank with
the number of conjugacy classes of subgroups with cyclic abelianization.

**III(5.4)–(5.10), pp. 211–214, representation rings.** The real representation ring is the split Grothendieck ring of real representations.
The Möbius formula (5.5) is stated for real representations, `K = ℝ` (the book: any field
`K ⊆ ℂ`), and allows virtual representations. In (5.4) the equality `functions G = dimensions ℝ G` is integral for every finite nilpotent
group. The abelian construction by cyclic quotients and the common-multiple lemma are also
available separately. In (5.8)–(5.9) the character equations defining the Adams differences
are realized by operations on the representation ring. In (5.10) the basis uses one simple
representation per orbit under the operations of exponent coprime to the group order.
This version is confirmed by the maintainer.

**III(5.11)–(5.14), pp. 214–216.** The semidihedral case in `proposition_III_5_11` is
given by a presentation with a rotation of order `4n` and an involution acting by the
power `2n − 1`. (5.12) is stated for real representations, and the normal line `H₀`
is not stated. In (5.12) the inducing subgroup is the normalizer of a line in the normal
elementary abelian plane. It equals the centralizer of the plane and has index `p`.
The inducing representation acts on the fixed vectors of the line. We express separation
by the uniqueness of the decomposition into line-fixed vectors and conjugacy of the lines
giving nonzero summands. In (5.13) and (5.14) the statements are equivalences, including
necessity. In (5.14) all fixed dimensions of complex representations are counted over
the reals, giving twice the complex dimensions.
This encoding is confirmed by the maintainer.

**III(5.17), Exercises 1 and 2, pp. 217–218.** For Exercise 1 we use the noncyclic
2-groups without a normal plane as in (5.11). The same cyclotomic substitution relates
the two real characters at every group element. Exercise 2 uses the semidihedral
presentation of (5.11).
This version is confirmed by the maintainer.

**(6.10) (encoding).** Stated for an arbitrary long exact sequence `U⁰ → V⁰ → W⁰ → U¹ → ⋯` of
vector spaces starting with an injection, in place of the sequence of the coefficient modules
`M₁ → M₂ → M₃`. This encoding is confirmed by the maintainer.

**(6.11) (stronger).** Proved for every finite-dimensional representation of a finite `p`-group
over a field of characteristic `p` (`TopComb.exists_trivialFiltration_of_isPGroup`), and stated for
`𝔽_p[ℤ/p]`. This version is confirmed by the maintainer.

**(6.13), (6.14) (restricted).** `X` is Hausdorff. This restriction is confirmed by the maintainer.

**III(5.16), p. 217, linear consequences.** For compact connected abelian
groups the dimension function separates virtual real representations. For unit
spheres, equivariant homotopy equivalence implies linear isomorphism of the
representations. Normalization then gives an equivariant homeomorphism of
spheres. These statements do not require that the given equivalence arise
from a linear map.
This convention is confirmed by the maintainer.

### Chapter IV

**Chapter IV for finite groups (restricted).** The book states (2.1), (2.2), (2.5), (2.12),
(2.13), (2.14), (4.1)–(4.7), (4.14), (5.7) and (7.1) for compact Lie groups, defining `A(G)`
through Euler characteristics of fixed point sets of finite `G`-complexes. They are formalized for
finite groups, with `A(G)` the Burnside ring of finite `G`-sets of I(2.18) (the book identifies the
two for finite `G` on p. 241): `χ(X^H)` becomes `|X^H|`, `χ_c(X_(H)/G)` the number of orbits of
type `(H)`, `Φ(G)` the set of all conjugacy classes and `C(G)` the ring of all functions on it. In
(4.5)(ii) and (iii) the torus `K/L` is trivial, so (ii) says that `K` and `L` are conjugate and
(iii) holds with `K = L`; in (4.7) the hypothesis on `|K/K₀|` reads `p ∤ |K|`. (2.12) omits the
naturality of the equivariant Euler characteristic `χ_G`, which is not formalized. This setting is
confirmed by the maintainer.

**IV(1.28)–(1.33): functorial additive invariants (stronger, encoding).** These results are
formal. `G` is any topological group. An admissible category is the full subcategory on a family
`X : ι → GSpaceCat G` of `G`-spaces indexed by a small type (`TopComb.GSpaceCat.Admissible`; the
book's `C` is equivalent to a small category), with the empty space `X(e)` of (1.28)(iii) chosen;
a `G`-cofibration is a `G`-map with the equivariant homotopy extension property for maps into
`G`-spaces, and the pushouts of (1.28)(ii), (1.29)(ii) are pushouts in the category of `G`-spaces.
(1.30) takes the point space to be an object with one point. (1.30), (1.31) are proved for every
small category with an additive structure (`TopComb.AdditiveStructure`: a homotopy relation
compatible with composition, homotopy equivalences containing the identities, a class of
distinguished squares and an object `∅`), of which the admissible categories are instances, and
(1.32), (1.33) and the restriction formula of p. 239 are stated in this form. Where p. 238 uses
that `(U(? × Y₂), u(? × Y₂))` is a functorial additive invariant, the product functor (in each
variable), and in the restriction formula the restriction functor, are assumed to carry
homotopies, homotopy equivalences and distinguished squares to the same and to send `∅` to an
object receiving a homotopy equivalence from `∅` (`TopComb.AdditiveStructure.Preserves`). A
natural pairing `U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)` is a natural transformation from `U₂` to
`Y₂ ↦ Hom(U₁, U(? × Y₂))`, as in the proof on p. 238; in (1.32) the invariant `(U, u)` on the
product category need not be universal.
This version is confirmed by the maintainer.

**IV(9.1), (9.2) (restricted).** For finite `G`, with the Mackey functors of II (9.2), (9.3) on the
category of finite `G`-sets; the induction system is a finite family `(G/H_j | j ∈ J)` and `G/G` a
terminal `G`-set.
This version is confirmed by the maintainer.

**IV(4.5)(i), IV(4.7), (4.8): `p`-group quotients (encoding).** "`K/H` is a `p`-group" is
`IsPGroup p (K ⧸ H)` in (4.5)(i); in the conclusion of (4.7), "`K ◁ H` and `H/K` is a finite
`p`-group" is stated as: `K ≤ H`, `H` normalizes `K` and every element of `H` has a `p`-power power
in `K`. `H_p` in (4.8) is `TopComb.pResidual p H`, the subgroup generated by the elements of `H` of
order prime to `p`, which is the smallest normal subgroup with `p`-group quotient. This encoding is
confirmed by the maintainer.

**IV(4.2): the defining subgroup (encoding).** The condition `φ_K(G/K) ≢ 0 mod p` is stated with
`φ_K[G/K]` computed in `A(G)`; `p` is `ringChar (A(G)/q)`. This encoding is confirmed by the
maintainer.

**IV(5.7): the form of the congruences (encoding).** The congruences are written as
`Σ_{w ∈ WH} z(⟨w⟩H) ≡ 0 mod |WH|` (the congruence (5.2) for `WH` acting on `X^H`, before the terms
are grouped by conjugacy classes as in (5.4)–(5.6)); `⟨w⟩H` is the preimage in `NH` of the cyclic
subgroup generated by `w ∈ WH`. This encoding is confirmed by the maintainer.

**IV(4.9)–(4.13) (restricted, encoding; (4.11), (4.13)(i) stronger).** (4.9), (4.10), (4.12),
(4.13)(ii) and (iii) are formalized for finite `G`, where `Φ(G)` is the finite discrete set of all
conjugacy classes and `C(Φ(G), ℚ)` the ring of all functions on it. `A(G)₀ = A(G) ⊗ ℚ` is
`ℚ ⊗[ℤ] A(G)`, and `C(X, ℚ)` (with `ℚ` discrete) is the ring `LocallyConstant X ℚ` of locally
constant functions. (4.11) and (4.13)(i) are stated for every compact, totally disconnected
Hausdorff space `X` (the proof of (4.13)(i) in the book is for such `X`) and (4.13)(i) for every
field in place of `ℚ`. That `ς` is a homeomorphism in (4.13)(ii) is stated as: `ς` is bijective and
`Spec A(G)₀` is discrete. This restriction is confirmed by the maintainer.

**IV(2.16), (2.18) (restricted, encoding).** For finite `G` (every subgroup `K` has finite index
and every normal subgroup `L` is finite), with finite `G`-sets in place of `G`-ENRs. In (2.16)
`Hom_K(G, X)` is `MulInd K X`, the maps `f : G → X` with `f(k a) = k f(a)`, `G` acting by
`(g f)(a) = f(a g)`; the map `m^G_K : A(K) → A(G)` is defined on all of `A(K)` through its marks
`φ_H(m x) = Π_{KgH} φ_{K ∩ gHg⁻¹}(x)` (the product over the `K`-orbits of `G/H`, written with
the stabilizers in `K` of the chosen points), which satisfy the congruences of (5.7) for every
`x` because they do for `K`-sets; the remark that `m` is in general not additive is not stated.
In (2.18) `X/L` is the orbit set `OrbitsNormal L X` with `gL · Lx = L(gx)`, and the induced map
is additive.
This version is confirmed by the maintainer.

**IV(5.3), (5.4) (encoding; (5.4) restricted).** In (5.3) the sum runs over all conjugacy classes
`(H)`, with `|H*|` the number of `g` with `⟨g⟩ = H` (zero unless `H` is cyclic). (5.4) is stated
for finite `G` through the Weyl group `WH = NH/H`: the sum runs over the conjugacy classes `(C)`
of subgroups of `WH`, with `C̃ ≤ NH` the preimage of `C`; the `NH`-classes of the `K` with
`H ◁ K`, `K/H` cyclic, are the `WH`-classes of the cyclic `C = K/H`, `|K/H*| = |C*|` and
`|NH/NH ∩ NK| = |WH : N_{WH} C|`.
This version is confirmed by the maintainer.

**IV(5.5) (restricted, encoding).** For finite `G`. The coefficients `n(H, K)` are indexed by all
conjugacy classes `(K)` and vanish except at the classes of the groups `⟨w⟩H`, `w ∈ WH` (the
preimage in `NH` of the cyclic group generated by `w`): these are the `K` with `H ◁ K` and `K/H`
cyclic. `n(H, K)` is the number of `w ∈ WH` with `(⟨w⟩H) = (K)`. This restriction is confirmed by
the maintainer.

**IV(8.9), (9.5), (9.7) (restricted, encoding).** For finite `G`, with the Mackey functors of
II (9.2), (9.3) on the category of finite `G`-sets in place of additive functors on `Ω(G)`. An
induction system `Σ = (G/H_j | j ∈ J)` is the finite `G`-set `T = ⊔_j G/H_j` (by additivity
(9.3), `⊕_j M(G/H_j) = M(T)`), `G/G` is a terminal `G`-set `P`, and `p(Σ)`, `i(Σ)` of (9.1),
(9.2) are `π_*`, `π^*` for `π : T → P`. In (9.5) the maps `p(Σ, G/H)`, `i(Σ, G/H)` of (9.3),
(9.4) are `pr_*`, `pr^*` for the projection `pr : T × S → S`, stated for every finite `G`-set `S`
(the book's summands `M(G/L_α)` are the orbits of `T × G/H`, all coefficients `n_α` being `1` for
finite `G`). In (9.7) the maps `p₁`, `p₂` are induced by the two projections `T × T → T`. This
restriction is confirmed by the maintainer.

**IV(8.1)–(8.8), (8.10)–(8.13): the induction category for finite `G` (restricted, encoding).**
For finite `G`, `U(G; X)` is `A(G; X)` (`TopComb.BurnsideOver G X`), the Burnside group of finite
`G`-sets over `X`, modelled on the free abelian group on the conjugacy classes of pairs `(L, x)`
with `x ∈ X^L` (the transitive `G`-sets `G/L → X`); its elements are detected by the numbers of
`K`-fixed points over the points of `X`. The objects of `Ω(G)` (`TopComb.BurnsideCat G`) are all
finite `G`-sets, not only the `G/H`; the book's category is the full subcategory on the `G/H`.
In (8.3) the composite is described as `pr₁₃_*(pr₁₂^* a · pr₂₃^* b)` over `S × T × U` in place of
the passage through `U(H₂; …)` by (1.21) and (1.24); in (8.4) the equivalence classes of spans
`G/H ← G/L → G/K` are the conjugacy classes of pairs `(L, (x, y))`, and two spans isomorphic over
`G/H × G/K` have the same class (the book's equivalence up to `G`-homotopy is isomorphism for
finite `G`). (8.5), (8.6) and (8.8) are stated through the functors
`BurnsideCat.transferFunctor`, `BurnsideCat.ordinaryFunctor` and the involution `dual` of the
morphism groups (with the functor `BurnsideCat.dualFunctor`). In (8.10) the universal Green
functor is `S ↦ A(G; S)` on all finite `G`-sets with the fibre product over `S` as product; the
isomorphism `U(G/H) ≅ U(H)` (`proposition_IV_8_10_iso`) is `[f : Y → G/H] ↦ [f⁻¹(eH)]`, stated
with `U(G/G) = A(G; P) ≅ A(G)` for a one-point `G`-set `P` and its compatibility with induction
and restriction; (8.12) and (8.13) are for Mackey functors and Green
functors on finite `G`-sets in the sense of II (9.2), (9.3) (`TopComb.MackeyFunctor`), with values
in the universe of `G`, which correspond to the additive functors on `Ω(G)` by
`MackeyFunctor.toBurnside` and `BurnsideCat.toMackey` (pp. 277–278). In (8.11) the ring structure
of `End_Ω(G/H)` is that of `CategoryTheory.End` (product `f * g = g ≫ f`); `δ(ab) = δ(a) ≫ δ(b)`.
These readings are confirmed by the maintainer.

**IV(9.3), (9.4) (restricted, encoding).** For finite `G`, with the induction system given as a
finite `G`-set `T`. The identity of `T × S` is expanded in the basis of
`A(G; S × (T × S))` (resp. `A(G; (T × S) × S)`) as `Σ_α n_α [α]`, and the statements are the
identities `pr_* = Σ_α n_α α(2)_* α^*` and `pr^* = Σ_α n_α α_* α(2)^*` for every Mackey functor,
which say that `p(Σ, S)` and `i(Σ, S)` composed with the decomposition of `M(T × S)` into the
`M(G/L_α)` are `pr_*` and `pr^*`; every finite `G`-set `S` stands for `G/H`. These readings are
confirmed by the maintainer.

**IV(9.6), (9.9)–(9.12) (restricted, encoding; (9.11) stronger).** For finite `G`, with the Green
functors of II (9.2), (9.3) on finite `G`-sets, `G/H` the object `FinGSet.quotObj G H` and `G/G`
a terminal object. An induction set is a finite set `E` of conjugacy classes with
`⊕_{(H) ∈ E} U(G/H) → U(G/G)` onto (`MackeyFunctor.IsInductionSet`), ordered by `InductionLE`.
In (9.6) "unique minimal induction set" is stated as: exactly one induction set is an antichain
and lies below every induction set (the minimal induction sets are the ones equivalent to it).
(9.9) is for the universal Green functor `U(S) = A(G; S)`, with `U(G/G) = A(G; P) ≅ A(G)` for a
one-point `G`-set `P` (for finite `G` the map `ν` of (1.14) and (2.4) is this isomorphism), and is
stated like (9.8) before localizing: `n = x + Σ_{K ∈ M} p(K)_* y_K` with `n` an integer prime to
`p` and `x` restricting to `0` on `N`. In (9.10) nilpotency refers to the ring `U(G/G)`
(`GreenFunctor.ring`), rational injectivity reads "an element whose restrictions to the `G/H`,
`H ∈ N`, are torsion is torsion", and surjectivity after localizing at `(p)` reads "every `u` has
a multiple `n • u`, `p ∤ n`, induced from `M`". In (9.11) a subgroup `K` is `p`-hyperelementary
(`IsPHyperelementary`) if it has a normal cyclic subgroup `S` of order prime to `p` such that
every element of `K` has a `p`-power power in `S`; the statement is that the defining groups of
`q(L, p)`, `L` in a cyclic subgroup, are themselves `p`-hyperelementary (the book: subgroups of a
member of `M(p)`). In (9.12) the cyclic subgroups are the `⟨g⟩`, and the conclusion is that every
element of `U(G/G)` is induced from a finite set of hyperelementary subgroups.
This version is confirmed by the maintainer.

**IV(9.8) (restricted, encoding).** For finite `G` and finite sets `N`, `M` of subgroups. The
condition on `M(p)` is stated as: for every `L ≤ H ∈ N`, each defining group `D` of `q(L, p)`
(`q(D, p) = q(L, p)` and `p ∤ |WD|`) is subconjugate to a member of `M`. Instead of the equality
`Ke(N) + Im(M(p)) = A(G)_(p)` of `(p)`-localizations, the statement gives an integer `n` prime to
`p` (a unit after localizing) with `n = x + Σ_{K ∈ M} e^G_K(y_K)`, `r^G_H(x) = 0` for `H ∈ N`. This
restriction is confirmed by the maintainer.

**IV(10.1)–(10.7), (10.16)–(10.17) for finite groups.** For a fixed argument of an
equivariant theory we use a Mackey functor on finite `G`-sets. Its values on the point
and on `G/H` give the two groups. The augmented complexes use the powers of `G/H`,
and stability means that the two pullbacks to its square coincide. The family terms are
algebraic. The ideal `A(G; F)` acts on the `p`-local module, and for a pair of families
we take the quotient of the two resulting submodules. Restriction to the stable quotient
is natural and split by a weighted transfer. (10.1) and (10.2) are stated for `U = G`, and `p` is
a prime throughout, so the case `q(H, 0)` is not covered.
This version is confirmed by the maintainer.

**IV(2.7), (2.8), (2.22) Exercise 5 and (10.18)–(10.21).** For a finite group,
linearization sends a finite `G`-set to its permutation representation. We take this
linearization as the homomorphism `χ_G` of (2.7), and `display_IV_2_7` records that its
complex and rational characters agree. The character at
`g` is the mark at the cyclic subgroup generated by `g`. Cartan subgroups are defined
topologically and reduce to cyclic subgroups for finite groups. In (10.19) the slice
theorem for conjugation gives finiteness of the Cartan conjugacy classes of an arbitrary
compact Lie group, including the disconnected case.
This version is confirmed by the maintainer.

**IV(10.20)–(10.21), splittings.** For (10.20) we localize the complex representation ring of a finite group at `q(H,p)`,
including `q(H,0)`, where `H₀ = H` and no regularity condition is imposed. For (10.21) we prove the splitting for modules over this representation
ring and in degree zero for discrete `G`-sets. Vector bundles are functors from the action
groupoid to finite-dimensional complex vector spaces. The splitting is natural for pullback.
For finite `G`-sets a factor is nonzero precisely when the corresponding subgroup fixes a point.
This convention is confirmed by the maintainer.

**IV(10.21), compact spaces (finite group, degree zero).** For a finite group acting
continuously on a compact Hausdorff space, we prove the splitting for the split
Grothendieck ring of locally trivial complex equivariant bundles. Charts may have
different ranks. Square roots of a partition of unity and finite averaging realize
each bundle as a continuous equivariant retract of a product. Conversely, comparing
nearby idempotents gives local trivializations. These constructions give an equivalence
of categories and an isomorphism of K⁰ rings. For Mathlib vector bundles with a fixed
model fibre we also construct the equivariant embedding and retraction on the given
total spaces and characterize continuous bundle maps. The splitting is natural under
continuous equivariant pullback. We prove homotopy invariance and identify the retract
model with `DiscreteK` on finite discrete bases.
This version is confirmed by the maintainer.

**IV(10.8) (restricted, encoding).** For finite `G`. The localization of an `A(G)`-module at a prime
ideal `q` is `LocalizedModule q.primeCompl M`, and "`≠ 0`" is `Nontrivial`. This restriction is
confirmed by the maintainer.

**IV(10.9)–(10.13) (restricted, encoding).** For finite `G` and a prime `p`. As for (10.8),
localizations are `LocalizedModule`, and "`≠ 0`" is `Nontrivial`; in (10.10) the maximal ideals of
`A(G)_(p)` are `MaximalSpectrum`, and `M` is a module over the ring `A(G)_(p)`. `A(G; F)` is the ideal
generated by the classes `[G/L]`, `L ∈ F`, and `A(G; F₁, F₂)` the quotient `A(G)`-module
`A(G; F₁)/A(G; F₂)`; `M_(p)` inverts the integers prime to `p`. `(H) ∈ Φ_p(G)` is the hypothesis
`p ∤ |WH|`. In (10.11) the families are taken among the subgroups of `H`, so `A(H; F_H) = A(H)` and
`A(H; F_H, F'_H)` is the quotient ring `A(H)/A(H; F'_H)`; the isomorphism is a ring isomorphism.
"Induce isomorphisms of their localizations" in (10.12) is the bijectivity of the localized maps,
and (10.13) is stated as: `A(G; F_H, F'_H) → A(G; F_H, F'_H)_(p)` is a localization at `q(H, p)`
(so the canonical map `A(G; F_H, F'_H)_(p) → A(G; F_H, F'_H)_{q(H, p)}` is an isomorphism). (10.13)
holds without the hypothesis on `H`.
This version is confirmed by the maintainer.

**IV(10.14) and (10.15) (finite groups, encoding).** Multiplication by `e(H)` identifies the
localized family quotient with the corresponding ideal. The direct sum of (10.15) is a finite
product indexed by conjugacy classes with `p ∤ card(WH)`. Stability in `A(H/H_p)_(p)` means equality
of marks on subgroups whose inverse images in `H` are conjugate in `G`. The library proves
equivalence with compatibility under conjugate restrictions on the summand at `q(H,p)`
(`mem_stableSubring_iff`) and with localization of the stable elements
(`mem_stableSubring_iff_fraction`).
This version is confirmed by the maintainer.

**IV(7.6): the bijection (encoding).** The bijection is stated on the conjugacy classes `(P)` with
`[P, P] = P`, sending `(P)` to the idempotent with `φ_H = 1` exactly when `(H_s) = (P)`.
"Indecomposable" is: nonzero, and every idempotent `e'` with `e' e = e'` is `0` or `e`. This
encoding is confirmed by the maintainer.

## Beyond the numbered results

* `properSMul_iff_isProperMap_theta` (Chapter I, p. 27): the book's proper actions (`θ(g, x) =
  (x, g x)` proper) are Mathlib's `ProperSMul`.
* `equivalence_induction_fiber` (Chapter I, p. 33): the equivalence `H-Top ≃ G-Top_{G/H}` on
  objects (the fibre of `G ×_H A → G/H` over `eH` is `A`; a `G`-space over `G/H` is induced from
  its fibre under (4.4)) and on morphisms (`G`-maps over `G/H` are `H`-maps of the fibres).
* `homogeneousR`, `homogeneousR_mk` (Chapter I, p. 5): the map `R_a : G/H → G/K`, `g H ↦ g a K`.
* `IsIsotropyFamily`, `IsClosedFamily`, `IsOpenFamily`, `IsStronglyLocallyTrivial`,
  `smul_mem_familyPart` (Chapter I, p. 46): families, strongly locally trivial spaces, and
  `X(𝔉)` as a `G`-subspace.

* `TopComb.isotropyPairs`, `TopComb.isotropyPairsProj`, `TopComb.isotropyPairsSection`
  (Chapter I, pp. 50–51): `I(X, Y)`, `q : M(X, Y) → X/G` and the section `s_f`.
* `TopComb.translationDomain`, `TopComb.translationFunction` (Chapter I, p. 55): `C(E)` and
  `τ_E`; `TopComb.HasEquivariantCharts.orbitHomeomorph` (p. 55): `E/G ≅ B`.
* `TopComb.OrbitCat`, `TopComb.OrbitOver`, `TopComb.OrbitComponent`, `TopComb.Transport`,
  `TopComb.ComponentTransport`, `TopComb.ComponentQuotient` with their functors (Chapter I,
  (10.1)–(10.6)), and `TopComb.fixedPointEquiv` (G-maps `G/H → X` are points of `X^H`, (3.8)).
* `abelian_rightModules` (Chapter I, p. 79): right `RΓ`-modules form an abelian category;
  `TopComb.CatTensor.bimodule`, `TopComb.CatTensor.homModule` (p. 79): `A ⊗_Γ B` and
  `Hom_Λ(B, C)`.

| Result | Lean | File |
| --- | --- | --- |
| III.2, p. 186: `H*(Bℤ/m; ℤ)` is `ℤ`, `0`, `ℤ/m` | `unnumbered_III_2_p186_integral` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| III.2, p. 186: `Hⁱ(Bℤ/p; 𝔽_p) ≅ 𝔽_p` | `unnumbered_III_2_p186_modp` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| III.1, p. 180: the Künneth formula for trivial actions | `unnumbered_III_1_p180_kunneth` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| III.1, p. 181: totally nonhomologous to zero | `IsTotallyNonhomologousToZero` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| III.4, p. 207: `ℤ/p × ℤ/p` does not act freely on a `ℤ`-cohomology sphere | `unnumbered_III_4_p207_not_free` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| III.4, p. 207: a group acting freely on a `ℤ`-cohomology sphere has cyclic abelian subgroups | `unnumbered_III_4_p207_abelian_cyclic` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |

* II §8, p. 157, the Burnside ring for finite `G` (restricted to finite groups): two finite
  `G`-sets have the same class in `A(G)` if and only if all `χ(X^H) = |X^H|` agree
  (`burnsideRing_classOf_eq_iff_card_fixedPoints`), and the degree function `δ : A(G) → C(G)` is
  an injective ring homomorphism (`burnsideRing_degreeFunction_injective`), in
  [`Section8.lean`](TomDieck/ChapterII/Section8.lean).
* II §9, p. 166: for any Mackey functor, `f^* f_* = id` for injective `f` and `f^*` is inverse to
  `f_*` for an isomorphism `f` (`TopComb.MackeyFunctor.pull_push_of_mono`,
  `TopComb.MackeyFunctor.push_pull_of_isIso`, in the library).
* II §9, p. 167, the remark on circle actions, first part: for a circle action on a Hausdorff
  space with finitely many isotropy groups there is a finite `μ_N ⊂ S¹` with `S¹/μ_N` acting
  semifreely on `X/μ_N` (`circle_exists_finite_subgroup_semifree`, in
  [`Section9.lean`](TomDieck/ChapterII/Section9.lean); stronger: the book assumes an
  `S¹`-complex of finite orbit type).
* IV §8, p. 273, the category `Ω(G)` for finite `G`: `TopComb.BurnsideCat G` (objects the finite
  `G`-sets, morphisms `A(G; S × T)`, preadditive), in the library.
* IV §8, pp. 277–278, Mackey functors as functors on `Ω(G)` for finite `G`: a Mackey functor on
  finite `G`-sets gives the additive functor `MackeyFunctor.toBurnside M : Ω(G)ᵒᵖ ⥤ Ab`, the
  span `S ←α Y →β T` acting as `α_* β^*` (`MackeyFunctor.spanAct_classOver`); an additive functor
  `F` gives the Mackey functor `BurnsideCat.toMackey F` with `f_* = F(f^!)`, `f^* = F(f)`; and
  the round trip returns the push-forwards and pullbacks of `M`
  (`MackeyFunctor.push_toMackey_toBurnside`, `MackeyFunctor.pull_toMackey_toBurnside`), in the
  library.

## Not formalized

### Chapter I

Chapter I, Sections 1–6, numbered items not yet formalized:
(1.24) (Arens); (2.4), (2.7), (2.8), (2.13) except the real spheres, (2.14); (2.10), (2.11),
(2.12) Theorem and the first
part of (2.12) (Montgomery–Zippin, Myers–Steenrod, space forms, symmetric spaces: not planned);
(5.1), (5.4), (5.6), (5.13), (5.15), (5.17); (6.6)–(6.8), (6.10), (6.11), (6.13)–(6.17)
(classifying spaces for families).

Chapter I, Sections 7–11. The uncovered numbered items are (9.1)–(9.9).
The definition of `G`-fibrations (p. 53), the other exercises of (7.5), and
the comparison of degree-two connecting maps in the Borel sequence in §10
remain open.

### Chapter II

* Chapter II, Display (2.2) (elements of `π_q(h, b)` as diagrams): the disk lifting property
  `TopComb.HasDiskLifting` of the library is the vanishing of these sets, but the sets themselves
  are not defined.
* Chapter II, Lemma (2.3) (a special case of the Blakers–Massey excision theorem, cited from tom
  Dieck–Kamps–Puppe): (2.4) is proved without it, by compressing maps of disks cell by cell.
* Chapter II, (2.8)–(2.10) (suspension, the equivariant Freudenthal theorem): not yet formalized.

Chapter II, Sections 3–5, open items:

* In II §3 obstruction theory for groups of positive dimension remains open.
  The degree results leave open `n = 1`, and (3.11) still requires the general
  case of `n`-simple targets.

* II §4 except (4.5): they need the cohomology of §3, degrees of fixed point maps and the free
  `ℤ/m`-complex structures on representation spheres; (4.14) is quoted from Löffler and not
  planned.
* In II §5 the K-theory of representation spheres in (5.1)–(5.3), (5.6)
  and the derivation of the character equation in (5.7) from a map remain
  open. The degree results in (5.9), (5.11) and (5.12) depend on that equation.
  The normalizer congruences (5.13)–(5.14), the circle degree formula (5.15)
  and realization in (5.17)–(5.18) require further degree and obstruction
  theory.

Chapter II, Sections 6–10, open items:

* II(9.7): the identification of the cellular groups `𝔥*(X, A; M(G))` of §3 needs the cellular
  cohomology of relatively free `G`-complexes.
* The rational isomorphism `H*(X, A) ≅ H*(X/G, A/G)` in the remark on p. 167: it needs (9.13) for
  `S¹`-complexes and the homotopy triviality of the action of the finite subgroup.
* II(9.4)–(9.6), (9.9), (9.14), (9.15): Bredon homology and cohomology with Mackey coefficients
  (singular chains of the fixed point systems `S ↦ Hom_G(S, X)` tensored over the category of
  finite `G`-sets) are not built yet.
* II §§6–8 otherwise require stabilization, equivariant ENR and fixed point index
  theory, and families.
* II §10 lacks an equivariant triangulation of linear spheres in (10.2) and
  continuity on the space of conjugacy classes in (10.3). Orientation behaviour,
  joins and homotopy representation groups (10.4)–(10.11) beyond the linear
  dimension homomorphism are open. The general (10.12)–(10.14) and (10.15)–(10.27)
  need the fixed-set comparisons and equivariant degree theory.

### Chapter III

* III(3.9), (3.11) and (3.12) require stable equivariant theories and
  families. The generalized theory in (3.10) and the characteristic-zero
  torus versions of (3.13) and (3.14) remain open.

* III(4.7)–(4.9) for general coefficients, pairs and the other rotation groups. The periodicity
  argument uses the cyclic cover for `ℤ/p` and the degree-two generator over `𝔽_p`.
* III(4.11)–(4.15) for the circle, the graded algebra structure in (4.15), the Serre
  comparison in (4.16). The circle case of (4.24)–(4.29)
  and the passage from Čech Smith theory to the singular sphere hypotheses remain open.
* The general specialization in III(4.34), the polynomial projection and Euler ideal hypotheses for the general
  formula for elementary abelian groups in (4.40), and identification of the
  torus polynomial with a topological Euler class. The topological Euler class comparison in (4.44)
  and the removal of the finite generation assumption for integral
  cohomology spheres remain open.

* III(5.15) and (5.16), the maps to homotopy representation groups for tori and
  the isomorphism theorem beyond the linear consequences above.

### Chapter IV

Chapter IV, open items:

* IV(10.20)–(10.21) beyond finite groups, and (10.21) in other K-degrees.
* IV(10.3), (10.16) and (10.17) require comparison of the algebraic family
  quotients with relative equivariant homology of classifying spaces for families.

## Building and checking

```bash
scripts/verify.sh
```

## License and authorship

Apache 2.0 (see `LICENSE`). The Lean code was written by AI coding agents under the direction of
Florian Frick.
