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
Chapter I, Section 2: 5 of 32 numbered items.
Chapter I, Section 3: 24 of 24 numbered items.
Chapter I, Section 4: 10 of 13 numbered items; the definitions (4.1) and (4.2) are the restricted
action and `TopComb.TwistedProduct`.
Chapter I, Section 5: 8 of 17 numbered items.
Chapter I, Section 6: 7 of 17 numbered items.
Chapter I, Section 7: 4 of 4 numbered items, and Exercises 1 and 3 (first part) of (7.5).
Chapter I, Section 8: 6 of 22 numbered items.
Chapter I, Section 10: 6 of 13 numbered items.
Chapter I, Section 11: 15 of 43 numbered items ((11.2) the anti-isomorphism, (11.3) in part,
(11.16) in part).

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
| (10.1) Definition, `Or(G)` | `definition_I_10_1` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.2) Definition, `Or(G, X)` | `definition_I_10_2` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.3) Definition, `π₀(G, X)` | `definition_I_10_3` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.4) Definition, `Tr(G, X)` | `definition_I_10_4` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.5) Definition, `Tr₀(G, X)` | `definition_I_10_5` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (10.6) Definition, `Q₀(G, X)` | `definition_I_10_6` | [`Section10.lean`](TomDieck/ChapterI/Section10.lean) |
| (11.1) Example | `example_I_11_1` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.2) Example, the anti-isomorphism | `example_I_11_2` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.3) Example, in part | `example_I_11_3` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.4) Example | `example_I_11_4` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.5) Definition | `definition_I_11_5` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.6) Definition, tensor product | `definition_I_11_6` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.7) | `display_I_11_7` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.8) Definition, restriction | `definition_I_11_8` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.9) Definition, induction | `definition_I_11_9` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.11) Proposition | `proposition_I_11_11` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.12) Definition, free modules | `definition_I_11_12` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.13) Definition, projective modules | `definition_I_11_13` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.14) | `display_I_11_14` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.15) | `display_I_11_15` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |
| (11.16)(i) Proposition, first part | `proposition_I_11_16_i` | [`Section11.lean`](TomDieck/ChapterI/Section11.lean) |

Chapter I, Section 2, item (2.18) (the Burnside ring of a finite group): the definition, the
marks and Proposition 2 (Proposition 1 is in the table above).

| Book | Lean | File |
| --- | --- | --- |
| (2.18) Definition of `A(G)`, Grothendieck ring of finite `G`-sets | `definition_I_2_18` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |
| (2.18) `A(G)` is free on the `[G/H]` | `definition_I_2_18_basis` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |
| (2.18) the marks `φ_H` | `display_I_2_18` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |
| (2.18) Proposition 2, the mark homomorphism is injective | `proposition_I_2_18_2` | [`Section2Burnside.lean`](TomDieck/ChapterI/Section2Burnside.lean) |

### Chapter II

Chapter II, Section 1: 16 of 16 numbered items ((1.1)–(1.16)) and Exercises 1.17.1, 1.17.5,
1.17.6 and 1.17.7. The definitions of Section 1 are in the shared library (`lib/TopComb/GCW/`,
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

Chapter II, Section 3: 5 of 20 numbered items ((3.1)–(3.3), (3.5), (3.12)) and part of (3.11),
for discrete `G`. The definitions are in the shared library (`lib/TopComb/GCW/`): the classical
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
| (3.11) Display, p. 116: cellular description | `display_II_3_11` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.11) Display, p. 116: vanishing for extendable maps | `display_II_3_11_extends` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.11) Display, p. 116: naturality in `Y` | `display_II_3_11_naturality` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |
| (3.12) Lemma | `lemma_II_3_12` | [`Section3.lean`](TomDieck/ChapterII/Section3.lean) |

Chapter II, Section 4: 1 of 20 numbered items ((4.5)).

| Result | Lean | File |
| --- | --- | --- |
| (4.5) Lemma (i) | `lemma_II_4_5_i` | [`Section4.lean`](TomDieck/ChapterII/Section4.lean) |
| (4.5) Lemma (ii) | `lemma_II_4_5_ii` | [`Section4.lean`](TomDieck/ChapterII/Section4.lean) |

Chapter II, Section 5: 2 of 18 numbered items ((5.8), and (5.10) with the integrality part under
a hypothesis on the characters, see "Differences from the book"), for finite groups `G` as in the
book's text from p. 135 to (5.12).

| Result | Lean | File |
| --- | --- | --- |
| II §5, p. 135: `Σ_g a(g) = \|G\| dim a^G` | `unnumbered_II_5_p135_character_sum` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.8) Display | `display_II_5_8` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.10) Lemma, `n(V − W, C)` is rational | `lemma_II_5_10_rat` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.10) Lemma, integrality | `lemma_II_5_10_int` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |
| (5.10) Lemma, `n(V − W, 1) = 1` | `lemma_II_5_10_trivial` | [`Section5.lean`](TomDieck/ChapterII/Section5.lean) |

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

### Chapter III

**Setting.** The book's spaces in Chapter III are finite-dimensional `G`-complexes of finite orbit
type, with a "suitable" cohomology (p. 177). This formalization uses two settings, both for finite
(or discrete) `G` first:

* the theorems of P. A. Smith and their relatives ((4.10), (4.16)(i), (4.21)–(4.23), (4.30),
  (6.7), (6.12) and the statements of p. 207) are stated for **finitistic paracompact Hausdorff
  `G`-spaces with Čech cohomology** (`TopComb.Cech.Finitistic`, `TopComb.Cech.cohomology`), the
  setting of Bredon, *Introduction to Compact Transformation Groups*, III.6–III.10, whose proofs
  are in the shared library; a finite-dimensional `G`-complex is such a space (Exercise 3.15.2
  of the book uses the same setting);
* Borel cohomology ((1.1)–(1.16), (2.4), (3.4), (4.1), (4.4)) is **singular cohomology of the Borel
  construction `EG ×_G X` for a discrete group `G`** over Milnor's `EG` (the vendored PaperLib's
  `AlgebraicTopology.borelSpace`), for arbitrary `G`-spaces.

The regular simplicial `G`-complexes of the Bredon package (III.1–III.5) are not used: the
finitistic setting contains them and has the circle and torus cases ((4.10), (4.22), (4.23),
(4.30), (6.7) for `p = 0`).

Chapter III, Section 1: 13 of 18 numbered items (for discrete `G`).
Chapter III, Section 2: 3 of 6 numbered items, and the cohomology of `Bℤ/m` (p. 186).
Chapter III, Section 3: 2 of 14 numbered items.
Chapter III, Section 4: 10 of 44 numbered items ((4.16) in part), and the two statements of p. 207.
Chapter III, Section 5: 2 of 16 numbered items.
Chapter III, Section 6: 6 of 16 numbered items.

| Result | Lean | File |
| --- | --- | --- |
| (1.1) Display, the bundle `X_G → BG` | `display_III_1_1` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.2) Display, `H*_G(X) = H*(EG ×_G X)` | `display_III_1_2` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.3) Display, functoriality and `G`-homotopy invariance | `display_III_1_3` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.4) Display, the exact sequence of a pair | `display_III_1_4` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.6) Display, the restriction `res^G_K` | `display_III_1_6` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.7) Display, `res(xy) = res(x) res(y)` | `display_III_1_7` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.8) Display, `res^G_L = res^K_L res^G_K` | `display_III_1_8` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.10) Display, the Thom isomorphism | `display_III_1_10` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.11) Display, free actions | `display_III_1_11` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.12) Definition, cohomology extension of the fibre | `IsCohomologyExtensionOfFiber`, `definition_III_1_12` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.13) Display, the map `φ_t` | `lerayHirschMap`, `display_III_1_13` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.15) Display, cohomology extensions of the fibre | `display_III_1_15` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (1.16) Display, trivial action on `H*(X)` | `display_III_1_16` | [`Section1.lean`](TomDieck/ChapterIII/Section1.lean) |
| (2.4) Lemma | `lemma_III_2_4` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.5) Theorem | `theorem_III_2_5`, `theorem_III_2_5_two` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.6) Display, `Q(4k)` in `S³` | `display_III_2_6` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (3.1) Proposition | `proposition_III_3_1_exact`, `proposition_III_3_1_ker`, `proposition_III_3_1_iii` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.4) Lemma | `lemma_III_3_4` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (4.1) Display | `display_III_4_1` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.4) Display, the Gysin sequence | `display_III_4_4` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.5) Display | `display_III_4_5` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.10) Proposition | `proposition_III_4_10`, `proposition_III_4_10_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.16) Proposition, part (i) | `proposition_III_4_16_i` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.19) Display | `display_III_4_19` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.21) Definition | `definition_III_4_21_disk`, `definition_III_4_21_sphere` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.22) Theorem | `theorem_III_4_22`, `theorem_III_4_22_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.23) Theorem | `theorem_III_4_23`, `theorem_III_4_23_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.30) Remark | `remark_III_4_30`, `remark_III_4_30_torus` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (5.3) Lemma | `lemma_III_5_3` | [`Section5.lean`](TomDieck/ChapterIII/Section5.lean) |
| (5.6) Display | `display_III_5_6` | [`Section5.lean`](TomDieck/ChapterIII/Section5.lean) |
| (6.7) Theorem | `theorem_III_6_7_i`, `theorem_III_6_7_ii` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.10) Display | `display_III_6_10` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.11) Lemma | `lemma_III_6_11` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.12) Theorem | `theorem_III_6_12` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.13) Theorem | `theorem_III_6_13` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.14) Corollary | `corollary_III_6_14` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |

### Chapter IV

The items of Chapter IV are formalized for finite groups `G` (see "Differences from the book"),
except (4.11) and (4.13)(i), which are stated for every compact, totally disconnected Hausdorff
space.

Chapter IV, Section 2: 6 of 21 numbered items. Section 4: 14 of 14. Section 5: 5 of 10.
Section 7: 3 of 8. Section 8: 13 of 13. Section 9: 5 of 12. Section 10: 1 of 21.

| Book | Lean | File |
| --- | --- | --- |
| (2.1) the marks `φ_H` | `display_IV_2_1` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.2) Proposition, basis and orbit decomposition | `proposition_IV_2_2` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.5) Proposition (Schwänzl) | `proposition_IV_2_5` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.12) restriction | `display_IV_2_12` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.13) fixed points `A(G) → A(WH)` | `display_IV_2_13` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.14) Proposition, induction `A(H) → A(G)` | `proposition_IV_2_14` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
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
| (8.10) Proposition, the universal Green functor | `proposition_IV_8_10` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.11) Proposition, `δ` is a ring homomorphism | `proposition_IV_8_11` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.12) Proposition, every Mackey functor is a `U`-module | `proposition_IV_8_12` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.13) Proposition, the natural transformation `h` | `proposition_IV_8_13` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (9.3) the induction maps `p(Σ, G/H)` | `definition_IV_9_3` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.4) the restriction maps `i(Σ, G/H)` | `definition_IV_9_4` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.5) Proposition | `proposition_IV_9_5` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.7) Proposition | `proposition_IV_9_7` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (9.8) Proposition | `proposition_IV_9_8` | [`Section9.lean`](TomDieck/ChapterIV/Section9.lean) |
| (10.8) Proposition (i), (ii) | `proposition_IV_10_8_i`, `proposition_IV_10_8_ii` | [`Section10.lean`](TomDieck/ChapterIV/Section10.lean) |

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

**Chapter I, (11.16), pp. 82–83.** Only the first statement of (i), `S_y E_x = 0` for non-isomorphic
`x` and `y`, is stated. This version is confirmed by the maintainer. Kind: weaker.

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

**Chapter II, Section 3: groups** (restricted). `G` is a discrete group (the book: a compact Lie
group), so `G₀ = 1`, the modules over `ℤ[G/G₀]` are `ℤG`-modules (`Rep ℤ G`) and (3.4) is the
identity; spaces, the group and coefficients are in `Type`. The statements hold for any relative
`G`-complex; freeness of the action on `X ∖ A` is a hypothesis only where the book uses it (p. 113,
free chain groups and cochains as functions on cells). This restriction is confirmed by the
maintainer.

**Chapter II, Section 3: cellular chains** (encoding). The cellular chains are those of the
classical CW structure with the ordinary cells `(j, gH_j)` and the same skeleta
(`TopComb.RelGCWComplex.toRelCWComplex`, `coe_skeletonLT_toRelCWComplex`); `Cₙ(X, A)` is the
relative singular homology of the classical skeletal pair, which (3.1) identifies with
`(Xₙ, Xₙ₋₁)`. A cellular map in (3.5) is an equivariant map `C → C'` carrying each skeleton into the
corresponding skeleton (`RelGCWComplex.CellularGMap`); (3.5) is stated as the formula of the
induced map of cochains. "Vanishing above the cellular dimension" (p. 113) is stated for each
dimension without cells. These readings are confirmed by the maintainer.

**Display II(3.11) and Lemma II(3.12)** (weaker; encoding). The obstruction cochain is
`h_* ∂ : Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Y)` with values in the representation `Hₙ(Y; ℤ)`, the homological form
of the book's `h_* ∂ ρ⁻¹` with values in `πₙ Y` (they agree through the Hurewicz isomorphism for
`(n − 1)`-connected `n`-simple `Y`). The `G`-map `h : Xₙ → Y` is a map on the subspace `Xₙ`
(`RelGCWComplex.SkeletonGMap`), not a homotopy class. Of the exactness in (3.11) only the vanishing
for extendable maps is stated; the cellular description on p. 116 is stated with the attaching map
of an ordinary cell and the generator of `Hₙ(Sⁿ)`. These readings are confirmed by the maintainer.

**Lemma II(4.5)** (encoding). A `ℤW`-module is an abelian group with a distributive action of the
finite group `W`; `Hom` and `Hom_W` are the additive and the equivariant additive maps. In (ii) the
free `ℤW`-module is given by a `ℤ`-basis indexed by `W × ι` on which `W` acts by left multiplication
on the first index. Part (i) is stated pointwise. This encoding is confirmed by the maintainer.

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

**(4.1) (encoding).** "`H*(BH; M) = 0`" is read as the vanishing of the reduced cohomology,
`Hⁱ(BH; M) = 0` for `i > 0`. This reading is confirmed by the maintainer.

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

**(6.10) (encoding).** Stated for an arbitrary long exact sequence `U⁰ → V⁰ → W⁰ → U¹ → ⋯` of
vector spaces starting with an injection, in place of the sequence of the coefficient modules
`M₁ → M₂ → M₃`. This encoding is confirmed by the maintainer.

**(6.11) (stronger).** Proved for every finite-dimensional representation of a finite `p`-group
over a field of characteristic `p` (`TopComb.exists_trivialFiltration_of_isPGroup`), and stated for
`𝔽_p[ℤ/p]`. This version is confirmed by the maintainer.

**(6.13), (6.14) (restricted).** `X` is Hausdorff. This restriction is confirmed by the maintainer.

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
functor is `S ↦ A(G; S)` on all finite `G`-sets with the fibre product over `S` as product (the
isomorphism `U(G/H) ≅ U(H)` is not stated); (8.12) and (8.13) are for Mackey functors and Green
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

**IV(9.8) (restricted, encoding).** For finite `G` and finite sets `N`, `M` of subgroups. The
condition on `M(p)` is stated as: for every `L ≤ H ∈ N`, each defining group `D` of `q(L, p)`
(`q(D, p) = q(L, p)` and `p ∤ |WD|`) is subconjugate to a member of `M`. Instead of the equality
`Ke(N) + Im(M(p)) = A(G)_(p)` of `(p)`-localizations, the statement gives an integer `n` prime to
`p` (a unit after localizing) with `n = x + Σ_{K ∈ M} e^G_K(y_K)`, `r^G_H(x) = 0` for `H ∈ N`. This
restriction is confirmed by the maintainer.

**IV(10.8) (restricted, encoding).** For finite `G`. The localization of an `A(G)`-module at a prime
ideal `q` is `LocalizedModule q.primeCompl M`, and "`≠ 0`" is `Nontrivial`. This restriction is
confirmed by the maintainer.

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
(1.24) (Arens); (2.4), (2.7), (2.8), (2.13), (2.14); (2.10), (2.11), (2.12) Theorem and the first
part of (2.12) (Montgomery–Zippin, Myers–Steenrod, space forms, symmetric spaces: not planned);
(4.13); (5.1), (5.4), (5.6), (5.13), (5.15), (5.17); (6.6)–(6.8), (6.10), (6.11), (6.13)–(6.17)
(classifying spaces for families).

Chapter I, Sections 7–11, numbered items not yet formalized: (8.7)–(8.21);
(9.1)–(9.9); (10.7)–(10.13); (11.10), (11.17)–(11.43), and the rest of (11.16). Not stated either:
the definition of `G`-fibrations (p. 53) and the other exercises of (7.5).

### Chapter II

* Chapter II, Display (2.2) (elements of `π_q(h, b)` as diagrams): the disk lifting property
  `TopComb.HasDiskLifting` of the library is the vanishing of these sets, but the sets themselves
  are not defined.
* Chapter II, Lemma (2.3) (a special case of the Blakers–Massey excision theorem, cited from tom
  Dieck–Kamps–Puppe): (2.4) is proved without it, by compressing maps of disks cell by cell.
* Chapter II, (2.8)–(2.10) (suspension, the equivariant Freudenthal theorem): not yet formalized.

Chapter II, Sections 3–5, open items:

* II §3 for compact Lie groups of positive dimension; for discrete groups: (3.4) (the identity),
  (3.6)–(3.9) (external products of pairs and the suspension isomorphism need a product
  `G`-complex structure on `(I, ∂I) × (X, A)` and the boundary formula of the cross product), the
  rest of (3.11) and (3.10), (3.13)–(3.17) (the converse of (3.11) needs the Hurewicz theorem for
  the attaching spheres in `Y` and the equivariant extension over the cells; difference cochains
  need the suspension isomorphism), (3.18)–(3.20) (the fundamental class `ι(Y)`).
* II §4 except (4.5): they need the cohomology of §3, degrees of fixed point maps and the free
  `ℤ/m`-complex structures on representation spheres; (4.14) is quoted from Löffler and not
  planned.
* II §5 except (5.8), (5.10): (5.1)–(5.3), (5.6), (5.7), (5.9), (5.11)–(5.15) and the necessity in
  (5.17) use equivariant K-theory (not planned); (5.4), (5.5) need the characters of exterior
  powers; (5.16) the real representations of tori; the sufficiency in (5.17) and (5.18) the
  obstruction theory of §3.

Chapter II, Sections 6–10, open items:

* II(9.7): the identification of the cellular groups `𝔥*(X, A; M(G))` of §3 needs the cellular
  cohomology of relatively free `G`-complexes.
* The rational isomorphism `H*(X, A) ≅ H*(X/G, A/G)` in the remark on p. 167: it needs (9.13) for
  `S¹`-complexes and the homotopy triviality of the action of the finite subgroup.
* II(9.4)–(9.6), (9.9), (9.14), (9.15): Bredon homology and cohomology with Mackey coefficients
  (singular chains of the fixed point systems `S ↦ Hom_G(S, X)` tensored over the category of
  finite `G`-sets) are not built yet.
* II §§6–8 otherwise and §10: they need pointed equivariant homotopy and stabilization,
  equivariant ENR and fixed point index theory, families and `G`-CW complexes (not yet formalized).

### Chapter III

* III(1.14) (the Leray–Hirsch theorem for `X_G → BG`): the colimit step over the directed union of
  finite unions of trivializing sets is in the library (as for the Thom isomorphism, field
  coefficients), and the product case is TauCeti's; the Mayer–Vietoris step for a family of classes
  of different degrees, which the induction over finite unions needs, is not built yet.

### Chapter IV

Chapter IV, open items:

* IV(2.8) (the permutation representation `χ_G[S] = ℚ(S)`): needs the rational representation
  ring of a finite group.
* IV(2.16) (multiplicative induction) and IV(2.18) (quotients by a finite normal subgroup): the
  `G`-sets `Hom_K(G, X)` and `X/L` and their fixed point formulas are not built yet; (2.16) also
  needs the extension of `X ↦ Hom_K(G, X)` from `G`-sets to all of `A(K)`.
* IV(5.3), (5.4) (the congruences grouped by conjugacy classes, with the class sizes
  `|G/NH|` and `|NH/NH ∩ NK|`; (5.5) and (5.7) are stated).
* IV(10.9)–(10.15) (iterated localizations, the splitting of `A(G)_(p)`, the families `F_H`,
  `F'_H` and the ideals `A(G; F₁, F₂)`; the target of (10.15) could not be read in the copy of
  the book used).
* IV §9: (9.6) (the defect set) and (9.9)–(9.12): (9.9) needs the isomorphism
  `A(G; G/H) ≅ A(H)` of (8.10) and its compatibility with restriction and induction, and (9.10)–(9.12)
  build on (9.9) (the natural transformation `h` of (8.13) is stated).
* IV(1.28)–(1.33) (Lück's universal functorial additive invariants).

## Building and checking

```bash
scripts/verify.sh
```

## License and authorship

Apache 2.0 (see `LICENSE`). The Lean code was written by AI coding agents under the direction of
Florian Frick.
