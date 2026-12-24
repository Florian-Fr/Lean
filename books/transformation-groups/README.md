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

Chapter I, Section 1: 18 of 24 numbered items, and Exercises 1–15 of (1.25); the definitions (1.1),
(1.2), (1.7)–(1.9) and (1.17) are Mathlib's notions (see the module documentation of
`Section1.lean`).
Chapter I, Section 2: 16 of 32 numbered items ((2.11) in part: Theorem 2), and item (2.18), see below; Exercises
1–16 of (2.19) (9 in part).
Chapter I, Section 3: 24 of 24 numbered items, and Exercises 1–27 of (3.25) (17 and 24 in
part, 26 restricted).
Chapter I, Section 4: 11 of 13 numbered items, and Exercises 1–12 of (4.14); the definitions (4.1) and (4.2) are the restricted
action and `TopComb.TwistedProduct`.
Chapter I, Section 5: 14 of 17 numbered items, and Exercises 1–7 and 9 of (5.18) (Exercise 8
is in Chapter IV, Section 3).
Chapter I, Section 6: 16 of 17 numbered items, and Exercises 1–7 of (6.18).
Chapter I, Section 7: 4 of 4 numbered items, the definition of a `G`-fibration (p. 53), and Exercises
1–9 of (7.5).
Chapter I, Section 8: 22 of 22 numbered items ((8.8) in part), including (8.13) and (8.15) for
compact Lie groups, and the classification on pp. 59–60 in part.
Chapter I, Section 9: 9 of 9 numbered items, and Exercises 1–6 of (9.10) (Exercise 1 for trivial
`G`-spaces `X` with `X` compact).
Chapter I, Section 10 covers 13 of 13 numbered items ((10.12) in part), with the topological
hypotheses and the scope of the Borel comparison described below.
Chapter I, Section 11: 43 of 43 numbered items ((11.2) the anti-isomorphism, (11.3), (11.10)
and (11.16) in part).
Exercises of Sections 8, 10 and 11: Exercises 1–15 of (8.22), Exercises 1–8 of (10.14), and Exercises 1–10 of (11.44).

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
| (1.24) Proposition, `Homeo(X)` for locally compact, locally connected `X` | `proposition_I_1_24`, `proposition_I_1_24_action` | [`Section1HomeomorphismGroup.lean`](TomDieck/ChapterI/Section1HomeomorphismGroup.lean) |
| Remark before (1.24), p. 8, a space `X` for which `f ↦ f⁻¹` is not continuous | `remark_I_1_24` | [`Section1HomeomorphismGroup.lean`](TomDieck/ChapterI/Section1HomeomorphismGroup.lean) |
| (1.25) Exercise 1 | `exercise_I_1_25_1`, `exercise_I_1_25_1_double` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 2 | `exercise_I_1_25_2` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 3 | `proposition_I_1_6`, `display_I_1_11`, `display_I_1_12`, `proposition_I_1_15` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.25) Exercise 4 | `exercise_I_1_25_4` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 5 | `exercise_I_1_25_5` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 6 | `exercise_I_1_25_6`, `exercise_I_1_25_6_hausdorff` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 7 | `exercise_I_1_25_7` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 8 | `exercise_I_1_25_8` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 9 | `exercise_I_1_25_9` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 10 | `exercise_I_1_25_10` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 11 | `exercise_I_1_25_11` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 12 | `exercise_I_1_25_12` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 13 | `exercise_I_1_25_13`, `exercise_I_1_25_13_uncountable` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
| (1.25) Exercise 14 | `exercise_I_1_25_14` | [`Section1.lean`](TomDieck/ChapterI/Section1.lean) |
| (1.25) Exercise 15 | `exercise_I_1_25_15`, `exercise_I_1_25_15_wellOrder` | [`Section1Exercises.lean`](TomDieck/ChapterI/Section1Exercises.lean) |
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
| (2.4) `Sp(1) = SU(2) ≅ S³` | `display_I_2_4_symplectic` | [`Section2Groups.lean`](TomDieck/ChapterI/Section2Groups.lean) |
| (2.4) `U(1) ≅ SO(2) ≅ S¹` | `display_I_2_4_circle` | [`Section2Groups.lean`](TomDieck/ChapterI/Section2Groups.lean) |
| (2.4) compact abelian Lie groups are `Tᵏ × F` with `F` finite | `display_I_2_4_abelian` | [`Section2Groups.lean`](TomDieck/ChapterI/Section2Groups.lean) |
| (2.7) real representations of compact abelian groups | `display_I_2_7_real`, `display_I_2_7_irreducible` | [`Section2Groups.lean`](TomDieck/ChapterI/Section2Groups.lean) |
| (2.7) `ℝPⁿ` and `ℂPⁿ` as orbit spaces of free actions | `display_I_2_7_real_projective`, `display_I_2_7_complex_projective`, `display_I_2_7_complex_projective_manifold` | [`Section2Projective.lean`](TomDieck/ChapterI/Section2Projective.lean) |
| (2.7) `ℝPⁿ` as a smooth manifold, the covering `Sⁿ → ℝPⁿ`, the manifold of lines, action of `O(n + 1)` | `display_I_2_7_real_projective_manifold`, `display_I_2_7_real_projective_lines`, `display_I_2_7_real_projective_action` | [`Section2ManifoldsMore.lean`](TomDieck/ChapterI/Section2ManifoldsMore.lean) |
| (2.7) lens spaces as differentiable manifolds | `display_I_2_7_lens_manifold` | [`Section2ExercisesMore.lean`](TomDieck/ChapterI/Section2ExercisesMore.lean) |
| (2.8) fixed points on `P(V)` | `display_I_2_8`, `display_I_2_8_nonabelian`, `display_I_2_8_decomposition` | [`Section2Projective.lean`](TomDieck/ChapterI/Section2Projective.lean) |
| (2.11) Theorem 2: isometry groups are locally compact | `theorem_I_2_11_2` | [`Section3ExercisesMore.lean`](TomDieck/ChapterI/Section3ExercisesMore.lean) |
| (2.13) spheres in complex space | `display_I_2_13_complexSphere` | [`Section2Homogeneous.lean`](TomDieck/ChapterI/Section2Homogeneous.lean) |
| (2.13) Stiefel and Grassmann manifolds | `display_I_2_13_stiefel`, `display_I_2_13_grassmann` | [`Section2Homogeneous.lean`](TomDieck/ChapterI/Section2Homogeneous.lean) |
| (2.13) flag manifolds `U(n)/T(n) ≅ F(ℂⁿ) ≅ GL(n, ℂ)/B` | `display_I_2_13_flags`, `display_I_2_13_flags_gl` | [`Section2Homogeneous.lean`](TomDieck/ChapterI/Section2Homogeneous.lean) |
| (2.13) the quadric, `O(n, 1)` and its components, `Q ≅ SO(n, 1)⁺/SO(n)` | `display_I_2_13_quadric`, `display_I_2_13_lorentz`, `display_I_2_13_hyperbolic` | [`Section2Homogeneous.lean`](TomDieck/ChapterI/Section2Homogeneous.lean) |
| (2.13) the upper half plane `SL(2, ℝ)/SO(2)` | `display_I_2_13_upperHalfPlane` | [`Section2Homogeneous.lean`](TomDieck/ChapterI/Section2Homogeneous.lean) |
| (2.13) Grassmann manifolds as real analytic and complex manifolds, charts `Hom(P, Q)`, action of `GL(n, 𝕜)` | `display_I_2_13_grassmannManifold`, `display_I_2_13_grassmannAction` | [`Section2Manifolds.lean`](TomDieck/ChapterI/Section2Manifolds.lean) |
| (2.13) the metric of hyperbolic space and its isometry group `O(n, 1)⁺` | `display_I_2_13_metric`, `display_I_2_13_isometryGroup` | [`Section2Manifolds.lean`](TomDieck/ChapterI/Section2Manifolds.lean) |
| (2.13) the flag manifold `F(ℂⁿ) ≅ GL(n, ℂ)/B` as a complex manifold, holomorphic action of `GL(n, ℂ)` | `display_I_2_13_flagManifold`, `display_I_2_13_flagAction` | [`Section2ManifoldsMore.lean`](TomDieck/ChapterI/Section2ManifoldsMore.lean) |
| (2.14) invariant polynomials are finitely generated | `display_I_2_14` | [`Section2Invariants.lean`](TomDieck/ChapterI/Section2Invariants.lean) |
| (2.18) Proposition 1 | `proposition_I_2_18_1` | [`Section2.lean`](TomDieck/ChapterI/Section2.lean) |
| (2.19) Exercise 1 | `exercise_I_2_19_1` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 2 | `exercise_I_2_19_2` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 3 | `exercise_I_2_19_3` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 4 | `exercise_I_2_19_4` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 5 | `exercise_I_2_19_5` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 6 | `exercise_I_2_19_6` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 7 | `exercise_I_2_19_7` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 8 | `exercise_I_2_19_8_freeProduct`, `exercise_I_2_19_8_translations`, `exercise_I_2_19_8_fundamentalDomain` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 9 | `exercise_I_2_19_9` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 10 | `exercise_I_2_19_10` | [`Section2ExercisesSymmetric.lean`](TomDieck/ChapterI/Section2ExercisesSymmetric.lean) |
| (2.19) Exercise 11 | `exercise_I_2_19_11_i_bundle`, `exercise_I_2_19_11_i_fibre`, `exercise_I_2_19_11_i_forms`, `exercise_I_2_19_11_ii` | [`Section2ExercisesSymmetric.lean`](TomDieck/ChapterI/Section2ExercisesSymmetric.lean) |
| (2.19) Exercise 11 (i), triviality of the bundle, the Möbius band | `exercise_I_2_19_11_i_trivial`, `exercise_I_2_19_11_i_moebius` | [`Section2ExercisesMore.lean`](TomDieck/ChapterI/Section2ExercisesMore.lean) |
| (2.19) Exercise 12 | `exercise_I_2_19_12` | [`Section2ExercisesLinear.lean`](TomDieck/ChapterI/Section2ExercisesLinear.lean) |
| (2.19) Exercise 13 | `exercise_I_2_19_13` | [`Section2Exercises.lean`](TomDieck/ChapterI/Section2Exercises.lean) |
| (2.19) Exercise 14 | `exercise_I_2_19_14` | [`Section2ExercisesLinear.lean`](TomDieck/ChapterI/Section2ExercisesLinear.lean) |
| (2.19) Exercise 15 | `exercise_I_2_19_15_isotropy`, `exercise_I_2_19_15_orbits`, `exercise_I_2_19_15_orbitSpace` | [`Section2ExercisesLinear.lean`](TomDieck/ChapterI/Section2ExercisesLinear.lean) |
| (2.19) Exercise 16 | `exercise_I_2_19_16_ball`, `exercise_I_2_19_16_conformal`, `exercise_I_2_19_16_quadric` | [`Section2ExercisesMore.lean`](TomDieck/ChapterI/Section2ExercisesMore.lean) |
| (2.19) Exercise 16, `O(n, 1)⁺` is the group of the conformal automorphisms of `Sⁿ⁻¹`, `n ≥ 3` | `exercise_I_2_19_16_automorphisms`, `exercise_I_2_19_16_automorphisms_differentiable` | [`Section2Conformal.lean`](TomDieck/ChapterI/Section2Conformal.lean) |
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
| (3.25) Exercise 1 | `exercise_I_3_25_1` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 2 | `exercise_I_3_25_2` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 3 | `exercise_I_3_25_3` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 4 | `exercise_I_3_25_4` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 5 | `exercise_I_3_25_5` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 6 | `exercise_I_3_25_6` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 7 | `exercise_I_3_25_7` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 8 | `exercise_I_3_25_8` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 9 | `exercise_I_3_25_9` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 10 | `exercise_I_3_25_10` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 11 | `exercise_I_3_25_11` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 12 | `exercise_I_3_25_12` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 13 | `exercise_I_3_25_13` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 14 | `exercise_I_3_25_14` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 15 | `exercise_I_3_25_15` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 16 | `exercise_I_3_25_16` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 17 | `exercise_I_3_25_17` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 18 | `exercise_I_3_25_18` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 19 | `exercise_I_3_25_19` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 20 (i) | `exercise_I_3_25_20_i` | [`Section3ExercisesMore.lean`](TomDieck/ChapterI/Section3ExercisesMore.lean) |
| (3.25) Exercise 20 (ii) | `exercise_I_3_25_20_ii` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 21 | `exercise_I_3_25_21` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 22 | `exercise_I_3_25_22` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 23 | `exercise_I_3_25_23` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 24 | `exercise_I_3_25_24`, `exercise_I_3_25_24_upperHalfPlane` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 25 | `exercise_I_3_25_25` | [`Section3Exercises.lean`](TomDieck/ChapterI/Section3Exercises.lean) |
| (3.25) Exercise 26, connected spaces; spaces with compact balls | `exercise_I_3_25_26`, `exercise_I_3_25_26_properSpace` | [`Section3ExercisesMore.lean`](TomDieck/ChapterI/Section3ExercisesMore.lean) |
| On (3.25) Exercise 26, an example | `exercise_I_3_25_26_twoLines` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
| (3.25) Exercise 27, for `Sⁿ`, `n ≥ 1` | `exercise_I_3_25_27_sphere` | [`Section3ExercisesMore.lean`](TomDieck/ChapterI/Section3ExercisesMore.lean) |
| (3.25) Exercise 27, for `S²` | `exercise_I_3_25_27`, `exercise_I_3_25_27_picard` | [`Section3ExercisesExamples.lean`](TomDieck/ChapterI/Section3ExercisesExamples.lean) |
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
| (4.14) Exercise 1 | `exercise_I_4_14_1` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 2 | `exercise_I_4_14_2` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 3 | `exercise_I_4_14_3` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 4 | `exercise_I_4_14_4` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 5 | `exercise_I_4_14_5` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 6 | `proposition_I_4_5`, `display_I_4_6`, `display_I_4_7`, `display_I_4_13` | [`Section4.lean`](TomDieck/ChapterI/Section4.lean) |
| (4.14) Exercise 7 | `exercise_I_4_14_7`, `exercise_I_4_14_7_natural`, `exercise_I_4_14_7_unpointed` | [`Section4ExercisesMore.lean`](TomDieck/ChapterI/Section4ExercisesMore.lean) |
| (4.14) Exercise 8 | `exercise_I_4_14_8` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| (4.14) Exercise 9 | `exercise_I_4_14_9` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 10 | `exercise_I_4_14_10` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 11 | `exercise_I_4_14_11` | [`Section4Exercises.lean`](TomDieck/ChapterI/Section4Exercises.lean) |
| (4.14) Exercise 12 | `exercise_I_4_14_12_induction`, `exercise_I_4_14_12_coinduction`, `exercise_I_4_14_12_exponential` | [`Section4ExercisesMore.lean`](TomDieck/ChapterI/Section4ExercisesMore.lean) |
| (5.1) Proposition, with proof (Exercise 4 of (5.18)) | `proposition_I_5_1` | [`Section5Quotients.lean`](TomDieck/ChapterI/Section5Quotients.lean) |
| (5.2) Proposition | `proposition_I_5_2`, `proposition_I_5_2_unique` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.3) Proposition | `proposition_I_5_3` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.5) Theorem | `theorem_I_5_5` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.7) Theorem | `theorem_I_5_7` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.9) Theorem | `theorem_I_5_9` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.10) Proposition | `proposition_I_5_10` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.11) Theorem | `theorem_I_5_11` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.14) Theorem | `theorem_I_5_14` | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (5.4) Proposition | `proposition_I_5_4` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| p. 40, `G ×_H V` as a `G`-manifold over `G/H` | `twistedProduct_smooth` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| (5.6) Theorem, existence | `theorem_I_5_6` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| (5.6) Theorem, uniqueness | `theorem_I_5_6_unique` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| p. 40, slice representation `T_m M / T_m(G m)` | `theorem_I_5_6_sliceRepresentation` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| p. 40, tangential representation at a fixed point | `theorem_I_5_6_tangentialRepresentation` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| (5.13) Proposition | `proposition_I_5_13` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| p. 42, `M^G` is a closed submanifold | `proposition_I_5_13_fixedPoints` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| (5.15) Proposition | `proposition_I_5_15` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| (5.17) Proposition | `proposition_I_5_17` | [`Section5Smooth.lean`](TomDieck/ChapterI/Section5Smooth.lean) |
| (5.18) Exercise 1 | `exercise_I_5_18_1` | [`Section5Exercises.lean`](TomDieck/ChapterI/Section5Exercises.lean) |
| (5.18) Exercise 2 | `exercise_I_5_18_2` | [`Section5Exercises.lean`](TomDieck/ChapterI/Section5Exercises.lean) |
| (5.18) Exercise 3 | `exercise_I_5_18_3`, `exercise_I_5_18_3_compact` | [`Section5Exercises.lean`](TomDieck/ChapterI/Section5Exercises.lean) |
| (5.18) Exercise 4 | `proposition_I_5_1` | [`Section5Quotients.lean`](TomDieck/ChapterI/Section5Quotients.lean) |
| (5.18) Exercise 5 | `exercise_I_5_18_5_submanifold`, `exercise_I_5_18_5_bundle`, `exercise_I_5_18_5_addition`, `exercise_I_5_18_5` | [`Section5TubularNeighborhoods.lean`](TomDieck/ChapterI/Section5TubularNeighborhoods.lean) |
| (5.18) Exercise 6 | `exercise_I_5_18_6`, `exercise_I_5_18_6_metric` | [`Section5Exercises.lean`](TomDieck/ChapterI/Section5Exercises.lean) |
| (5.18) Exercise 7 | `exercise_I_5_18_7` | [`Section5Exercises.lean`](TomDieck/ChapterI/Section5Exercises.lean) |
| (5.18) Exercise 9 | `exercise_I_5_18_9` | [`Section5Exercises.lean`](TomDieck/ChapterI/Section5Exercises.lean) |
| (6.1) Definition | `familyPart` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.2) Proposition | `proposition_I_6_2` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.3) | `display_I_6_3` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.4), (6.5) Definition, `𝔉`-numerable `G`-spaces | `TopComb.IsFamilyNumerable`, `definition_I_6_5` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.6) Theorem | `theorem_I_6_6`, `theorem_I_6_6_uniqueness` | [`Section6Classifying.lean`](TomDieck/ChapterI/Section6Classifying.lean) |
| The join of a family of spaces, (6.7) | `definition_I_6_7_join`, `display_I_6_7` | [`Section6Join.lean`](TomDieck/ChapterI/Section6Join.lean) |
| (6.8), the Milnor topology and the action on the join | `display_I_6_8`, `display_I_6_8_continuous_iff`, `display_I_6_8_action` | [`Section6Join.lean`](TomDieck/ChapterI/Section6Join.lean) |
| (6.9) Lemma (Dold) | `lemma_I_6_9` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.10) Definition of `E(𝔉)` | `TopComb.FamilyClassifyingSpace`, `definition_I_6_10`, `definition_I_6_10_choice` | [`Section6Join.lean`](TomDieck/ChapterI/Section6Join.lean) |
| (6.11) Lemma | `lemma_I_6_11` | [`Section6Join.lean`](TomDieck/ChapterI/Section6Join.lean) |
| (6.12) Lemma | `lemma_I_6_12` | [`Section6.lean`](TomDieck/ChapterI/Section6.lean) |
| (6.13) Lemma | `lemma_I_6_13` | [`Section6Classifying.lean`](TomDieck/ChapterI/Section6Classifying.lean) |
| (6.14) Proposition | `proposition_I_6_14` | [`Section6Classifying.lean`](TomDieck/ChapterI/Section6Classifying.lean) |
| (6.15) | `display_I_6_15` | [`Section6Classifying.lean`](TomDieck/ChapterI/Section6Classifying.lean) |
| (6.17) Proposition | `proposition_I_6_17` | [`Section6Classifying.lean`](TomDieck/ChapterI/Section6Classifying.lean) |
| (6.18) Exercise 1 | `exercise_I_6_18_1`, `exercise_I_6_18_1_family` | [`Section6ExercisesMore.lean`](TomDieck/ChapterI/Section6ExercisesMore.lean) |
| (6.18) Exercise 2 | `exercise_I_6_18_2` | [`Section6ExercisesMore.lean`](TomDieck/ChapterI/Section6ExercisesMore.lean) |
| (6.18) Exercise 3 | `exercise_I_6_18_3` | [`Section6Join.lean`](TomDieck/ChapterI/Section6Join.lean) |
| (6.18) Exercise 4 | `exercise_I_6_18_4` | [`Section6ExercisesMore.lean`](TomDieck/ChapterI/Section6ExercisesMore.lean) |
| (6.18) Exercise 5 | `exercise_I_6_18_5` | [`Section6Classifying.lean`](TomDieck/ChapterI/Section6Classifying.lean) |
| (6.18) Exercise 6 | `exercise_I_6_18_6`, `exercise_I_6_18_6_closed`, `exercise_I_6_18_6_numerable`, `exercise_I_6_18_6_classifying` | [`Section6ExercisesMore.lean`](TomDieck/ChapterI/Section6ExercisesMore.lean) |
| (6.18) Exercise 7 | `exercise_I_6_18_7`, `exercise_I_6_18_7_inter` | [`Section6ExercisesMore.lean`](TomDieck/ChapterI/Section6ExercisesMore.lean) |
| (7.1) Definition, admissible pairs | `TopComb.IsAdmissible` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.2) Proposition | `proposition_I_7_2` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.3) Proposition | `proposition_I_7_3` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.4) Proposition | `proposition_I_7_4` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.5) Exercise 1 | `exercise_I_7_5_1` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.5) Exercise 2 | `exercise_I_7_5_2` | [`Section7FibrationsPairs.lean`](TomDieck/ChapterI/Section7FibrationsPairs.lean) |
| (7.5) Exercise 3, first part | `exercise_I_7_5_3` | [`Section7.lean`](TomDieck/ChapterI/Section7.lean) |
| (7.5) Exercise 3, second part | `exercise_I_7_5_3_bundle` | [`Section7FibrationsPairs.lean`](TomDieck/ChapterI/Section7FibrationsPairs.lean) |
| Definition of a G-fibration, p. 53 | `definition_I_7_fibration`, `definition_I_7_fibration_universe` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
| (7.5) Exercise 4 | `exercise_I_7_5_4_i`, `exercise_I_7_5_4_ii`, `exercise_I_7_5_4_iii` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
| (7.5) Exercise 5 | `exercise_I_7_5_5`, `exercise_I_7_5_5_invariant` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
| (7.5) Exercise 6 | `exercise_I_7_5_6` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
| (7.5) Exercise 7 | `exercise_I_7_5_7` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
| (7.5) Exercise 8 | `exercise_I_7_5_8` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
| (7.5) Exercise 9 | `exercise_I_7_5_9` | [`Section7Fibrations.lean`](TomDieck/ChapterI/Section7Fibrations.lean) |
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
| (8.22) Exercise 1 | `exercise_I_8_22_1` | [`Section8Exercises.lean`](TomDieck/ChapterI/Section8Exercises.lean) |
| (8.22) Exercise 2, shrinkable maps and the universal property | `exercise_I_8_22_2_maps` | [`Section8ExercisesUniversal.lean`](TomDieck/ChapterI/Section8ExercisesUniversal.lean) |
| (8.22) Exercise 2, the bundle (8.11) | `exercise_I_8_22_2_join` | [`Section8ExercisesUniversal.lean`](TomDieck/ChapterI/Section8ExercisesUniversal.lean) |
| (8.22) Exercise 2, contractible total space | `exercise_I_8_22_2` | [`Section8Exercises.lean`](TomDieck/ChapterI/Section8Exercises.lean) |
| (8.22) Exercise 3 | `exercise_I_8_22_3` | [`Section8Exercises.lean`](TomDieck/ChapterI/Section8Exercises.lean) |
| (8.22) Exercise 4 | `exercise_I_8_22_4` | [`Section8Exercises.lean`](TomDieck/ChapterI/Section8Exercises.lean) |
| (8.22) Exercise 5 | `exercise_I_8_22_5` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 6 | `exercise_I_8_22_6` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 7 | `exercise_I_8_22_7` | [`Section8Exercises.lean`](TomDieck/ChapterI/Section8Exercises.lean) |
| (8.22) Exercise 8 | `exercise_I_8_22_8_i`, `exercise_I_8_22_8_ii`, `exercise_I_8_22_8_iii` | [`Section8Exercises.lean`](TomDieck/ChapterI/Section8Exercises.lean) |
| (8.22) Exercise 9 (i) | `exercise_I_8_22_9_i` | [`Section8ExercisesUniversal.lean`](TomDieck/ChapterI/Section8ExercisesUniversal.lean) |
| (8.22) Exercise 9 (ii) | `exercise_I_8_22_9_ii` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 9 (iii) | `exercise_I_8_22_9_iii` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 10 | `exercise_I_8_22_10` | [`Section8ExercisesUniversal.lean`](TomDieck/ChapterI/Section8ExercisesUniversal.lean) |
| (8.22) Exercise 11, change of the structure group | `exercise_I_8_22_11` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 11, the maps `B(ρ)` | `exercise_I_8_22_11_maps`, `exercise_I_8_22_11_comp` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 12, principal bundles | `exercise_I_8_22_12` | [`Section8ExercisesUniversal.lean`](TomDieck/ChapterI/Section8ExercisesUniversal.lean) |
| (8.22) Exercise 12, the maps `Bρ` for principal bundles | `exercise_I_8_22_12_maps` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 12, `(Γ, G)`-bundles | `exercise_I_8_22_12_equivariant`, `exercise_I_8_22_12_equivariant_maps` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 13 | `exercise_I_8_22_13` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 14 | `exercise_I_8_22_14`, `exercise_I_8_22_14_bijective` | [`Section8ExercisesMaps.lean`](TomDieck/ChapterI/Section8ExercisesMaps.lean) |
| (8.22) Exercise 15 | `exercise_I_8_22_15_simplicial`, `exercise_I_8_22_15` | [`Section8ExercisesRealization.lean`](TomDieck/ChapterI/Section8ExercisesRealization.lean) |
| p. 67, `G`-vector bundles | `vectorBundle_I_9` (`TopComb.EquivariantVectorBundle`) | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| pp. 67, 70, local objects, bundles over `G/H` | `localObject_I_9`, `bundleOverOrbit_I_9` | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| (9.1) Definition | `definition_I_9_1_trivialOver`, `definition_I_9_1_locallyTrivial`, `definition_I_9_1_finiteType`, `definition_I_9_1_numerable` | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| (9.2) Proposition | `proposition_I_9_2` | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| (9.3) Corollary | `corollary_I_9_3`, `corollary_I_9_3_completelyRegular` | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| (9.4) Proposition | `proposition_I_9_4`, `orbitBundle_I_9` | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| p. 68, isotypic decomposition of a representation | `isotypicSum_I_9` | [`Section9Isotypic.lean`](TomDieck/ChapterI/Section9Isotypic.lean) |
| (9.5) | `display_I_9_5`, `display_I_9_5_iso` | [`Section9Isotypic.lean`](TomDieck/ChapterI/Section9Isotypic.lean) |
| (9.8) | `display_I_9_8`, `display_I_9_8_converse` | [`Section9.lean`](TomDieck/ChapterI/Section9.lean) |
| Whitney sum of `G`-vector bundles, p. 69 | `whitneySum_I_9` | [`Section9Inverse.lean`](TomDieck/ChapterI/Section9Inverse.lean) |
| Inverse bundle, p. 69 | `definition_I_9_inverse` | [`Section9Inverse.lean`](TomDieck/ChapterI/Section9Inverse.lean) |
| `D(V)` is `ℝ`, `ℂ` or `ℍ`, p. 69 | `endomorphismAlgebra_I_9` | [`Section9Real.lean`](TomDieck/ChapterI/Section9Real.lean) |
| (9.6) | `display_I_9_6`, `display_I_9_6_iso`, `isotypicSum_I_9_6`, `balancedPart_I_9_6`, `balancedTensor_I_9_6` | [`Section9Real.lean`](TomDieck/ChapterI/Section9Real.lean) |
| (9.7) Proposition | `proposition_I_9_7`, `proposition_I_9_7_paracompact`, `proposition_I_9_7_compact`; the two steps of the proof: `classifyingMap_I_9_7`, `fibrewiseInjective_I_9_7`; "numerable of finite type": `definition_I_9_7_numerableFiniteType`, `numerableFiniteType_I_9_7` | [`Section9Inverse.lean`](TomDieck/ChapterI/Section9Inverse.lean) |
| (9.7), the condition "numerable of finite type": an example | `proposition_I_9_7_example` | [`Section9InverseExample.lean`](TomDieck/ChapterI/Section9InverseExample.lean) |
| (9.10) Exercise 1, free `G`-spaces | `exercise_I_9_10_1_free`, `exercise_I_9_10_1_free_natural` | [`Section9ExerciseBundleGroups.lean`](TomDieck/ChapterI/Section9ExerciseBundleGroups.lean) |
| (9.10) Exercise 1, trivial `G`-spaces | `exercise_I_9_10_1_trivial`, `exercise_I_9_10_1_trivial_natural`, `exercise_I_9_10_1_trivial_injective`, `exercise_I_9_10_1_trivial_infinite` | [`Section9ExerciseBundleGroups.lean`](TomDieck/ChapterI/Section9ExerciseBundleGroups.lean) |
| (9.10) Exercise 2 | `exercise_I_9_10_2`, `exercise_I_9_10_2_splitting` | [`Section9Inverse.lean`](TomDieck/ChapterI/Section9Inverse.lean) |
| (9.10) Exercise 3 | `exercise_I_9_10_3` | [`Section9Inverse.lean`](TomDieck/ChapterI/Section9Inverse.lean) |
| (9.10) Exercise 4 | `exercise_I_9_10_4`, `exercise_I_9_10_4_summand` | [`Section9Inverse.lean`](TomDieck/ChapterI/Section9Inverse.lean) |
| (9.10) Exercise 5 | `exercise_I_9_10_5` | [`Section9Exercises.lean`](TomDieck/ChapterI/Section9Exercises.lean) |
| (9.10) Exercise 6 | `exercise_I_9_10_6` | [`Section9Exercises.lean`](TomDieck/ChapterI/Section9Exercises.lean) |
| p. 70, normal representation, `V_x^{G_x} = 0` | `normalRepresentation_I_9` | [`Section9Strata.lean`](TomDieck/ChapterI/Section9Strata.lean) |
| pp. 70–71, normal orbit types | `normalOrbitType_I_9`, `normalOrbitType_I_9_smul` | [`Section9Strata.lean`](TomDieck/ChapterI/Section9Strata.lean) |
| (9.9) Proposition | `proposition_I_9_9`, `proposition_I_9_9_finrank`, `proposition_I_9_9_isClopen` | [`Section9Strata.lean`](TomDieck/ChapterI/Section9Strata.lean) |
| p. 70, normal bundle of an orbit `G ×_{G_x} S_x` | `normalBundle_orbit_I_9` | [`Section9NormalBundles.lean`](TomDieck/ChapterI/Section9NormalBundles.lean) |
| p. 71, proof of (9.9), structure group `NH/H` of `M_(H) → M_(H)/G` | `structureGroup_I_9`, `structureGroup_I_9_smooth` | [`Section9NormalBundles.lean`](TomDieck/ChapterI/Section9NormalBundles.lean) |
| p. 71, normal bundle `ν(M_(H), M)` | `normalBundle_stratum_I_9_local`, `normalBundle_stratum_I_9_fibre`, `normalBundle_stratum_I_9_partition`, `normalBundle_stratum_I_9_types` | [`Section9NormalBundles.lean`](TomDieck/ChapterI/Section9NormalBundles.lean) |
| p. 71, partial ordering of `Norm(G)` | `normalOrbitTypes_I_9_order` | [`Section9NormalBundles.lean`](TomDieck/ChapterI/Section9NormalBundles.lean) |
| p. 67, the tangent bundle is a differentiable `G`-vector bundle | `tangentBundle_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 69, the normal bundle in a representation is inverse to the tangent bundle | `inverseTangentBundle_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 69, `B(G, U(n))` classifies `n`-dimensional complex `G`-vector bundles | `classifyingSpace_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, components of `B(G, U(n))^H` and `H`-modules | `fixedPointComponents_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, the restriction to `B(G, U(n))^H` is universal, `H ◁ G` | `restrictedUniversalBundle_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, the partition into the `X_j` | `fixedPointPartition_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, the `G`-homotopy type of `X_j` | `fixedPointSplitting_I_9` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, bundles over `G/H`, smooth version | `homogeneousBundle_I_9_smooth` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, normal bundle of an orbit `G ×_{G_x} S_x`, smooth version | `normalBundle_orbit_I_9_smooth` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 70, `G ×_H V → G/H` is a differentiable `G`-vector bundle | `homogeneousBundle_I_9_isSmoothBundle` | [`Section9Models.lean`](TomDieck/ChapterI/Section9Models.lean) |
| p. 70, the first factor of `X_j` is a model of `B(G/H, U(j₀))` | `fixedPointFactor_I_9_model`, `fixedPointFactor_I_9_equiv` | [`Section9Models.lean`](TomDieck/ChapterI/Section9Models.lean) |
| p. 71, `NH/H` as a Lie group acting on `G/H` | `structureGroup_I_9_lieGroup` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 71, `M_H → M_(H)/G` as a smooth principal `NH/H`-bundle | `principalBundle_I_9_smooth` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
| p. 71, `G/H ×_{NH/H} M_H ≅ M_(H)`, smooth version | `associatedBundle_I_9_smooth` | [`Section9Smooth.lean`](TomDieck/ChapterI/Section9Smooth.lean) |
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
| (10.10), (10.12), p. 76, the connecting homomorphism `π₂(BW) → π₁(X(x))` and the first map of (10.10) | `connecting_I_10_10` | [`Section10Connecting.lean`](TomDieck/ChapterI/Section10Connecting.lean) |
| (10.12), p. 76, the diagram in the proof, with exact rows; (10.14) Exercise 4 | `proposition_I_10_12_diagram` | [`Section10Connecting.lean`](TomDieck/ChapterI/Section10Connecting.lean) |
| pp. 75–76, the connecting homomorphisms of (10.11) and of `W → EW → BW` by squares | `connecting_I_10_11_square`, `connecting_I_10_12_square` | [`Section10Connecting.lean`](TomDieck/ChapterI/Section10Connecting.lean) |
| (10.13) Contravariant universal covering functor and endpoint projection | `definition_I_10_13`, `definition_I_10_13_covering` | [`Section10Fundamental.lean`](TomDieck/ChapterI/Section10Fundamental.lean) |
| (10.14) Exercise 1 | `exercise_I_10_14_1` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
| (10.14) Exercise 2 | `exercise_I_10_14_2` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
| (10.14) Exercise 3 | `exercise_I_10_14_3` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
| (10.14) Exercise 5 | `exercise_I_10_14_5` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
| (10.14) Exercise 6 | `exercise_I_10_14_6`, `exercise_I_10_14_6_order`, `exercise_I_10_14_6_components` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
| (10.14) Exercise 7 | `exercise_I_10_14_7` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
| (10.14) Exercise 8 | `exercise_I_10_14_8` | [`Section10Exercises.lean`](TomDieck/ChapterI/Section10Exercises.lean) |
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
| (11.26)–(11.28) `K₁(RΓ)` and `Wh(RΓ)` with the printed relations, and their quotients `K̃₁`, `W̃h` | `definition_I_11_26_unreduced`, `definition_I_11_27_unreduced`, `definition_I_11_28_unreduced` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.26)–(11.28) `K₁ ≅ K̃₁ ⊕ K₀(free)` and `Wh ≅ W̃h ⊕ K₀(free)` | `display_I_11_28_sum` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.29) Splitting of `K₁` and `Wh` | `proposition_I_11_29_unreduced` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.30) Extension and external tensor product | `display_I_11_30`, `display_I_11_30_generators` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.31) Exact sequence of modules | `display_I_11_31`, `display_I_11_31_exact` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.31) Natural isomorphism for splitting and its action on classes | `display_I_11_31_splitting`, `display_I_11_31_classes` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.32) Generators of the singular part | `display_I_11_32` | [`Section11External.lean`](TomDieck/ChapterI/Section11External.lean) |
| (11.33), (11.34) Extension and splitting under induction | `display_I_11_33`, `display_I_11_34` | [`Section11KTheory.lean`](TomDieck/ChapterI/Section11KTheory.lean) |
| (11.33), (11.34) for `K₁` and `Wh` | `display_I_11_33_unreduced`, `display_I_11_34_unreduced` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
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
| (11.41), (11.42) for `K₁` and `Wh` | `display_I_11_41_unreduced`, `display_I_11_42_unreduced` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.43) for `K₁` and `Wh` | `proposition_I_11_43_unreduced_induction`, `proposition_I_11_43_unreduced_restriction` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.44) Exercise 1 | `exercise_I_11_44_1`, `exercise_I_11_44_1_sum`, `exercise_I_11_44_1_tensor`, `exercise_I_11_44_1_distributive`, `exercise_I_11_44_1_adjunction` | [`Section11ExercisesTensor.lean`](TomDieck/ChapterI/Section11ExercisesTensor.lean) |
| (11.44) Exercise 2, characterizations of projective modules | `exercise_I_11_44_2`, `exercise_I_11_44_2_iii`, `exercise_I_11_44_2_finite` | [`Section11Exercises.lean`](TomDieck/ChapterI/Section11Exercises.lean) |
| (11.44) Exercise 2, direct sums | `exercise_I_11_44_2_sum` | [`Section11Exercises.lean`](TomDieck/ChapterI/Section11Exercises.lean) |
| (11.44) Exercise 2, tensor products | `exercise_I_11_44_2_tensor` | [`Section11ExercisesTensor.lean`](TomDieck/ChapterI/Section11ExercisesTensor.lean) |
| (11.44) Exercise 3 | `exercise_I_11_44_3` | [`Section11Exercises.lean`](TomDieck/ChapterI/Section11Exercises.lean) |
| (11.44) Exercise 4 | `exercise_I_11_44_4` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.44) Exercise 5 | `exercise_I_11_44_5`, `exercise_I_11_44_5_index` | [`Section11Exercises.lean`](TomDieck/ChapterI/Section11Exercises.lean) |
| (11.44) Exercise 6 | `exercise_I_11_44_6`, `exercise_I_11_44_6_matrices` | [`Section11Exercises.lean`](TomDieck/ChapterI/Section11Exercises.lean) |
| (11.44) Exercise 7, first factor `K₀(free)` | `exercise_I_11_44_7`, `exercise_I_11_44_7_splitting` | [`Section11ExercisesTensor.lean`](TomDieck/ChapterI/Section11ExercisesTensor.lean) |
| (11.44) Exercise 7, the triples `(K₁, K₁, K₁)`, `(Wh, Wh, Wh)` | `exercise_I_11_44_7_unreduced`, `exercise_I_11_44_7_unreduced_components`, `exercise_I_11_44_7_unreduced_splitting` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.44) Exercise 7, the triples `(K₀(free), K₁, K₁)`, `(K₀(free), Wh, Wh)` | `exercise_I_11_44_7_unreduced_free`, `exercise_I_11_44_7_unreduced_free_splitting` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.44) Exercise 8 | `exercise_I_11_44_8` | [`Section11Exercises.lean`](TomDieck/ChapterI/Section11Exercises.lean) |
| (11.44) Exercise 9 | `exercise_I_11_44_9` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |
| (11.44) Exercise 10 | `exercise_I_11_44_10_zero`, `exercise_I_11_44_10_one`; the group `K₁(R[x])` of (11.26): `exercise_I_11_44_10_unreduced` | [`Section11Unreduced.lean`](TomDieck/ChapterI/Section11Unreduced.lean) |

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

Chapter II, Section 2: 10 of 10 numbered items ((2.1)–(2.7), and (2.8)–(2.10), the equivariant
Freudenthal theorem, for compact Lie groups) and Exercises 1 (the case of one cell), 2 (which asks for (2.3)) and 3–9 of (2.11) (3, 8 and 9 for compact Lie groups; in Exercise 3 the representation `V` depends on `U`). The definitions of Section 2 are in the shared library: `n`-connected pairs
`TopComb.IsNConnectedPair` (p. 104), `ν`-equivalences `TopComb.IsNuEquivalence` and the cellular
dimension `TopComb.RelGCWComplex.DimLE`, `DimLT` (p. 106), `G`-homotopy sets
`TopComb.GHomotopySet` with `f_* = GHomotopySet.mapRight f`.

| Result | Lean | File |
| --- | --- | --- |
| (2.1) Theorem | `theorem_II_2_1` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.2) Display, p. 105 | `display_II_2_2` | [`Section2Exercises.lean`](TomDieck/ChapterII/Section2Exercises.lean) |
| p. 105, `n`-connected maps and `π_q(h, b)` | `unnumbered_II_2_p105` | [`Section2Exercises.lean`](TomDieck/ChapterII/Section2Exercises.lean) |
| p. 105, the groups `π_q(h, b)` and the exact homotopy sequence of a map | `unnumbered_II_2_p105_mappingCylinder`, `unnumbered_II_2_p105_exact`, `unnumbered_II_2_p105_maps`, `unnumbered_II_2_p105_group`, `unnumbered_II_2_p105_comm` | [`Section2HomotopyGroups.lean`](TomDieck/ChapterII/Section2HomotopyGroups.lean) |
| (2.3) Lemma | `lemma_II_2_3` | [`Section2BlakersMassey.lean`](TomDieck/ChapterII/Section2BlakersMassey.lean) |
| (2.4) Lemma | `lemma_II_2_4` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.5) Proposition | `proposition_II_2_5` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.6) Proposition | `proposition_II_2_6` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.7) Proposition | `proposition_II_2_7` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.8) Display, the suspension map `Σ^V` | `display_II_2_8` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| p. 107–108 Adjunction of `Σ^V` and `Ω^V`; the diagram with `η` | `adjunction_II_2_8`, `diagram_II_2_8` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| p. 108 The number `Hur(B)` | `definition_II_2_Hur` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| (2.9) Conditions (i), (ii); finite `G` | `Condition_II_2_9` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| (2.10) Theorem; finite `G` | `theorem_II_2_10`, `theorem_II_2_10_complex` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| p. 108 `Σ^V` on homotopy sets, from (2.10) and (2.6); finite `G` | `theorem_II_2_10_homotopySets` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| (2.11) Exercise 1 | `exercise_II_2_11_1` | [`Section2.lean`](TomDieck/ChapterII/Section2.lean) |
| (2.11) Exercise 3; finite `G` | `IsLargeFor_II_2_11_3`, `exercise_II_2_11_3`, `exercise_II_2_11_3_exists` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| (2.11) Exercise 4 (i) | `exercise_II_2_11_4_i` | [`Section2Exercises.lean`](TomDieck/ChapterII/Section2Exercises.lean) |
| (2.11) Exercise 4 (ii) | `exercise_II_2_11_4_ii` | [`Section2Exercises.lean`](TomDieck/ChapterII/Section2Exercises.lean) |
| (2.11) Exercise 5 | `exercise_II_2_11_5` | [`Section2Exercises.lean`](TomDieck/ChapterII/Section2Exercises.lean) |
| (2.11) Exercise 6 | `exercise_II_2_11_6` | [`Section2HomotopyGroups.lean`](TomDieck/ChapterII/Section2HomotopyGroups.lean) |
| (2.11) Exercise 7, `π^G_{i+V}(X)`, `π^G_{i+V}(X, A)` and their exact sequence | `exercise_II_2_11_7_sets`, `exercise_II_2_11_7_functorial`, `exercise_II_2_11_7_group`, `exercise_II_2_11_7_comm`, `exercise_II_2_11_7_relGroup`, `exercise_II_2_11_7_relComm`, `exercise_II_2_11_7_map_mul`, `exercise_II_2_11_7_exact`, `exercise_II_2_11_7_homomorphisms`, `exercise_II_2_11_7_natural` | [`Section2HomotopyGroups.lean`](TomDieck/ChapterII/Section2HomotopyGroups.lean) |
| (2.11) Exercise 8; finite `G` | `exercise_II_2_11_8_bijective`, `exercise_II_2_11_8_surjective` | [`Section2HomotopyGroups.lean`](TomDieck/ChapterII/Section2HomotopyGroups.lean) |
| (2.11) Exercise 9; finite `G` | `exercise_II_2_11_9` | [`Section2Suspension.lean`](TomDieck/ChapterII/Section2Suspension.lean) |
| (2.9) Conditions (i), (ii), compact Lie `G` | `Condition_II_2_9_lie`, `condition_II_2_9_lie_iff` | [`Section2SuspensionLie.lean`](TomDieck/ChapterII/Section2SuspensionLie.lean) |
| (2.10) Theorem, compact Lie `G` | `theorem_II_2_10_lie`, `theorem_II_2_10_complex_lie`, `theorem_II_2_10_genr_lie`, `theorem_II_2_10_lie_weylDim` (with the dimensions of the orbit sets), `theorem_II_2_10_of_lie` (finite `G` as a case) | [`Section2SuspensionLie.lean`](TomDieck/ChapterII/Section2SuspensionLie.lean) |
| p. 108 `Σ^V` on homotopy sets, compact Lie `G` | `theorem_II_2_10_homotopySets_lie`, `theorem_II_2_10_spheres_lie` | [`Section2SuspensionLie.lean`](TomDieck/ChapterII/Section2SuspensionLie.lean) |
| (2.11) Exercise 3, compact Lie `G` | `IsLargeFor_II_2_11_3_lie`, `IsLargeFor_II_2_11_3.lie`, `exercise_II_2_11_3_lie`, `exercise_II_2_11_3_exists_lie`, `exercise_II_2_11_3_orthogonalTwo` | [`Section2SuspensionLie.lean`](TomDieck/ChapterII/Section2SuspensionLie.lean) |
| (2.11) Exercise 8, compact Lie `G` | `exercise_II_2_11_8_bijective_lie`, `exercise_II_2_11_8_surjective_lie` | [`Section2SuspensionLie.lean`](TomDieck/ChapterII/Section2SuspensionLie.lean) |
| (2.11) Exercise 9, compact Lie `G` | `exercise_II_2_11_9_lie` | [`Section2SuspensionLie.lean`](TomDieck/ChapterII/Section2SuspensionLie.lean) |

Chapter II, Section 3: 20 of 20 numbered items, including (3.1)–(3.5) for
compact locally path-connected groups. The products in (3.6)–(3.7) allow arbitrary pairs and
triples.
The cellular suspension and (3.10)–(3.17) are stated for compact Lie groups of any dimension, with
chain groups over the group ring of `G/G₀` (`Section3Lie.lean`), and in a separate form for discrete
groups. The hypotheses are those of the book: (3.10)–(3.14) for path connected `n`-simple `Y`, from
(3.15) on for `(n − 1)`-connected `Y`, `n ≥ 1` (for `n = 1` the coefficients are
`H₁(Y; ℤ) = π₁(Y)`). (3.18)–(3.20) concern spaces without group action. The definitions are in the shared library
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
| (3.11), (3.12) for `n`-simple targets, `n ≥ 2` | `coefficients_II_3_simple`, `display_II_3_11_simple`, `display_II_3_11_simple_homotopy`, `display_II_3_11_simple_naturality`, `display_II_3_11_simple_naturality_complex`, `display_II_3_11_simple_exact`, `lemma_II_3_12_simple` | [`Sections35More.lean`](TomDieck/ChapterII/Sections35More.lean) |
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
| (3.10), (3.11), targets for `n ≥ 1` | `target_II_3_general`, `target_II_3_one`, `target_II_3_one_simple` | [`Sections35More.lean`](TomDieck/ChapterII/Sections35More.lean) |
| (3.10), (3.11), (3.13), primary obstruction, `n ≥ 1` | `theorem_II_3_10_general`, `display_II_3_11_general`, `proposition_II_3_13_general`, `primary_II_3_general` | [`Sections35More.lean`](TomDieck/ChapterII/Sections35More.lean) |
| (3.16)–(3.18), `n ≥ 1` | `proposition_II_3_16_general`, `proposition_II_3_16_iv_general`, `theorem_II_3_17_general`, `proposition_II_3_18_general` | [`Sections35More.lean`](TomDieck/ChapterII/Sections35More.lean) |
| (3.20), `n ≥ 1` | `display_II_3_20_fundamental_general`, `display_II_3_20_general`, `display_II_3_20_degree_general` | [`Sections35More.lean`](TomDieck/ChapterII/Sections35More.lean) |
| (3.10) for `n`-simple targets, `n ≥ 2` | `theorem_II_3_10_simple`, `theorem_II_3_10_simple_apply`, `theorem_II_3_10_simple_representative`, `theorem_II_3_10_simple_wellDefined`, `theorem_II_3_10_simple_precomp`, `theorem_II_3_10_simple_postcomp` | [`Section3Simple.lean`](TomDieck/ChapterII/Section3Simple.lean) |
| (3.13), (3.14) for `n`-simple targets, `n ≥ 2` | `display_II_3_13_simple_cells`, `proposition_II_3_13_simple_refl`, `proposition_II_3_13_simple_trans`, `proposition_II_3_13_simple_symm`, `proposition_II_3_13_simple_realization`, `lemma_II_3_14_simple` | [`Section3Simple.lean`](TomDieck/ChapterII/Section3Simple.lean) |
| (3.8), (3.9) for compact Lie groups | `display_II_3_8_lie`, `display_II_3_9_lie`, `display_II_3_9_cochains_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| p. 115, compact Lie groups: the obstruction theory with coefficients `πₙ(Y)`, `n ≥ 2`, and with coefficients `Hₙ(Y; ℤ)`, `n ≥ 1` | `homotopyTheory`, `homologyTheory`, `coefficients_II_3_10_lie`, `lieGroup_II_3_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.10) for compact Lie groups | `theorem_II_3_10_lie`, `theorem_II_3_10_apply_lie`, `theorem_II_3_10_representative_lie`, `theorem_II_3_10_wellDefined_lie`, `theorem_II_3_10_precomp_lie`, `theorem_II_3_10_postcomp_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.11), (3.12) for compact Lie groups | `display_II_3_11_lie`, `display_II_3_11_value_lie`, `display_II_3_11_homotopy_lie`, `display_II_3_11_precomp_lie`, `lemma_II_3_12_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| p. 117, the difference cochain, compact Lie groups | `difference_II_3_suspension_lie`, `difference_II_3_value_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.13)(i)–(iv), (3.14) for compact Lie groups | `proposition_II_3_13_refl_lie`, `proposition_II_3_13_trans_lie`, `proposition_II_3_13_symm_lie`, `proposition_II_3_13_realization_lie`, `lemma_II_3_14_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.15) for compact Lie groups | `proposition_II_3_15_extension_lie`, `proposition_II_3_15_homotopy_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| pp. 119–120, the primary obstruction, its exact sequence and its naturality, compact Lie groups | `primary_II_3_homotopy_lie`, `primary_II_3_exact_lie`, `primary_II_3_precomp_lie`, `primary_II_3_postcomp_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.16)(i)–(vi) for compact Lie groups | `proposition_II_3_16_refl_lie`, `proposition_II_3_16_trans_lie`, `proposition_II_3_16_symm_lie`, `proposition_II_3_16_realization_lie`, `proposition_II_3_16_realization_lower_lie`, `proposition_II_3_16_postcomp_lie`, `proposition_II_3_16_precomp_lie`; p. 120: `display_II_3_16_suspension_lie`, `proposition_II_3_16_base_lie`, `proposition_II_3_16_zero_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.17) for compact Lie groups | `theorem_II_3_17_lie`, `theorem_II_3_17_image_lie` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |
| (3.10)–(3.14), (3.16), (3.17) for compact Lie groups, `n ≥ 1`, coefficients `Hₙ(Y; ℤ)` | the names of the rows above with the suffix `_homology`, e.g. `theorem_II_3_10_lie_homology`, `theorem_II_3_17_lie_homology` | [`Section3Lie.lean`](TomDieck/ChapterII/Section3Lie.lean) |

Chapter II, Section 4: 19 of 20 numbered items ((4.1)–(4.13), (4.15)–(4.20)), for compact Lie groups `G`; (4.4)–(4.9)
concern finite groups `W`, (4.12) and (4.13) the groups `ℤ/m`, and (4.17) is a statement for finite `G`.

| Result | Lean | File |
| --- | --- | --- |
| (4.1)–(4.3) Primary obstruction to a homotopy on `X^H` | `weylComplex`, `primaryObstruction`, `display_II_4_2` | [`Section4Sequences.lean`](TomDieck/ChapterII/Section4Sequences.lean) |
| (4.1)-(4.3) for `n(K) ≥ 1`, in particular `n(K) = 1` | `primaryObstructionOfTarget`, `primaryObstructionOfTarget_eq`, `display_II_4_2_target`, `display_II_4_2_one` | [`Section4Stabilization.lean`](TomDieck/ChapterII/Section4Stabilization.lean) |
| (4.4) The pair `(U, B)` | `pair_II_4_4` | [`Section4Sequences.lean`](TomDieck/ChapterII/Section4Sequences.lean) |
| (4.5) Lemma (i) | `lemma_II_4_5_i` | [`Section4.lean`](TomDieck/ChapterII/Section4.lean) |
| (4.5) Lemma (ii) | `lemma_II_4_5_ii` | [`Section4.lean`](TomDieck/ChapterII/Section4.lean) |
| (4.6) Exact sequences in the top degree, the maps `t` and `N` | `display_II_4_6_equivariant`, `display_II_4_6_ordinary`, `forget_II_4_6`, `norm_II_4_6` | [`Section4Sequences.lean`](TomDieck/ChapterII/Section4Sequences.lean) |
| (4.7) | `display_II_4_7` | [`Section4Sequences.lean`](TomDieck/ChapterII/Section4Sequences.lean) |
| (4.8) | `display_II_4_8`, `injective_II_4_8` | [`Section4Sequences.lean`](TomDieck/ChapterII/Section4Sequences.lean) |
| (4.9) Proposition (i), (ii) | `proposition_II_4_9_i`, `proposition_II_4_9_ii` | [`Section4Sequences.lean`](TomDieck/ChapterII/Section4Sequences.lean) |
| (4.10) Assumptions, orientations and degrees | `assumption_II_4_10_iii`, `degree_II_4_10`, `orientation_II_4_10` | [`Section4Hopf.lean`](TomDieck/ChapterII/Section4Hopf.lean) |
| (4.11) Theorem (i)–(iv), the equivariant Hopf theorem | `theorem_II_4_11_i`, `theorem_II_4_11_ii`, `theorem_II_4_11_iii`, `theorem_II_4_11_iv` | [`Section4Hopf.lean`](TomDieck/ChapterII/Section4Hopf.lean) |
| (4.10)(iii), (4.11)(ii)–(iv) for `n(K) ≥ 1` | `assumption_II_4_10_iii_general`, `theorem_II_4_11_ii_general`, `theorem_II_4_11_iii_general`, `theorem_II_4_11_iv_general` | [`Section4Circles.lean`](TomDieck/ChapterII/Section4Circles.lean) |
| (4.10) for `n(K) = 0` | `assumption_II_4_10_iii_zero`, `assumption_II_4_10_components`, `assumption_II_4_10_zero`, `assumption_II_4_10_zero_weyl`, `degree_II_4_10_zero`, `orientation_II_4_10_zero` | [`Section4ZeroDimensional.lean`](TomDieck/ChapterII/Section4ZeroDimensional.lean) |
| (4.11) with all assumptions of (4.10), `n(K) ≥ 0` | `theorem_II_4_11_all` | [`Section4ZeroDimensional.lean`](TomDieck/ChapterII/Section4ZeroDimensional.lean) |
| (4.11)(ii)–(iv), versions for `n(K) = 0` | `theorem_II_4_11_ii_zero`, `theorem_II_4_11_iii_zero`, `theorem_II_4_11_iv_zero`, `theorem_II_4_11_iv_zero_degree`, `example_II_4_11_iv_zero` | [`Section4ZeroDimensional.lean`](TomDieck/ChapterII/Section4ZeroDimensional.lean) |
| p. 126, Remark (i) after (4.11) | `remark_II_4_11_i` | [`Section4Hopf.lean`](TomDieck/ChapterII/Section4Hopf.lean) |
| p. 127, the action of `ℤ/m` on `S(r₁, …, rₙ)` | `action_II_4_12` | [`Section4Lens.lean`](TomDieck/ChapterII/Section4Lens.lean) |
| p. 127, `G`-homotopy equivalences, homotopy equivalences and degree `±1` | `equivalences_II_4_12` | [`Section4Lens.lean`](TomDieck/ChapterII/Section4Lens.lean) |
| p. 127, the degrees form one class modulo `m`; `G`-homotopy classes | `degrees_II_4_12`, `homotopy_II_4_12` | [`Section4Lens.lean`](TomDieck/ChapterII/Section4Lens.lean) |
| (4.12) Proposition | `proposition_II_4_12`, `proposition_II_4_12_equivalence` | [`Section4Lens.lean`](TomDieck/ChapterII/Section4Lens.lean) |
| p. 128, lens spaces; lifts of homotopy equivalences | `lens_II_4_13`, `lift_II_4_13` | [`Section4Lens.lean`](TomDieck/ChapterII/Section4Lens.lean) |
| (4.13) Proposition, homotopy classification of lens spaces | `proposition_II_4_13` | [`Section4Lens.lean`](TomDieck/ChapterII/Section4Lens.lean) |
| (4.15) Lemma | `lemma_II_4_15` | [`Section4Congruences.lean`](TomDieck/ChapterII/Section4Congruences.lean) |
| (4.16) The degree homomorphism | `display_II_4_16` | [`Section4Congruences.lean`](TomDieck/ChapterII/Section4Congruences.lean) |
| (4.17) Pull-back diagram | `display_II_4_17` | [`Section4Congruences.lean`](TomDieck/ChapterII/Section4Congruences.lean) |
| (4.18) Proposition | `proposition_II_4_18` | [`Section4Congruences.lean`](TomDieck/ChapterII/Section4Congruences.lean) |
| (4.16)–(4.18) without the condition `n(K) ≠ 1` | `assumption_II_4_16_ne_one`, `display_II_4_16_general`, `display_II_4_17_general`, `proposition_II_4_18_general` | [`Section4Circles.lean`](TomDieck/ChapterII/Section4Circles.lean) |
| p. 129, the maps `[X, Y]_G → [ΣⁿσX, ΣⁿσY]⁰_G` | `suspension_II_4_empty`, `suspensionMap_II_4`, `suspensionMap_II_4_apply`, `forget_II_4_suspension`, `degree_II_4_suspension` | [`Section4Suspensions.lean`](TomDieck/ChapterII/Section4Suspensions.lean) |
| p. 129, the suspensions satisfy (4.10), `n(K) > 0` | `unnumbered_II_4_p129_isotropy`, `unnumbered_II_4_p129_sphere`, `unnumbered_II_4_p129_hypotheses`, `unnumbered_II_4_p129_support` | [`Section4Stabilization.lean`](TomDieck/ChapterII/Section4Stabilization.lean) |
| p. 129, the suspensions satisfy (4.10), `n(K) ≥ 0` | `unnumbered_II_4_p129_hypotheses_zero`, `unnumbered_II_4_p129_support_zero`, `unnumbered_II_4_p130_degree_zero` | [`Section4ZeroDimensional.lean`](TomDieck/ChapterII/Section4ZeroDimensional.lean) |
| p. 130, rational congruence after (4.18) | `congruence_II_4_18_rational`, `congruence_II_4_18_singular` | [`Section4Suspensions.lean`](TomDieck/ChapterII/Section4Suspensions.lean) |
| p. 130, congruences on `[X, Y]_G` | `congruence_II_4_general`, `congruence_II_4_general_index` | [`Section4Stabilization.lean`](TomDieck/ChapterII/Section4Stabilization.lean) |
| (4.19), (4.20) Congruences between the degrees `d(f^H)`, triangular basis, exponent of the cokernel (finite groups) | `display_II_4_20`, `theorem_II_4_19_i`, `theorem_II_4_19_ii`, `theorem_II_4_19_exponent` | [`Section4DegreeCongruences.lean`](TomDieck/ChapterII/Section4DegreeCongruences.lean) |
| (4.1)–(4.3) for compact Lie groups, finite `WH` | `weylComplexLie`, `base_weylComplex_lie`, `free_weylComplex_lie`, `finite_iff_discreteTopology_lie`, `display_II_4_1_lie`, `primaryObstructionLie`, `primaryObstruction_eq_lie`, `display_II_4_2_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.1)–(4.3) for compact Lie groups, infinite `WH`: no obstruction | `display_II_4_3_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| p. 127, the dimension of the cells of type `G/H` for infinite `WH` | `unnumbered_II_4_p127_cells_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.10) for compact Lie groups: assumptions, orientations, degree function | `assumption_II_4_10_iii_lie`, `degree_II_4_10_lie`, `orientation_II_4_10_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.11)(i)–(iv) for compact Lie groups | `theorem_II_4_11_i_lie`, `theorem_II_4_11_ii_lie`, `theorem_II_4_11_iii_lie`, `theorem_II_4_11_iv_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| p. 126, Remarks (i) and (ii) after (4.11) | `remark_II_4_11_i_lie`, `remark_II_4_11_ii_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.10), (4.11): comparison with the statements for finite groups | `comparison_II_4_10_lie`, `comparison_II_4_11_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.15), (4.16), (4.18) for compact Lie groups | `lemma_II_4_15_lie`, `display_II_4_16_lie`, `proposition_II_4_18_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.19), (4.20) for compact Lie groups; exponent of the cokernel | `support_II_4_19_lie`, `theorem_II_4_19_i_lie`, `theorem_II_4_19_ii_lie`, `theorem_II_4_19_exponent_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |
| (4.19): comparison with the statement for finite groups | `comparison_II_4_19_lie` | [`Section4Lie.lean`](TomDieck/ChapterII/Section4Lie.lean) |

Chapter II, Section 5 covers 18 of 18 numbered items ((5.1)–(5.3), (5.6) and (5.7) for finite `G`)
and Exercises 1 and 2 of (5.19).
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
| (5.12) Example, `l ≥ 1` | `example_II_5_12` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| (5.15) Display | `display_II_5_15` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| p. 137, `V_C = ⊕ V(kᵢ)` | `unnumbered_II_5_p137_weights` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| p. 137, `d(f^K) = ± d(f^L)` for `L/K` a torus | `unnumbered_II_5_p137_torus` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| p. 138, divisibility of the degrees | `unnumbered_II_5_p138_divisibility` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| p. 138, `∏ lᵢ / ∏ kᵢ = ± 1` | `unnumbered_II_5_p138_prod` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| (5.16) Real torus representations from fixed dimensions | `proposition_II_5_16`, `proposition_II_5_16_iso` | [`Section5Torus.lean`](TomDieck/ChapterII/Section5Torus.lean) |
| (5.16) Finite subgroups suffice | `proposition_II_5_16_finite` | [`Section5Torus.lean`](TomDieck/ChapterII/Section5Torus.lean) |
| (5.1) Theorem, finite groups | `theorem_II_5_1` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.3) Display, with (5.6), for the K-theory degree of a `G`-map `S(V) → S(W)` | `display_II_5_3` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.6) Proposition, the value at a generator of `C` | `proposition_II_5_6` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.7) Display, for maps `S^V → S^W` and `S(V) → S(W)` | `display_II_5_7`, `display_II_5_7_sphere` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.9) Display, without a condition on the dimensions | `display_II_5_9`, `display_II_5_9_sphere` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.11) Remark | `remark_II_5_11`, `remark_II_5_11_integral` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.12) Example, the number `λ(V − W, G) = 2^(-l)` | `display_II_5_12` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.12) Example, the congruence from the character equation | `example_II_5_12_character` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.13) Display, without a condition on the dimensions | `display_II_5_13`, `display_II_5_13_sphere`, `display_II_5_13_coefficient` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.14) Display, the coefficients `n(H, K)` and their integrality | `display_II_5_14`, `display_II_5_14_sphere`, `display_II_5_14_coefficient`, `display_II_5_14_integral` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.17) Theorem, finite groups | `theorem_II_5_17` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| (5.18) Display, the inductive step in the proof of (5.17), finite groups | `display_II_5_18` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| pp. 133, 135, the degree of a map `S^V → S^W` | `degree_II_5_invariant`, `degree_II_5_selfMap` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| p. 138, the degree function is constant on conjugacy classes | `degreeFunction_II_5_conj` | [`Section5Congruences.lean`](TomDieck/ChapterII/Section5Congruences.lean) |
| p. 134, the K-theory degree `a(f)` of a pointed `G`-map `f : S^V → S^W`, finite `G` | `degree_II_5_K` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| p. 134, `a(f)` for radial extensions and for the suspension which defines `d(f)` | `degree_II_5_K_radial`, `degree_II_5_K_suspension` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| p. 134, `a(f)` for identities, compositions, homotopies, smash products, restrictions, and for `f(0) = 0` | `degree_II_5_K_id`, `degree_II_5_K_comp`, `degree_II_5_K_homotopic`, `degree_II_5_K_smash`, `degree_II_5_K_res`, `degree_II_5_K_euler` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| (5.2) Diagram, for pointed maps and each subgroup `C`, finite `G` | `display_II_5_2` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| (5.3), the equation `λ(W_C) d(f^C) = a_C(f) λ(V_C)` in `R(C)`, each subgroup `C` | `display_II_5_3_restriction` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| (5.3) Display, for pointed maps `S^V → S^W` | `display_II_5_3_pointed` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| (5.6) Proposition, in `R(C)`, and the value at a generator of `C` | `proposition_II_5_6_ring`, `proposition_II_5_6_lambda` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| (5.7) Display, for the K-theory degree of a pointed map | `display_II_5_7_pointed` | [`Section5PointedDegrees.lean`](TomDieck/ChapterII/Section5PointedDegrees.lean) |
| (5.19) Exercise 1, "if" | `exercise_II_5_19_1_if` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| (5.19) Exercise 1 | `exercise_II_5_19_1_only_if`, `exercise_II_5_19_1` | [`Sections35More.lean`](TomDieck/ChapterII/Sections35More.lean) |
| (5.19) Exercise 1, real representations | `summands_II_5_19`, `exercise_II_5_19_1_real_only_if`, `exercise_II_5_19_1_real` | [`Section5ExercisesReal.lean`](TomDieck/ChapterII/Section5ExercisesReal.lean) |
| (5.19) Exercise 2, for a torus | `exercise_II_5_19_2_torus` | [`Section5Circle.lean`](TomDieck/ChapterII/Section5Circle.lean) |
| (5.19) Exercise 2, for a finite group | `exercise_II_5_19_2`, `exercise_II_5_19_2_iff`, `exercise_II_5_19_2_dimensions`, `exercise_II_5_19_2_equivalence` | [`Section5Oriented.lean`](TomDieck/ChapterII/Section5Oriented.lean) |
| p. 136, `(H) ∈ φ(G)` and `H ⊆ K` give `(K) ∈ φ(G)` | `unnumbered_II_5_p136_finite` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| p. 136, the homotopy class of `f : S(V) → S(W)` is determined by the degrees `d(f^H)`, compact Lie groups | `unnumbered_II_5_p136_homotopy` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| (5.13) for compact Lie groups; the groups `K` | `display_II_5_13_lie`, `display_II_5_13_sphere_lie`, `display_II_5_13_subgroups_lie` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| (5.14) for compact Lie groups, the sum over `φ(G)`; integrality of `n(H, K)` | `display_II_5_14_lie`, `display_II_5_14_sphere_lie`, `display_II_5_14_integral_lie` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| p. 137, an isotropy group `H` with `V^H = V^K` for `(K) ∈ φ(G)` | `unnumbered_II_5_p137_isotropy` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| p. 137, `d(f^K) = ± d(f^L)` with `(L) ∈ φ(G)` and `L/K` a torus, for each closed subgroup `K` | `unnumbered_II_5_p137_torus_lie` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| p. 138, the degree function is an element of `C(G)` | `degreeFunction_II_5_continuous` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| (5.17) Theorem, compact Lie groups | `theorem_II_5_17_lie`, `theorem_II_5_17_continuity` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| (5.18) Display, the inductive step, compact Lie groups | `display_II_5_18_lie` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |
| (5.19) Exercise 2, compact Lie groups | `exercise_II_5_19_2_lie`, `exercise_II_5_19_2_iff_lie`, `exercise_II_5_19_2_equivalence_lie` | [`Section5Lie.lean`](TomDieck/ChapterII/Section5Lie.lean) |

Chapter II, Section 6: 14 of 14 numbered items.
Section 7: 7 of 7 and Exercises 1–5 of (7.8). Section 8: 12 of 12 ((8.1)–(8.3) and
(8.5) for finite `G`, (8.4) for compact Lie groups), and Exercises 1, 2, 3, 4 (for compact structure groups, and for fibrations over
relative cell pairs), 5, 6 (for finite `W`), 7 and 8 (for finite `G`)
and 9 of (8.13). Section 9: 15 of 15 and Exercises 1, 2, 4 and 5 of (9.16) (for finite groups `G`, the book's standing assumption from (9.2) on).

| Book | Lean | File |
| --- | --- | --- |
| (6.1) Lemma | `lemma_II_6_1` | [`Section6.lean`](TomDieck/ChapterII/Section6.lean) |
| p. 140 `S^{U ⊕ V} ≅ S^U ∧ S^V`; the maps `b_{W,V}` | `sphere_sum_II_6`, `independence_II_6`, `transitivity_II_6` | [`Section6Stable.lean`](TomDieck/ChapterII/Section6Stable.lean) |
| p. 140 The set `ω₀ᴳ(X; Y)` | `definition_II_6_stable` | [`Section6Stable.lean`](TomDieck/ChapterII/Section6Stable.lean) |
| p. 140 The abelian group `ω₀ᴳ(X; Y)`; `b_{W,V}` is additive | `suspension_add_II_6`, `group_II_6` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| p. 140–141 Naturality of the group structure | `functoriality_II_6`, `functoriality_II_6_homotopic` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| (6.3) Proposition, for the spectrum of spheres | `proposition_II_6_3` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| (6.4) Proposition, for the spectrum of spheres | `proposition_II_6_4`, `description_II_6_4` | [`Section6Stable.lean`](TomDieck/ChapterII/Section6Stable.lean) |
| (6.5), (6.6) Suspension isomorphisms, for `ω_nᴳ` | `display_II_6_5`, `display_II_6_6` | [`Section6Stable.lean`](TomDieck/ChapterII/Section6Stable.lean) |
| (6.4)–(6.6) as isomorphisms of groups, for the spectrum of spheres | `proposition_II_6_4_additive`, `display_II_6_5_additive`, `display_II_6_6_additive` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| (6.2) Definition; the groups `χ_nᴳ(X; Y)`, p. 142 | `definition_II_6_2`, `spectrumGroup_II_6`, `spectrumGroup_II_6_limit`, `spectrumGroup_II_6_map` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| (6.3) Proposition, for each spectrum | `proposition_II_6_3_spectrum` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| (6.4) Proposition, for each spectrum | `proposition_II_6_4_spectrum`, `proposition_II_6_4_spectrum_finite` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| (6.5), (6.6) Suspension isomorphisms, for each spectrum | `display_II_6_5_spectrum`, `display_II_6_6_spectrum`, `display_II_6_5_spectrum_natural` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| pp. 141–145, the homology and cohomology theories of a spectrum | `homology_II_6_spectrum`, `cohomology_II_6_spectrum` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| p. 141, the spectrum of spheres; its groups are `ω_nᴳ(X; Y)` | `spheres_II_6`, `spheres_II_6_equiv`, `spheres_II_6_equiv_rep`, `spheres_II_6_equiv_natural` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| (6.7) Definition; p. 145 cohomology theories | `definition_II_6_7`, `definition_II_6_7_cohomology` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| (6.8) Definition; finite `G` | `definition_II_6_8`, `definition_II_6_8_unstable` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| p. 141, 145 Stable homotopy is a homology theory in `Y`, a cohomology theory in `X` | `homology_II_6`, `cohomology_II_6` | [`Section6Theories.lean`](TomDieck/ChapterII/Section6Theories.lean) |
| p. 140 The group `ω₀ᴳ(X; Y)`, compact Lie `G` | `stableGroup_II_6_lie`, `definition_II_6_stable_lie`, `representations_II_6_lie`, `group_II_6_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| p. 140 The direct limit over a directed set, compact Lie `G` | `limit_II_6_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| p. 140–141 The groups `ω_nᴳ(X; Y)` and their naturality, compact Lie `G` | `gradedGroup_II_6_lie`, `functoriality_II_6_lie`, `functoriality_II_6_homotopic_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| (6.3) Proposition, spectrum of spheres, compact Lie `G` | `proposition_II_6_3_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| (6.4) Proposition, spectrum of spheres, compact Lie `G` | `proposition_II_6_4_lie`, `description_II_6_4_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| (6.5), (6.6) Suspension isomorphisms of groups, compact Lie `G` | `display_II_6_5_lie`, `display_II_6_6_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| p. 143 Remark (i), spectrum of spheres | `remark_II_6_i_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| p. 141, 144–145 Stable homotopy as an (unstable) homology theory in `Y`, cohomology theory in `X`, compact Lie `G` | `homology_II_6_lie`, `cohomology_II_6_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| p. 146 Restriction to a subgroup and along a continuous homomorphism | `restriction_II_6_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| p. 140, comparison with the groups of `Section6Stable.lean` for finite `G` | `comparison_II_6_lie` | [`Section6LieStable.lean`](TomDieck/ChapterII/Section6LieStable.lean) |
| (6.8), p. 144–145, stable equivariant homotopy as a stable homology theory; finite `G` | `theory_II_6_8`, `theory_II_6_8_groups`, `theory_II_6_8_integral` | [`Section9StableTheories.lean`](TomDieck/ChapterII/Section9StableTheories.lean) |
| (6.8), p. 144–146, stable equivariant cohomotopy as a stable cohomology theory; finite `G` | `theory_II_6_8_cohomology`, `cohomotopy_II_6_8_degree`, `theory_II_6_8_cohomology_groups`, `theory_II_6_8_cohomology_integral` | [`Section9StableCohomology.lean`](TomDieck/ChapterII/Section9StableCohomology.lean) |
| p. 145, theories graded over `RO(G)` and over `ℤ` with `V ↦ dim_ℝ V` | `display_II_6_gradings`, `theory_II_6_8_gradingRO`, `theory_II_6_8_gradingInt`, `theory_II_6_8_cohomology_gradingRO`, `theory_II_6_8_cohomology_gradingInt` | [`Section9StableCohomology.lean`](TomDieck/ChapterII/Section9StableCohomology.lean) |
| p. 145, a necessary condition for a change of the grading | `theory_II_6_8_gradings_condition`, `theory_II_6_8_cohomology_gradings_condition` | [`Section9StableCohomology.lean`](TomDieck/ChapterII/Section9StableCohomology.lean) |
| p. 145, theories graded over `RO(G)` with single groups | `theory_II_6_8_singleGradingRO`, `theory_II_6_8_cohomology_singleGradingRO`, `display_II_6_cohomotopy_singleGradingRO` | [`Section6Gradings.lean`](TomDieck/ChapterII/Section6Gradings.lean) |
| p. 145, units of the graded cohomotopy ring over the kernel of `R(G) × ℤ → RO(G)`; graded commutativity (used for the last row) | `display_II_6_gradings_units`, `display_II_6_cohomotopy_graded_commutative` | [`Section6Gradings.lean`](TomDieck/ChapterII/Section6Gradings.lean) |
| p. 145, the augmentation `R(G) × ℤ → ℤ`, `V ↦ dim_ℝ V` | `display_II_6_augmentation` | [`Section6IntegerGrading.lean`](TomDieck/ChapterII/Section6IntegerGrading.lean) |
| p. 145, systems of Thom isomorphisms (additional structure on a theory) | `definition_II_6_ThomSystem_homology`, `definition_II_6_ThomSystem` | [`Section6IntegerGrading.lean`](TomDieck/ChapterII/Section6IntegerGrading.lean) |
| p. 145, theories graded over `ℤ` with single groups: necessary and sufficient condition | `theory_II_6_8_integerGrading`, `theory_II_6_8_cohomology_integerGrading` | [`Section6IntegerGrading.lean`](TomDieck/ChapterII/Section6IntegerGrading.lean) |
| p. 145, the theory graded over `ℤ` | `theory_II_6_8_singleGradingInt`, `theory_II_6_8_cohomology_singleGradingInt` | [`Section6IntegerGrading.lean`](TomDieck/ChapterII/Section6IntegerGrading.lean) |
| p. 145, example: equivariant K-theory | `example_II_6_8_integerGrading_K` | [`Section6IntegerGrading.lean`](TomDieck/ChapterII/Section6IntegerGrading.lean) |
| p. 145, example: stable cohomotopy, only for `G = 1` | `example_II_6_8_integerGrading_cohomotopy`, `example_II_6_8_integerGrading_degrees` | [`Section6IntegerGrading.lean`](TomDieck/ChapterII/Section6IntegerGrading.lean) |
| p. 145, the homomorphisms `R(G) × ℤ → RO(G)` and `R(G) × ℤ → ℤ`, compact Lie `G`; comparison for finite `G` | `display_II_6_gradings_lie`, `display_II_6_augmentation_lie`, `display_II_6_RO_lie`, `display_II_6_gradings_finite_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, graded commutativity and units over the kernel of `R(G) × ℤ → RO(G)`, compact Lie `G` | `display_II_6_cohomotopy_graded_commutative_lie`, `display_II_6_gradings_units_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, theories graded over `RO(G)` and over `ℤ`, sums of groups, compact Lie `G` | `theory_II_6_8_gradingRO_lie`, `theory_II_6_8_gradingInt_lie`, `theory_II_6_8_cohomology_gradingRO_lie`, `theory_II_6_8_cohomology_gradingInt_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, a necessary condition for a change of the grading, compact Lie `G` | `theory_II_6_8_gradings_condition_lie`, `theory_II_6_8_cohomology_gradings_condition_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, theories graded over `RO(G)` with single groups, compact Lie `G` | `theory_II_6_8_singleGradingRO_lie`, `theory_II_6_8_cohomology_singleGradingRO_lie`, `display_II_6_cohomotopy_singleGradingRO_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, systems of Thom isomorphisms, compact Lie `G` | `definition_II_6_ThomSystem_homology_lie`, `definition_II_6_ThomSystem_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, theories graded over `ℤ` with single groups: necessary and sufficient condition, and the theory, compact Lie `G` | `theory_II_6_8_integerGrading_lie`, `theory_II_6_8_cohomology_integerGrading_lie`, `theory_II_6_8_singleGradingInt_lie`, `theory_II_6_8_cohomology_singleGradingInt_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 145, example: stable cohomotopy, only for `G = 1`, compact Lie `G` | `example_II_6_8_integerGrading_cohomotopy_lie`, `example_II_6_8_integerGrading_degrees_lie`, `example_II_6_8_integerGrading_representation_lie` | [`Section6GradingsLie.lean`](TomDieck/ChapterII/Section6GradingsLie.lean) |
| p. 146, relative groups, exact sequence, excision, transformations | `isPairOf_II_6`, `relativeGroup_II_6`, `exactSequence_II_6`, `excision_II_6`, `transformation_II_6` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| p. 146, additivity of `ω_*ᴳ(K; X)` in `X`; finite `G`, compact `K` | `additive_II_6` | [`Section9StableTheories.lean`](TomDieck/ChapterII/Section9StableTheories.lean) |
| p. 146, additivity, for each spectrum and compact `A` | `additive_II_6_spectrum` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| p. 146 Restricted representations are cofinal | `restricted_II_6` | [`Section6Induction.lean`](TomDieck/ChapterII/Section6Induction.lean) |
| (6.9) Display; finite `G` | `display_II_6_9_unstable`, `display_II_6_9`, `description_II_6_9` | [`Section6Induction.lean`](TomDieck/ChapterII/Section6Induction.lean) |
| (6.10) Display | `display_II_6_10` | [`Section6.lean`](TomDieck/ChapterII/Section6.lean) |
| (6.11) Display; p. 147 the map `j_*` is bijective | `display_II_6_11`, `large_II_6`, `bijective_II_6_11` | [`Section6Induction.lean`](TomDieck/ChapterII/Section6Induction.lean) |
| p. 147, the inclusion of a finite wedge into the product | `connectivity_II_6_wedge` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| p. 147, `j` on fixed point sets and its connectivity; finite `G` | `fixedPoints_II_6`, `connectivity_II_6_j` | [`Section6Spectra.lean`](TomDieck/ChapterII/Section6Spectra.lean) |
| (6.12) Proposition | `proposition_II_6_12`, `proposition_II_6_12_stable`, `description_II_6_12` | [`Section6Induction.lean`](TomDieck/ChapterII/Section6Induction.lean) |
| (6.13) Display; finite `G` | `display_II_6_13`, `naturality_II_6_13` | [`Section6Induction.lean`](TomDieck/ChapterII/Section6Induction.lean) |
| (6.14) Proposition; finite `G` | `proposition_II_6_14`, `inverse_II_6_14` | [`Section6Induction.lean`](TomDieck/ChapterII/Section6Induction.lean) |
| (6.8) Definition, compact Lie `G` | `definition_II_6_8_lie`, `definition_II_6_8_unstable_lie`, `representationRing_II_6_8_lie`, `representationRing_II_6_8_lie_class` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| p. 145, stable equivariant cohomology theories, compact Lie `G` | `definition_II_6_8_cohomology_lie`, `definition_II_6_8_cohomology_unstable_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.8), the comparison of the two definitions for finite `G` | `comparison_II_6_8_lie`, `comparison_II_6_8_cohomology_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.8), p. 144–145, stable equivariant homotopy as a stable homology theory, compact Lie `G` | `theory_II_6_8_lie`, `theory_II_6_8_degrees_lie`, `theory_II_6_8_groups_lie`, `theory_II_6_8_groups_lie_map`, `theory_II_6_8_integral_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.8), p. 145, stable equivariant cohomotopy as a stable cohomology theory, compact Lie `G` | `cohomotopy_II_6_8_lie`, `cohomotopy_II_6_8_degree_lie`, `cohomotopy_II_6_8_groups_lie`, `cohomotopy_II_6_8_groups_lie_map`, `cohomotopy_II_6_8_integral_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| p. 146, additivity in the second variable, compact Lie `G` | `additive_II_6_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.2) Definition, compact Lie `G`; the groups `χ_nᴳ(X; Y)`, p. 142, and their functoriality | `definition_II_6_2_lie`, `restriction_II_6_2_lie`, `spectrumGroup_II_6_lie`, `spectrumGroup_II_6_limit_lie`, `spectrumGroup_II_6_add_lie`, `spectrumGroup_II_6_map_lie`, `spectrumGroup_II_6_map_comp_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| pp. 140, 142, the direct limit `χ₀ᴳ(X; Y)` over a directed set, compact Lie `G` | `spectrumGroup_II_6_sequence_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| (6.3) Proposition, for each spectrum, compact Lie `G` | `proposition_II_6_3_spectrum_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| (6.4) Proposition, for each spectrum, compact Lie `G` | `proposition_II_6_4_spectrum_lie`, `description_II_6_4_spectrum_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| p. 143 Remark (i), for each spectrum over a class of representations | `remark_II_6_i_spectrum_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| (6.5), (6.6) Suspension isomorphisms, for each spectrum, compact Lie `G` | `display_II_6_5_spectrum_lie`, `display_II_6_6_spectrum_lie`, `display_II_6_5_spectrum_natural_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| pp. 141–145, the homology and cohomology theories of a spectrum, compact Lie `G` | `homology_II_6_spectrum_lie`, `cohomology_II_6_spectrum_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| p. 141, the spectrum of spheres; its groups are `ω_nᴳ(X; Y)`, compact Lie `G` | `spheres_II_6_lie`, `spheres_II_6_equiv_lie`, `spheres_II_6_equiv_rep_lie`, `spheres_II_6_equiv_natural_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| p. 146, relative groups of a spectrum, exact sequence, excision, compact Lie `G` | `relativeGroup_II_6_spectrum_lie`, `exactSequence_II_6_spectrum_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| p. 146, additivity, for each spectrum and compact `A`, compact Lie `G` | `additive_II_6_spectrum_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| pp. 141–143, comparison with the groups of `Section6Spectra.lean` for finite `G` | `comparison_II_6_spectrum_lie`, `comparison_II_6_spectrum_natural_lie` | [`Section6SpectraLie.lean`](TomDieck/ChapterII/Section6SpectraLie.lean) |
| p. 150, the groups `ω_nᴳ` as an additive homology theory on all pairs of `G`-spaces, compact Lie `G` | `stableHomology_II_7_lie`, `stableHomology_II_7_lie_obj`, `isAdditive_stableHomology_II_7_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| pp. 146, 150, `ω_nᴳ(X, ∅) = ω_nᴳ(X⁺)`; `ω_nᴳ(X, A) = ω_nᴳ(X/A)` for closed `G`-cofibrations, compact Lie `G` | `stableHomology_II_7_space_lie`, `stableHomology_II_7_quotient_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (7.1) Proposition, for transformations from the stable groups, compact Lie `G` | `proposition_II_7_1_stable_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| p. 146, restricted representations are cofinal, closed subgroups of compact Lie groups | `restricted_II_6_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.9) Display, closed subgroups of compact Lie groups | `display_II_6_9_unstable_lie`, `display_II_6_9_lie`, `description_II_6_9_lie`, `description_II_6_9_unstable_lie`, `comparison_II_6_9_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.9), naturality in both variables | `naturality_II_6_9_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (6.9) for the groups `ω_nᴳ`, `n ∈ ℤ` | `display_II_6_9_graded_lie`, `display_II_6_9_graded_zero_lie`, `naturality_II_6_9_graded_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| p. 147–148, the representation `L` and the tubular neighbourhood of an orbit, compact Lie `G` | `tangentRepresentation_II_6_13_lie`, `tubularNeighbourhood_II_6_13_lie` | [`Section6WirthmullerLie.lean`](TomDieck/ChapterII/Section6WirthmullerLie.lean) |
| p. 148, the map `S^V → G₊ ∧_H S^W`, compact Lie `G` | `collapse_II_6_13_lie` | [`Section6WirthmullerLie.lean`](TomDieck/ChapterII/Section6WirthmullerLie.lean) |
| (6.13) Display, compact Lie `G` | `display_II_6_13_lie`, `description_II_6_13_lie`, `naturality_II_6_13_lie` | [`Section6WirthmullerLie.lean`](TomDieck/ChapterII/Section6WirthmullerLie.lean) |
| (6.14) Proposition, compact Lie `G` | `proposition_II_6_14_lie`, `inverse_II_6_14_lie` | [`Section6WirthmullerLie.lean`](TomDieck/ChapterII/Section6WirthmullerLie.lean) |
| (6.14), comparison with the statement for finite `G` | `finite_II_6_14_lie` | [`Section6WirthmullerLie.lean`](TomDieck/ChapterII/Section6WirthmullerLie.lean) |
| p. 150, adjacent families | `IsAdjacentPair` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| p. 150, the pair `(E𝔉₁, E𝔉₂)`: existence | `exists_familyPair` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| p. 150, the pair `(E𝔉₁, E𝔉₂)`: uniqueness | `familyPair_unique` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| (7.1) Proposition | `proposition_II_7_1` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| p. 151, `E𝔉₁^H = EW` | `fixedPoints_equiv_universalSpace` | [`Section7Join.lean`](TomDieck/ChapterII/Section7Join.lean) |
| p. 151, `(E𝔉₁/E𝔉₂)^H = EW⁺` | `quotient_fixedPoints_equiv_universalSpace` | [`Section7Join.lean`](TomDieck/ChapterII/Section7Join.lean) |
| (7.2), the model `(G ×_N EW) * E𝔉₂` of `E𝔉₁` | `display_II_7_2` | [`Section7AdjacentModel.lean`](TomDieck/ChapterII/Section7AdjacentModel.lean) |
| (7.3) | `display_II_7_3` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| (7.4) Proposition | `proposition_II_7_4` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| (7.3), (7.4) with target `[X^H, EW⁺ ∧ Y^H]⁰_W`, `EW = W * W * ⋯` | `display_II_7_3_universal`, `display_II_7_3_existsUnique`, `proposition_II_7_4_universal` | [`Section7WeylClasses.lean`](TomDieck/ChapterII/Section7WeylClasses.lean) |
| (7.5) Lemma | `lemma_II_7_5` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| p. 153, the map `ζ_H` as the composite of the maps (1), (2), (3), finite `G` | `zeta_II_7`, `zeta_II_7_apply` | [`Section7Splitting.lean`](TomDieck/ChapterII/Section7Splitting.lean) |
| p. 153, `ζ_H` is natural in `X` | `naturality_II_7` | [`Section7Splitting.lean`](TomDieck/ChapterII/Section7Splitting.lean) |
| p. 153, `ζ_H` commutes with the suspension isomorphisms (6.5) | `suspension_II_7` | [`Section7Boundary.lean`](TomDieck/ChapterII/Section7Boundary.lean) |
| p. 153, the theories `ω_nᵂ(EW⁺ ∧ X^H)` and `ω_nᴳ(X)`; `ζ_H` as a transformation of homology theories | `weylTheory_II_7`, `stableTheory_II_7`, `transformation_II_7`, `transformation_II_7_apply`, `weylClass_II_7` | [`Section7Boundary.lean`](TomDieck/ChapterII/Section7Boundary.lean) |
| p. 153, `ζ_H` and the boundary maps, for pointed maps and for pairs | `boundary_II_7`, `pairBoundary_II_7` | [`Section7Boundary.lean`](TomDieck/ChapterII/Section7Boundary.lean) |
| p. 150, the groups `ω_nᴳ(X, A)` for closed `G`-cofibrations of compact Hausdorff `G`-spaces | `stablePairs_II_7` | [`Section7Boundary.lean`](TomDieck/ChapterII/Section7Boundary.lean) |
| p. 150, the groups `ω_nᴳ` as an additive homology theory on all pairs of `G`-spaces | `stableHomology_II_7`, `stableHomology_II_7_obj`, `isAdditive_stableHomology_II_7` | [`Section7Pairs.lean`](TomDieck/ChapterII/Section7Pairs.lean) |
| pp. 146, 150, `ω_nᴳ(X, ∅) = ω_nᴳ(X⁺)`; `ω_nᴳ(X, A) = ω_nᴳ(X/A)` for closed `G`-cofibrations | `stableHomology_II_7_space`, `stableHomology_II_7_quotient` | [`Section7Pairs.lean`](TomDieck/ChapterII/Section7Pairs.lean) |
| (7.1) for transformations from and to `ω_*ᴳ` | `proposition_II_7_1_stable`, `proposition_II_7_1_stable'` | [`Section7Pairs.lean`](TomDieck/ChapterII/Section7Pairs.lean) |
| (7.6), finite `G` | `display_II_7_6`, `display_II_7_6_of`, `representatives_II_7_6`, `classifyingSpace_II_7_6` | [`Section7Splitting.lean`](TomDieck/ChapterII/Section7Splitting.lean) |
| (7.7) Theorem, finite `G` | `theorem_II_7_7`, `isomorphism_II_7_7`, `theorem_II_7_7_elements` | [`Section7Splitting.lean`](TomDieck/ChapterII/Section7Splitting.lean) |
| p. 153, the tangent representation `L` of `G/NH`; p. 155, `L^H = {0}`, compact Lie `G` | `tangent_II_7_lie`, `fixedVectors_II_7_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| p. 153, the map `ζ_H` as the composite of the maps (1), (2), (3), compact Lie `G` | `zeta_II_7_lie`, `zeta_II_7_lie_apply`, `zeta_II_7_lie_eq` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| p. 153, `ζ_H` is natural in `X` and commutes with the suspension isomorphisms (6.5), compact Lie `G` | `naturality_II_7_lie`, `suspension_II_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| p. 153, the theories `ω_nᵂ(EW⁺ ∧ X^H)` and `ω_nᴳ(X)`; `ζ_H` as a transformation of homology theories, compact Lie `G` | `weylTheory_II_7_lie`, `stableTheory_II_7_lie`, `transformation_II_7_lie`, `transformation_II_7_lie_apply`, `weylClass_II_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| p. 153, `ζ_H` and the boundary maps, for pointed maps and for pairs, compact Lie `G` | `boundary_II_7_lie`, `pairBoundary_II_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| p. 154–155, the `H`-fixed points of `ζ_H`, compact Lie `G` | `fixedPoints_II_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| (7.6), compact Lie `G` | `display_II_7_6_lie`, `display_II_7_6_lie_of`, `display_II_7_6_lie_eq`, `representatives_II_7_6_lie`, `classifyingSpace_II_7_6_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| (7.7) Theorem, compact Lie `G` | `theorem_II_7_7_lie`, `theorem_II_7_7_complex_lie`, `isomorphism_II_7_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| (7.6), (7.7), the comparison with the statements for finite `G` | `finite_II_7_lie`, `finite_II_7_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterII/Section7Lie.lean) |
| (7.8) Exercise 1, the glued space is a model | `exercise_II_7_8_1` | [`Section7Models.lean`](TomDieck/ChapterII/Section7Models.lean) |
| (7.8) Exercise 1, existence of the glued space | `exercise_II_7_8_1_exists` | [`Section7Join.lean`](TomDieck/ChapterII/Section7Join.lean) |
| (7.8) Exercise 2 | `exercise_II_7_8_2` | [`Section7Models.lean`](TomDieck/ChapterII/Section7Models.lean) |
| (7.8) Exercise 3 | `exercise_II_7_8_3` | [`Section7AdjacentModel.lean`](TomDieck/ChapterII/Section7AdjacentModel.lean) |
| (7.8) Exercise 4 | `exercise_II_7_8_4` | [`Section7.lean`](TomDieck/ChapterII/Section7.lean) |
| (7.8) Exercise 5, the component of `eN` in `(G/N)^H` | `exercise_II_7_8_5_component` | [`Section7Join.lean`](TomDieck/ChapterII/Section7Join.lean) |
| (7.8) Exercise 5, `T(G/N) ≅ G ×_N L` | `exercise_II_7_8_5_tangentBundle` | [`Section7ExercisesTangent.lean`](TomDieck/ChapterII/Section7ExercisesTangent.lean) |
| (7.8) Exercise 5, `L^H = {0}` | `exercise_II_7_8_5_fixedVectors` | [`Section7ExercisesTangent.lean`](TomDieck/ChapterII/Section7ExercisesTangent.lean) |
| p. 155–156, the ring structure of `ω₀ᴳ` | `stableStem_multiplication` (the commutative ring structure is an instance of the library) | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| p. 156, the degree function `δ : ω₀ᴳ → C(G)`, finite `G` | `degreeFunction_welldefined` (ring homomorphism: `TopComb.stemGhostHom`) | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| p. 156, after (8.2), a basis of `ω₀ᴳ`, finite `G` | `stableStem_basis` (basis `I(G/H)`) | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| (8.1), p. 156, finite `G`: `(ζ_H) : ⨁ ω₀^{WH}(EWH⁺) ≅ ω₀ᴳ` | `zeta_II_8`, `zeta_II_8_apply`, `display_II_8_1`, `display_II_8_1_elements` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| (8.2) Proposition, p. 156, for `dim WH = 0`; the element `1_H`, p. 157 | `proposition_II_8_2`, `proposition_II_8_2_trivial`, `unit_II_8_2`, `unit_II_8_2_unique` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| (8.3), p. 156, finite `W` | `display_II_8_3` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| p. 156, the basis `x_H = ζ_H(1_H)` of `ω₀ᴳ`, finite `G` | `basis_II_8` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| p. 156–157, the Lefschetz–Dold index, finite `G`-sets | `index_independent` | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| pp. 156–157, the map `f : S^V → S^V` of a compact `G`-ENR; existence of `V`, `U`, `i`, `r`, `ϱ`; finite `G` | `index_II_8`, `index_II_8_exists` | [`Section8Index.lean`](TomDieck/ChapterII/Section8Index.lean) |
| p. 157, `deg f = χ(X)` | `degree_II_8_retraction` | [`Section8Index.lean`](TomDieck/ChapterII/Section8Index.lean) |
| p. 157, `deg f^H = χ(X^H)`, finite `G` | `degree_II_8_index` | [`Section8Index.lean`](TomDieck/ChapterII/Section8Index.lean) |
| p. 157, independence of `i`, `r`, `ϱ` and `V`; dependence on the family `χ(X^H)` only; finite `G` | `index_II_8_independent`, `index_II_8_euler` | [`Section8Index.lean`](TomDieck/ChapterII/Section8Index.lean) |
| p. 157, the Lefschetz–Dold index `I(X)`, finite `G` | `index_II_8_class`, `index_II_8_homotopy`, `index_II_8_finite` | [`Section8Index.lean`](TomDieck/ChapterII/Section8Index.lean) |
| (8.4), p. 157, `I : A(G) ≅ ω₀ᴳ`, finite `G` | `display_II_8_4` (finite `G`-sets), `display_II_8_4_retracts` (classes of compact `G`-ENRs) | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| (8.4), p. 157, with `A(G)` as the set of classes of compact `G`-ENRs under `χ(X^H) = χ(Y^H)`, finite `G` | `eulerRelation`, `display_II_8_4_burnside` | [`Section2Stems.lean`](TomDieck/ChapterIV/Section2Stems.lean) |
| (8.4), p. 157, `X ↦ I(X)` induces `A(G) → ω₀ᴳ`, finite `G` | `display_II_8_4_index` | [`Section8Index.lean`](TomDieck/ChapterII/Section8Index.lean) |
| p. 157, the congruences for `ω₀ᴳ ⊂ C(G)`, finite `G` | `degreeFunction_congruences` | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| (8.5), p. 157, finite `G`, for the transfer from `H` to `G` | `proposition_II_8_5_transfer` | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| (8.5) Proposition, p. 157, finite `G`: `ζ_H(1_H) = I(G/H)`; `I[G/H] = x_H` | `proposition_II_8_5`, `display_II_8_4_basis` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| pp. 157–158, the transfer map, finite `G`-sets | `transfer_II_8_projection`, `transfer_II_8_unit`, `transfer_II_8_5` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| (8.6) Proposition | `proposition_II_8_6` | [`Section8.lean`](TomDieck/ChapterII/Section8.lean) |
| (8.7) Proposition, differentiable `G`-manifolds are `G`-ENRs | `proposition_II_8_7` | [`Section8Manifolds.lean`](TomDieck/ChapterII/Section8Manifolds.lean) |
| (8.8) Proposition, locally `(n - 1)`-connected subsets of `ℝⁿ` | `proposition_II_8_8` | [`Section8Retracts.lean`](TomDieck/ChapterII/Section8Retracts.lean) |
| After (8.8), local contractibility and characterization of ENRs (p. 159) | `enr_locallyContractible`, `enr_iff` | [`Section8Retracts.lean`](TomDieck/ChapterII/Section8Retracts.lean) |
| (8.9) Proposition, orbit spaces of `G`-ENRs | `proposition_II_8_9` | [`Section8Retracts.lean`](TomDieck/ChapterII/Section8Retracts.lean) |
| (8.10) Proposition (Jaworowski) | `proposition_II_8_10` | [`Section8Retracts.lean`](TomDieck/ChapterII/Section8Retracts.lean) |
| (8.11) Corollary, `X_(H)` is a `G`-ENR | `corollary_II_8_11` | [`Section8Retracts.lean`](TomDieck/ChapterII/Section8Retracts.lean) |
| (8.12) Proposition, finite `G`-complexes are `G`-ENRs | `proposition_II_8_12` | [`Section8Retracts.lean`](TomDieck/ChapterII/Section8Retracts.lean) |
| (8.13) Exercise 1, p. 160, finite `G`-sets | `exercise_II_8_13_1` | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| (8.13), Exercise 2 (p. 160) | `exercise_II_8_13_2`, `exercise_II_8_13_2_singular` | [`Section8Bundles.lean`](TomDieck/ChapterII/Section8Bundles.lean) |
| (8.13), Exercise 3 (p. 160) | `exercise_II_8_13_3` | [`Section8Bundles.lean`](TomDieck/ChapterII/Section8Bundles.lean) |
| (8.13), Exercise 4 (p. 160), compact structure group | `exercise_II_8_13_4`, `exercise_II_8_13_4_product`, `exercise_II_8_13_4_compactSupport` | [`Section8Bundles.lean`](TomDieck/ChapterII/Section8Bundles.lean) |
| (8.13), Exercise 4 (p. 160), fibrations and bundles over relative cell pairs `(Y, B)` | `exercise_II_8_13_4_fibration`, `exercise_II_8_13_4_bundle`, `exercise_II_8_13_4_fibration_compactSupport`, `exercise_II_8_13_4_relCWComplex` | [`Section8Fibrations.lean`](TomDieck/ChapterII/Section8Fibrations.lean) |
| (8.13) Exercise 5, p. 160, finite `G` | `exercise_II_8_13_5`, `exercise_II_8_13_5_unstable` | [`Section8Stable.lean`](TomDieck/ChapterII/Section8Stable.lean) |
| (8.13) Exercise 6, p. 160, finite `W`, all `W`-complexes `X` | `exercise_II_8_13_6`, `orbitComponents_II_8_13_6`, `exercise_II_8_13_6_free` | [`Section8ExercisesComplexes.lean`](TomDieck/ChapterII/Section8ExercisesComplexes.lean) |
| (8.13) Exercise 7, p. 160, finite `G`, all `G`-complexes `X` | `exercise_II_8_13_7_complexes`, `transferElement_II_8_13_7`, `exercise_II_8_13_7_spaces` | [`Section8ExercisesComplexes.lean`](TomDieck/ChapterII/Section8ExercisesComplexes.lean) |
| (8.13) Exercise 7, p. 160, finite `G`-sets `X` | `exercise_II_8_13_7`, `element_II_8_13_7` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| (8.13) Exercise 8, p. 160, finite `G` | `exercise_II_8_13_8`, `isomorphism_II_8_13_8` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| (8.13) Exercise 9, p. 160, first sentence | `exercise_II_8_13_9`, `linearity_II_8_13_9`, `product_II_8_13_9` | [`Section8Splitting.lean`](TomDieck/ChapterII/Section8Splitting.lean) |
| p. 155–156, the ring structure of `ω₀ᴳ`, topological group `G` | `stableStem_multiplication_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| p. 156, the degree function `δ : ω₀ᴳ → C(G)`, compact Lie `G` | `degree_II_8_lie`, `degreeFunction_II_8_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| pp. 156–157, a basis of `ω₀ᴳ`, compact Lie `G` | `basis_II_8_lie` (basis `I(G/H)`, `(H) ∈ φ(G)`) | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| p. 156, existence of `V`, `U`, `i`, `r`, `ϱ` for a compact `G`-ENR, topological group `G` | `index_II_8_exists_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| p. 157, `deg f^H = χ(X^H)`, topological group `G` | `degree_II_8_index_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| p. 157, independence of `i`, `r`, `ϱ` and `V`; dependence on the family `χ(X^H)` only; compact Lie `G` | `index_II_8_independent_lie`, `index_II_8_euler_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| p. 157, the Lefschetz–Dold index `I(X)`, compact Lie `G` | `index_II_8_class_lie`, `index_II_8_homotopy_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| (8.4), p. 157, `X ↦ I(X)` induces `A(G) ≅ ω₀ᴳ`, compact Lie `G` | `eulerRelationLie`, `display_II_8_4_lie` (set of classes of compact `G`-ENRs), `display_II_8_4_ring_lie` (ring `LieBurnsideRing G`, `d_H I_G = φ_H`) | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| (8.4), comparison with the isomorphism for finite `G` | `display_II_8_4_finite_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| p. 157, the congruences for `ω₀ᴳ ⊂ C(G)`, compact Lie `G` | `degreeFunction_congruences_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| (8.13) Exercise 1, p. 160, compact Lie `G` | `display_II_8_4_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| (8.13) Exercise 5, p. 160, compact Lie `G` | `exercise_II_8_13_5_lie`, `exercise_II_8_13_5_unstable_lie` | [`Section8Lie.lean`](TomDieck/ChapterII/Section8Lie.lean) |
| (8.1), p. 156, compact Lie `G`: `(ζ_H) : ⨁ ω₀^{WH}(EWH⁺) ≅ ω₀ᴳ` | `zeta_II_8_lie`, `zeta_II_8_lie_eq`, `display_II_8_1_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| p. 156, the basis `(x_H)`, `(H) ∈ φ(G)`, of `ω₀ᴳ`, compact Lie `G` | `basis_II_8_splitting_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.2) Proposition, p. 156, compact Lie `W`, both cases; the element `1_H`, p. 157 | `proposition_II_8_2_infinite_lie`, `proposition_II_8_2_finite_lie`, `unit_II_8_2_lie`, `unit_II_8_2_unique_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.3), p. 156, compact Lie `W` | `display_II_8_3_lie`, `tangent_II_8_3_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.5) Proposition, p. 157, compact Lie `G`: `ζ_H(1_H) = I(G/H)`; `I[G/H] = x_H` | `proposition_II_8_5_lie`, `display_II_8_4_basis_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.13) Exercise 6, p. 160, compact Lie `W` | `exercise_II_8_13_6_infinite_lie`, `exercise_II_8_13_6_finite_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.13) Exercise 7, p. 160, compact Lie `G` | `transferElement_II_8_13_7_lie`, `exercise_II_8_13_7_lie`, `exercise_II_8_13_7_spaces_lie`, `exercise_II_8_13_7_zero_lie`, `exercise_II_8_13_7_free_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.13) Exercise 8, p. 160, compact Lie `G` | `isomorphism_II_8_13_8_lie`, `exercise_II_8_13_8_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.1), (8.13) Exercise 7, comparison with the statements for finite `G` | `finite_II_8_lie`, `finite_II_8_13_7_lie` | [`Section8SplittingLie.lean`](TomDieck/ChapterII/Section8SplittingLie.lean) |
| (8.13) Exercise 9, p. 160, second sentence; finite `G` | `exercise_II_8_13_9_homology`, `exercise_II_8_13_9_cohomology` | [`Section9StableTheories.lean`](TomDieck/ChapterII/Section9StableTheories.lean) |
| (8.13) Exercise 9, p. 160, first sentence, compact Lie `G` | `exercise_II_8_13_9_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (8.13) Exercise 9, p. 160, second sentence, modules over `ω₀ᴳ`, compact Lie `G` | `exercise_II_8_13_9_homology_lie`, `exercise_II_8_13_9_cohomology_lie`, `suspension_II_8_13_9_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (8.13) Exercise 9, p. 160, second sentence, modules over the Burnside ring `A(G)`, compact Lie `G` | `exercise_II_8_13_9_burnside_homology_lie`, `exercise_II_8_13_9_burnside_cohomology_lie` | [`Section6TheoriesLie.lean`](TomDieck/ChapterII/Section6TheoriesLie.lean) |
| (9.2) the Mackey axiom | `definition_II_9_2` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.3) additivity of Mackey functors | `definition_II_9_3` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.8) Example, `Abb(S/G, K)` | `example_II_9_8` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.10) `p_* p^!` is multiplication by the order of `G` | `display_II_9_10` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.11) `p^! p_* = Σ_g l_g*` | `display_II_9_11` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.12) `Im p^! ⊆ H_*(X, A)^G` | `display_II_9_12` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.13) Proposition | `proposition_II_9_13`, `proposition_II_9_13_cohomology` | [`Section9.lean`](TomDieck/ChapterII/Section9.lean) |
| (9.1), axioms of an equivariant (co)homology theory | `definition_II_9_1`, `definition_II_9_1_cohomology`, `definition_II_9_1_ordinary`, `remark_II_9_1_excision` | [`Section9Bredon.lean`](TomDieck/ChapterII/Section9Bredon.lean) |
| (9.4), Bredon homology with coefficients in a Mackey functor | `definition_II_9_4`, `definition_II_9_4_tensor`, `remark_II_9_4_orbits` | [`Section9Bredon.lean`](TomDieck/ChapterII/Section9Bredon.lean) |
| (9.5), Bredon cohomology | `definition_II_9_5` | [`Section9Bredon.lean`](TomDieck/ChapterII/Section9Bredon.lean) |
| p. 163, ordinary equivariant theories with `H_0(?; M) ≅ M_*`; Exercise (9.16.1) | `exercise_II_9_16_1`, `display_II_9_zero` | [`Section9Bredon.lean`](TomDieck/ChapterII/Section9Bredon.lean) |
| p. 163, Mackey structures | `definition_II_9_mackeyStructure`, `definition_II_9_mackeyStructure_cohomology` | [`Section9Bredon.lean`](TomDieck/ChapterII/Section9Bredon.lean) |
| (9.6) Proposition; Exercise (9.16.2) | `proposition_II_9_6`, `proposition_II_9_6_cohomology`, `exercise_II_9_16_2` | [`Section9Bredon.lean`](TomDieck/ChapterII/Section9Bredon.lean) |
| p. 161, uniqueness of ordinary equivariant theories | `uniqueness_II_9_homology`, `uniqueness_II_9_cohomology`, `uniqueness_II_9_homology_finiteDimensional`, `uniqueness_II_9_cohomology_finiteDimensional` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| p. 161, an ordinary homology theory is determined by its coefficient system (finite groups) | `transformation_II_9_homology`, `theorem_II_9_homology`, `theorem_II_9_homology_determined`, `theorem_II_9_homology_unique`, `theorem_II_9_homology_exists` | [`Section9Classification.lean`](TomDieck/ChapterII/Section9Classification.lean) |
| p. 161, the same for cohomology (finite groups, additive theories) | `transformation_II_9_cohomology`, `theorem_II_9_cohomology`, `theorem_II_9_cohomology_determined`, `theorem_II_9_cohomology_unique`, `theorem_II_9_cohomology_exists` | [`Section9Classification.lean`](TomDieck/ChapterII/Section9Classification.lean) |
| p. 161, an ordinary homology theory is determined by its coefficient system on finite `G`-complexes (topological groups, in particular compact Lie groups) | `theorem_II_9_homology_lie`, `theorem_II_9_homology_determined_lie`, `theorem_II_9_homology_unique_lie`; finite relative `G`-complexes: `theorem_II_9_homology_relative_lie`; additive theories, finite-dimensional `G`-complexes: `theorem_II_9_homology_additive_lie`; comparison with finite `G`: `theorem_II_9_homology_finite` | [`Section9Lie.lean`](TomDieck/ChapterII/Section9Lie.lean) |
| p. 161, the same for cohomology, without additivity (topological groups) | `theorem_II_9_cohomology_lie`, `theorem_II_9_cohomology_determined_lie`, `theorem_II_9_cohomology_unique_lie`, `theorem_II_9_cohomology_relative_lie`; for the theories of (9.1) and finite `G`: `theorem_II_9_cohomology_finite` | [`Section9Lie.lean`](TomDieck/ChapterII/Section9Lie.lean) |
| (9.9) `H_*(X/G, A/G; K) ≅ H_*(X, A; M)` | `display_II_9_9`, `display_II_9_9_cohomology`, `display_II_9_9_cohomology_invertible` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| (9.13) for `G`-complexes, cohomology | `proposition_II_9_13_complexes` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| p. 164, the Bredon cohomology of a relatively free `G`-complex | `proposition_II_9_7_bredon`, `proposition_II_9_7_module` | [`Sections89More.lean`](TomDieck/ChapterII/Sections89More.lean) |
| (9.7) Proposition | `proposition_II_9_7_i`, `proposition_II_9_7_ii` | [`Sections89More.lean`](TomDieck/ChapterII/Sections89More.lean) |
| (9.14) Thom isomorphism for orbit spaces | `display_II_9_14_generator`, `thomClass_II_9_14`, `display_II_9_14_class`, `display_II_9_14` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| (9.15) Gysin sequence | `eulerClass_II_9_15`, `eulerClass_II_9_15_spec`, `display_II_9_15` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| (9.14) for pairs `(X, A)` | `thomClass_II_9_14_relative`, `thomHom_II_9_14_relative`, `thomHom_II_9_14_relative_spec`, `display_II_9_14_neighbourhood`, `thomHom_II_9_14_relative_unique`, `display_II_9_14_relative`, `thomHom_II_9_14_relative_natural` | [`Sections89More.lean`](TomDieck/ChapterII/Sections89More.lean) |
| (9.15) for pairs `(X, A)` | `eulerHom_II_9_15_relative`, `eulerHom_II_9_15_relative_spec`, `display_II_9_15_relative` | [`Sections89More.lean`](TomDieck/ChapterII/Sections89More.lean) |
| p. 167, remark on `S¹`-complexes of finite orbit type | `remark_II_9_15`, `remark_II_9_15_rational` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| (9.16) Exercise 4 | `exercise_II_9_16_4`, `exercise_II_9_16_4_counterexample` | [`Section9Uniqueness.lean`](TomDieck/ChapterII/Section9Uniqueness.lean) |
| (9.16) Exercise 4, second question, for compact `G`-spaces | `exercise_II_9_16_4_compact` | [`Section9Example.lean`](TomDieck/ChapterII/Section9Example.lean) |
| p. 163, Mackey structures on stable theories | `definition_II_9_mackeyStructure_stable`, `definition_II_9_mackeyStructure_stableCohomology`, `display_II_9_mackeyFunctor_stable`, `display_II_9_mackeyFunctor_stableCohomology` | [`Section9StableTheories.lean`](TomDieck/ChapterII/Section9StableTheories.lean) |
| (9.16) Exercise 5, p. 168; finite `G` | `exercise_II_9_16_5_homology`, `exercise_II_9_16_5_cohomology`; the transfers: `exercise_II_9_16_5_transfer`, `exercise_II_9_16_5_transfer_cohomology`, `exercise_II_9_16_5_embedding` | [`Section9StableTheories.lean`](TomDieck/ChapterII/Section9StableTheories.lean) |
| p. 163, the transfers and the Mackey functors of a pair `(X, A)`; finite `G` | `display_II_9_pairTransfer`, `display_II_9_mackeyFunctor_pair`, `display_II_9_mackeyFunctor_pair_maps`, `display_II_9_pairTransfer_natural`; cohomology: `display_II_9_pairTransfer_cohomology`, `display_II_9_mackeyFunctor_pairCohomology`, `display_II_9_mackeyFunctor_pairCohomology_maps`, `display_II_9_pairTransfer_cohomology_natural` | [`Section9StableCohomology.lean`](TomDieck/ChapterII/Section9StableCohomology.lean) |
| p. 163, additivity of `h[S]` | `display_II_9_additive`, `display_II_9_additive_stableHomotopy`, `display_II_9_additive_cohomology` | [`Section9StableCohomology.lean`](TomDieck/ChapterII/Section9StableCohomology.lean) |
| (9.16) Exercise 5, p. 168, for pairs | `exercise_II_9_16_5_homology_pair`, `exercise_II_9_16_5_cohomology_pair` | [`Section9StableCohomology.lean`](TomDieck/ChapterII/Section9StableCohomology.lean) |

Chapter II, Section 10 covers 27 of 27 numbered items ((10.2) and (10.8) in part) and Exercises 1, 2,
3, 5, 6 and 7 of (10.28). The count includes (10.2) with a finite complex on `S(V)` for finite groups, and
(10.8) with the map from the linear category for finite groups. (10.3), (10.9), (10.10) and (10.12)–(10.17)
are for compact Lie groups (`Section10Lie.lean`), (10.7) in the form described in the notes;
(10.18)–(10.26), the injectivity in (10.27) and Exercises 5–7 are for compact Lie groups
(`Section10PicardLie.lean`), for the class of spaces described in the notes; (10.8) and the surjectivity in
(10.27) are for finite groups.

| Result | Lean | File |
| --- | --- | --- |
| (10.1) Homotopy representations and the two conventions | `definition_II_10_1_generalized`, `definition_II_10_1`, `definition_II_10_1_finite`, `definition_II_10_1_geometric` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.2) Orbit types, fixed spheres and covering dimensions | `example_II_10_2` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.2) Unit spheres of representations are homotopy representations; `JO(G) → V(G)` (finite groups) | `example_II_10_2_finite`, `display_II_10_8_linear` | [`Section10Picard.lean`](TomDieck/ChapterII/Section10Picard.lean) |
| (10.3) Dimension function and its invariance | `definition_II_10_3`, `definition_II_10_3_conjugate`, `definition_II_10_3_homotopy` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.4) Orientation behaviour, generators and empty fixed sets | `display_II_10_4`, `display_II_10_4_cyclic`, `display_II_10_4_generator`, `display_II_10_4_empty` | [`Section10Orientation.lean`](TomDieck/ChapterII/Section10Orientation.lean) |
| (10.4) Conjugate subgroups, G-homotopy invariance, independence of `l_g^*` | `display_II_10_4_conjugate`, `display_II_10_4_homotopy`, `display_II_10_4_independent` | [`Section10Orientation.lean`](TomDieck/ChapterII/Section10Orientation.lean) |
| Join of G-spaces, p. 169 | `join_II_10_fixed`, `join_II_10_quotient`, `join_II_10_compact`, `join_II_10_homotopy`, `join_II_10_orbitTypes` | [`Section10Joins.lean`](TomDieck/ChapterII/Section10Joins.lean) |
| (10.5) `Dim(X * Y) = Dim X + Dim Y` | `display_II_10_5` | [`Section10Joins.lean`](TomDieck/ChapterII/Section10Joins.lean) |
| p. 169, (10.5), the join of two homotopy representations of a torus is one | `display_II_10_5_torus` | [`Section10More.lean`](TomDieck/ChapterII/Section10More.lean) |
| (10.6) Orientation behaviour of a join | `display_II_10_6` | [`Section10Joins.lean`](TomDieck/ChapterII/Section10Joins.lean) |
| (10.7) Definition, `J(G, 𝔄)` | `definition_II_10_7` | [`Section10Groups.lean`](TomDieck/ChapterII/Section10Groups.lean) |
| (10.7) The five categories (complexes: finite groups) | `definition_II_10_7_linear`, `definition_II_10_7_infinite`, `definition_II_10_7_finite`, `definition_II_10_7_generalized`, `definition_II_10_7_finiteGeneralized` | [`Section10Groups.lean`](TomDieck/ChapterII/Section10Groups.lean) |
| (10.8) Commutative square of the four categories of complexes, finite groups | `display_II_10_8` | [`Section10Groups.lean`](TomDieck/ChapterII/Section10Groups.lean) |
| (10.9) The dimension homomorphism on RO(G) | `display_II_10_9_linear`, `display_II_10_9_linear_of` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.9) Dimension homomorphism (values in `C(ψ(G), ℤ)`: finite groups) | `display_II_10_9`, `display_II_10_9_category`, `display_II_10_9_of` | [`Section10Groups.lean`](TomDieck/ChapterII/Section10Groups.lean) |
| (10.10) `v^∞(G)`, finite groups | `display_II_10_10` | [`Section10Groups.lean`](TomDieck/ChapterII/Section10Groups.lean) |
| (10.11) Orientation homomorphism | `display_II_10_11`, `display_II_10_11_of` | [`Section10Groups.lean`](TomDieck/ChapterII/Section10Groups.lean) |
| (10.12) Equality of comparable fixed spaces for linear spheres | `proposition_II_10_12_linear` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.13) Closed subgroup generated by equal-dimension overgroups | `proposition_II_10_13_linear` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.14) Largest overgroup and its realization as a stabilizer | `proposition_II_10_14_linear`, `proposition_II_10_14_isotropy` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.12) `X^K ⊂ X^H` is a homotopy equivalence if `n(H) = n(K)` (finite groups) | `proposition_II_10_12` | [`Section10Dimension.lean`](TomDieck/ChapterII/Section10Dimension.lean) |
| (10.13) The group generated by `K` and `L` (finite groups) | `proposition_II_10_13` | [`Section10Dimension.lean`](TomDieck/ChapterII/Section10Dimension.lean) |
| (10.14) The maximal group `Ĥ`; `Ĥ` is an isotropy group (finite groups) | `proposition_II_10_14`, `proposition_II_10_14_isotropyGroup`, `proposition_II_10_14_empty` | [`Section10Dimension.lean`](TomDieck/ChapterII/Section10Dimension.lean) |
| (10.15) Coherent orientations | `definition_II_10_15` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.16) Equal orientation behaviour, existence of coherent orientations (finite groups) | `lemma_II_10_16_i`, `lemma_II_10_16_ii` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.17) Degree functions and their properties (finite groups) | `display_II_10_17`, `display_II_10_17_i`, `display_II_10_17_ii`, `display_II_10_17_iii`, `display_II_10_17_iv`, `display_II_10_17_comp` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.18) `d(f) = ± d(f^T)` for a torus | `proposition_II_10_18`, `proposition_II_10_18_subgroups` | [`Section10Torus.lean`](TomDieck/ChapterII/Section10Torus.lean) |
| (10.19) Degrees prime to `c` (finite groups) | `lemma_II_10_19` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.20) Existence of maps with degrees prime to `c` (finite groups) | `theorem_II_10_20`, `theorem_II_10_20_weylLcm` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.21), (10.22) Inverses modulo `c` (finite groups) | `proposition_II_10_21`, `display_II_10_22` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.23) Congruence for self-maps, under the hypotheses of (4.19) (finite groups) | `display_II_10_23`, `display_II_10_23_one` | [`Section10Degrees.lean`](TomDieck/ChapterII/Section10Degrees.lean) |
| (10.23) Congruence for the self-maps of each homotopy representation (finite groups) | `display_II_10_23_general`, `display_II_10_23_explicit`, `display_II_10_23_general_one` | [`Section10More.lean`](TomDieck/ChapterII/Section10More.lean) |
| (10.1) with (iv) of p. 171, (10.2), compact Lie groups: fixed sets of homotopy representations and of unit spheres | `spherical_II_10_complex_lie`, `spherical_II_10_linear_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.3) for compact Lie groups: `Dim X` is a continuous function on `ψ(G)` | `definition_II_10_3_lie`, `definition_II_10_3_spherical_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.7) for compact Lie groups | `definition_II_10_7_infinite_lie` (monoid generated by the homotopy representations), `definition_II_10_7_lie` (compact `G`-ENRs with spherical fixed sets), `definition_II_10_7_finite_lie`, `definition_II_10_7_linear_lie`, `definition_II_10_7_complex_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| p. 169, (10.5): joins for compact Lie groups | `join_II_10_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.9), (10.10) for compact Lie groups, values in `C(ψ(G), ℤ)` | `display_II_10_9_lie`, `display_II_10_9_of_lie`, `display_II_10_9_linear_lie`, `display_II_10_9_retract_lie`, `display_II_10_10_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| `G`-ENRs have the `G`-homotopy type of `G`-complexes (compact Lie groups) | `homotopyType_II_10_retract_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.12), (10.13) for compact Lie groups | `proposition_II_10_12_lie`, `proposition_II_10_13_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.14) for compact Lie groups | `proposition_II_10_14_lie`, `proposition_II_10_14_isotropyGroup_lie`, `proposition_II_10_14_empty_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.15), (10.16) for compact Lie groups | `lemma_II_10_16_i_lie`, `lemma_II_10_16_ii_lie`, `lemma_II_10_16_criterion_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.17) for compact Lie groups, as a continuous function on `ψ(G)` | `display_II_10_17_lie`, `display_II_10_17_mk_lie`, `display_II_10_17_i_lie`, `display_II_10_17_ii_lie`, `display_II_10_17_iii_lie`, `display_II_10_17_iv_lie` | [`Section10Lie.lean`](TomDieck/ChapterII/Section10Lie.lean) |
| (10.24) The rings `C̄ ⊃ Ā` and the group `Pic(G)` (finite groups) | `display_II_10_24_ring`, `display_II_10_24_burnside`, `display_II_10_24_quotient`, `display_II_10_24`, `display_II_10_24_iff` | [`Section10Picard.lean`](TomDieck/ChapterII/Section10Picard.lean) |
| (10.25), Exercises (10.28).6 and 7 (finite groups) | `lemma_II_10_25`, `exercise_II_10_28_6` | [`Section10Picard.lean`](TomDieck/ChapterII/Section10Picard.lean) |
| (10.26) The homomorphism `D` (finite groups) | `display_II_10_10_eq`, `display_II_10_26`, `display_II_10_26_eq`, `display_II_10_26_exists`, `display_II_10_26_coherent` | [`Section10Picard.lean`](TomDieck/ChapterII/Section10Picard.lean) |
| (10.27) Theorem, `D : v^∞(G) → Pic(G)` is an isomorphism (finite groups) | `theorem_II_10_27`, `theorem_II_10_27_equiv` | [`Section10Realization.lean`](TomDieck/ChapterII/Section10Realization.lean) |
| (10.27) `D` is injective (finite groups) | `theorem_II_10_27_injective`, `theorem_II_10_27_stable` | [`Section10Picard.lean`](TomDieck/ChapterII/Section10Picard.lean) |
| (10.27) The surjectivity, realization of degree functions | `theorem_II_10_27_surjective`, `theorem_II_10_27_realization` | [`Section10Realization.lean`](TomDieck/ChapterII/Section10Realization.lean) |
| p. 175, the invertible `A(G)`-module of a unit of `C̄` | `module_II_10_24`, `module_II_10_24_mem`, `module_II_10_24_invertible` | [`Section10PicardRing.lean`](TomDieck/ChapterII/Section10PicardRing.lean) |
| p. 175, `Pic(G)` is the Picard group of `A(G)`, finite `G` | `picard_II_10_24`, `picard_II_10_24_class`, `picard_II_10_24_modules` | [`Section10PicardRing.lean`](TomDieck/ChapterII/Section10PicardRing.lean) |
| (10.27) with values in the Picard group of `A(G)`, finite `G` | `theorem_II_10_27_picard`, `theorem_II_10_27_picard_eq` | [`Section10PicardRing.lean`](TomDieck/ChapterII/Section10PicardRing.lean) |
| (10.1), (10.2) for compact Lie groups: the class of spaces of (10.18)–(10.27) | `cellModel_II_10_complex_lie`, `cellModel_II_10_linear_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.7) for compact Lie groups, homotopy representations and linear spheres | `definition_II_10_7_all_lie`, `definition_II_10_7_all_le_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.18) for an extension `K ⊴ L` by a torus, compact Lie groups | `proposition_II_10_18_lie`, `proposition_II_10_18_self_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.19) Degrees prime to `c`, compact Lie groups | `lemma_II_10_19_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.20) Existence of maps with degrees prime to `c`, compact Lie groups | `theorem_II_10_20_lie`, `theorem_II_10_20_weylExponent_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.21), (10.22) Inverses modulo `c`, compact Lie groups | `proposition_II_10_21_lie`, `display_II_10_22_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.23) Congruence for self-maps, compact Lie groups | `display_II_10_23_lie`, `display_II_10_23_one_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.24) The rings `C̄ ⊃ Ā` and the group `Pic(G)`, compact Lie groups | `display_II_10_24_ring_lie`, `display_II_10_24_burnside_lie`, `display_II_10_24_quotient_lie`, `display_II_10_24_lie`, `display_II_10_24_iff_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.24) `Pic(G)` as a subgroup of the Picard group of `A(G)`; comparison with finite groups | `display_II_10_24_picard_lie`, `display_II_10_24_finite_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.25) and Exercises (10.28).6 and 7, compact Lie groups | `lemma_II_10_25_lie`, `exercise_II_10_28_6_lie`, `exercise_II_10_28_7_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.26) The homomorphism `D`, compact Lie groups | `display_II_10_10_kernel_lie`, `display_II_10_26_lie`, `display_II_10_26_eq_lie`, `display_II_10_26_exists_lie`, `display_II_10_26_coherent_lie`, `display_II_10_26_complex_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.27) `D` is injective, compact Lie groups | `theorem_II_10_27_injective_lie`, `theorem_II_10_27_injective_of_linear_lie`, `theorem_II_10_27_stable_lie`, `theorem_II_10_27_complex_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.28), Exercise 5, joins, compact Lie groups | `exercise_II_10_28_5_lie` | [`Section10PicardLie.lean`](TomDieck/ChapterII/Section10PicardLie.lean) |
| (10.28), Exercise 1, orbit types of a product | `exercise_II_10_28_1` | [`Section10Joins.lean`](TomDieck/ChapterII/Section10Joins.lean) |
| (10.28) Exercise 2, the canonical orientation of a join, its characterization and associativity, (10.6) | `exercise_II_10_28_2_generators`, `orientation_II_10`, `exercise_II_10_28_2_sphere`, `exercise_II_10_28_2`, `exercise_II_10_28_2_characterization`, `exercise_II_10_28_2_assoc`, `exercise_II_10_28_2_behaviour` | [`Section10More.lean`](TomDieck/ChapterII/Section10More.lean) |
| (10.28) Exercise 2, compatible orientations of p. 172, degree functions, coherent orientations (finite groups) | `exercise_II_10_28_2_compatible`, `exercise_II_10_28_2_degree`, `exercise_II_10_28_2_coherent` | [`Section10More.lean`](TomDieck/ChapterII/Section10More.lean) |
| (10.28), Exercise 3, the two isotropy conditions | `exercise_II_10_28_3_v`, `exercise_II_10_28_3_vi` | [`Section10.lean`](TomDieck/ChapterII/Section10.lean) |
| (10.28), Exercise 5, the join of homotopy representations, finite groups | `exercise_II_10_28_5` | [`Section10Joins.lean`](TomDieck/ChapterII/Section10Joins.lean) |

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
  (4.24)–(4.29) use this theory for `G = ℤ/p` with the sphere and localization hypotheses below. For topological
  groups `G`, with Milnor's countable join and Milnor's topology, see `Section1Topological.lean` and
  `Section1GeneralGroups.lean`.
* For (4.18)–(4.19) the circle Borel construction of an invariant pair is used, with
  singular cohomology. The torus case of (4.40) uses rational Čech cohomology.

The regular simplicial `G`-complexes of the Bredon package (III.1–III.5) are not used: the
finitistic setting contains them and has the circle and torus cases ((4.10), (4.22), (4.23),
(4.30), (6.7) for `p = 0`).

Chapter III, Section 1: 18 of 18 numbered items ((1.1)–(1.18) for topological groups and
commutative rings, (1.9) and (1.11) for numerable bundles, the Künneth formula of p. 180 under finiteness
hypotheses), and Exercises 1 (for topological `G`), 2 (for compact Lie groups) and 3
(for discrete `G`, over principal ideal domains) of (1.19).
Chapter III, Section 2: 6 of 6 numbered items, the Gysin sequences and the Euler class of `γᵐ` (pp. 184–186)
the cohomology of `Bℤ/m` (p. 186), and Exercises 1–5 of (2.7).
Chapter III, Section 3: 14 of 14 numbered items, (3.9)–(3.12) for stable theories and compact Lie groups,
(3.10) also in Borel cohomology, (3.13)–(3.14) for elementary abelian groups and for tori, and Exercises 1–5
of (3.15).
Chapter III, Section 4: 44 of 44 numbered items, counting the restricted and conditional
versions below: (4.11)–(4.15) for every `p`, for the circle over fields of
characteristic zero, for `S¹`-complexes of bounded dimension and finite orbit type without further
hypotheses, also for pairs; (4.19) for single spaces when `p ≠ 0`;
(4.24)–(4.29) for finite primes and for the circle; (4.36) for finite primes; (4.34), also for pairs, if the cohomology of
`(X^C, A^C)` lifts to `H*_G(X^C, A^C)`, and a description of the left side for every action of `G` on `X^C` with cohomology
in finitely many degrees; (4.37)–(4.39) in algebraic
models; (4.40) for finite dimensional complexes, for elementary
abelian groups and for tori, with the Euler class; (4.44) with the
cellular Euler class, which is identified with that of the bundle `EG ×_G X → BG`. Also covered are two unnumbered statements on free actions on p. 207, and Exercises 1–7 of (4.45) (2 asks for (4.33) and (4.34)).
Chapter III, Section 5: 16 of 16 numbered items, and Exercises 1 (in the cases of (5.11))
and 2 of (5.17). The count excludes the two linear consequences of (5.16).
Chapter III, Section 6: 15 of 16 numbered items (the hypotheses (6.1) as in (6.2)–(6.5)), and Exercises 1–4 of (6.17).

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
| (1.17) Proposition, pairs, discrete groups | `proposition_III_1_17` | [`Sections12Pairs.lean`](TomDieck/ChapterIII/Sections12Pairs.lean) |
| (1.19) Exercise 1, discrete groups | `exercise_III_1_19_1_pair`, `exercise_III_1_19_1_base`, `exercise_III_1_19_1` | [`Sections12ExercisesMore.lean`](TomDieck/ChapterIII/Sections12ExercisesMore.lean) |
| (1.19) Exercise 1, principal ideal domains, discrete `G` | `exercise_III_1_19_1_pair_principal`, `exercise_III_1_19_1_base_principal`, `exercise_III_1_19_1_principal` | [`Sections13Exercises.lean`](TomDieck/ChapterIII/Sections13Exercises.lean) |
| (1.19) Exercise 2, `EG` as a `G`-complex with finite skeleta, finite `G` | `exercise_III_1_19_2` | [`Section1Exercises.lean`](TomDieck/ChapterIII/Section1Exercises.lean) |
| (1.19) Exercise 1, topological groups, commutative rings: (1.14) for pairs over `BG` and over `X_G` | `exercise_III_1_19_1_pair_topological`, `exercise_III_1_19_1_base_topological` | [`Section1LieExercises.lean`](TomDieck/ChapterIII/Section1LieExercises.lean) |
| (1.19) Exercise 1, topological groups, commutative rings: (1.10) from (1.14) | `exercise_III_1_19_1_topological` (disk and sphere bundle), `exercise_III_1_19_1_topological_nonzero` (`(V, V ∖ 0)`) | [`Section1LieExercises.lean`](TomDieck/ChapterIII/Section1LieExercises.lean) |
| (1.19) Exercise 2, compact Lie groups | `exercise_III_1_19_2_lie`; comparison with finite `G`: `exercise_III_1_19_2_lie_finite` | [`Section1LieExercises.lean`](TomDieck/ChapterIII/Section1LieExercises.lean) |
| (1.19) Exercise 3, proof of (1.18), in part | `exercise_III_1_19_3_basis`, `exercise_III_1_19_3_free`, `exercise_III_1_19_3_cyclic` | [`Section1Exercises.lean`](TomDieck/ChapterIII/Section1Exercises.lean) |
| (1.19) Exercise 3, (1.16) and (1.18)(i) ⇔ (ii) for pairs, discrete groups | `exercise_III_1_19_3_pair_trivial`, `exercise_III_1_19_3_pair`, `exercise_III_1_19_3_pair_converse` | [`Sections12Pairs.lean`](TomDieck/ChapterIII/Sections12Pairs.lean) |
| (1.19) Exercise 3, (1.18)(iii) for pairs | `exercise_III_1_19_3_pair_basis`, `exercise_III_1_19_3_pair_free` | [`Sections12Pairs.lean`](TomDieck/ChapterIII/Sections12Pairs.lean) |
| p. 182, the pages `E_r` and `d_r`, `r ≥ 1`, on cochains (discrete groups) | `unnumbered_III_1_p182_pages` | [`Section1SpectralSequence.lean`](TomDieck/ChapterIII/Section1SpectralSequence.lean) |
| p. 182, `E₂^{0,q} ≅ H^q(X, A)^G` (discrete groups) | `unnumbered_III_1_p182_secondPage`, `unnumbered_III_1_p182_invariants` | [`Section1SpectralSequence.lean`](TomDieck/ChapterIII/Section1SpectralSequence.lean) |
| p. 182, `E₁^{p,q}` and `d₁` as equivariant cochains on the simplices of `EG` (discrete groups) | `unnumbered_III_1_p182_firstPage` | [`Section1SecondPage.lean`](TomDieck/ChapterIII/Section1SecondPage.lean) |
| p. 182, `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A))` with local coefficients, and `≅ Hᵖ(G; H^q(X, A))` (discrete groups) | `unnumbered_III_1_p182_secondPage_local`, `unnumbered_III_1_p182_secondPage_group` | [`Section1SecondPage.lean`](TomDieck/ChapterIII/Section1SecondPage.lean) |
| p. 182, the column `p = 0` on cochains | `unnumbered_III_1_p182_column_zero` | [`Section1SecondPage.lean`](TomDieck/ChapterIII/Section1SecondPage.lean) |
| p. 182, `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A))` for trivial action | `unnumbered_III_1_p182_secondPage_trivial` | [`Section1SecondPage.lean`](TomDieck/ChapterIII/Section1SecondPage.lean) |
| p. 182, `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}` | `unnumbered_III_1_p182_tensor`, `unnumbered_III_1_p182_tensor_rows`, `unnumbered_III_1_p182_tensor_connected` | [`Section1SecondPage.lean`](TomDieck/ChapterIII/Section1SecondPage.lean) |
| (1.16), (1.17) for commutative rings (discrete groups) | `equation_III_1_16_ring`, `proposition_III_1_17_ring` | [`Section1SpectralSequence.lean`](TomDieck/ChapterIII/Section1SpectralSequence.lean) |
| (1.18), (1.19) Exercise 3, for principal ideal domains (discrete groups) | `exercise_III_1_19_3_principal`, `exercise_III_1_19_3_principal_basis`, `exercise_III_1_19_3_principal_free` | [`Section1SpectralSequence.lean`](TomDieck/ChapterIII/Section1SpectralSequence.lean) |
| (1.18)(ii) ⇒ (i) for commutative rings (discrete groups) | `exercise_III_1_19_3_converse_ring` | [`Section1SpectralSequence.lean`](TomDieck/ChapterIII/Section1SpectralSequence.lean) |
| p. 182, the pages on cochains, and convergence to `H*_G(X, A)` (topological groups) | `unnumbered_III_1_p182_pages_topological`, `unnumbered_III_1_p182_convergence` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| p. 182, `E₂^{0,q} ≅ H^q(X, A)^{π₀(G)}` and the edge homomorphism (topological groups) | `unnumbered_III_1_p182_secondPage_components`, `unnumbered_III_1_p182_invariants_components` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| p. 182, `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A))` for trivial action and for connected groups | `unnumbered_III_1_p182_secondPage_topological`, `unnumbered_III_1_p182_secondPage_connected` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| p. 182, `E₂^{p,q} ≅ Hᵖ(BG) ⊗ E₂^{0,q}` (topological groups) | `unnumbered_III_1_p182_tensor_topological` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| p. 182, `E₂^{p,q} ≅ Hᵖ(BG) ⊗ E₂^{0,q}` and `≅ E₂^{p,0} ⊗ E₂^{0,q}` by products, natural in `(X, A)` (topological groups) | `unnumbered_III_1_p182_tensor_natural`, `unnumbered_III_1_p182_tensor_rows_natural` | [`Section1ProjectiveSpaces.lean`](TomDieck/ChapterIII/Section1ProjectiveSpaces.lean) |
| p. 182, naturality in `(X, A)` of `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A))` and `≅ Hᵖ(BG; H^q(X, A))` (discrete groups) | `unnumbered_III_1_p182_naturality_group`, `unnumbered_III_1_p182_naturality_local`, `unnumbered_III_1_p182_naturality_trivial` | [`Section1SecondPageNatural.lean`](TomDieck/ChapterIII/Section1SecondPageNatural.lean) |
| p. 182, `π₁(BG) ≅ π₀(G)` and its operation on the local coefficients `H^q(X, A)` (topological groups) | `unnumbered_III_1_p182_fundamental_group`, `unnumbered_III_1_p182_fundamental_group_acts` | [`Section1SecondPageNatural.lean`](TomDieck/ChapterIII/Section1SecondPageNatural.lean) |
| p. 182, `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A))` with local coefficients (topological groups) | `unnumbered_III_1_p182_secondPage_local_topological`, `unnumbered_III_1_p182_local_eq_trivial` | [`Section1SecondPageNatural.lean`](TomDieck/ChapterIII/Section1SecondPageNatural.lean) |
| p. 182, naturality in `(X, A)` (topological groups) | `unnumbered_III_1_p182_naturality_topological`, `unnumbered_III_1_p182_naturality_connected` | [`Section1SecondPageNatural.lean`](TomDieck/ChapterIII/Section1SecondPageNatural.lean) |
| p. 182, products on the pages, and the product on `E₂` as cup product with sign `(-1)^{q p'}` (topological groups) | `unnumbered_III_1_p182_product_derivation`, `unnumbered_III_1_p182_product_naturality`, `unnumbered_III_1_p182_product_local`, `unnumbered_III_1_p182_product_trivial` | [`Section1SecondPageNatural.lean`](TomDieck/ChapterIII/Section1SecondPageNatural.lean) |
| p. 182, products `E_r(X, A₁) × E_r(X, A₂) → E_r(X, A₁ ∪ A₂)` for excisive pairs (topological groups) | `unnumbered_III_1_p182_excisive_open`, `unnumbered_III_1_p182_excisive_derivation`, `unnumbered_III_1_p182_excisive_local`, `unnumbered_III_1_p182_excisive_restriction` | [`Section1ProjectiveSpaces.lean`](TomDieck/ChapterIII/Section1ProjectiveSpaces.lean) |
| p. 182, the pages as modules over `H*(BG)` (topological groups) | `unnumbered_III_1_p182_module`, `unnumbered_III_1_p182_module_derivation`, `unnumbered_III_1_p182_module_local`, `unnumbered_III_1_p182_module_trivial` | [`Section1SecondPageNatural.lean`](TomDieck/ChapterIII/Section1SecondPageNatural.lean) |
| (1.1) for topological groups, and maps over `BG` | `display_III_1_1_topological`, `display_III_1_1_topological_equivalence` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.2) for topological groups, and the comparison for discrete groups | `equivariantCohomology_III_1_topological`, `display_III_1_2_topological`, `display_III_1_2_topological_discrete` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.3) for topological groups | `display_III_1_3_topological`, `display_III_1_3_topological_homotopy`, `display_III_1_3_topological_equivalence` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.4) for topological groups, and excision | `display_III_1_4_topological`, `display_III_1_4_topological_excision` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.5) for topological groups, the products and their properties | `display_III_1_5_topological`, `display_III_1_5_topological_triads`, `display_III_1_5_topological_natural`, `display_III_1_5_topological_assoc`, `display_III_1_5_topological_comm` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.5) for topological groups, the algebra `H*_G(X, A)`, the `H*(BG)`-module structure, the boundary operator | `display_III_1_5_topological_algebra`, `display_III_1_5_topological_module`, `display_III_1_5_topological_exact`, `display_III_1_5_topological_boundary` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.6)–(1.8) for topological groups | `display_III_1_6_topological`, `display_III_1_6_topological_model`, `display_III_1_7_topological`, `display_III_1_7_topological_products`, `display_III_1_8_topological` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.9) for topological groups | `display_III_1_9_topological`, `display_III_1_9_topological_homeomorph`, `display_III_1_9_topological_module`, `display_III_1_9_topological_restriction` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.10) for topological groups | `display_III_1_10_topological` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.11) for topological groups | `display_III_1_11_topological`, `display_III_1_11_topological_compact`, `display_III_1_11_topological_natural`, `display_III_1_11_topological_module` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| p. 180, trivial actions and the Künneth formula (topological groups) | `unnumbered_III_1_p180_trivial_topological`, `unnumbered_III_1_p180_kunneth_topological`, `unnumbered_III_1_p180_kunneth_topological_pairs`, `unnumbered_III_1_p180_kunneth_topological_field` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| p. 180, the inclusions of the fibre; (1.12), (1.13) for topological groups | `unnumbered_III_1_p180_fibre_topological`, `definition_III_1_12_topological`, `display_III_1_13_topological` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.14), (1.15) for topological groups and commutative rings | `proposition_III_1_14_topological`, `proposition_III_1_14_topological_total`, `display_III_1_15_topological` | [`Section1Topological.lean`](TomDieck/ChapterIII/Section1Topological.lean) |
| (1.16), (1.17) for topological groups and commutative rings | `equation_III_1_16_topological`, `proposition_III_1_17_topological` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| (1.18) for topological groups and commutative rings | `proposition_III_1_18_topological`, `proposition_III_1_18_topological_basis`, `proposition_III_1_18_topological_free` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| p. 183, cohomology in even degrees | `unnumbered_III_1_p183_degenerates`, `unnumbered_III_1_p183_surjective`, `unnumbered_III_1_p183_free` | [`Section1GeneralGroups.lean`](TomDieck/ChapterIII/Section1GeneralGroups.lean) |
| p. 183, `X` with the cohomology of `ℂPⁿ`: the basis `1, y, …, yⁿ` of `H*_G(X)` over `H*(BG)`, and `H*_G(X)` as quotient of `H*(BG)[T]` by one monic polynomial | `unnumbered_III_1_p183_projective_basis`, `unnumbered_III_1_p183_projective_ring` | [`Section1ProjectiveSpaces.lean`](TomDieck/ChapterIII/Section1ProjectiveSpaces.lean) |
| p. 183, existence of `y ∈ H²_G(X)`: the obstruction in `H³(BG)`, and sufficient conditions | `unnumbered_III_1_p183_projective_obstruction`, `unnumbered_III_1_p183_projective_connected`, `unnumbered_III_1_p183_projective_second`, `unnumbered_III_1_p183_projective_integral`, `unnumbered_III_1_p183_projective_unitary` | [`Section1ProjectiveSpaces.lean`](TomDieck/ChapterIII/Section1ProjectiveSpaces.lean) |
| p. 183, a necessary condition for `y`, and `SO(3)` acting on `S²` | `unnumbered_III_1_p183_projective_fixedPoint`, `unnumbered_III_1_p183_projective_rotation` | [`Section1ProjectiveSpaces.lean`](TomDieck/ChapterIII/Section1ProjectiveSpaces.lean) |
| (2.1) Proposition, `H*(BS¹; ℤ) = ℤ[c]`; every commutative coefficient ring; additively | `proposition_III_2_1`, `proposition_III_2_1_ring`, `proposition_III_2_1_groups` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| p. 184 Gysin sequence of `ES¹ → BS¹` and periodicity | `unnumbered_III_2_p184_gysin`, `unnumbered_III_2_p184_periodicity` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| p. 184 The Künneth map | `unnumbered_III_2_p184_kunneth`, `unnumbered_III_2_p184_kunneth_field`, `unnumbered_III_2_p184_kunneth_product` | [`Sections12Pairs.lean`](TomDieck/ChapterIII/Sections12Pairs.lean) |
| (2.2) Proposition, `H*(BT(n); ℤ) = ℤ[t₁, …, tₙ]`; every commutative coefficient ring | `proposition_III_2_2`, `proposition_III_2_2_ring` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| p. 185 The bundle `γᵐ` | `unnumbered_III_2_p185_power` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| (2.3) Lemma, `S(γᵐ) ≅ ES¹/G`; `ES¹/G` as a model of `BG` | `lemma_III_2_3`, `unnumbered_III_2_p185_model` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| p. 185 `e(γᵐ) = m c` and the Gysin sequence of `S(γᵐ)` | `unnumbered_III_2_p185_euler`, `unnumbered_III_2_p185_gysin` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| p. 186 `q^* : H*(BS¹) → H*(Bℤ/m)`; the split sequences for `m = 0` in `K` | `unnumbered_III_2_p186_chern`, `unnumbered_III_2_p186_split` | [`Section2Circle.lean`](TomDieck/ChapterIII/Section2Circle.lean) |
| (2.4) Lemma | `lemma_III_2_4` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.5) Theorem | `theorem_III_2_5`, `theorem_III_2_5_two` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.6) Display, `Q(4k)` in `S³` | `display_III_2_6` | [`Section2.lean`](TomDieck/ChapterIII/Section2.lean) |
| (2.7) Exercise 1, `Hᵏ(Bℤ/m; M) ≅ Hᵏ⁺²(Bℤ/m; M)` | `exercise_III_2_7_1` | [`Section2Exercises.lean`](TomDieck/ChapterIII/Section2Exercises.lean) |
| (2.7) Exercise 2, `H*(S(ℂⁿ)/G)`, `S^∞ = EG`, the restriction | `exercise_III_2_7_2_groups`, `exercise_III_2_7_2_limit`, `exercise_III_2_7_2_surjective` | [`Section2Exercises.lean`](TomDieck/ChapterIII/Section2Exercises.lean) |
| (2.7) Exercise 2, degree zero | `exercise_III_2_7_2_zero` | [`Sections12ExercisesMore.lean`](TomDieck/ChapterIII/Sections12ExercisesMore.lean) |
| (2.7) Exercise 3, `H*(BS³; ℤ) ≅ ℤ[d]` | `exercise_III_2_7_3`, `exercise_III_2_7_3_bundle` | [`Section2Exercises.lean`](TomDieck/ChapterIII/Section2Exercises.lean) |
| (2.7) Exercise 4, `H*((Bℤ/p)ⁿ; ℤ/p)` | `exercise_III_2_7_4`, `exercise_III_2_7_4_two` | [`Section2Exercises.lean`](TomDieck/ChapterIII/Section2Exercises.lean) |
| (2.7) Exercise 5, the periodic complex and `Hⁱ(BG; L)`, algebraic part | `exercise_III_2_7_5_resolution`, `exercise_III_2_7_5` | [`Section2Exercises.lean`](TomDieck/ChapterIII/Section2Exercises.lean) |
| (2.7) Exercise 5, cell structure | `exercise_III_2_7_5_cells` | [`Section2ExercisesPeriodic.lean`](TomDieck/ChapterIII/Section2ExercisesPeriodic.lean) |
| (3.1) Proposition | `proposition_III_3_1_exact`, `proposition_III_3_1_ker`, `proposition_III_3_1_iii` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.2) Definition, finite `S`-type, and the family `𝔉(S)` (p. 190) | `definition_III_3_2` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.3) Theorem | `theorem_III_3_3` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.2)–(3.3) Numerable covers of bounded order | `definition_III_3_2_numerable`, `theorem_III_3_3_numerable` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.4) Lemma | `lemma_III_3_4` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.5) Definition, tautness | `definition_III_3_5` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.6) Theorem, the localization theorem | `theorem_III_3_6` | [`Section3.lean`](TomDieck/ChapterIII/Section3.lean) |
| (3.7) Excision before localization | `display_III_3_7` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.8) Tautness and localization of bounded-dimensional relative complexes | `taut_III_3_8`, `theorem_III_3_8`, `theorem_III_3_8_finite` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| p. 194, multiplication with the Euler class, cohomology | `definition_III_3_eulerMap` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 194, multiplication with the Euler class, homology | `definition_III_3_eulerMap_homology` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 194, naturality | `eulerMap_III_3_naturality`, `eulerMap_III_3_naturality_homology` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 194, `e(V) e(W) = e(V ⊕ W)` and invariance under isomorphisms | `eulerMap_III_3_prod`, `eulerMap_III_3_prod_homology` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 194, `X(S)` and `X^S` | `definition_III_3_9_localizedSet` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 194, `X^S = X^G` | `localizedSet_III_3_9_fixedPoints` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| (3.9), stable theories | `display_III_3_9`, `display_III_3_9_degree`, `display_III_3_9_fixedPoints`, `display_III_3_9_homology`, `display_III_3_9_relative` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| (3.9), additive homology theories, arbitrary dimension | `display_III_3_9_additive` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| (3.10), stable theories | `proposition_III_3_10_stable`, `proposition_III_3_10_stable_homology` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| kernel of the map to the localization | `toLocalized_III_3_9_eq_zero_iff` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 195, `(S⁻¹h(X))_a` as the direct limit of `h_{a-V_i}(X)` | `limit_III_3_11_euler`, `limit_III_3_11_transition` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 195, `(S⁻¹h(X))_a` as the direct limit of `h_a((DV_i, SV_i) × X)` | `limit_III_3_11_spheres`, `limit_III_3_11_inclusion` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| p. 195, direct limit for cohomology | `limit_III_3_11_cohomology` | [`Section3Stable.lean`](TomDieck/ChapterIII/Section3Stable.lean) |
| (3.11) Proposition, finite `G`: `(S⁻¹h_*(X))_a ≅ h_a𝔉_∞, 𝔉_S` | `proposition_III_3_11`, `proposition_III_3_11_exact`, `proposition_III_3_11_euler` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| (3.11) for stable equivariant homotopy, finite `G` | `proposition_III_3_11_degree`, `proposition_III_3_11_stableHomotopy` | [`Section9StableTheories.lean`](TomDieck/ChapterII/Section9StableTheories.lean) |
| p. 194, the family `𝔉_S` | `definition_III_3_11_family` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| p. 195, cofinal sequences exist; subrepresentations are direct summands | `cofinal_III_3_11_exists`, `cofinal_III_3_11_directSummand` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| p. 195, `V_∞ = ⋃ V_i`; `SV_∞` is a model for `E𝔉_S` | `union_III_3_11`, `sphere_III_3_11`, `pair_III_3_11` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| p. 195, the second direct limit is `h_a((DV_∞, SV_∞) × X)` | `limit_III_3_11_union` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| (3.12) Remark, finite `G`: exact triangle for homology; excision | `remark_III_3_12`, `remark_III_3_12_excision` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| (3.12) Remark, finite `G`: exact triangle for cohomology | `remark_III_3_12_cohomology` | [`Section3Cohomology.lean`](TomDieck/ChapterIII/Section3Cohomology.lean) |
| p. 194, multiplication with the Euler class, compact Lie `G` | `definition_III_3_eulerMap_lie`, `eulerMap_III_3_naturality_lie`, `eulerMap_III_3_prod_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 194, `X^S` and `X^S = X^G`, compact Lie `G` | `definition_III_3_9_localizedSet_lie`, `localizedSet_III_3_9_fixedPoints_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.9), stable theories, compact Lie `G` | `display_III_3_9_lie`, `display_III_3_9_homology_lie`, `display_III_3_9_degree_lie`, `display_III_3_9_relative_lie`, `display_III_3_9_fixedPoints_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.9), additive homology theories, arbitrary dimension and orbit types, compact Lie `G` | `display_III_3_9_additive_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.10), stable theories, compact Lie `G` | `proposition_III_3_10_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| kernel of the map to the localization, compact Lie `G` | `toLocalized_III_3_9_eq_zero_iff_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 194, the action of stable cohomotopy on `h^*(X)` and `S⁻¹h^*(X)`, compact Lie `G` | `display_III_3_cohomotopy_action_lie`, `display_III_3_euler_action_lie`, `display_III_3_cohomotopy_action_localized_lie`, `display_III_3_localized_module_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 195, cofinal sequences of representations, compact Lie `G` | `cofinal_III_3_11_exists_lie`, `cofinal_III_3_11_inclusions_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 195, `(S⁻¹h(X))_a` as a direct limit, compact Lie `G` | `limit_III_3_11_euler_lie`, `limit_III_3_11_spheres_lie`, `limit_III_3_11_cohomology_lie`, `limit_III_3_11_union_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.11) Proposition, compact Lie `G` | `proposition_III_3_11_lie`, `proposition_III_3_11_exists_lie`, `proposition_III_3_11_exact_lie`, `proposition_III_3_11_euler_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.11) for stable equivariant homotopy, compact Lie `G` | `proposition_III_3_11_stableHomotopy_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 194, `𝔉_∞` as the set of the closed subgroups | `definition_III_3_11_allSubgroups_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 195, `(DV_∞, SV_∞)` as a pair of classifying spaces, compact Lie `G` | `pair_III_3_11_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.12) Remark, compact Lie `G`: exact triangle for homology; excision | `remark_III_3_12_lie`, `remark_III_3_12_excision_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.12) Remark, compact Lie `G`: exact triangle for cohomology | `remark_III_3_12_cohomology_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| p. 195, the Gysin sequence and its direct limit, compact Lie `G` | `display_III_3_gysin_lie`, `limit_III_3_12_gysin_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.10) for `K_G`, Euler classes of the theory | `euler_class_IV_10_stable`, `proposition_III_3_10_equivariantK` | [`Section10Stable.lean`](TomDieck/ChapterIV/Section10Stable.lean) |
| (3.9), localization theorem for `K_G`, compact `G`-complexes | `display_III_3_9_equivariantK`, `display_III_3_9_equivariantK_elements` | [`Section10Stable.lean`](TomDieck/ChapterIV/Section10Stable.lean) |
| (3.12), Gysin sequence of `S(V)` for `K_G` | `gysin_III_3_12_equivariantK`, `kernel_III_3_12_equivariantK` | [`Section10Stable.lean`](TomDieck/ChapterIV/Section10Stable.lean) |
| p. 195, the Gysin sequence and its direct limit | `display_III_3_gysin`, `limit_III_3_12_gysin` | [`Section3Cohomology.lean`](TomDieck/ChapterIII/Section3Cohomology.lean) |
| p. 194, the action of stable cohomotopy on `h^*(X)`; the Euler class as a special case | `display_III_3_cohomotopy_action`, `display_III_3_euler_action` | [`Section3Cohomology.lean`](TomDieck/ChapterIII/Section3Cohomology.lean) |
| p. 194, the action on `S⁻¹h^*(X)`; the module structure over `ω₀ᴳ` | `display_III_3_cohomotopy_action_localized`, `display_III_3_localized_module`, `display_III_3_euler_linear` | [`Section3Cohomology.lean`](TomDieck/ChapterIII/Section3Cohomology.lean) |
| p. 194, the graded ring of stable cohomotopy (coefficient ring) | `display_III_3_cohomotopy_ring` | [`Section3Modules.lean`](TomDieck/ChapterIII/Section3Modules.lean) |
| p. 194, `h^*(X)` as a module over this ring, all degrees | `display_III_3_cohomotopy_module`, `display_III_3_cohomotopy_module_special` | [`Section3Modules.lean`](TomDieck/ChapterIII/Section3Modules.lean) |
| p. 194, the module structure for homology theories | `display_III_3_cohomotopy_module_homology` | [`Section3Modules.lean`](TomDieck/ChapterIII/Section3Modules.lean) |
| pp. 193–194, integral degrees; the suspension isomorphism of the line | `display_III_3_cohomotopy_module_integral`, `display_III_3_cohomotopy_module_line` | [`Section3Modules.lean`](TomDieck/ChapterIII/Section3Modules.lean) |
| p. 193, the graded ring of the stable cohomotopy of a `G`-space, induced homomorphisms | `display_III_3_space_cohomotopy_ring`, `display_III_3_space_cohomotopy_restriction` | [`Section3Products.lean`](TomDieck/ChapterIII/Section3Products.lean) |
| p. 193, `h^*(X)` as a module over the stable cohomotopy of `X` | `display_III_3_space_cohomotopy_module` | [`Section3Products.lean`](TomDieck/ChapterIII/Section3Products.lean) |
| p. 193, `h^*(X, A)` as a module over the stable cohomotopy of `X`; exact sequence of the pair | `display_III_3_space_cohomotopy_module_pair` | [`Section3Products.lean`](TomDieck/ChapterIII/Section3Products.lean) |
| p. 193, the relative products `h(X, B) × ω(X, A) → h(X, A ∪ B)` | `display_III_3_space_cohomotopy_relative_products` | [`Section3Products.lean`](TomDieck/ChapterIII/Section3Products.lean) |
| pp. 193–194, the cap products for homology theories | `display_III_3_space_cohomotopy_module_homology` | [`Section3Products.lean`](TomDieck/ChapterIII/Section3Products.lean) |
| pp. 193–194, the sign for the suspension isomorphism of the line | `display_III_3_cohomotopy_module_line_sign` | [`Section3Products.lean`](TomDieck/ChapterIII/Section3Products.lean) |
| p. 194, the graded ring of stable cohomotopy (coefficient ring), compact Lie `G` | `display_III_3_cohomotopy_ring_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| p. 194, `h^*(X)` as a module over this ring, all degrees, compact Lie `G` | `display_III_3_cohomotopy_module_lie`, `display_III_3_cohomotopy_module_special_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| p. 194, the module structure for homology theories, compact Lie `G` | `display_III_3_cohomotopy_module_homology_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| pp. 193–194, integral degrees; the suspension isomorphism of the line, compact Lie `G` | `display_III_3_cohomotopy_module_integral_lie`, `display_III_3_cohomotopy_module_line_lie`, `display_III_3_cohomotopy_module_line_sign_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| p. 193, the graded ring of the stable cohomotopy of a `G`-space, induced homomorphisms, compact Lie `G` | `display_III_3_space_cohomotopy_ring_lie`, `display_III_3_space_cohomotopy_restriction_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| p. 193, `h^*(X)` as a module over the stable cohomotopy of `X`, compact Lie `G` | `display_III_3_space_cohomotopy_module_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| p. 193, `h^*(X, A)` as a module over the stable cohomotopy of `X`; exact sequence of the pair, compact Lie `G` | `display_III_3_space_cohomotopy_module_pair_lie`, `display_III_3_space_cohomotopy_exact_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| p. 193, the relative products `h(X, B) × ω(X, A) → h(X, A ∪ B)`, compact Lie `G` | `display_III_3_space_cohomotopy_relative_products_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| pp. 193–194, the cap products for homology theories, for spaces and pairs, compact Lie `G` | `display_III_3_space_cohomotopy_module_homology_lie`, `display_III_3_space_cohomotopy_module_homology_pair_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| pp. 193–194, the rings of a finite group | `display_III_3_cohomotopy_ring_finite_lie` | [`Section3ProductsLie.lean`](TomDieck/ChapterIII/Section3ProductsLie.lean) |
| (3.10) Euler class obstruction for complex representations | `proposition_III_3_10` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.13)–(3.14) Elementary abelian groups, localization and fixed points | `theorem_III_3_13`, `proposition_III_3_14` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.13) Theorem for a torus: `S⁻¹H_T(X) ≅ S⁻¹H_T(X^T)`; on elements; with `H_T(X^T) ≅ H*(BT) ⊗ H*(X^T)` | `theorem_III_3_13_torus`, `theorem_III_3_13_torus_elements`, `theorem_III_3_13_torus_tensor`, `theorem_III_3_13_torus_denominators` | [`Section3Torus.lean`](TomDieck/ChapterIII/Section3Torus.lean) |
| (3.14) Proposition for a torus | `proposition_III_3_14_torus` | [`Section3Torus.lean`](TomDieck/ChapterIII/Section3Torus.lean) |
| (3.15) Exercises 1–2, finitistic spaces | `exercise_III_3_15_1`, `exercise_III_3_15_2` | [`Section3Localization.lean`](TomDieck/ChapterIII/Section3Localization.lean) |
| (3.15) Exercise 1, `G`-finitistic spaces | `exercise_III_3_15_1_orbits`, `exercise_III_3_15_1_compact`, `exercise_III_3_15_1_finite` | [`Section3Exercises.lean`](TomDieck/ChapterIII/Section3Exercises.lean) |
| (3.15) Exercise 2, `G`-finitistic spaces, finite `G` | `exercise_III_3_15_2_finitistic` | [`Section3Exercises.lean`](TomDieck/ChapterIII/Section3Exercises.lean) |
| (3.15) Exercise 3 | `exercise_III_3_15_3_i`, `exercise_III_3_15_3_ii`, `exercise_III_3_15_3_iii`, `exercise_III_3_15_3_iv` | [`Section3Tautness.lean`](TomDieck/ChapterIII/Section3Tautness.lean) |
| (3.15) Exercise 4, the family defined by `h*_G`, discrete `G` | `exercise_III_3_15_4`, `exercise_III_3_15_4_field`, `exercise_III_3_15_4_theorem_3_6`, `exercise_III_3_15_4_theorem_3_8` | [`Section3Exercises.lean`](TomDieck/ChapterIII/Section3Exercises.lean) |
| (3.15) Exercise 4, further modules | `exercise_III_3_15_4_generator`, `exercise_III_3_15_4_free` | [`Section3ExercisesCoefficients.lean`](TomDieck/ChapterIII/Section3ExercisesCoefficients.lean) |
| (3.15) Exercise 4, (3.6) and (3.8) for all modules, discrete `G` | `exercise_III_3_15_4_localization`, `exercise_III_3_15_4_complexes`, `exercise_III_3_15_4_quotient`, `exercise_III_3_15_4_example` | [`Sections13Exercises.lean`](TomDieck/ChapterIII/Sections13Exercises.lean) |
| (3.15) Exercise 2, `G`-finitistic spaces, compact Lie `G` | `exercise_III_3_15_2_lie`, `exercise_III_3_15_2_modules_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.15) Exercise 4, all topological groups | `exercise_III_3_15_4_family_lie`, `exercise_III_3_15_4_field_lie`, `exercise_III_3_15_4_lie`, `exercise_III_3_15_4_complexes_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.15) Exercise 4, comparison with the statements for discrete `G` | `exercise_III_3_15_4_discrete_lie` | [`Section3Lie.lean`](TomDieck/ChapterIII/Section3Lie.lean) |
| (3.15) Exercise 5 | `exercise_III_3_15_5`, `exercise_III_3_15_5_pair` | [`Section3Families.lean`](TomDieck/ChapterIII/Section3Families.lean) |
| (4.1) Display | `display_III_4_1` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| p. 197, (4.1): the two descriptions of the family `𝔉`, for the subgroups of `ℤ/m`, the finite subgroups of `S¹`, and `S¹` | `display_III_4_1_family_cyclic`, `display_III_4_1_family_circle`, `display_III_4_family_top` | [`Section4CirclePairRestriction.lean`](TomDieck/ChapterIII/Section4CirclePairRestriction.lean) |
| p. 197, the set `F` for `G = S¹` | `display_III_4_singular_set` | [`Section4CirclePairRestriction.lean`](TomDieck/ChapterIII/Section4CirclePairRestriction.lean) |
| (4.2) Theorem | `theorem_III_4_2` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.3) Cup product by the degree-two class | `display_III_4_3` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.4) Display, the Gysin sequence | `display_III_4_4` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.5) Display | `display_III_4_5` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.5) for the circle and pairs, all coefficients | `display_III_4_5_circle_pair`, `display_III_4_5_circle_pair_line` | [`Section4CircleMore.lean`](TomDieck/ChapterIII/Section4CircleMore.lean) |
| (4.5) for finite groups, pairs, all coefficients; for `G = ℤ/m` and `V = ℂ` | `display_III_4_5_finite_pair`, `display_III_4_5_cyclic_pair`, `display_III_4_5_cyclic` | [`Section4FreePairs.lean`](TomDieck/ChapterIII/Section4FreePairs.lean) |
| (4.6) Lemma, rotation quotients | `lemma_III_4_6_cyclic`, `lemma_III_4_6_circle` | [`Section4Torus.lean`](TomDieck/ChapterIII/Section4Torus.lean) |
| (4.7) Lemma, periodicity | `lemma_III_4_7` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.8) Proposition, localization | `proposition_III_4_8` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.9) Proposition, restriction to fixed points | `proposition_III_4_9` | [`Section4.lean`](TomDieck/ChapterIII/Section4.lean) |
| (4.6) for pairs, `G = ℤ/m` and `G = S¹` | `lemma_III_4_6_pair_cyclic`, `lemma_III_4_6_pair_circle` | [`Section4Multiplication.lean`](TomDieck/ChapterIII/Section4Multiplication.lean) |
| (4.3), (4.4), (4.7), (4.8) for pairs, `G = S¹`, all coefficients | `display_III_4_3_circle_pair`, `display_III_4_4_circle_pair`, `lemma_III_4_7_circle_pair`, `proposition_III_4_8_circle_pair` | [`Section4CirclePeriodicity.lean`](TomDieck/ChapterIII/Section4CirclePeriodicity.lean) |
| (4.3), (4.7), (4.8) for pairs, `G = ℤ/m`, all coefficients | `display_III_4_3_cyclic_pair`, `lemma_III_4_7_cyclic_pair`, `proposition_III_4_8_cyclic_pair` | [`Section4PeriodicityPairs.lean`](TomDieck/ChapterIII/Section4PeriodicityPairs.lean) |
| (4.9) for pairs, `G = ℤ/m`, coefficients in modules over a ring with `p = 0` | `proposition_III_4_9_cyclic_pair_prime` | [`Section4PeriodicityPairs.lean`](TomDieck/ChapterIII/Section4PeriodicityPairs.lean) |
| (4.9) for pairs, `G = ℤ/m`, general coefficients | `proposition_III_4_9_cyclic_pair_injective`, `proposition_III_4_9_cyclic_pair_torsionFree`, `proposition_III_4_9_cyclic_pair_vanishing`, `display_III_4_9_ring` | [`Section4PeriodicityPairs.lean`](TomDieck/ChapterIII/Section4PeriodicityPairs.lean) |
| (4.9) for pairs, `G = S¹`, coefficients in modules over a ring with `p = 0` or with all `k ≠ 0` invertible | `proposition_III_4_9_circle_pair_prime`, `proposition_III_4_9_circle_pair_rational` | [`Section4CirclePairRestriction.lean`](TomDieck/ChapterIII/Section4CirclePairRestriction.lean) |
| (4.9) for pairs, `G = S¹`, general coefficients | `proposition_III_4_9_circle_pair_injective`, `proposition_III_4_9_circle_pair_torsionFree`, `proposition_III_4_9_circle_pair_vanishing` | [`Section4CirclePairRestriction.lean`](TomDieck/ChapterIII/Section4CirclePairRestriction.lean) |
| (4.9) for pairs, `G = ℤ/m`, general coefficients: when the restriction is surjective | `proposition_III_4_9_cyclic_pair_iff`, `proposition_III_4_9_cyclic_pair_torsion` | [`Section4Surjectivity.lean`](TomDieck/ChapterIII/Section4Surjectivity.lean) |
| (4.9) for pairs, `G = S¹`, general coefficients: when the restriction is surjective | `proposition_III_4_9_circle_pair_iff` | [`Section4Surjectivity.lean`](TomDieck/ChapterIII/Section4Surjectivity.lean) |
| (4.9), (4.10) with integral coefficients: an example for `G = ℤ/3` | `proposition_III_4_9_integral_example` | [`Section4Surjectivity.lean`](TomDieck/ChapterIII/Section4Surjectivity.lean) |
| (4.10) Proposition | `proposition_III_4_10`, `proposition_III_4_10_circle` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.10) Vanishing via Borel cohomology | `proposition_III_4_10_borel` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.11) The prime cyclic case | `convention_III_4_11` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.12) Generators in every degree | `display_III_4_12`, `display_III_4_12_two` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.13) Evaluation on total cohomology | `display_III_4_13` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.14) Extension to the localization | `display_III_4_14` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.15) Specialization to fixed points | `display_III_4_15` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.11) Convention, `p = 0` | `convention_III_4_11_circle` | [`Section4CircleSpecialization.lean`](TomDieck/ChapterIII/Section4CircleSpecialization.lean) |
| (4.12) `H*(BS¹; K) ≅ K[t]` | `display_III_4_12_circle` | [`Section4CircleSpecialization.lean`](TomDieck/ChapterIII/Section4CircleSpecialization.lean) |
| (4.13) The homomorphism `η`, `p = 0` | `display_III_4_13_circle` | [`Section4CircleSpecialization.lean`](TomDieck/ChapterIII/Section4CircleSpecialization.lean) |
| (4.14) Extension of `η` to the localization, `p = 0` | `display_III_4_14_circle` | [`Section4CircleSpecialization.lean`](TomDieck/ChapterIII/Section4CircleSpecialization.lean) |
| (4.15) Specialization for the circle, as `K`-algebras; localization, kernel and parity; naturality | `display_III_4_15_circle`, `display_III_4_15_circle_localization`, `display_III_4_15_circle_kernel`, `display_III_4_15_circle_natural` | [`Section4CircleSpecialization.lean`](TomDieck/ChapterIII/Section4CircleSpecialization.lean) |
| (4.15) for `S¹`-complexes of bounded dimension with finitely many isotropy groups | `display_III_4_15_circle_complex`, `display_III_4_15_circle_complex_hypotheses`, `display_III_4_15_circle_complex_localization`, `display_III_4_15_circle_complex_kernel` | [`Section4CircleComplexes.lean`](TomDieck/ChapterIII/Section4CircleComplexes.lean) |
| (4.15) for pairs of circle spaces: the isomorphism; the presentation; products and grading; naturality; exact sequences | `display_III_4_15_circle_pair`, `display_III_4_15_circle_pair_kernel`, `display_III_4_15_circle_pair_products`, `display_III_4_15_circle_pair_natural`, `display_III_4_15_circle_pair_sequences` | [`Section4CirclePairs.lean`](TomDieck/ChapterIII/Section4CirclePairs.lean) |
| (4.15) for pairs: the localization theorem and its hypotheses | `display_III_4_15_circle_pair_localization`, `display_III_4_15_circle_pair_hypotheses` | [`Section4CirclePairs.lean`](TomDieck/ChapterIII/Section4CirclePairs.lean) |
| (4.15) for pairs of `S¹`-complexes of bounded dimension with finitely many isotropy groups | `display_III_4_15_circle_pair_complex`, `display_III_4_15_circle_pair_complex_hypotheses` | [`Section4CirclePairs.lean`](TomDieck/ChapterIII/Section4CirclePairs.lean) |
| (4.15) for pairs, `p ≠ 0`: the isomorphism and the kernel | `display_III_4_15_cyclic_pair`, `display_III_4_15_cyclic_pair_kernel` | [`Section4CyclicPairs.lean`](TomDieck/ChapterIII/Section4CyclicPairs.lean) |
| (4.15) for pairs, `p ≠ 0`: localization | `display_III_4_15_cyclic_pair_localization`, `display_III_4_15_cyclic_pair_hypotheses` | [`Section4CyclicPairs.lean`](TomDieck/ChapterIII/Section4CyclicPairs.lean) |
| (4.15) for pairs, `p ≠ 0`: products, grading for odd `p`, naturality, exact sequences | `display_III_4_15_cyclic_pair_products`, `display_III_4_15_cyclic_pair_parity`, `display_III_4_15_cyclic_pair_natural`, `display_III_4_15_cyclic_pair_sequences` | [`Section4CyclicPairs.lean`](TomDieck/ChapterIII/Section4CyclicPairs.lean) |
| (4.15) Evaluation on generators and naturality | `display_III_4_15_apply`, `display_III_4_15_natural` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.15) Graded specialization | `display_III_4_15_projections`, `display_III_4_15_graded` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.15) Specialization for `ℤ/p`, as `K`-algebras: the homomorphism, the isomorphism, the kernel | `display_III_4_15_homomorphism`, `display_III_4_15_algebra`, `display_III_4_15_kernel` | [`Section4Algebras.lean`](TomDieck/ChapterIII/Section4Algebras.lean) |
| (4.15) Grading modulo two for odd `p` | `display_III_4_15_parity` | [`Section4Algebras.lean`](TomDieck/ChapterIII/Section4Algebras.lean) |
| (4.16) Proposition, part (i) | `proposition_III_4_16_i` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.16) Betti numbers, stable dimension and restriction to the fibre | `proposition_III_4_16_i_borel`, `proposition_III_4_16_stable`, `proposition_III_4_16_tnhz` | [`Section4Specialization.lean`](TomDieck/ChapterIII/Section4Specialization.lean) |
| (4.16) Invariant bound, edge map and collapse criterion | `proposition_III_4_16_invariants`, `unnumbered_III_4_16_edge`, `proposition_III_4_16_collapse` | [`Section4Invariants.lean`](TomDieck/ChapterIII/Section4Invariants.lean) |
| (4.16) Proposition for pairs, with the Leray–Serre spectral sequence | `proposition_III_4_16_pair`, `proposition_III_4_16_pair_taut`, `proposition_III_4_16_pair_complex` | [`Section4More.lean`](TomDieck/ChapterIII/Section4More.lean) |
| (4.16) Proposition for the circle and pairs, with the Leray–Serre spectral sequence | `proposition_III_4_16_circle_pair`, `proposition_III_4_16_circle_pair_taut`, `proposition_III_4_16_circle_pair_complex` | [`Section4CircleMore.lean`](TomDieck/ChapterIII/Section4CircleMore.lean) |
| (4.16)(iv), `p = 0`, for the single groups | `proposition_III_4_16_circle_pair_iv` | [`Section4CircleMore.lean`](TomDieck/ChapterIII/Section4CircleMore.lean) |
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
| (4.23) Theorem for finite dimensional complexes, singular cohomology | `theorem_III_4_23_complex` | [`Section4More.lean`](TomDieck/ChapterIII/Section4More.lean) |
| (4.23) Theorem for the circle and finite dimensional complexes, singular cohomology | `theorem_III_4_23_circle_complex` | [`Section4CircleMore.lean`](TomDieck/ChapterIII/Section4CircleMore.lean) |
| (4.24) Restriction for equal sphere dimensions | `proposition_III_4_24` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.25) Thom and Euler classes in reduced and relative cohomology | `display_III_4_25`, `display_III_4_25_relative` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.25)–(4.26) Relative lift and nonvanishing for the empty fixed sphere | `display_III_4_25_free`, `lemma_III_4_26_free` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.26) Nonvanishing for a nonempty fixed sphere | `lemma_III_4_26` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.27) Degrees and pullback of the relative Thom class | `display_III_4_27`, `display_III_4_27_relative` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| p. 203 The Thom class `t(X)` for the circle | `thom_class_III_4_circle` | [`Section4CircleEuler.lean`](TomDieck/ChapterIII/Section4CircleEuler.lean) |
| (4.27) for the circle | `display_III_4_27_circle` | [`Section4CircleEuler.lean`](TomDieck/ChapterIII/Section4CircleEuler.lean) |
| p. 203 The hypotheses of (4.24)–(4.29) for `S¹`-complexes | `sphere_hypotheses_III_4_circle`, `sphere_hypotheses_III_4_circle_free` | [`Section4CircleSpheres.lean`](TomDieck/ChapterIII/Section4CircleSpheres.lean) |
| (4.24) Proposition for the circle | `proposition_III_4_24_circle` | [`Section4CircleSpheres.lean`](TomDieck/ChapterIII/Section4CircleSpheres.lean) |
| (4.25) for the circle; `r = -1` | `display_III_4_25_circle`, `display_III_4_25_circle_free` | [`Section4CircleSpheres.lean`](TomDieck/ChapterIII/Section4CircleSpheres.lean) |
| (4.26) Lemma for the circle; `r = -1` | `lemma_III_4_26_circle`, `lemma_III_4_26_circle_free` | [`Section4CircleSpheres.lean`](TomDieck/ChapterIII/Section4CircleSpheres.lean) |
| (4.28) for the circle; `r = -1` | `display_III_4_28_circle`, `display_III_4_28_circle_free` | [`Section4CircleSpheres.lean`](TomDieck/ChapterIII/Section4CircleSpheres.lean) |
| (4.29) for the circle; `r = -1` | `display_III_4_29_circle`, `display_III_4_29_circle_free` | [`Section4CircleSpheres.lean`](TomDieck/ChapterIII/Section4CircleSpheres.lean) |
| (4.28) Degree formula for nonempty and empty fixed spheres | `display_III_4_28`, `display_III_4_28_free` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.29) Nonvanishing and equality for equal Euler classes | `display_III_4_29`, `display_III_4_29_congruence` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.29) Empty fixed sphere, finite `S`-type or compact Hausdorff target | `display_III_4_29_free`, `display_III_4_29_compact` | [`Section4Euler.lean`](TomDieck/ChapterIII/Section4Euler.lean) |
| (4.24)–(4.29) for finite dimensional complexes | `proposition_III_4_24_complex`, `display_III_4_25_complex`, `display_III_4_28_complex`, `display_III_4_29_complex` | [`Section4More.lean`](TomDieck/ChapterIII/Section4More.lean) |
| (4.26), (4.29) for `r = -1`, finite dimensional complexes | `lemma_III_4_26_complex_free`, `display_III_4_29_complex_free` | [`Section4More.lean`](TomDieck/ChapterIII/Section4More.lean) |
| (4.24)–(4.29) for the circle and finite dimensional complexes | `proposition_III_4_24_circle_complex`, `display_III_4_25_circle_complex`, `display_III_4_28_circle_complex`, `display_III_4_29_circle_complex` | [`Section4CircleMore.lean`](TomDieck/ChapterIII/Section4CircleMore.lean) |
| (4.26), (4.28), (4.29) for the circle and `r = -1`, finite dimensional complexes | `lemma_III_4_26_circle_complex_free`, `display_III_4_28_circle_complex_free`, `display_III_4_29_circle_complex_free` | [`Section4CircleMore.lean`](TomDieck/ChapterIII/Section4CircleMore.lean) |
| (4.30) Remark | `remark_III_4_30`, `remark_III_4_30_torus` | [`Section4Smith.lean`](TomDieck/ChapterIII/Section4Smith.lean) |
| (4.31) Parity for a cyclic group of order four | `proposition_III_4_31` | [`Section4PGroup.lean`](TomDieck/ChapterIII/Section4PGroup.lean) |
| (4.32) Quaternion actions and the central fixed sphere | `singular_set_III_4_32`, `proposition_III_4_32`, `proposition_III_4_32_empty` | [`Section4Quaternion.lean`](TomDieck/ChapterIII/Section4Quaternion.lean) |
| (4.33) Localization at the central fixed subpair | `display_III_4_33`, `display_III_4_33_pair` | [`Section4Quaternion.lean`](TomDieck/ChapterIII/Section4Quaternion.lean) |
| (4.34) Specialization modulo four, single spaces with fiber extensions | `display_III_4_34`, `display_III_4_34_graded`, `display_III_4_34_trivial` | [`Section4Quaternion.lean`](TomDieck/ChapterIII/Section4Quaternion.lean) |
| (4.34), the information about `H*(BG; 𝔽₂)` and the map `η` (p. 204) | `coefficients_III_4_34`, `evaluation_III_4_34` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| (4.34) without hypotheses on the ring `H*(BG; 𝔽₂)` | `display_III_4_34_extension`, `display_III_4_34_fixed` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| (4.34), the example `X = G/C` | `example_III_4_34` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| p. 204, `η : H*(BG; 𝔽₂) → 𝔽₂` exists and is unique | `display_III_4_34_pair_character` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34) for pairs `(X, A)`, trivial action of `G` on `X^C` | `display_III_4_34_pair` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34) for pairs, if `H*_G(X^C, A^C) → H*(X^C, A^C)` is surjective | `display_III_4_34_pair_lifts` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34) for pairs: products, naturality, connecting homomorphisms | `display_III_4_34_pair_products`, `display_III_4_34_pair_relative_products`, `display_III_4_34_pair_natural`, `display_III_4_34_pair_boundary` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34), the restriction to `(X^C, A^C)`, every action | `display_III_4_34_pair_restriction` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34), nontrivial action on `H*(X^C, A^C)`: invariant classes | `display_III_4_34_pair_invariants` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34), the left side if `H*(X^C, A^C)` is projective over `𝔽₂[G/C]` | `display_III_4_34_pair_projective` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34), the left side for every action, in terms of `H^m_G(X^C, A^C)` for large `m` | `display_III_4_34_pair_periodicity`, `display_III_4_34_pair_high_degrees` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.34), an example on `S¹ × S¹` with trivial action on the cohomology | `example_III_4_34_torus` | [`Section4QuaternionPairs.lean`](TomDieck/ChapterIII/Section4QuaternionPairs.lean) |
| (4.35) Fixed sphere dimensions and defining forms | `definition_III_4_35_dimension`, `fixed_dimensions_III_4_35`, `linear_III_4_35` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.35) Integer dimension of a rational Čech fixed sphere | `definition_III_4_35_torus` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.36) Character products and polynomial denominators | `denominators_III_4_36` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.36) Subgroup localization on spaces, pairs and bounded-dimensional complexes | `family_III_4_36`, `display_III_4_36_absolute`, `display_III_4_36`, `display_III_4_36_cells` | [`Section4Subgroup.lean`](TomDieck/ChapterIII/Section4Subgroup.lean) |
| (4.37) Polynomial and nilpotent parts in the exterior algebra | `display_III_4_37` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.38) Factorization from global vanishing | `lemma_III_4_38` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.39) Localized Euler quotient | `lemma_III_4_39` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Borel's formula from localized Euler quotients | `theorem_III_4_40_algebra` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) The sum formula (ii) from the degrees of the Euler classes | `theorem_III_4_40_sum` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Rational Čech spheres without torus fixed points | `theorem_III_4_40_torus`, `theorem_III_4_40_subtori` | [`Section4Formula.lean`](TomDieck/ChapterIII/Section4Formula.lean) |
| (4.40) Borel's formula for a torus with nonempty stationary sphere | `theorem_III_4_40_torus_fixed` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) Principal ideals and multiplicities in the weight polynomial | `theorem_III_4_40_torus_factors`, `theorem_III_4_40_torus_irreducible` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) All connected subgroups and compact rational Čech spheres | `theorem_III_4_40_torus_connected`, `theorem_III_4_40_torus_compact` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) Real representation realizing the shifted dimensions on connected subgroups | `theorem_III_4_40_torus_linear`, `theorem_III_4_40_torus_compact_linear` | [`Section4TorusDimension.lean`](TomDieck/ChapterIII/Section4TorusDimension.lean) |
| (4.40) Linear spheres in every rank | `theorem_III_4_40_linear` | [`Section4Subgroup.lean`](TomDieck/ChapterIII/Section4Subgroup.lean) |
| (4.35), the fixed point sets are spheres | `fixed_spheres_III_4_35`, `fixed_spheres_III_4_35_torus` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| p. 205, the generator `t(X)`, the kernel of `H*(BG) → H*_G(X)`, the ideal of `e` | `thom_III_4_36`, `kernel_III_4_36`, `ideal_III_4_36`, `thom_III_4_36_torus` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| (4.40) for elementary abelian `p`-groups | `theorem_III_4_40`, `theorem_III_4_40_dimensions`, `theorem_III_4_40_finitistic` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| (4.40) for tori with the Euler class; the Euler ideal without stationary points | `theorem_III_4_40_torus_euler`, `kernel_III_4_36_torus` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| (4.41) Semifree actions of `ℤ/p × ℤ/p` | `proposition_III_4_41` | [`Section4PGroup.lean`](TomDieck/ChapterIII/Section4PGroup.lean) |
| (4.41) for complexes; no free actions in rank at least two (p. 207) | `proposition_III_4_41_complex`, `not_free_III_4_40` | [`Section4BorelFormula.lean`](TomDieck/ChapterIII/Section4BorelFormula.lean) |
| (4.42) Semifree action with fixed inclusion of degree one | `remark_III_4_42`, `deformation_III_4_42`, `inclusion_III_4_42` | [`Section4Semifree.lean`](TomDieck/ChapterIII/Section4Semifree.lean) |
| (4.43) Classification of `p`-groups and application to free actions | `proposition_III_4_43`, `cyclic_or_quaternion_III_4_43_of_free` | [`Section4PGroup.lean`](TomDieck/ChapterIII/Section4PGroup.lean) |
| (4.43) Both directions of the classification | `proposition_III_4_43_iff` | [`Section5NormalPlane.lean`](TomDieck/ChapterIII/Section5NormalPlane.lean) |
| p. 208 Orientation character and the order-two exception for finite free complexes | `orientation_III_4_44`, `orientation_III_4_44_preserved`, `orientation_III_4_44_order` | [`Section4Periodicity.lean`](TomDieck/ChapterIII/Section4Periodicity.lean) |
| (4.44) Tate cup periodicity for oriented integral homology and cohomology spheres | `proposition_III_4_44_tate`, `proposition_III_4_44` | [`Section4Periodicity.lean`](TomDieck/ChapterIII/Section4Periodicity.lean) |
| (4.44) Positive group and classifying-space cohomology and the Euler generator | `periodicity_III_4_44`, `basePeriodicity_III_4_44`, `proposition_III_4_44_generator` | [`Section4Periodicity.lean`](TomDieck/ChapterIII/Section4Periodicity.lean) |
| (4.44) The hypothesis: integral cohomology spheres are homology spheres | `hypothesis_III_4_44` | [`Section4Orders.lean`](TomDieck/ChapterIII/Section4Orders.lean) |
| (4.44) for integral cohomology spheres without finiteness of the homology | `eulerClass_III_4_44`, `proposition_III_4_44_cohomology`, `proposition_III_4_44_cohomology_generator`, `proposition_III_4_44_cohomology_periodic` | [`Section4Orders.lean`](TomDieck/ChapterIII/Section4Orders.lean) |
| p. 207, periodicity generators and periodic cohomology | `IsPeriodicityGenerator_III_4`, `HasPeriodicCohomology_III_4`, `BaseCoh_III_4`, `baseCup_III_4` | [`Section4PeriodicityGenerators.lean`](TomDieck/ChapterIII/Section4PeriodicityGenerators.lean) |
| (4.44) `e(X)` is a periodicity generator | `proposition_III_4_44_periodicity_generator`, `proposition_III_4_44_periodicity_generator_right`, `proposition_III_4_44_periodic_cohomology` | [`Section4PeriodicityGenerators.lean`](TomDieck/ChapterIII/Section4PeriodicityGenerators.lean) |
| p. 208 The Euler class `e(X)` of the bundle `EG ×_G X → BG` | `euler_class_III_4_44_fibration`, `euler_class_III_4_44_independent` | [`Section4Orders.lean`](TomDieck/ChapterIII/Section4Orders.lean) |
| (4.45), Exercise 1, the exact sequence | `exercise_III_4_45_1_exact` | [`Section4ExercisesExtensions.lean`](TomDieck/ChapterIII/Section4ExercisesExtensions.lean) |
| (4.45), Exercise 1, its class in `Hⁿ(BG; ℤ)` | `exercise_III_4_45_1` (product of short exact sequences, with sign), `exercise_III_4_45_1_cocycle` (without sign) | [`Section4ExercisesExtensions.lean`](TomDieck/ChapterIII/Section4ExercisesExtensions.lean) |
| (4.45), Exercise 3, `q ∣ p - 1`, the generators `u`, `v` | `exercise_III_4_45_3_dvd`, `exercise_III_4_45_3_generators` | [`Section4ExercisesExtensions.lean`](TomDieck/ChapterIII/Section4ExercisesExtensions.lean) |
| (4.45), Exercise 3, the ring `H*(BG; 𝔽_p)` | `exercise_III_4_45_3_ring`, `exercise_III_4_45_3_even`, `exercise_III_4_45_3_reduced` | [`Section4ExercisesExtensions.lean`](TomDieck/ChapterIII/Section4ExercisesExtensions.lean) |
| (4.45), Exercise 3, the homomorphism `u ↦ 1` | `exercise_III_4_45_3_eta` | [`Section4ExercisesExtensions.lean`](TomDieck/ChapterIII/Section4ExercisesExtensions.lean) |
| (4.45), Exercise 3, the analogue of (4.34) | `exercise_III_4_45_3_base`, `exercise_III_4_45_3`, `exercise_III_4_45_3_graded` | [`Section4ExercisesExtensions.lean`](TomDieck/ChapterIII/Section4ExercisesExtensions.lean) |
| (4.45), Exercise 3, the analogue of (4.34) for pairs | `exercise_III_4_45_3_pair`, `exercise_III_4_45_3_pair_products`, `exercise_III_4_45_3_pair_graded` | [`Section4SemidirectPairs.lean`](TomDieck/ChapterIII/Section4SemidirectPairs.lean) |
| (4.45), Exercise 4, free modules `F₁`, `F₂` and `φ : ℤ ⊕ F₂ ≅ ℤ ⊕ F₁` | `exercise_III_4_45_4_modules` | [`Section4ExercisesFixedDegree.lean`](TomDieck/ChapterIII/Section4ExercisesFixedDegree.lean) |
| (4.45), Exercise 4, realization of `φ` by a `G`-complex | `exercise_III_4_45_4_realization` | [`Section4ExercisesFixedDegree.lean`](TomDieck/ChapterIII/Section4ExercisesFixedDegree.lean) |
| (4.45), Exercise 4, `X ≃ S^n ≃ X^G` of degree `k` with free action on `X ∖ X^G` | `exercise_III_4_45_4` | [`Section4ExercisesFixedDegree.lean`](TomDieck/ChapterIII/Section4ExercisesFixedDegree.lean) |
| (4.45), Exercise 5: degrees of maps between generalized homotopy representations of a torus | `exercise_III_4_45_5` | [`Section4Exercises.lean`](TomDieck/ChapterIII/Section4Exercises.lean) |
| (4.45), Exercise 6, the class `t`, the homomorphism `η` | `exercise_III_4_45_6_class`, `exercise_III_4_45_6_eta` | [`Section4ExercisesInvolutions.lean`](TomDieck/ChapterIII/Section4ExercisesInvolutions.lean) |
| (4.45), Exercise 6, `S⁻¹H*(BG; ℤ) ≅ 𝔽₂[t, t⁻¹]` | `exercise_III_4_45_6_laurent`, `exercise_III_4_45_6_localization` | [`Section4ExercisesInvolutions.lean`](TomDieck/ChapterIII/Section4ExercisesInvolutions.lean) |
| (4.45), Exercise 6, `H*_G(X; ℤ) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)` for finite-dimensional `G`-complexes | `exercise_III_4_45_6` | [`Section4ExercisesInvolutions.lean`](TomDieck/ChapterIII/Section4ExercisesInvolutions.lean) |
| (4.45), Exercise 6, coefficients `ℤ_(2)` | `exercise_III_4_45_6_localized` | [`Section4ExercisesInvolutions.lean`](TomDieck/ChapterIII/Section4ExercisesInvolutions.lean) |
| (4.45), Exercise 6, taut fixed point sets | `exercise_III_4_45_6_taut`, `exercise_III_4_45_6_products_taut` | [`Section4ExercisesInvolutions.lean`](TomDieck/ChapterIII/Section4ExercisesInvolutions.lean) |
| (4.45), Exercise 6, pairs | `exercise_III_4_45_6_pair_taut`, `exercise_III_4_45_6_pair_products`, `exercise_III_4_45_6_pair`, `exercise_III_4_45_6_pair_localized` | [`Section4More.lean`](TomDieck/ChapterIII/Section4More.lean) |
| (4.45), Exercise 7, trivial action on `H*(X, A; ℤ_(2))` | `exercise_III_4_45_7_trivial` | [`Section4ExercisesParity.lean`](TomDieck/ChapterIII/Section4ExercisesParity.lean) |
| (4.45), Exercise 7, parity of `n − r` for disks | `exercise_III_4_45_7`, `exercise_III_4_45_7_iff` | [`Section4ExercisesParity.lean`](TomDieck/ChapterIII/Section4ExercisesParity.lean) |
| (4.45), Exercise 7, parity of `n − r` for spheres | `exercise_III_4_45_7_sphere` | [`Section4ExercisesParity.lean`](TomDieck/ChapterIII/Section4ExercisesParity.lean) |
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
| (5.15) The homomorphisms `RO(T) → V(T) → V^∞(T) → Ṽ^∞(T)` | `display_III_5_15_V`, `display_III_5_15_VInf`, `display_III_5_15_VGen`, `display_III_5_15_linear`, `display_III_5_15_linear_of`, `display_III_5_15_finite`, `display_III_5_15_generalized` | [`Section5Homotopy.lean`](TomDieck/ChapterIII/Section5Homotopy.lean) |
| (5.15) `V(T)`, `V^∞(T)`, `Ṽ^∞(T)` are formed from the types of homotopy representations | `display_III_5_15_finite_types`, `display_III_5_15_types`, `display_III_5_15_generalized_types` | [`Section10More.lean`](TomDieck/ChapterII/Section10More.lean) |
| (5.16), part (i) of the proof: homotopy representations of a torus with the same dimension function | `theorem_III_5_16_i`, `theorem_III_5_16_i_join` | [`Section5Homotopy.lean`](TomDieck/ChapterIII/Section5Homotopy.lean) |
| (5.16), part (ii) of the proof: the dimension function is stably linear (finite homotopy representations) | `theorem_III_5_16_ii`, `theorem_III_5_16_ii_stable` | [`Section5Homotopy.lean`](TomDieck/ChapterIII/Section5Homotopy.lean) |
| (5.16), part (i) of the proof: a homotopy representation and a generalized one with the same dimension function | `theorem_III_5_16_i_generalized` | [`Section5Tori.lean`](TomDieck/ChapterIII/Section5Tori.lean) |
| (5.16), part (ii) of the proof: the dimension functions of generalized homotopy representations; stable linearity | `theorem_III_5_16_ii_generalized`, `theorem_III_5_16_ii_image`, `theorem_III_5_16_ii_stable_generalized` | [`Section5Tori.lean`](TomDieck/ChapterIII/Section5Tori.lean) |
| (5.16), part (iii) of the proof: `Dim : Ṽ^∞(T) → C'(T)` is injective | `theorem_III_5_16_iii`, `theorem_III_5_16_iii_stable` | [`Section5Tori.lean`](TomDieck/ChapterIII/Section5Tori.lean) |
| (5.16) The homomorphisms (5.15) are isomorphisms | `theorem_III_5_16_full`, `theorem_III_5_16_finite`, `theorem_III_5_16_generalized` | [`Section5Tori.lean`](TomDieck/ChapterIII/Section5Tori.lean) |
| (5.16), first homomorphism: `RO(T) → V(T)` is an isomorphism; `V(T) → V^∞(T)` and `V(T) → Ṽ^∞(T)` are injective | `theorem_III_5_16`, `theorem_III_5_16_finite_injective`, `theorem_III_5_16_composite_injective` | [`Section5Homotopy.lean`](TomDieck/ChapterIII/Section5Homotopy.lean) |
| (5.16) Injectivity on RO(T) and rigidity of linear spheres | `theorem_III_5_16_dim`, `theorem_III_5_16_linear` | [`Section5Linear.lean`](TomDieck/ChapterIII/Section5Linear.lean) |
| (5.17), Exercise 1 in the noncyclic cases of (5.11), Galois conjugacy | `exercise_III_5_17_1` | [`Section5Realization.lean`](TomDieck/ChapterIII/Section5Realization.lean) |
| (5.17), Exercises 1 and 2, fixed dimensions and an index-two quaternion subgroup | `dimension_III_5_17_1`, `exercise_III_5_17_2` | [`Section5NormalPlane.lean`](TomDieck/ChapterIII/Section5NormalPlane.lean) |
| (6.2) Additivity of `dim Hᵐ(S^q ×_G -)` | `display_III_6_2_prime`, `display_III_6_2_circle` | [`Section6Dimensions.lean`](TomDieck/ChapterIII/Section6Dimensions.lean) |
| (6.3) The dimension for the fixed point set | `display_III_6_3_prime`, `display_III_6_3_circle` | [`Section6Dimensions.lean`](TomDieck/ChapterIII/Section6Dimensions.lean) |
| (6.4) The upper bound by the invariants | `display_III_6_4_prime`, `display_III_6_4_circle` | [`Section6Dimensions.lean`](TomDieck/ChapterIII/Section6Dimensions.lean) |
| (6.5) Lemma, the lower bound by the orbit space | `lemma_III_6_5_prime`, `lemma_III_6_5_circle` | [`Section6Dimensions.lean`](TomDieck/ChapterIII/Section6Dimensions.lean) |
| (6.6) Proposition | `proposition_III_6_6_prime`, `proposition_III_6_6_circle` | [`Section6Invariants.lean`](TomDieck/ChapterIII/Section6Invariants.lean) |
| (6.6) from (6.2)–(6.5), for pairs of complexes | `proposition_III_6_6_prime_of_displays`, `proposition_III_6_6_circle_of_displays` | [`Section6Dimensions.lean`](TomDieck/ChapterIII/Section6Dimensions.lean) |
| (6.8) Display | `display_III_6_8` | [`Section6Free.lean`](TomDieck/ChapterIII/Section6Free.lean) |
| (6.9) Display | `display_III_6_9` | [`Section6Free.lean`](TomDieck/ChapterIII/Section6Free.lean) |
| (6.7) Theorem | `theorem_III_6_7_i`, `theorem_III_6_7_ii` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.10) Display | `display_III_6_10` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.11) Lemma | `lemma_III_6_11` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.12) Theorem | `theorem_III_6_12` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.13) Theorem | `theorem_III_6_13` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.14) Corollary | `corollary_III_6_14` | [`Section6.lean`](TomDieck/ChapterIII/Section6.lean) |
| (6.15) Theorem | `theorem_III_6_15` | [`Section6Contractible.lean`](TomDieck/ChapterIII/Section6Contractible.lean) |
| (6.17), Exercise 1, `χ(X; 𝔽_p) = \|G\| χ(X/G; 𝔽_p)` for free actions of `p`-groups | `exercise_III_6_17_1` | [`Section6Exercises.lean`](TomDieck/ChapterIII/Section6Exercises.lean) |
| (6.17), Exercise 2, `χ_G(X; ℚ) = χ(X/G; ℚ) ℚG` for free actions | `exercise_III_6_17_2` | [`Section6Exercises.lean`](TomDieck/ChapterIII/Section6Exercises.lean) |
| (6.17), Exercise 3, `L(g, X) = χ(X^g)` | `exercise_III_6_17_3` | [`Section6Exercises.lean`](TomDieck/ChapterIII/Section6Exercises.lean) |
| (6.17), Exercise 4, `\|G\| χ(X/G) = ∑ χ(X^g)` | `exercise_III_6_17_4` | [`Section6Exercises.lean`](TomDieck/ChapterIII/Section6Exercises.lean) |

### Chapter IV

The items of Chapter IV are formalized for finite groups `G` (see "Differences from the book"),
except (4.11) and (4.13)(i) for compact totally disconnected Hausdorff spaces, and, for compact Lie
groups, the Euler characteristics and the groups `U'(G)` and `U(G; X)` of Section 1, the ring `A(G)` with
(2.1)–(2.5), (2.12)–(2.14) and (2.16), Section 3, all of Section 4, (5.6)–(5.8), the finiteness
theorems of Section 6, (7.1)–(7.5), (7.7) and (7.8), and the Cartan subgroup definitions and finiteness theorem
(10.18)–(10.19).

Chapter IV, Section 1: 33 of 33 numbered items ((1.1)–(1.11), the universal additive invariant of
finite `G`-complexes; (1.12)–(1.14), the ring `U'(G)` of compact `G`-ENRs; (1.15)–(1.17), the groups `U(G; X)` of compact `G`-ENRs over `X`; (1.18)–(1.24), the
same groups by finite `G`-complexes over `X`; (1.25)–(1.27), `π(X)`-spaces and
`π(X)`-complexes; and (1.28)–(1.33), Lück's functorial additive invariants) and Exercises 1–8 of (1.34), 7 and 8 also for the category `𝔄_G` of the book.
Section 2: 21 of 21 ((2.17) for finite `G`, and for compact Lie groups in a form with degrees;
(2.7), (2.8) and (2.10) as homomorphisms of rings and groups for finite `G` and for compact Lie groups) and Exercises 1 and 5–9 of (2.22) (7 for finite `G`).
Section 3: 7 of 7 and Exercises 1–7 of (3.8). Section 4: 14 of 14
(for compact Lie groups; (4.8), which the book states for finite `G`, for these) and Exercises 1–5 of (4.15). Section 5: 9 of 10 ((5.6)–(5.8) for compact Lie groups) and
Exercises 1–5 of (5.11).
Section 6: 14 of 15 ((6.1)–(6.4) and (6.6)–(6.15) for compact Lie groups), and the statements on solvable groups on p. 263.
Section 7: 8 of 8 (for compact Lie groups; (7.6), which the book states for finite `G`, for those with finitely many classes of perfect
subgroups), the idempotents of pp. 268–269 and Exercise 1 of (7.9). Section 8: 13 of 13 (for compact Lie groups), and Exercises 1–7 of (8.14)
(7 for finite groups). Section 9: 12 of 12. Section 10: 21 of 21 ((10.20) and
(10.21) in part), counting the restricted forms of (10.20)–(10.21), and Exercises 1–10 of (10.22) (for finite groups).

| Book | Lean | File |
| --- | --- | --- |
| (1.1) additive invariants of finite `G`-complexes | `TopComb.FiniteAdditiveInvariant`, `definition_IV_1_1` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.2) Proposition, `b(X) = ∑ n(X, H) b(G/H)` | `proposition_IV_1_2` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.3) attaching a cell | `display_IV_1_3`, `display_IV_1_3_cell` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.4) `b(G/H × Sⁿ)` | `display_IV_1_4`, `display_IV_1_4_exists` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.5) pointed additive invariants, the universal group `U(G)` | `TopComb.PointedAdditiveInvariant`, `TopComb.UniversalAdditiveGroup`, `definition_IV_1_5`, `universal_IV_1_5` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.6) the invariants `χ_H(X) = χ(X^H/NH) - 1` | `display_IV_1_6`, `finiteFixedOrbits_IV_1_6` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.7) the homomorphisms `χ_H : U(G) → ℤ` | `TopComb.orbitEulerHom`, `display_IV_1_7` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.8) Proposition, `U(G)` is free abelian | `proposition_IV_1_8`, `proposition_IV_1_8_lie` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.9) Corollary | `corollary_IV_1_9` | [`Section1Universal.lean`](TomDieck/ChapterIV/Section1Universal.lean) |
| (1.10) Proposition, the ring `U(G)`, finite `G` | `proposition_IV_1_10` | [`Section1Ring.lean`](TomDieck/ChapterIV/Section1Ring.lean) |
| (1.10) Proposition, the ring `U(G)`, compact Lie groups | `proposition_IV_1_10_lie`, `proposition_IV_1_10_lie_complex`, `proposition_IV_1_10_lie_finite`, `retractClass_IV_1_10` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.11) Remark | `remark_IV_1_11` | [`Section1Ring.lean`](TomDieck/ChapterIV/Section1Ring.lean) |
| p. 230, Euler characteristic of an ENR in singular cohomology | `eulerChar_eq_singular` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| p. 230, the group `U'(G)` and additive inverses | `group_classes`, `group_inverse` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| (1.12) Proposition | `proposition_IV_1_12_i`, `proposition_IV_1_12_ii` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| p. 230, display in the proof of (1.12) | `display_IV_1_12` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| pp. 230–231, `U''(G) → U'(G)` and the isomorphism `ι` | `complexes_surjective`, `iota_isomorphism` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| (1.13) Proposition, for finite `G`-complexes as representatives | `proposition_IV_1_13` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| (1.13) `ι` is multiplicative, finite `G` | `proposition_IV_1_13_finite` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| (1.13) `ι` is an isomorphism of rings, compact Lie groups | `proposition_IV_1_13_iota_lie` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.13) Proposition, arbitrary compact `G`-ENRs as representatives | `proposition_IV_1_13_welldefined`, `proposition_IV_1_13_ring`, `proposition_IV_1_13_complexes`, `proposition_IV_1_13_iota` | [`Section1RetractRing.lean`](TomDieck/ChapterIV/Section1RetractRing.lean) |
| (1.14) Proposition, `[G/H]` is nilpotent if `NH/H` is infinite | `proposition_IV_1_14`, `proposition_IV_1_14_powers` | [`Section1Retracts.lean`](TomDieck/ChapterIV/Section1Retracts.lean) |
| (1.14) Proposition, in the ring `U'(G)` | `proposition_IV_1_14_nilpotent`, `proposition_IV_1_14_exponent` | [`Section1RetractRing.lean`](TomDieck/ChapterIV/Section1RetractRing.lean) |
| p. 232, the group `U(G; X)`, `χ_α`, `U(G; pt) = U(G)` | `TopComb.UniversalAdditiveGroupOver`, `TopComb.fiberEuler`, `definition_IV_1_15`, `definition_IV_1_15_fiber`, `definition_IV_1_15_group`, `display_IV_1_15_aut`, `display_IV_1_15_euler`, `display_IV_1_15_injective`, `display_IV_1_15_point` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.15) Proposition | `proposition_IV_1_15_i`, `proposition_IV_1_15_ii`, `proposition_IV_1_15_object` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.16) Proposition, `U(G; X)` is free abelian | `proposition_IV_1_16_free`, `proposition_IV_1_16` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| p. 232, the group `U(G; X)` by compact `G`-ENRs over `X` | `definition_IV_1_15_retracts`, `definition_IV_1_15_retracts_group`, `display_IV_1_15_retracts_euler`, `display_IV_1_15_retracts_point`, `display_IV_1_15_retracts_injective` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.15) Proposition, for compact `G`-ENRs | `proposition_IV_1_15_retracts_i`, `proposition_IV_1_15_retracts_ii`, `proposition_IV_1_15_retracts_object` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.16) Proposition, for compact `G`-ENRs | `proposition_IV_1_16_retracts_free`, `proposition_IV_1_16_retracts` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.17) Proposition and the display after it (p. 234) | `proposition_IV_1_17_i`, `proposition_IV_1_17_ii_iii`, `display_IV_1_17` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| p. 234, comparison with finite `G`-complexes over `X` | `display_IV_1_18_comparison` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.18) Proposition, `[f] = ∑ n(α) [α]` | `proposition_IV_1_18` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.19) additive invariants over `X` | `TopComb.FiniteAdditiveInvariantOver`, `definition_IV_1_19` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.20) Proposition, universality | `proposition_IV_1_20` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.21) Proposition, `U(H; X) ≅ U(G; G ×_H X)` | `proposition_IV_1_21`, `proposition_IV_1_21_natural`, `proposition_IV_1_21_inverse`, `finiteFixedOrbits_IV_1_21` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.21), the finite `H`-complex on the preimage of `H ×_H X` | `proposition_IV_1_21_preimage` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.22) `U(φ)`, image of finite index | `display_IV_1_22` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.22) `U(φ)`, all homomorphisms of compact Lie groups | `display_IV_1_22_lie` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.23) Proposition, external product | `proposition_IV_1_23` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.24) internal product, finite `G` | `display_IV_1_24`, `display_IV_1_24_ring` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean) |
| (1.24) internal product, compact Lie groups | `display_IV_1_24_lie`, `display_IV_1_24_lie_ring` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.25), `π(X)`-spaces and `((G/H, α) × S)⁺` (pp. 235–236) | `definition_IV_1_25`, `display_IV_1_25_cell` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.26), attaching a cell to a compact `π(X)`-space (p. 236) | `display_IV_1_26` | [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.27) finite `π(X)`-complexes, `U(G; π(X)) ≅ U(G; X)` | `definition_IV_1_27_complex`, `display_IV_1_27_relations`, `display_IV_1_27_universal`, `display_IV_1_27_orbit`, `display_IV_1_27` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.28) admissible categories of `G`-spaces | `TopComb.GSpaceCat.Admissible` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.29) functorial additive invariants | `TopComb.FunctorialAdditiveInvariant`, `definition_IV_1_29` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.30) Proposition | `proposition_IV_1_30` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.31) Proposition, existence of a universal invariant | `proposition_IV_1_31` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.32) the external pairing | `display_IV_1_32` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.33) the internal pairing; the restriction formula (p. 239) | `display_IV_1_33`, `display_IV_1_33_restriction` | [`Section1.lean`](TomDieck/ChapterIV/Section1.lean) |
| (1.34), Exercise 1, p. 239 | `exercise_IV_1_34_1`, `exercise_IV_1_34_1_bundle` | [`Section1Exercises.lean`](TomDieck/ChapterIV/Section1Exercises.lean) |
| (1.34), Exercise 2, p. 239 | `exercise_IV_1_34_2` | [`Section1Exercises.lean`](TomDieck/ChapterIV/Section1Exercises.lean) |
| (1.34), Exercise 3, p. 239, the proofs of (1.15), (1.17) and (1.18) | `proposition_IV_1_15_i`, `proposition_IV_1_15_ii`, `proposition_IV_1_17_i`, `proposition_IV_1_17_ii_iii`, `proposition_IV_1_18` | [`Section1Over.lean`](TomDieck/ChapterIV/Section1Over.lean), [`Section1RetractsOver.lean`](TomDieck/ChapterIV/Section1RetractsOver.lean) |
| (1.34), Exercise 4, p. 239 | `exercise_IV_1_34_4_induction`, `exercise_IV_1_34_4_restriction`, `exercise_IV_1_34_4_product`, `exercise_IV_1_34_4_internal_product` | [`Section1Exercises.lean`](TomDieck/ChapterIV/Section1Exercises.lean) |
| (1.34), Exercise 5 | `exercise_IV_1_34_5` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (1.34), Exercise 6, p. 239 | `exercise_IV_1_34_6` | [`Section1Exercises.lean`](TomDieck/ChapterIV/Section1Exercises.lean) |
| (1.34), Exercise 7, pp. 239–240 | `exercise_IV_1_34_7_universal`, `exercise_IV_1_34_7_ring`, `exercise_IV_1_34_7_simply_connected`, `exercise_IV_1_34_7_extension` | [`Section1Exercises.lean`](TomDieck/ChapterIV/Section1Exercises.lean) |
| (1.34), Exercise 8, p. 240 | `exercise_IV_1_34_8`, `exercise_IV_1_34_8_finite`, `exercise_IV_1_34_8_fixed_points` | [`Section1Exercises.lean`](TomDieck/ChapterIV/Section1Exercises.lean) |
| (1.34), Exercise 7, p. 240, for `𝔄_G` | `exercise_IV_1_34_7_finite_type`, `exercise_IV_1_34_7_finite_type_universal`, `exercise_IV_1_34_7_finite_type_simply_connected`, `exercise_IV_1_34_7_finite_type_ring` | [`Section1ExercisesMore.lean`](TomDieck/ChapterIV/Section1ExercisesMore.lean) |
| (1.34), Exercise 8, p. 240, for `𝔄_G` and for finite complexes | `exercise_IV_1_34_8_finite_type`, `exercise_IV_1_34_8_finite_type_sum`, `exercise_IV_1_34_8_finite_type_fixed_points`, `exercise_IV_1_34_8_finite_fixed_points` | [`Section1ExercisesMore.lean`](TomDieck/ChapterIV/Section1ExercisesMore.lean) |
| (1.34), Exercise 7, p. 240, the ring `K(𝔄_G)` for compact Lie groups | `exercise_IV_1_34_7_finite_type_ring_lie` | [`Section1ExercisesLie.lean`](TomDieck/ChapterIV/Section1ExercisesLie.lean) |
| (1.34), Exercise 8, p. 240, for `𝔄_G`, compact Lie groups | `exercise_IV_1_34_8_finite_type_lie`, `exercise_IV_1_34_8_finite_type_sum_lie`, `exercise_IV_1_34_8_finite_type_fixed_points_lie` | [`Section1ExercisesLie.lean`](TomDieck/ChapterIV/Section1ExercisesLie.lean) |
| Remark after (1.34), p. 240, `K(𝔄_G(1)) → K₀(ℤ[G])` | `remark_IV_1_34`, `remark_IV_1_34_realization` | [`Section1ExercisesMore.lean`](TomDieck/ChapterIV/Section1ExercisesMore.lean) |
| Remark after (1.34), p. 240, `K(𝔄_G(1)) ≅ K₀(ℤ[G])` | `remark_IV_1_34_isomorphism`, `remark_IV_1_34_stable` | [`Section1Projective.lean`](TomDieck/ChapterIV/Section1Projective.lean) |
| Remark after (1.34), p. 240, `K(𝔄_G(1)) ≅ K₀(ℤ[G/G₀])` for compact Lie groups | `remark_IV_1_34_isomorphism_lie`, `remark_IV_1_34_realization_lie`, `remark_IV_1_34_stable_lie` | [`Section1ProjectiveLie.lean`](TomDieck/ChapterIV/Section1ProjectiveLie.lean) |
| (2.1) the marks `φ_H` | `display_IV_2_1` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.2) Proposition, basis and orbit decomposition | `proposition_IV_2_2` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.3) `ν : U(G) → A(G)`, finite `G` | `display_IV_2_3` | [`Section1Ring.lean`](TomDieck/ChapterIV/Section1Ring.lean) |
| (2.4) Proposition, finite `G` | `proposition_IV_2_4` | [`Section1Ring.lean`](TomDieck/ChapterIV/Section1Ring.lean) |
| (2.5) Proposition (Schwänzl) | `proposition_IV_2_5` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.6) Lemma, `L(l_g) = χ(X^g)`, finite `G`; the character of `χ_G(X)` (p. 242) | `lemma_IV_2_6`, `remark_IV_2_6` | [`Section2Lefschetz.lean`](TomDieck/ChapterIV/Section2Lefschetz.lean) |
| (2.7) `χ_G : A(G) → R(G)` through homology, and the comparison with permutation representations, finite `G` | `display_IV_2_7_homology`, `display_IV_2_7_comparison` | [`Section2Lefschetz.lean`](TomDieck/ChapterIV/Section2Lefschetz.lean) |
| (2.7), (2.8) Permutation characters and rational linearization | `display_IV_2_7`, `display_IV_2_8` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (2.9) Proposition (Ritter, Segal): `χ_G : A(G) → R(G; ℚ)` is surjective for a finite `p`-group `G` | `proposition_IV_2_9`, `proposition_IV_2_9_representations` | [`Section2RitterSegal.lean`](TomDieck/ChapterIV/Section2RitterSegal.lean) |
| (2.10) the units `e(V) = 1 - [S(V)]` and `ν : R(G; ℝ) → A(G)*`, finite `G` | `display_IV_2_10_marks`, `display_IV_2_10_complex`, `display_IV_2_10_relations`, `display_IV_2_10` | [`Section2Spheres.lean`](TomDieck/ChapterIV/Section2Spheres.lean) |
| (2.11) Theorem (Tornehave): `ν : R(G; ℝ) → A(G)*` is surjective for a finite 2-group `G` | `theorem_IV_2_11`, `theorem_IV_2_11_representations` | [`Section2Tornehave.lean`](TomDieck/ChapterIV/Section2Tornehave.lean) |
| (2.12) restriction | `display_IV_2_12` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.13) fixed points `A(G) → A(WH)` | `display_IV_2_13` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.14) Proposition, induction `A(H) → A(G)` | `proposition_IV_2_14` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.16) Proposition, multiplicative induction `A(K) → A(G)` | `proposition_IV_2_16` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.18) Proposition, `X ↦ X/L` | `proposition_IV_2_18` | [`Section2.lean`](TomDieck/ChapterIV/Section2.lean) |
| (2.19) Proposition, `(M, X) ↦ (M × X^r)/S_r`, finite `G` | `proposition_IV_2_19`, `proposition_IV_2_19_composition` | [`Section2Operations.lean`](TomDieck/ChapterIV/Section2Operations.lean) |
| (2.20) Proposition, `X ↦ X^r/Π`, finite `G` | `proposition_IV_2_20`, `remark_IV_2_20` | [`Section2Operations.lean`](TomDieck/ChapterIV/Section2Operations.lean) |
| (2.21) Proposition, the ring `⨁ A(S_r)` and its operations; (2.22), Exercise 9 | `proposition_IV_2_21_circ`, `proposition_IV_2_21_star`, `proposition_IV_2_21_ring`, `proposition_IV_2_21_identities`, `remark_IV_2_21_unit`, `proposition_IV_2_21_operations`, `remark_IV_2_21_faithful` | [`Section2Operations.lean`](TomDieck/ChapterIV/Section2Operations.lean) |
| p. 240, the Burnside ring `A(G)` of a compact Lie group | `burnsideRing_IV_2` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (2.1) `φ_H : A(G) → ℤ` | `display_IV_2_1_lie` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (2.2) Proposition, the basis `[G/H]` and the expansion of `[X]` | `proposition_IV_2_2_lie`, `orbit_eq_zero_IV_2` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| pp. 230, 240, the two relations on compact `G`-ENRs agree, finite `G` | `eulerRelation_iff` | [`Section2Stems.lean`](TomDieck/ChapterIV/Section2Stems.lean) |
| (2.2), p. 240, the expansion of the class of `X` in `ω₀ᴳ`, finite `G` | `proposition_IV_2_2_stems` | [`Section2Stems.lean`](TomDieck/ChapterIV/Section2Stems.lean) |
| p. 244, `d_H I_G = φ_H`; `I_G` and the restriction (2.12) to a subgroup, finite `G` | `degree_index_IV_2`, `restriction_index_IV_2` | [`Section2Stems.lean`](TomDieck/ChapterIV/Section2Stems.lean) |
| p. 244, `I_G` and the restriction (2.12) along a homomorphism, finite `G` | `restriction_index_IV_2_hom` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| p. 244, `I_G` and the fixed points (2.13), `[f] ↦ [f^H]`, finite `G` | `fixedPoints_index_IV_2` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| (2.15) `I_G e = ẽ I_H`, finite `G` | `display_IV_2_15` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| p. 244, the transfer map of `G/H`, compact Lie `G` | `transferMap_IV_2_15_lie` | [`Section2TransferLie.lean`](TomDieck/ChapterIV/Section2TransferLie.lean) |
| (2.15) `I_G e = ẽ I_H`, compact Lie `G` | `IsExtension_IV_2_15_lie`, `display_IV_2_15_lie`, `representative_IV_2_15_lie`, `index_IV_2_15_lie`, `vanishing_IV_2_15_lie` | [`Section2TransferLie.lean`](TomDieck/ChapterIV/Section2TransferLie.lean) |
| (2.15), comparison with the statement for finite `G` | `finite_IV_2_15_lie` | [`Section2TransferLie.lean`](TomDieck/ChapterIV/Section2TransferLie.lean) |
| (2.17) `I_G m = m̃ I_H`, finite `G` | `display_IV_2_17` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| p. 241, comparison with I(2.18) for finite `G` | `burnsideRing_IV_2_finite` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (2.3) `v : U'(G) → A(G)`, `v : U(G) → A(G)` | `display_IV_2_3_lie`, `display_IV_2_3_lie_complexes` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.3), (2.4) `ν : U(G) → A(G)` as a homomorphism of rings, its kernel, compact Lie groups | `display_IV_2_3_lie_ring` | [`Section1More.lean`](TomDieck/ChapterIV/Section1More.lean) |
| (2.4) Proposition, the kernel is the nilradical; isomorphism for finite `G` | `proposition_IV_2_4_lie`, `proposition_IV_2_4_lie_finite` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.5) Proposition (Schwänzl) | `proposition_IV_2_5_lie` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.6) Lemma, `L(l_g) = χ(X^g) = χ(X^S)`, compact Lie `G` | `lemma_IV_2_6_lie`, `lemma_IV_2_6_retract` | [`Section2LefschetzLie.lean`](TomDieck/ChapterIV/Section2LefschetzLie.lean) |
| (2.7) `χ_G(X) ∈ R(G)`, `R(G/G₀)`, compact Lie `G`, on the level of spaces | `display_IV_2_7_lie_congr`, `display_IV_2_7_lie`, `display_IV_2_7_lie_one`, `remark_IV_2_7_lie` | [`Section2LefschetzLie.lean`](TomDieck/ChapterIV/Section2LefschetzLie.lean) |
| (2.10) `e(V)` and `ν`, compact Lie `G`, as functions on the closed subgroups | `display_IV_2_10_lie_marks`, `display_IV_2_10_lie_relations`, `display_IV_2_10_lie` | [`Section2LefschetzLie.lean`](TomDieck/ChapterIV/Section2LefschetzLie.lean) |
| (2.12) `α^* : A(G₂) → A(G₁)` | `display_IV_2_12_lie` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.13) `A(G) → A(WH)` | `display_IV_2_13_lie` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| p. 244, `I_G` and (2.12), (2.13); compact Lie `G` | `index_IV_2_lie`, `restriction_index_IV_2_lie`, `fixedPoints_index_IV_2_lie` | [`Section2LieMore.lean`](TomDieck/ChapterIV/Section2LieMore.lean) |
| p. 244, `d_H I_G = φ_H`, compact Lie `G` | `index_IV_2_stable_lie` | [`Section2StableLie.lean`](TomDieck/ChapterIV/Section2StableLie.lean) |
| p. 244, `I_G` and the restriction (2.12), `α^* : ω₀ᴳ → ω₀ᴷ`, compact Lie groups | `restriction_index_IV_2_stable_lie` | [`Section2StableLie.lean`](TomDieck/ChapterIV/Section2StableLie.lean) |
| p. 244, `I_G` and the fixed points (2.13), `ω₀ᴳ → ω₀^{WH}`, `[f] ↦ [f^H]`, compact Lie `G` | `fixedPoints_index_IV_2_stable_lie` | [`Section2StableLie.lean`](TomDieck/ChapterIV/Section2StableLie.lean) |
| (2.17) `I_G m = m̃ I_K`, p. 245, compact Lie `G`, `K` closed of finite index | `display_IV_2_17_stable_lie` | [`Section2StableLie.lean`](TomDieck/ChapterIV/Section2StableLie.lean) |
| pp. 244–245, comparison with the maps for finite `G` | `finite_IV_2_stable_lie` | [`Section2StableLie.lean`](TomDieck/ChapterIV/Section2StableLie.lean) |
| (2.14) Proposition, `X ↦ G ×_H X` | `proposition_IV_2_14_lie` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.16) multiplicative induction | `proposition_IV_2_16_lie`, `proposition_IV_2_16_not_additive_lie` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.17) Display, p. 245; compact Lie `G`, `H` of finite index | `display_IV_2_17_lie` | [`Section2LieMore.lean`](TomDieck/ChapterIV/Section2LieMore.lean) |
| (2.18) Proposition, p. 245; compact Lie `G`, `L` finite | `proposition_IV_2_18_lie_hom`, `proposition_IV_2_18_lie`, `remark_IV_2_18_lie` | [`Section2LieMore.lean`](TomDieck/ChapterIV/Section2LieMore.lean) |
| (2.19) Proposition, p. 245; compact Lie `G` | `proposition_IV_2_19_lie`, `proposition_IV_2_19_lie_composition` | [`Section2LieMore.lean`](TomDieck/ChapterIV/Section2LieMore.lean) |
| (2.20) Proposition, p. 246; compact Lie `G` | `proposition_IV_2_20_lie` | [`Section2LieMore.lean`](TomDieck/ChapterIV/Section2LieMore.lean) |
| (2.21) Proposition, pp. 246–247; compact Lie `G` | `proposition_IV_2_21_lie`, `remark_IV_2_21_lie` | [`Section2LieMore.lean`](TomDieck/ChapterIV/Section2LieMore.lean) |
| (2.22) Exercise 1 | `exercise_IV_2_22_1_lie` | [`Section2LieGroups.lean`](TomDieck/ChapterIV/Section2LieGroups.lean) |
| (2.22), Exercise 5, compact Lie `G`, on the level of spaces | `exercise_IV_2_22_5_lie` | [`Section2LefschetzLie.lean`](TomDieck/ChapterIV/Section2LefschetzLie.lean) |
| (2.7) `χ_G : A(G) → R(G)`, `R(G/G₀; ℚ)`, compact Lie `G` | `display_IV_2_7_ring_lie`, `display_IV_2_7_ring_lie_ofGENR`, `remark_IV_2_7_ring_lie` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.8) for the ring `A(G)` of a finite group considered as a compact Lie group | `display_IV_2_8_ring_lie` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.9) for the ring `A(G)` of a compact Lie group `G` with `G/G₀` a `p`-group | `proposition_IV_2_9_lie` | [`Section2RitterSegal.lean`](TomDieck/ChapterIV/Section2RitterSegal.lean) |
| (2.10) `e(V) = 1 - [S(V)]`, `ν : R(G; ℝ) → A(G)*`, compact Lie `G` | `display_IV_2_10_ring_lie`, `display_IV_2_10_ring_lie_marks`, `display_IV_2_10_ring_lie_sum`, `display_IV_2_10_ring_lie_comparison` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.11) for a finite 2-group considered as a compact Lie group | `theorem_IV_2_11_lie` | [`Section2Tornehave.lean`](TomDieck/ChapterIV/Section2Tornehave.lean) |
| (2.12), remark: `χ_G` is a natural transformation | `remark_IV_2_12_lie` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.13), remark: `ρ_H`, dimensions of `ℂ(S^H)` and `ℂ(S)^H`, `φ̃_H` and `ρ_H` are not compatible | `display_IV_2_13_rep`, `remark_IV_2_13_sets`, `remark_IV_2_13_torus` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.22) Exercise 5, compact Lie `G`, on `A(G)` | `exercise_IV_2_22_5_ring_lie` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.22) Exercise 6 | `exercise_IV_2_22_6`, `exercise_IV_2_22_6_injective` | [`Section2RingLie.lean`](TomDieck/ChapterIV/Section2RingLie.lean) |
| (2.22) Exercise 7, finite `G` | `exercise_IV_2_22_7` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| (2.22) Exercise 8 | `exercise_IV_2_22_8` | [`Section2StemMaps.lean`](TomDieck/ChapterIV/Section2StemMaps.lean) |
| (2.22), Exercise 5, the character formula | `exercise_IV_2_22_5` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| p. 248 Hausdorff metric on `F(E)`; vanishing; completeness; compactness | `hausdorffMetric_IV_3`, `hausdorffMetric_IV_3_eq_zero_iff`, `hausdorffMetric_IV_3_complete`, `hausdorffMetric_IV_3_compact` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.1) Convergence in `F(E)`; the limit as an intersection | `display_IV_3_1`, `display_IV_3_1_iInter` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| p. 248 The topology of `S(G)`, for every metric on `G` | `subgroupSpace_IV_3_tendsto_iff` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.2) Proposition, (i) | `proposition_IV_3_2_i` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.2) Proposition, (ii) | `proposition_IV_3_2_ii_continuous`, `proposition_IV_3_2_ii` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.2) Proposition, (iii) | `proposition_IV_3_2_iii` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.3) Proposition | `proposition_IV_3_3` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.4) Proposition | `proposition_IV_3_4` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.6) Proposition; Exercise (3.8) 2: the subgroups `P(m)` and their convergence | `proposition_IV_3_6`, `proposition_IV_3_6_subgroups`, `proposition_IV_3_6_tendsto` | [`Section3Extensions.lean`](TomDieck/ChapterIV/Section3Extensions.lean) |
| (3.7), p. 250, limits of proper subgroups | `proposition_IV_3_7`; as isolated point of `S(G)`: `proposition_IV_3_7_isolated` | [`Section3Limits.lean`](TomDieck/ChapterIV/Section3Limits.lean) |
| (3.8) Exercise 1, bi-invariant metrics | `exercise_IV_3_8_1` | [`Section3.lean`](TomDieck/ChapterIV/Section3.lean) |
| (3.8) Exercise 3, p. 251, extensions of a torus by a finite `p`-group | `exercise_IV_3_8_3` | [`Section3Limits.lean`](TomDieck/ChapterIV/Section3Limits.lean) |
| (3.8) Exercise 4, p. 251, the maps `m_S` | `exercise_IV_3_8_4_least` (minimal element), `exercise_IV_3_8_4` (continuity), `exercise_IV_3_8_4_classes` (conjugacy classes), `exercise_IV_3_8_4_comp` (`m_T m_S = m_T`), `exercise_IV_3_8_4_example` | [`Section3Limits.lean`](TomDieck/ChapterIV/Section3Limits.lean) |
| (3.8) Exercise 5, p. 251, limits of normal subgroups | `exercise_IV_3_8_5` | [`Section3Limits.lean`](TomDieck/ChapterIV/Section3Limits.lean) |
| (3.8) Exercise 6, p. 251, the map `τ` | `exercise_IV_3_8_6`, `exercise_IV_3_8_6_torus`, `exercise_IV_3_8_6_retractions`, `exercise_IV_3_8_6_maximalTori` | [`Section3Limits.lean`](TomDieck/ChapterIV/Section3Limits.lean) |
| (3.8) Exercise 7, p. 251, inverse limits of finite sets | `exercise_IV_3_8_7` (`φ(G)`), `exercise_IV_3_8_7_psi` (`ψ(G)`) | [`Section3Limits.lean`](TomDieck/ChapterIV/Section3Limits.lean) |
| (3.5) Proposition, continuity of `(H) ↦ χ(X^H)` | `proposition_IV_3_5` | [`Section3Euler.lean`](TomDieck/ChapterIV/Section3Euler.lean) |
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
| (4.1) the prime ideals `q(H, p)` | `display_IV_4_1_lie` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (4.6) Proposition | `proposition_IV_4_6_lie` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (4.14) Proposition, a basis of `C(G)` | `proposition_IV_4_14_lie` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (4.15) Exercise 2 | `exercise_IV_4_15_2_i`, `exercise_IV_4_15_2_ii`, `exercise_IV_4_15_2_iii` | [`Section4Lie.lean`](TomDieck/ChapterIV/Section4Lie.lean) |
| (4.1) `q(H, p)` for the generator `p` | `display_IV_4_1_lie_nat` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.2) Theorem | `theorem_IV_4_2_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.3) the relation for `[G/H] x` | `display_IV_4_3_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.4) Proposition | `proposition_IV_4_4_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.5) Proposition | `proposition_IV_4_5_i_extension_lie`, `proposition_IV_4_5_ii_lie`, `proposition_IV_4_5_iii_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.7) Proposition | `proposition_IV_4_7_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.9) `q : φ(G) → Spec A(G)₀` | `display_IV_4_9_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.10) `φ : A(G)₀ → C(φ(G), ℚ)` | `display_IV_4_10_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.11), (4.12) `Spec φ ∘ F = q` | `display_IV_4_12_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.13) Proposition | `proposition_IV_4_13_i_lie`, `proposition_IV_4_13_ii_lie`, `proposition_IV_4_13_iii_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| p. 255, `C(G)/A(G)` is a torsion group | `torsion_IV_4_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.15) Exercise 1 | `exercise_IV_4_15_1_classes`, `exercise_IV_4_15_1` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.15) Exercise 3 | `exercise_IV_4_15_3_lie` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.15) Exercise 4 | `exercise_IV_4_15_4_euler`, `exercise_IV_4_15_4_components`, `exercise_IV_4_15_4_square`, `exercise_IV_4_15_4_sylow` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (4.15) Exercise 5 | `exercise_IV_4_15_5` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (5.1) orthogonality | `display_IV_5_1` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.2) `Σ_g φ_⟨g⟩(x) ≡ 0 mod \|G\|` | `display_IV_5_2` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.3) `Σ_(H) \|H*\| \|G/NH\| φ_H(x) ≡ 0 mod \|G\|` | `display_IV_5_3` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.4) the congruence for `NH/H` on `X^H` | `display_IV_5_4` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.5) `Σ n(H, K) φ_K(x) ≡ 0 mod \|NH/H\|`, `n(H, H) = 1` | `display_IV_5_5` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.7) Theorem (Dress) | `theorem_IV_5_7` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| (5.10) Proposition, the Möbius congruence | `proposition_IV_5_10` | [`Section5.lean`](TomDieck/ChapterIV/Section5.lean) |
| p. 257, the numbers `n(H, K)` | `congruenceCoeff_IV_5_lie` | [`Section5Lie.lean`](TomDieck/ChapterIV/Section5Lie.lean) |
| (5.6) congruences for `χ(X^K)` | `display_IV_5_6` | [`Section5Lie.lean`](TomDieck/ChapterIV/Section5Lie.lean) |
| (5.7) Theorem | `theorem_IV_5_7_lie` | [`Section5Lie.lean`](TomDieck/ChapterIV/Section5Lie.lean) |
| (5.8) Proposition | `proposition_IV_5_8` | [`Section5Lie.lean`](TomDieck/ChapterIV/Section5Lie.lean) |
| (5.11), Exercise 1, `N SO(2) = O(2)`, `N O(2) = O(2)`, `N D_n = D_{2n}` for `n ≥ 3`; `NZ_n/Z_n` is infinite; pole types of finite subgroups | `exercise_IV_5_11_1`, `exercise_IV_5_11_1_cyclic`, `exercise_IV_5_11_1_types` | [`Section5Exercises.lean`](TomDieck/ChapterIV/Section5Exercises.lean) |
| (5.11), Exercise 1, the list of the closed subgroups, `I ≅ A(5)`, `O ≅ S(4)`, `T ≅ A(4)`, the normalizers of `D₂`, `A(4)`, `S(4)`, `A(5)` | `exercise_IV_5_11_1_list`, `exercise_IV_5_11_1_finite`, `exercise_IV_5_11_1_normalizers` | [`Section5ExercisesRotations.lean`](TomDieck/ChapterIV/Section5ExercisesRotations.lean) |
| (5.11), Exercise 2 | `exercise_IV_5_11_2_classes`, `exercise_IV_5_11_2`, `exercise_IV_5_11_2_continuity` | [`Section5ExercisesRotations.lean`](TomDieck/ChapterIV/Section5ExercisesRotations.lean) |
| (5.11), Exercise 3 | `exercise_IV_5_11_3_cyclic`, `exercise_IV_5_11_3_dihedral`, `exercise_IV_5_11_3_tetrahedral`, `exercise_IV_5_11_3_octahedral`, `exercise_IV_5_11_3_icosahedral` | [`Section5Exercises.lean`](TomDieck/ChapterIV/Section5Exercises.lean) |
| (5.11), Exercise 4 | `exercise_IV_5_11_4_elements`, `exercise_IV_5_11_4`, `exercise_IV_5_11_4_perfect`, `exercise_IV_5_11_4_values` | [`Section5ExercisesRotations.lean`](TomDieck/ChapterIV/Section5ExercisesRotations.lean) |
| (5.11), Exercise 5 | `exercise_IV_5_11_5`, `exercise_IV_5_11_5_image` | [`Section5ExercisesRotations.lean`](TomDieck/ChapterIV/Section5ExercisesRotations.lean) |
| (6.1) | `theorem_I_5_11` (the book quotes it from I(5.11)) | [`Section5.lean`](TomDieck/ChapterI/Section5.lean) |
| (6.2) Proposition | `proposition_IV_6_2` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.3) Proposition | `proposition_IV_6_3` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.4) Theorem | `theorem_IV_6_4`, `theorem_IV_6_4_unitary` | [`Section6Jordan.lean`](TomDieck/ChapterIV/Section6Jordan.lean) |
| (6.6) Theorem (Borel–de Siebenthal) | `theorem_IV_6_6`, `theorem_IV_6_6_normalizer` | [`Section6MaximalRank.lean`](TomDieck/ChapterIV/Section6MaximalRank.lean) |
| p. 263, solvable groups | `solvable_iff`, `solvable_iff_isSolvable`, `solvable_iff_of_exact`, `solvable_iff_torus_extension` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.7) Proposition | `proposition_IV_6_7_i` to `proposition_IV_6_7_vi` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.8) Theorem | `theorem_IV_6_8` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.9) Theorem | `theorem_IV_6_9`; steps of the proof: `theorem_IV_6_9_bddAbove`, `theorem_IV_6_9_finite` | [`Section6WeylGroups.lean`](TomDieck/ChapterIV/Section6WeylGroups.lean) |
| (6.9), p. 265, a bound for `F(G)` in terms of `\|G/G₀\|` and `dim G` | `theorem_IV_6_9_bddAbove_uniform` | [`Section6UniformBounds.lean`](TomDieck/ChapterIV/Section6UniformBounds.lean) |
| (6.10) | `display_IV_6_10`, `display_IV_6_10_finite` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.11) | `display_IV_6_11` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (6.12) | `display_IV_6_12` | [`Section6WeylGroups.lean`](TomDieck/ChapterIV/Section6WeylGroups.lean) |
| (6.13) Proposition | `proposition_IV_6_13` | [`Section6TorusNormalizers.lean`](TomDieck/ChapterIV/Section6TorusNormalizers.lean) |
| (6.14) Proposition | `proposition_IV_6_14` | [`Section6WeylGroups.lean`](TomDieck/ChapterIV/Section6WeylGroups.lean) |
| (6.15) Proposition, and p. 255, `C(G)/A(G)` has bounded exponent | `proposition_IV_6_15_lie` | [`Section6Cokernel.lean`](TomDieck/ChapterIV/Section6Cokernel.lean) |
| (6.15) Proposition, finite `G`, with the ring of finite `G`-sets | `proposition_IV_6_15` | [`Section6.lean`](TomDieck/ChapterIV/Section6.lean) |
| (7.1) Proposition | `proposition_IV_7_1` | [`Section7.lean`](TomDieck/ChapterIV/Section7.lean) |
| (7.6) Proposition | `proposition_IV_7_6` | [`Section7.lean`](TomDieck/ChapterIV/Section7.lean) |
| (7.7) Proposition (Dress) | `proposition_IV_7_7` | [`Section7.lean`](TomDieck/ChapterIV/Section7.lean) |
| p. 267, idempotents of `A(G)` | `isIdempotentElem_IV_7` | [`Section7Lie.lean`](TomDieck/ChapterIV/Section7Lie.lean) |
| (7.1) Proposition | `proposition_IV_7_1_lie` | [`Section7Lie.lean`](TomDieck/ChapterIV/Section7Lie.lean) |
| (7.2) Proposition | `proposition_IV_7_2` | [`Section7Lie.lean`](TomDieck/ChapterIV/Section7Lie.lean) |
| (7.3) Proposition | `proposition_IV_7_3` | [`Section7Lie.lean`](TomDieck/ChapterIV/Section7Lie.lean) |
| p. 267, the closed quotient map `q` | `quotientMap_IV_7` | [`Section7Components.lean`](TomDieck/ChapterIV/Section7Components.lean) |
| (7.4) Proposition | `proposition_IV_7_4` | [`Section7Components.lean`](TomDieck/ChapterIV/Section7Components.lean) |
| (7.5) Theorem | `theorem_IV_7_5` | [`Section7Components.lean`](TomDieck/ChapterIV/Section7Components.lean) |
| (7.7) Proposition (Dress) | `proposition_IV_7_7_lie` | [`Section7Lie.lean`](TomDieck/ChapterIV/Section7Lie.lean) |
| pp. 268–269, `e(U)`, `S(U)`, components, compact Lie `G` | `existsUnique_idempotent_IV_7`, `mark_eq_one_iff_IV_7`, `isIndecomposableIdempotent_iff_IV_7`, `idempotents_IV_7` | [`Section7IdempotentsLie.lean`](TomDieck/ChapterIV/Section7IdempotentsLie.lean) |
| p. 269, `U(H)` and `e_H`, compact Lie `G` | `perfectIdempotent_IV_7`, `indecomposableIdempotents_IV_7`, `isolated_iff_IV_7`, `limit_conjugate_IV_7` | [`Section7IdempotentsLie.lean`](TomDieck/ChapterIV/Section7IdempotentsLie.lean) |
| (7.6) for compact Lie groups with finitely many classes of perfect subgroups | `proposition_IV_7_6_lie`, `discreteTopology_perfectClasses_IV_7` | [`Section7IdempotentsLie.lean`](TomDieck/ChapterIV/Section7IdempotentsLie.lean) |
| p. 269, `[X]` is idempotent if every `X^H` is empty or contractible | `isIdempotentElem_of_IV_7` | [`Section7IdempotentsLie.lean`](TomDieck/ChapterIV/Section7IdempotentsLie.lean) |
| (7.8) Proposition | `proposition_IV_7_8` | [`Section4LieGroups.lean`](TomDieck/ChapterIV/Section4LieGroups.lean) |
| (7.9), Exercise 1 | `exercise_IV_7_9_1_action`, `exercise_IV_7_9_1` | [`Section7Exercises.lean`](TomDieck/ChapterIV/Section7Exercises.lean) |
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
| (8.14), Exercise 1 | `proposition_IV_8_12`, `proposition_IV_8_13` | [`Section8.lean`](TomDieck/ChapterIV/Section8.lean) |
| (8.14), Exercise 2 | `exercise_IV_8_14_2` | [`Section8Exercises.lean`](TomDieck/ChapterIV/Section8Exercises.lean) |
| (8.14), Exercise 3, finite `G` | `exercise_IV_8_14_3`; for finite `G`-sets: `exercise_IV_8_14_3_sets` | [`Section8ExercisesStable.lean`](TomDieck/ChapterIV/Section8ExercisesStable.lean) |
| (8.1)–(8.3), pp. 271–272, the category `Ω(G)`, compact Lie `G` | `display_IV_8_1_lie`, `display_IV_8_2_lie`, `display_IV_8_3_lie` | [`Section8StableOrbitsLie.lean`](TomDieck/ChapterIV/Section8StableOrbitsLie.lean) |
| (8.4) Proposition, p. 273, the basis of diagrams `G/H ← G/L → G/K`, compact Lie `G` | `proposition_IV_8_4_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.5), pp. 273–274, transfer morphisms, a contravariant functor on `π₀ Or(G)`, compact Lie `G` | `display_IV_8_5_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.6), pp. 273–274, ordinary morphisms, a covariant functor on `π₀ Or(G)`, compact Lie `G` | `display_IV_8_6_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.7), pp. 273–274, a diagram is `α^!` followed by `β`, compact Lie `G` | `display_IV_8_7_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.8) Remark, p. 274, the duality `Ω(G) ≅ Ω(G)ᵒᵖ`, compact Lie `G` | `remark_IV_8_8_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| pp. 274–275, Mackey functors, `M^*` and `M_*`, compact Lie `G` | `definition_IV_8_mackey_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| p. 274, Mackey functors with values in an abelian category, compact Lie `G` | `definition_IV_8_mackey_abelian`, `definition_IV_8_mackey_abelian_hom`, `definition_IV_8_mackey_abelian_modules` | [`Section8AbelianMackey.lean`](TomDieck/ChapterIV/Section8AbelianMackey.lean) |
| p. 274, the abelian category of these Mackey functors, exact sequences | `abelian_IV_8_mackey`, `abelian_IV_8_mackey_exact` | [`Section8AbelianMackey.lean`](TomDieck/ChapterIV/Section8AbelianMackey.lean) |
| p. 274, change of the abelian category; the opposite category and the duality (8.8) | `mackey_IV_8_abelian_target`, `remark_IV_8_8_abelian` | [`Section8AbelianMackey.lean`](TomDieck/ChapterIV/Section8AbelianMackey.lean) |
| (8.9), p. 275, pairings of Mackey functors; Green functors, compact Lie `G` | `definition_IV_8_9_lie`, `definition_IV_8_green_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| p. 275, `β^*` by pullback and `α_*` by composition, compact Lie `G` | `display_IV_8_10_basic_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.10) Proposition, p. 276, the universal Green functor, compact Lie `G` | `proposition_IV_8_10_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| pp. 275–276, `U(G; G/H) ≅ U(H)` as rings, `β^*[X] = [X']`, `α_*[X] = [X'']`, compact Lie `G` | `proposition_IV_8_10_iso_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.11) Proposition, p. 277, `δ` is a ring homomorphism, compact Lie `G` | `proposition_IV_8_11_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.12) Proposition, p. 277, every Mackey functor is a `U`-module, compact Lie `G` | `proposition_IV_8_12_lie`, `proposition_IV_8_12_modules_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.12) Proposition, p. 277, for Mackey functors with values in an abelian category | `proposition_IV_8_12_abelian`, `proposition_IV_8_12_abelian_natural`, `proposition_IV_8_12_abelian_hom` | [`Section8AbelianMackey.lean`](TomDieck/ChapterIV/Section8AbelianMackey.lean) |
| (8.13) Proposition, p. 277, the natural transformation `h`, compact Lie `G` | `proposition_IV_8_13_lie`, `proposition_IV_8_13_universal_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.14), Exercise 1, p. 278, compact Lie `G` | `proposition_IV_8_12_lie`, `proposition_IV_8_13_lie` | [`Section8InductionLie.lean`](TomDieck/ChapterIV/Section8InductionLie.lean) |
| (8.14), Exercise 3, p. 278, compact Lie `G` | `exercise_IV_8_14_3_lie`, `exercise_IV_8_14_3_kernel_lie`, `exercise_IV_8_14_3_finite_lie` | [`Section8StableOrbitsLie.lean`](TomDieck/ChapterIV/Section8StableOrbitsLie.lean) |
| (8.14), Exercise 4, finite groups | `exercise_IV_8_14_4_universal`, `exercise_IV_8_14_4_basis` | [`Section8Exercises.lean`](TomDieck/ChapterIV/Section8Exercises.lean) |
| (8.14), Exercise 4, p. 278; compact Lie groups | `exercise_IV_8_14_4_universal_lie`, `exercise_IV_8_14_4_basis_lie`, `exercise_IV_8_14_4_retracts_lie` | [`Section8ExercisesLie.lean`](TomDieck/ChapterIV/Section8ExercisesLie.lean) |
| (8.14), Exercise 5, finite groups | `exercise_IV_8_14_5`, `exercise_IV_8_14_5_factorization` | [`Section8Exercises.lean`](TomDieck/ChapterIV/Section8Exercises.lean) |
| (8.14), Exercise 5, p. 278; compact Lie groups | `exercise_IV_8_14_5_lie`, `exercise_IV_8_14_5_factorization_lie` | [`Section8ExercisesLie.lean`](TomDieck/ChapterIV/Section8ExercisesLie.lean) |
| (8.14), Exercise 6, finite groups | `exercise_IV_8_14_6`, `exercise_IV_8_14_6_bundle` | [`Section8Exercises.lean`](TomDieck/ChapterIV/Section8Exercises.lean) |
| (8.14), Exercise 6, p. 278; compact Lie groups | `exercise_IV_8_14_6_lie`, `exercise_IV_8_14_6_bundle_lie` | [`Section8ExercisesLie.lean`](TomDieck/ChapterIV/Section8ExercisesLie.lean) |
| (8.14), Exercise 7, finite groups | `exercise_IV_8_14_7`, `exercise_IV_8_14_7_bundles`, `exercise_IV_8_14_7_induction` | [`Section8ExercisesStable.lean`](TomDieck/ChapterIV/Section8ExercisesStable.lean) |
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
| (10.3) Proposition for `h_*F₁, F₂` | `proposition_IV_10_3_homology` (setting: `familyPair_IV_10`, `value_IV_10_point`) | [`Section10Families.lean`](TomDieck/ChapterIV/Section10Families.lean) |
| (10.3) for cohomology theories, `q(H, p)` and `q(H, 0)` | `value_IV_10_point_cohomology`, `proposition_IV_10_3_cohomology`, `proposition_IV_10_3_cohomology_rational` | [`Section10Cohomology.lean`](TomDieck/ChapterIV/Section10Cohomology.lean) |
| pp. 285–286, (10.1), (10.2), homology theories with transfers, compact Lie `G` | `display_IV_10_1_lie`, `display_IV_10_2_lie` (structure `TopComb.GHomologyTheory.OrbitTransfers`) | [`Section10FamiliesLie.lean`](TomDieck/ChapterIV/Section10FamiliesLie.lean) |
| (10.3) Proposition, compact Lie `G`, `p` prime or `0` | `proposition_IV_10_3_lie`, `recall_IV_10_3_lie` | [`Section10FamiliesLie.lean`](TomDieck/ChapterIV/Section10FamiliesLie.lean) |
| (10.3) for cohomology theories, compact Lie `G` | `proposition_IV_10_3_cohomology_lie` | [`Section10FamiliesLie.lean`](TomDieck/ChapterIV/Section10FamiliesLie.lean) |
| (10.3), the compatibility of the actions of `A(G)` and `A(U)` | `remark_IV_10_3_compatibility_lie` | [`Section10FamiliesLie.lean`](TomDieck/ChapterIV/Section10FamiliesLie.lean) |
| p. 285, the restriction in stable equivariant homotopy is induced by the transfer map of `G/K → G/U`, compact Lie `G` | `display_IV_10_restriction_lie` | [`Section10TransfersLie.lean`](TomDieck/ChapterIV/Section10TransfersLie.lean) |
| (10.1), (10.2) for stable equivariant homotopy, compact Lie `G` | `display_IV_10_1_stable_lie`, `display_IV_10_2_stable_lie` | [`Section10TransfersLie.lean`](TomDieck/ChapterIV/Section10TransfersLie.lean) |
| (10.3) for stable equivariant homotopy, compact Lie `G` | `proposition_IV_10_3_stable_lie`, `proposition_IV_10_3_stableHomotopy_lie` | [`Section10TransfersLie.lean`](TomDieck/ChapterIV/Section10TransfersLie.lean) |
| (10.3) for stable homology and cohomology theories, compact Lie `G` | `proposition_IV_10_3_theories_lie`, `proposition_IV_10_3_cohomologyTheories_lie` | [`Section10TransfersLie.lean`](TomDieck/ChapterIV/Section10TransfersLie.lean) |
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
| (10.16) The maps `r_H` for `h_*F_H, F'_H`; comparison with the algebraic quotients | `display_IV_10_16_homology`, `comparison_IV_10_16` | [`Section10Families.lean`](TomDieck/ChapterIV/Section10Families.lean) |
| (10.17) Proposition (i), (ii), (iii) for `h_*F_H, F'_H` | `proposition_IV_10_17_i_homology`, `proposition_IV_10_17_ii_homology`, `proposition_IV_10_17_iii_homology` | [`Section10Families.lean`](TomDieck/ChapterIV/Section10Families.lean) |
| (10.3), (10.16), (10.17) for `q(H, 0)` | `primeIdeal_IV_10_zero`, `proposition_IV_10_3_rational`, `display_IV_10_16_rational`, `proposition_IV_10_17_i_rational`, `proposition_IV_10_17_ii_rational`, `proposition_IV_10_17_iii_rational` | [`Section10Rational.lean`](TomDieck/ChapterIV/Section10Rational.lean) |
| (10.16), (10.17) for cohomology theories | `block_IV_10_cohomology`, `display_IV_10_16_cohomology`, `proposition_IV_10_17_i_cohomology`, `proposition_IV_10_17_ii_cohomology`, `proposition_IV_10_17_iii_cohomology`, `proposition_IV_10_17_iii_cohomology_rational` | [`Section10Cohomology.lean`](TomDieck/ChapterIV/Section10Cohomology.lean) |
| (10.18) Cartan and p-regular subgroups for finite groups | `definition_IV_10_18` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.19) Finiteness of Cartan classes for compact Lie groups | `proposition_IV_10_19`, `proposition_IV_10_19_finite`, `proposition_IV_10_19_central`, `proposition_IV_10_19_connected` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.20) Support of the representation ring | `proposition_IV_10_20`, `proposition_IV_10_20_zero` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.21) Splitting in degree zero, naturality and support | `corollary_IV_10_21_module`, `corollary_IV_10_21`, `corollary_IV_10_21_natural`, `corollary_IV_10_21_factor` | [`Section10Cartan.lean`](TomDieck/ChapterIV/Section10Cartan.lean) |
| (10.21) Compact Hausdorff G-spaces, splitting and naturality | `corollary_IV_10_21_continuous`, `corollary_IV_10_21_continuous_natural` | [`Section10Continuous.lean`](TomDieck/ChapterIV/Section10Continuous.lean) |
| (10.21) Local vector bundles, comparison with equivariant retracts and the K⁰ ring | `atlas_retract_IV_10_21`, `retract_atlas_IV_10_21`, `bundle_equivalence_IV_10_21`, `bundle_ring_IV_10_21` | [`Section10Bundle.lean`](TomDieck/ChapterIV/Section10Bundle.lean) |
| (10.21) Equivariant embedding, retraction and continuity on vector bundle total spaces | `vector_bundle_retract_IV_10_21`, `vector_bundle_maps_IV_10_21` | [`Section10Bundle.lean`](TomDieck/ChapterIV/Section10Bundle.lean) |
| (10.21) Splitting, naturality and homotopy invariance for locally trivial bundles | `corollary_IV_10_21_local`, `corollary_IV_10_21_local_natural`, `homotopy_IV_10_21_local` | [`Section10Bundle.lean`](TomDieck/ChapterIV/Section10Bundle.lean) |
| (10.21) Continuous bundle model, finite averaging, normal form, comparison and homotopy invariance | `averaging_IV_10_21`, `normal_form_IV_10_21`, `comparison_IV_10_21`, `homotopy_IV_10_21` | [`Section10Continuous.lean`](TomDieck/ChapterIV/Section10Continuous.lean) |
| (10.21) for `K_G^{-n}(X, A)` | `definition_IV_10_21_degrees`, `functor_IV_10_21_degrees`, `degree_zero_IV_10_21`, `corollary_IV_10_21_degrees`, `corollary_IV_10_21_degrees_space`, `corollary_IV_10_21_degrees_natural`, `corollary_IV_10_21_linear_natural` | [`Section10Degrees.lean`](TomDieck/ChapterIV/Section10Degrees.lean) |
| (10.21), exact sequences of `K_G^{-n}(X, A)` | `exact_IV_10_22_10`, `long_exact_sequence_IV_10_21`, `boundary_natural_IV_10_21` | [`Section10KTheory.lean`](TomDieck/ChapterIV/Section10KTheory.lean) |
| (10.21), periodicity for trivial actions | `periodicity_IV_10_21_trivial` | [`Section10KTheory.lean`](TomDieck/ChapterIV/Section10KTheory.lean) |
| (10.21), product theorem `K_G(X) ⊗ K(S²) ≅ K_G(X × S²)`, finite `G` | `bott_class_IV_10_21`, `product_IV_10_21`, `product_IV_10_21_basis`, `product_IV_10_21_natural` | [`Section10Periodicity.lean`](TomDieck/ChapterIV/Section10Periodicity.lean) |
| (10.21), periodicity of `K_G^{-n}(X, A)`, finite `G` | `periodicity_IV_10_21_reduced`, `periodicity_IV_10_21`, `periodicity_IV_10_21_natural`, `periodicity_IV_10_21_boundary` | [`Section10Periodicity.lean`](TomDieck/ChapterIV/Section10Periodicity.lean) |
| (10.21), the groups `K_G^m(X, A)`, `m ∈ ℤ`, exact sequences | `definition_IV_10_21_integral`, `periodicity_IV_10_21_integral`, `long_exact_sequence_IV_10_21_integral`, `boundary_periodicity_IV_10_21_integral`, `six_term_sequence_IV_10_21`, `natural_IV_10_21_integral` | [`Section10Periodicity.lean`](TomDieck/ChapterIV/Section10Periodicity.lean) |
| (10.21) for `K_G^m(X, A)`, `m ∈ ℤ` | `corollary_IV_10_21_integral`, `corollary_IV_10_21_integral_natural` | [`Section10Periodicity.lean`](TomDieck/ChapterIV/Section10Periodicity.lean) |
| p. 291, Bott class and Euler class of a complex representation, finite `G` | `bott_class_IV_10_thom`, `bott_class_IV_10_projective`, `euler_class_IV_10_thom`, `euler_class_IV_10_22_7`, `unitary_model_IV_10` | [`Section10Thom.lean`](TomDieck/ChapterIV/Section10Thom.lean) |
| p. 291, Thom isomorphism `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)`, finite `G` | `thom_isomorphism_IV_10`, `thom_isomorphism_IV_10_linear`, `thom_isomorphism_IV_10_natural`, `thom_isomorphism_IV_10_space` | [`Section10Thom.lean`](TomDieck/ChapterIV/Section10Thom.lean) |
| p. 291, Thom isomorphism for pairs in the degrees `m ∈ ℤ`, finite `G` | `thom_isomorphism_IV_10_degrees`, `thom_isomorphism_IV_10_integral`, `thom_isomorphism_IV_10_integral_natural` | [`Section10Thom.lean`](TomDieck/ChapterIV/Section10Thom.lean) |
| (10.18) Cartan and `p`-regular Cartan subgroups, compact Lie groups | `definition_IV_10_18_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| p. 291, the subgroup `H_p` and the ideals `q(H_p, p) = q(H, p)`, compact Lie groups | `residual_IV_10_lie`, `residual_primeIdeal_IV_10_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| (10.20) Proposition, compact Lie groups | `proposition_IV_10_20_lie`, `proposition_IV_10_20_weyl_lie`, `proposition_IV_10_20_general_lie`, `proposition_IV_10_20_zero_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| (10.20), examples for the condition on the Weyl group | `example_IV_10_20_trivial_lie`, `example_IV_10_20_dihedral_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| (10.21) Corollary in degree zero, compact Lie groups | `corollary_IV_10_21_lie`, `corollary_IV_10_21_module_lie`, `corollary_IV_10_21_natural_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| (10.21), nonzero factors, compact Lie groups | `corollary_IV_10_21_factor_lie`, `example_IV_10_21_factor_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| p. 291, the ring `K_G(X)` for compact Lie groups: equivariant vector bundles, normal form, homotopy invariance | `equivariantK_IV_10_lie`, `normal_form_IV_10_21_lie`, `homotopy_IV_10_21_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| (10.20), (10.21), comparison with the statements for finite groups | `comparison_IV_10_21_lie` | [`Section10KTheoryLie.lean`](TomDieck/ChapterIV/Section10KTheoryLie.lean) |
| p. 291, the Bott classes are natural and multiplicative, `b_V × b_U = b_{U ⊕ V}`, finite `G` | `bott_class_IV_10_natural`, `bott_class_IV_10_prod`, `bott_class_IV_10_innerProduct`, `bott_class_IV_10_restriction`, `thom_isomorphism_IV_10_prod` | [`Section10Stable.lean`](TomDieck/ChapterIV/Section10Stable.lean) |
| p. 291, `K_G` as a stable equivariant cohomology theory graded over `R(G) × ℤ`, finite `G` | `stable_theory_IV_10`, `stable_theory_IV_10_groups`, `stable_theory_IV_10_suspension`, `stable_theory_IV_10_pairs`, `stable_theory_IV_10_compact` | [`Section10Stable.lean`](TomDieck/ChapterIV/Section10Stable.lean) |
| p. 291, products `K̃_G^{-m}(X) × K̃_G^{-n}(Y) → K̃_G^{-m-n}(X ∧ Y)`, compatibility with the Thom isomorphisms, finite `G` | `reduced_product_IV_10_21`, `reduced_product_IV_10_21_degrees`, `reduced_product_IV_10_21_thom` | [`Section10Products.lean`](TomDieck/ChapterIV/Section10Products.lean) |
| p. 291, products `K_G^m(X, A) × K_G^n(Y, B) → K_G^{m+n}(X × Y, X × B ∪ A × Y)`, `m, n ∈ ℤ`, finite `G` | `product_IV_10_21_integral`, `product_IV_10_21_integral_reduced`, `product_IV_10_21_integral_natural`, `product_IV_10_21_integral_assoc`, `product_IV_10_21_integral_comm`, `product_IV_10_21_integral_periodicity`, `product_IV_10_21_integral_boundary` | [`Section10Products.lean`](TomDieck/ChapterIV/Section10Products.lean) |
| p. 291, the graded ring `K_G^*(X)` and the graded module `K_G^*(X, A)`, finite `G` | `internal_product_IV_10_21`, `internal_product_IV_10_21_apply`, `internal_product_IV_10_21_boundary`, `graded_module_IV_10_21`, `graded_ring_IV_10_21`, `graded_ring_IV_10_21_zero`, `graded_ring_IV_10_21_pullback`, `graded_ring_IV_10_21_bott` | [`Section10Products.lean`](TomDieck/ChapterIV/Section10Products.lean) |
| p. 291, `K_G^*(pt) = R(G)[b, b⁻¹]`, finite `G` | `point_ring_IV_10_21`, `point_ring_IV_10_21_degrees` | [`Section10Products.lean`](TomDieck/ChapterIV/Section10Products.lean) |
| (10.21), p. 291, isomorphism of graded rings, finite `G` | `corollary_IV_10_21_graded`, `corollary_IV_10_21_graded_mk`, `corollary_IV_10_21_graded_components`, `corollary_IV_10_21_graded_natural`, `localization_IV_10_21_graded` | [`Section10Products.lean`](TomDieck/ChapterIV/Section10Products.lean) |
| p. 291 and II.(9.16), Exercise 5, the transfer of `K_G` as a stable theory and the transfer of bundles, finite `G` | `transfer_IV_10_bundles` | [`Section10Products.lean`](TomDieck/ChapterIV/Section10Products.lean) |
| (10.22), Exercise 1, finite `G` | `exercise_IV_10_22_1`, `exercise_IV_10_22_1_rational` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 2, finite `G` | `exercise_IV_10_22_2` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 3, finite `G` | `exercise_IV_10_22_3` | [`Section10Families.lean`](TomDieck/ChapterIV/Section10Families.lean) |
| (10.22), Exercise 4, finite `G` | `exercise_IV_10_22_4` | [`Section10Families.lean`](TomDieck/ChapterIV/Section10Families.lean) |
| (10.22), Exercise 4, `q(H, 0)` and cohomology, finite `G` | `exercise_IV_10_22_4_rational`, `exercise_IV_10_22_4_cohomology` | [`Section10Rational.lean`](TomDieck/ChapterIV/Section10Rational.lean), [`Section10Cohomology.lean`](TomDieck/ChapterIV/Section10Cohomology.lean) |
| (10.22), Exercise 5, finite `G` | `exercise_IV_10_22_5`, `exercise_IV_10_22_5_natural` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 6, finite `G` | `exercise_IV_10_22_6`, `exercise_IV_10_22_6_unique` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 6, for `K_G^m(X)`, finite `G` | `exercise_IV_10_22_6_stable`, `exercise_IV_10_22_6_character` | [`Section10Stable.lean`](TomDieck/ChapterIV/Section10Stable.lean) |
| (10.22), Exercise 7 | `exercise_IV_10_22_7` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 8 | `exercise_IV_10_22_8_ring`, `exercise_IV_10_22_8`, `exercise_IV_10_22_8_subgroup`, `exercise_IV_10_22_8_action`, `exercise_IV_10_22_8_kernel` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 9, finite `G` | `exercise_IV_10_22_9`, `exercise_IV_10_22_9_iff` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 10, finite `G`-sets | `exercise_IV_10_22_10`, `exercise_IV_10_22_10_order` | [`Section10Exercises.lean`](TomDieck/ChapterIV/Section10Exercises.lean) |
| (10.22), Exercise 10, for compact Hausdorff `G`-spaces and finite `G`-complexes, finite `G` | `exercise_IV_10_22_10_compact`, `exercise_IV_10_22_10_complex`, `exercise_IV_10_22_10_action`, `exercise_IV_10_22_10_trivial`, `exercise_IV_10_22_10_complexK` | [`Section10KTheory.lean`](TomDieck/ChapterIV/Section10KTheory.lean) |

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

**Chapter I, (1.24), p. 8 (encoding).** `Homeo(X)` is `TopComb.CompactOpenHomeo X` with the topology induced
from `C(X, X)`, as in (1.21) and (1.22). The statement of (1.24) contains the description of this topology by
the subbasis of the sets `{f | f(K) ⊆ U}`. The book cites N. Bourbaki for the proof. The proof in the library:
if `C` is an open neighbourhood of `f₀⁻¹(y)` with compact closure in `U`, `V` a connected open neighbourhood
of `y` with closure in `f₀(C)`, and `f` is so near to `f₀` that `f` maps the boundary of `C` into the
complement of the closure of `V` and `f₀⁻¹(y)` into `V`, then `f⁻¹(V) ⊆ C`.

**Chapter I, p. 8, the remark before (1.24) (more explicit).** The book states that there are locally compact
spaces `X` for which `f ↦ f⁻¹` is not continuous, without an example. `remark_I_1_24` uses the disjoint union
of a convergent sequence and an infinite discrete space, which is a locally compact Hausdorff space.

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

**Chapter I, (1.25) Exercise 1, p. 8 (reading).** "Prove or disprove" the homeomorphism of `K\(G/H)`
and `(K\G)/H`: it is proved for arbitrary subgroups `H`, `K` of a topological group.

**Chapter I, (1.25) Exercise 6, p. 9 (reading).** The question whether the Hausdorff property is
needed is answered by an example: the trivial subgroup of `S₃` with the indiscrete topology.

**Chapter I, (1.25) Exercise 13, p. 9 (reading, more general).** "When are `𝒪(λ₁)` and `𝒪(λ₂)`
equal?" is answered by `ℤ λ₁ + ℤ = ℤ λ₂ + ℤ`, with the explicit forms for irrational and rational
numbers. In the last part the topology is defined by all functions `f_λ`, `λ ∈ ℝ`; it has no
countable neighbourhood base at `0` either.

**Chapter I, (1.25) Exercise 15, p. 9 (encoding).** A compact Lie group is a compact group with
`IsFiniteDimRealLieGroup`. The conjugacy classes of closed subgroups are the elements of `OrbitType
G` with a closed representative.

**Chapter I, (2.19) Exercises 3, 5 and 8, pp. 19–20 (encoding, reading).** `ℤ/m` is `Multiplicative
(ZMod m)`, and `ℤ/2` is `ℤˣ` in Exercise 8. The number `c` in Exercise 5 is `|G : H K|`. In Exercise
8 the integer `n` corresponds to the translation `x ↦ x + 2n`.

**Chapter I, (2.19) Exercise 9, p. 20 (restricted, more general).** The fixed points in the
Grassmannian are described as the `k`-dimensional subrepresentations, for any group and any field.
The topology of the fixed point set and its description by the isotypical decomposition are not
treated.

**Chapter I, (2.19) Exercises 10 and 11, p. 20 (encoding).** `T(n)` is `(S¹)ⁿ`, embedded by
`TauCeti.unitaryTorusHom`. `SPⁿ(X)` is `TopComb.SymmetricProduct (Fin n) X`, the orbit space of the
permutation action on `Xⁿ`.

**Chapter I, (2.19) Exercise 11 (i), p. 20 (reading).** The fundamental domain is `D = {x ∈ N | x₁ ≥
… ≥ xₙ ≥ x₁ - 1}`, which is a simplex. The book prints the conditions `x₁ ≥ … ≥ xₙ₋₁ ≥ 0`; for `n =
2` they describe the half-line `{(x, -x) | x ≥ 0}`, which contains the equivalent points `(0, 0)`
and `(1, -1)`.

**Chapter I, (2.19) Exercise 11 (i), p. 20 (encoding).** `Γ` is the group of the transformations `x ↦ (x_{σ i} + mᵢ)ᵢ`; its
description as a semidirect product is not stated separately. "Trivial" means that there is a homeomorphism `SPⁿ(S¹) ≅ S¹ × F`
over `S¹`, for `n ≥ 1`. The Möbius band is the quotient of `[0, 1] × [-1, 1]` in which `(0, y)` is identified with `(1, -y)`.

**Chapter I, (2.19) Exercise 14, p. 21 (encoding).** The space is that of the orthogonal complex
structures `J ∈ O(2n)`, `J² = -1`, with the action by conjugation. The coordinates of `ℝ²ⁿ` are
indexed by two copies of `{1, …, n}`.

**Chapter I, (2.19) Exercise 15, p. 21 (reading, restricted).** "Linearly dependent" means:
dependent and not both zero. For `x = y = 0` the isotropy group is `O(n)`; this is part of the
statement. The orbit space is described for `n ≥ 2`.

**Chapter I, (2.19) Exercise 16, p. 21 (encoding).** Hyperbolic space is the sheet `Hⁿ` of the hyperboloid, and `Bⁿ` with the metric
`4 ⟨u, v⟩/(1 - |p|²)²` is its Poincaré model. In the statements on `Sⁿ` the group is `O(n + 1, 1)⁺`. The tangent space of the
quadric at `[x]` is described by the vectors `u` with `b(x, u) = 0`, modulo the multiples of `x`.

**Chapter I, (2.19) Exercise 16, p. 21.** `O(n + 1, 1)⁺` acts by conformal automorphisms of `Sⁿ`, faithfully for `n ≥ 1`.
That these are all the conformal automorphisms for `n ≥ 2` is `exercise_I_2_19_16_automorphisms`.

**I(2.19) Exercise 16, p. 21, all conformal automorphisms (reading, encoding).** The statement is read for `n
≥ 2` in `O(n + 1, 1)⁺` acting on `Sⁿ`: each diffeomorphism of `S¹` is conformal. A conformal automorphism is a
diffeomorphism of class `C^∞` whose derivative multiplies the round metric by a positive function;
orientation-reversing maps are included. By `exercise_I_2_19_16_automorphisms_differentiable`, bijections of
class `C³` suffice. The book states the fact without a proof. The proof passes to stereographic coordinates
from `e` and `f(e)`, where the map is an injective conformal map between Euclidean spaces. It is a similarity
by Liouville's theorem for `n ≥ 3`, and because injective entire functions are affine for `n = 2`.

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

**Chapter I, (3.25) Exercise 1, p. 30 (encoding).** The class of `a ∈ NH` corresponds to `g H ↦ g
a⁻¹ H`, so that the bijection is a homomorphism.

**Chapter I, (3.25) Exercise 2, p. 30 (more general).** The periods are an arbitrary basis of `ℂ`
over `ℝ`, and the values lie in an arbitrary topological space.

**Chapter I, (3.25) Exercises 4, 5, 8 and 10, p. 30 (encoding).** The group `ℤ` is `Multiplicative
ℤ`, `ℤ/2` is `ℤˣ`, and the torus `ℝ²/ℤ²` is `UnitAddCircle × UnitAddCircle`.

**Chapter I, (3.25) Exercise 15, p. 30 (more general).** The set `A` need not be closed.

**Chapter I, (3.25) Exercise 17, p. 31 (encoding, restricted).** Both actions are written from the
left. The question why this is a special case of (3.4) has no counterpart in Lean.

**Chapter I, (3.25) Exercise 18, p. 31 (reading, more general).** The property for metric spaces is
"separable metrizable". For paracompact spaces the Hausdorff property is not needed.

**Chapter I, (3.25) Exercise 20 (i), p. 31 (more general, reading).** `M` need not be connected. It is a Hausdorff manifold without
boundary with a countable basis.

**Chapter I, (3.25) Exercise 24, p. 31 (more general, restricted).** `G` is any topological group
and `K` a compact subgroup; the statement on discrete subgroups holds for closed subgroups. The
example of `PSL(2, ℝ)` on the upper half plane is included. The statement on maximal compact
subgroups, cited from Hochschild, and the example `SO(n, 1)⁺/SO(n)` are not.

**Chapter I, (3.25) Exercise 25, p. 31 (restricted).** The local compactness of `G` is stated for
nonempty `X`: for empty `X` the hypothesis says nothing about `G`.

**Chapter I, (3.25) Exercise 26, p. 31 (restricted).** The exercise allows a finite number of components. The statement is proved
for connected locally compact spaces and, with any number of components, for spaces in which the closed balls are compact. An
example shows that a condition is needed for several components: on the union of two lines, with the metric `min(|x - y|, 1)`
on each line and distance `1` between them, the isometry group has an isotropy group which is not compact, so that by (3.19)
the action is not proper.

**Chapter I, (3.25) Exercise 27, pp. 31–32 (more general, reading).** The action of the conformal automorphisms of `Sⁿ`, `n ≥ 1`, is
not proper for any topology on this group; for `n = 0` the group is finite. The action of `SL(2, ℂ)` on the Riemann sphere is
continuous and not proper, and `SL(2, ℤ[i])` is discrete and does not act properly.

**Chapter I, (4.14) Exercises 2, 3 and 11, pp. 36–37 (encoding).** Right actions are left actions by
the inverse elements, and `X ×_H Y` is `TopComb.BalancedProduct H X Y`. In Exercise 3 the group `K ⊆
H` is regarded as a subgroup of `H`. In Exercise 11 `X/A` is `TopComb.Collapse A`; for empty `A` a
point is added.

**Chapter I, (4.14) Exercise 5, p. 36 (encoding).** The adjunction is a bijection of the sets of
equivariant maps with the formula `F ↦ (y ↦ F [e, y])`. The continuity of `α` is not used.

**Chapter I, (4.14) Exercise 8, p. 37 (encoding).** The smash product of the spaces `gH ×_H X` over the cosets is the
quotient of `Hom_H(G, X)` in which the functions with a value `x₀` are identified to one point. It is also described as a
quotient of a product of copies of `X` indexed by the right cosets. A comparison with a smash product formed step by step is
not stated.

**Chapter I, (4.14) Exercise 7, pp. 36–37 (more general).** `X` and `Y` need not be Hausdorff spaces.

**Chapter I, (4.14) Exercise 8, p. 37 (reading).** The subgroup `H` of finite index is closed.

**Chapter I, (4.14) Exercise 12, p. 37 (reading).** The exercise asks for conditions; they are those in the statements. `m_H^G X`
carries the topology of pointwise convergence, for any subgroup `H`; for a subgroup of finite index this is the topology of
(4.10).

**Chapter I, (5.1), p. 38, and (5.18) Exercise 4, p. 45 (encoding).** The submanifold `R ⊆ M × M` is a manifold
`N` of a fixed dimension with a smooth embedding `ι : N → M × M` whose image is `R`; `pr₁ : R → M` is
`a ↦ (ι a).1`.

**Chapter I, (5.1), p. 38 (more general).** The statement also gives the dimension `2 dim M - dim R` of `M/R`, and
that `M/R` is a Hausdorff second countable space for the quotient topology. That `R` is closed is
used for the Hausdorff property only; the library version `TopComb.exists_isManifold_quotient` does
not assume it and holds for `C^n` manifolds, `n ≥ 1`.

**Chapter I, (5.2), pp. 38–39.** The manifold `M` is boundaryless and modelled on a
finite-dimensional space, `G` is a finite-dimensional Lie group, and uniqueness is stated as: for
any smooth structure on `M/G` making `M → M/G` a submersion, the identity of `M/G` is smooth in both
directions. This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (5.4), (5.6), (5.13), (5.15), (5.17), pp. 39–44 (reading).** A differentiable `G`-manifold is
a boundaryless Hausdorff second countable smooth manifold with a smooth action. (5.4), and the uniqueness,
the slice representation and the tangential representation in (5.6), do not use second countability.

**Chapter I, (5.6), p. 40 (encoding).** The representation `V` found by the theorem is an orthogonal
representation on some `ℝᵈ`. Uniqueness holds for arbitrary finite-dimensional real representations, up to
isomorphism.

**Chapter I, (5.13), p. 42 (encoding, more general).** "Submanifold which may have components of different
dimension" is `TopComb.IsSmoothSubmanifold`: near each of its points the set is a linear subspace in a
suitable smooth chart. `H` is any subgroup of `G`, not only an isotropy group of `M`.

**Chapter I, (5.15), p. 43 (reading).** The codimension is stated at each point of `M_(U)`, whose
dimension may vary.

**Chapter I, (5.17), p. 44.** `n` is the dimension of the model space of `M`, and "effectively" is
`FaithfulSMul`. The proof uses the action of `G_x` near `x` instead of the induction of the book.

**Chapter I, (5.18) and (9.10), standing hypotheses (encoding).** Manifolds are Hausdorff, second
countable, finite-dimensional and without boundary.

**Chapter I, (5.18) Exercise 1, p. 45 (more general).** The library version
(`TopComb.exists_forall_eq_conj_of_preconnectedSpace`) allows any connected parameter space in place
of `[0, 1]`.

**Chapter I, (5.18) Exercise 2, p. 45 (encoding).** The example is `h(x, t) = t x` on the Lie group
`ℝ`.

**Chapter I, (5.18) Exercise 3, p. 45 (reading).** `ℝ(G/H)` is `MonoidAlgebra ℝ (G ⧸ H)`. For
compact Lie groups the representation is `C(G/H, ℝ)`; it is infinite-dimensional when `G/H` is
infinite.

**Chapter I, (5.18) Exercise 5, p. 45 (encoding).** The `G`-submanifold `M ⊆ V` is an equivariant smooth
embedding `f : M → V`, and `T_x M` is the image of `df_x`. `E` is the total space of the bundle with
the fibres `N_x(M)` and a model fibre `F` of dimension `dim V - dim M`.

**Chapter I, (5.18) Exercise 5, p. 45 (more general).** `M` is neither assumed compact nor closed in `V`. The
tubular neighbourhood lies in any given open neighbourhood of `M`, and its radius is a smooth
invariant positive function on `M`.

**Chapter I, (5.18) Exercise 6, p. 45 (encoding).** The closed subsets are the nonempty ones, as in
the proof of (5.9) on p. 41; since `G/H` is compact they are `NonemptyCompacts (G ⧸ H)`. The
Hausdorff metric is the maximum of the two one-sided distances, while p. 41 uses their sum;
`exercise_I_5_18_6_metric` shows that the two agree up to a factor of 2.

**Chapter I, (5.18) Exercise 7, p. 45 (encoding).** `G` with the conjugation action is the type
synonym `TopComb.ConjugationSpace G`. The statement also gives the isotropy groups and the density
of the principal orbit bundle.

**Chapter I, (5.18) Exercise 9, pp. 45–46 (encoding).** The representation spaces in the hypothesis
are any finite-dimensional normed spaces with a continuous linear action; those in the conclusion
are orthogonal representations on `ℝᵐ`.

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

**Chapter I, (6.6), (6.10), (6.11), (6.13), (6.17), pp. 47–50.** Stated for every topological group
`G` (for (6.10), (6.11), (6.13), (6.17) and Exercises 3 and 5: every group with a topology), where
the book assumes `G` compact Lie. In (6.11), (6.13), (6.17) and Exercise 5, `𝔉` is any set of
subgroups. The hypotheses of (6.6) on `𝔉` are used only for the additional conclusions of
`theorem_I_6_6`: `E(𝔉)` is a Hausdorff space (the members of `𝔉` are closed) and its isotropy groups
belong to `𝔉`, which is the remark `E(𝔉)(𝔉) = E(𝔉)` of p. 50 (`𝔉` is closed under conjugation and
under intersections of two members). The `𝔉`-numerable spaces `X`, `Z` need not be Hausdorff, and
may lie in any universe.
This version is confirmed by the maintainer. Kind: stronger.

**Chapter I, (6.7), (6.8), pp. 47–48.** A point of the join `*_j X_j` (`TopComb.IndexedMilnorJoin X`)
consists of the weights `t_j` (real numbers `≥ 0`, finitely many nonzero, with sum `1`) and of points
`x_j ∈ X_j` for the `j` with `t_j > 0` only. If no `X_j` is empty, this is the set of classes of
tuples `(t_j x_j)` described in the book (`definition_I_6_7_join`); if some `X_j` are empty, the join
is that of the remaining `X_j`. "Coarsest topology" is the greatest element in Mathlib's order of
topologies.
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.10), p. 48.** `E(𝔉)` is formed with all homogeneous spaces `G/H`, `H ∈ 𝔉`, and its
coordinates are numbered from `0`. For another family `(G/H_α)` as in the book, the resulting space
is `G`-homotopy equivalent to `E(𝔉)` (`definition_I_6_10_choice`).
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.14), (6.15), p. 49.** The infinite sequence of homotopies is given by one formula:
the coordinate with index `n` moves to its new index during a time interval depending on `n`. The
normal forms (6.15) are deduced from (6.14), not conversely; the coordinates are numbered from `0`,
so that they have the indices `2n` and `2n + 1`.
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.17), p. 50.** `X * E(𝔉)` is the join of a family with two members
(`TopComb.MilnorJoinPair`). The inclusion `E(𝔉) → X * E(𝔉)` is shown directly to be a `G`-homotopy
equivalence, without the intermediate space `E(𝔉) * X * X * ⋯` and without associativity of the
join.
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter I, (6.18) Exercise 1, p. 50 (more general).** The exercise asks for a proof or a disproof; the join is associative.
The statement is also given for families of any size, and the homeomorphisms are equivariant.

**Chapter I, (6.18) Exercise 2, p. 50 (restricted, encoding).** `X` and `Y` are not empty, because the quotient `CX` of the empty
space is empty while `∅ * Y = Y`. They need not be Hausdorff. The subspace of `CX × CY` is given by an embedding and its image.

**Chapter I, (6.18) Exercise 4, p. 50 (reading).** `G` is a compact Lie group, and `M` is a paracompact Hausdorff manifold, which
may have a boundary.

**Chapter I, (6.18) Exercise 6, p. 50 (reading).** The first statement, that `𝔉 ∩ L` is a closed family, is proved for open families
in place of closed ones (definitions on p. 46). `exercise_I_6_18_6_closed` gives a closed family `𝔉` for the symmetric group `S₄`
and a subgroup `L` of order `4` for which `𝔉 ∩ L` is not closed. The two other statements do not need that `𝔉` is closed.

**Chapter I, (6.18) Exercise 6, p. 50 (restricted, encoding).** In the second and third statement `G` is a compact Lie group and `L`
is closed. `𝔉 ∩ L` is a set of subgroups of the group `L`, and the equality `res_L E(𝔉) = E(𝔉 ∩ L)` is an `L`-homotopy
equivalence.

**Chapter I, (6.18) Exercise 7, p. 50 (restricted, more general).** `G` is a compact Lie group. The converse holds as well, and
the statement is also given for the families of (6.6).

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

**Chapter I, (7.5) Exercise 2, p. 53 (more general).** `G` is a compact group and `X` a `T₁`-space;
`Y` is an arbitrary `G`-space.

**Chapter I, (7.5) Exercise 3, second part, p. 53 (encoding).** The bundle is `q` followed by the
homeomorphism `X/G ≅ B`; its structure group `G` acts on the fibre `Y` by `y g = g⁻¹ y`.

**Chapter I, definition of a `G`-fibration, p. 53 (encoding).** Homotopies are maps on
`[0, 1] × X`. The test spaces `X` are the `G`-spaces of a universe `w`. A map with the homotopy
lifting property for the `G`-spaces in the universe of `E` and `B` has it for every universe
(`definition_I_7_fibration_universe`).

**Chapter I, (7.5) Exercise 4, p. 53 (reading).** The hypothesis is the homotopy lifting property
for test spaces in the universe of `E` and `B`, the conclusions hold for every universe.

**Chapter I, (7.5) Exercises 5 and 9, pp. 53–54 (encoding).** A numerable covering `(V_j)` is given
with a locally finite partition of unity `(ρ_j)` with `{ρ_j ≠ 0} ⊆ V_j`.

**Chapter I, (7.5) Exercises 5 and 9, pp. 53–54 (more general).** The `G`-sets `V_j` need not be
open, and in Exercise 9 the group is compact, not necessarily a Lie group. Exercise 5 also holds
for every topological group when the functions `ρ_j` are invariant (`exercise_I_7_5_5_invariant`);
for Exercise 9 this is `TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity`. In Exercise 5
hypothesis and conclusion refer to test spaces in the same, arbitrary universe.

**Chapter I, (7.5) Exercise 6, p. 54 (reading).** "Completely regular" includes the Hausdorff
property; `G` acts trivially on `E/G`.

**Chapter I, (7.5) Exercise 8, p. 54 (reading).** `B` is a Hausdorff space. The two sides of the
equivalence refer to test spaces in the universe of `E` and `B`.

**Chapter I, (7.5) Exercise 8, p. 54 (more general).** The hypothesis that `B^H → B^H/NH` is a
numerable bundle is not used.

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

**I(8.20), pp. 64–65, group law.** In (8.20) the twist is trivial, `A` is abelian and the group law is
multiplicative: classes are multiplied through the product of their coordinates. On classifying maps this law
is induced by some multiplication and inversion of `B(G, A)`; these maps are not identified with `B(m)` and
`B(i)`. Local bundle data modulo changes of trivialization represent isomorphism classes. The Borel
homomorphism sends the class of `E` to that of `EG ×_G E`. For compact Lie groups `G` and `A` the
formalization contains the map on numerable classes and its description by a classifying map, including the
formula using the inverse comparison of (8.15.1). This convention is confirmed by the maintainer.

**Theorem I(8.21), p. 65.** For compact Lie groups `G` and `A` with `A` abelian, the
Lashof–May–Segal isomorphism identifies all equivariant principal `A`-bundle classes
over a `G`-complex `X` with ordinary bundle classes over `EG ×_G X`. The proof establishes
that both bases are paracompact Hausdorff. The geometric descent statement gives an
`A`-equivariant homeomorphism over the Borel construction. For numerable bundles and for
homotopy classes of classifying maps, the comparison is bijective on every `G`-space.
The library also proves the all-bundles version for compact Hausdorff `G`, compact
abelian Lie `A` and paracompact Hausdorff `X`.
This version is confirmed by the maintainer.

**I §9, `G`-vector bundles (encoding).** `TopComb.EquivariantVectorBundle 𝕜 G X`, `𝕜 = ℝ` or `ℂ`,
consists of a family of vector spaces over `X`, a topology on its total space with linear local
trivializations with fibres `𝕜ⁿ` (`n` locally constant), and a continuous action on the total space
which is linear on the fibres. A Mathlib `VectorBundle` with such an action gives an object
(`EquivariantVectorBundle.ofVectorBundle`). The morphisms are the continuous equivariant maps over
`X` which are linear on the fibres; the isomorphisms are those which are bijective on each fibre.

**I(9.1) (encoding).** "Trivial over `U`" is defined by a `G`-vector bundle over some `G/H`, `H`
closed; `definition_I_9_1_trivialOver` is the formulation with a local object `G ×_H V` for compact
Lie groups. A `G`-numerable covering is an open covering `(U_j)` by `G`-sets with a locally finite
partition of unity by invariant functions `t_j`, `t_j⁻¹ ]0, 1] ⊆ U_j`.

**I(9.2), (9.8), local objects (more general).** Stated for topological groups `G` and subgroups `H`
for which `G → G/H` has a local section, as used in the book's proof; closed subgroups of compact Lie
groups satisfy this (`hasLocalSection_I_9`). In (9.2), `G` and `S` lie in one universe.

**I(9.3) (reading).** "Locally trivial in the sense of Section 6" is read as strongly locally trivial
(p. 46): there is a tube `U → G/G_x` about each point `x`. The isotropy groups are assumed to be
closed. For completely regular Hausdorff spaces both conditions hold, and
`corollary_I_9_3_completelyRegular` has no further hypothesis. This reading is confirmed by the
maintainer.

**I(9.4), (9.5).** (9.4) holds for every topological group `G`; `X → X/G` is a principal bundle with
equivariant charts (`HasEquivariantCharts`). (9.5) holds for every compact group; `Irr(G, ℂ)` is given
by a skeleton of irreducible unitary representations, and the direct sum is locally finite.
`display_I_9_5` describes the isomorphism on total spaces, without a restriction on universes;
`display_I_9_5_iso` is the isomorphism in the category.

**I(9.8), converse (reading).** The page asks for a pair `a, L` with (9.8). `L` is assumed to be a
linear isomorphism; by the first part (`display_I_9_8`) this is necessary. This reading is confirmed
by the maintainer.

**I(9.7), p. 69 (reading).** "Numerable of finite type" is read as a condition on one covering: `E` is trivial
over the sets of a finite `G`-numerable covering of `X` (`IsNumerableFiniteType`). This is what the proof uses
and what it gives. Such a bundle is numerable and of finite type in the sense of (9.1); over a paracompact
Hausdorff `G`-space the condition is equivalent to finite type (`numerableFiniteType_I_9_7`,
`proposition_I_9_7_paracompact`), and over a compact Hausdorff `G`-space every `G`-vector bundle has an
inverse (`proposition_I_9_7_compact`). Over general spaces the two conditions of (9.1) together are weaker
(`proposition_I_9_7_example`).

**I(9.7), p. 69 (reading, addition).** For every compact Lie group `G` there is a real `G`-line bundle over a
Hausdorff space with trivial `G`-action which is numerable and of finite type in the sense of (9.1), but which
has no inverse bundle and is not trivial over the sets of a finite `G`-numerable covering. So (9.7) is stated
for "numerable of finite type" as a condition on one covering.

**I(9.7), p. 69 (encoding).** In the first step of the proof, the rank of `E` is only locally constant.
The classifying map therefore goes to the space of all linear subspaces of `V`, which is a compact
`G`-space; the Grassmannian `G_k(V)` is its open and closed part of rank `k`
(`EquivariantVectorBundle.planesHomeomorph` identifies it with the usual Grassmannian). Representations of
`G` are unitary (orthogonal) representations on `𝕜ⁿ`, `𝕜 = ℝ, ℂ`; every finite-dimensional continuous
representation of a compact group is isomorphic to one of these (`TopComb.exists_unitary_model`).

**I(9.6), p. 69 (encoding).** The tensor product over `D(V)` is the quotient of `Hom_G(V, E_x) ⊗_ℝ V` by
the relations `(f ∘ d) ⊗ v = f ⊗ d v`; its universal property is `balancedTensor_I_9_6`. The bundle
`Hom_G(V, E) ⊗_{D(V)} V` carries the quotient topology of `Hom_G(V, E) ⊗_ℝ V` (`balancedPart_I_9_6`). The
set `Irr(G, ℝ)` is represented by a family of orthogonal irreducible representations with exactly one
member in each isomorphism class, as for (9.5).

**I(9.6), p. 69 (more general).** In the library the decomposition is proved for the scalars `ℝ` and `ℂ`
at the same time (`EquivariantVectorBundle.balancedHomeomorph`).

**I(9.9), p. 71 (encoding).** The normal orbit type of `(H, V)` is the class for
`TopComb.IsConjugatePair`, the pairs `(a, L)` of (9.8); `normalOrbitType_I_9` shows that this is
isomorphism of the bundles `G ×_H V`. The manifold `M` is as in (5.6), and `B_α` has the subspace topology
of `M/G`.

**I(9.9), p. 71 (more general).** The condition `V^H = {0}` is not needed. The local trivializations are
equivariant, and the inclusion of the stratum in `M` is a smooth embedding.

**Chapter I, Section 9, pp. 70–71, standing hypotheses (encoding).** Manifolds are Hausdorff, second
countable, finite-dimensional and without boundary.

**Chapter I, p. 70, the normal bundle of an orbit (encoding).** The isomorphism with `G ×_{G_x} S_x` is
one of topological `G`-vector bundles over `G/G_x`; the normal bundle of `Gx` is pulled back along the
homeomorphism `G/G_x ≅ Gx`. This concerns `normalBundle_orbit_I_9`; the smooth version is
`normalBundle_orbit_I_9_smooth`.

**Chapter I, p. 71, the structure group `NH/H` (encoding).** The bundle with structure group `NH/H`, the
principal bundle `M_H → M_(H)/G` and `G/H ×_{NH/H} M_H ≅ M_(H)` are stated topologically
(`structureGroup_I_9`). Smoothness is stated separately, on each stratum `M_α`: transition functions of
any two trivializations as in (9.9) are smooth as maps into `G/H`, which contains `NH/H` as a closed
subset (`structureGroup_I_9_smooth`). The Lie group
`NH/H`, the smooth principal bundle and the diffeomorphism `G/H ×_{NH/H} M_H ≅ M_(H)` over each stratum are
`structureGroup_I_9_lieGroup`, `principalBundle_I_9_smooth` and `associatedBundle_I_9_smooth`.

**Chapter I, p. 67 (encoding).** A differentiable `G`-vector bundle is a smooth vector bundle in the sense of Mathlib
with a smooth action of `G` on the total space by linear maps between the fibres
(`TopComb.IsSmoothEquivariantVectorBundle`).

**Chapter I, pp. 69–71, submanifolds and normal bundles (encoding).** A submanifold is given by an equivariant smooth
embedding `f : A → M`; its normal bundle has the fibres `T_{f(x)}M / df(T_x A)`. For the orbit of `x` the embedding is
`G/G_x → M`.

**Chapter I, p. 69, the inverse of the tangent bundle (encoding).** `TM ⊕ N ≅ M × V` is stated as an equivariant
diffeomorphism of the total spaces over `M` which is linear on the fibres; `V` is a representation of `G` in which `M`
is embedded.

**Chapter I, p. 70, `S_x` (encoding).** The slice representation is replaced by an orthogonal representation of `G_x` on
`ℝᵐ` with an equivariant linear isomorphism to `T_xM/T_xGx`. In this form `G ×_{G_x} S_x` has the smooth structure used
elsewhere.

**Chapter I, p. 71, `G/H ×_{NH/H} M_H ≅ M_(H)` (reading).** `M_(H)` is the disjoint union of the open and closed strata
`M_α`, `α = [H, V]`, which can have different dimensions. The smooth statements are on each `M_α`; `M_H ∩ M_α` is the
fixed point set of `H` in `M_α`.

**Chapter I, p. 71, the action of `NH/H` (encoding).** `NH/H` acts on `G/H` from the left by `(nH, gH) ↦ g n⁻¹ H`.

**Chapter I, pp. 69–70, the classifying space (encoding).** `B(G, U(n))` is the base of any universal `(G, U(n))`-bundle
in the sense of (8.12), `TopComb.IsTwistedBundle.IsUniversal`; the structure group acts from the left. The universal
vector bundle is the associated bundle with fibre `ℂⁿ`; its fibre over `b` is the space of the equivariant maps `p⁻¹(b)
→ ℂⁿ`.

**Chapter I, p. 69, universality (encoding).** "Universal" means: a numerable bundle is induced along a `G`-map to `B(G,
U(n))` which is unique up to `G`-homotopy; numerable is meant in the sense of (9.1). `G` is a compact Lie group.

**Chapter I, p. 70, components of `X` (different proof, more general).** The page derives the statement from the
universal property. Here the restriction of the universal bundle to `H`, (8.22) Exercise 6, and the components of the
fixed point set, (8.22) Exercise 13, are used, and conjugate homomorphisms `H → U(n)` are compared with isomorphic
modules. `H` is any closed subgroup; it need not be normal.

**Chapter I, p. 70, the `X_j` (encoding).** `X_j` is defined by a representative `τ` of `j`: its points are those over
which the fibre is isomorphic to `a ↦ τ(g a g⁻¹)` for some `g ∈ G`.

**Chapter I, p. 70, `X_j ≃ BU(j₀) × Y_j` (reading).** The page lets `G` act trivially on the first factor. For `H = {e}`
one has `X_j = B(G, U(n))`, which carries in general a non-trivial action. The first factor is therefore read as the
`G`-space `Z ⊆ B(G, U(j₀))^H` of the points over which `H` acts trivially on the fibres. It classifies the numerable
`j₀`-dimensional `G`-vector bundles with trivial `H`-action on the total space (second part of
`fixedPointSplitting_I_9`). `Y_j` is the subspace of `B(G, U(n - j₀))^H` over which the fibre has no fixed vectors and
is the complement of the trivial summand of a conjugate of `τ`.

**I, p. 70, `G ×_H V → G/H` (encoding).** The bundle is given by the transition functions `(x, v) ↦ s_j(x)⁻¹
s_i(x) v` for smooth local sections `s_i` of `G → G/H`. Its total space is identified with the manifold `G ×_H
V` of Section 5 by an equivariant diffeomorphism over `G/H` which is linear on the fibres. `V` is a
finite-dimensional real representation.

**I, p. 70, the first factor of `X_j` (reading).** The restriction of a universal `(G, U(j₀))`-bundle to `Z`
is a universal `(G/H, U(j₀))`-bundle, and `X_j ≃ B(G/H, U(j₀)) × Y_j` as `G`-spaces for every model. The page
has `BU(j₀)` with trivial action; the two agree for `H = G`. `G` is a compact Lie group and `H` a closed
normal subgroup.

**Chapter I, p. 71, `ν(M_(H), M)` is locally the normal bundle of `G ×_H S^H ⊆ G ×_H S` (encoding).**
Stated for every tube `φ : G ×_{G_x} S → M` as in (5.6): the differential of `φ` gives an equivariant open
embedding of the total spaces, linear and bijective on fibres.

**Chapter I, p. 71, the `M_α` and the isomorphism types of `H`-module fibres (reading).** Read as
isomorphism types up to twisting by elements of `NH`: `normalBundle_stratum_I_9_types` proves that `[H, V]
= [H, W]` holds exactly when `W` is isomorphic to `V` twisted by the conjugation with an element of `NH`.

**Chapter I, p. 71, the ordering of `Norm(G)` (reading).** The relation printed as `[H, V] < [K, W]` is
read as `≤`, because `G ×_H V` contains the orbit `G ×_H {0}` of type `[H, V]`. With this reading it is a
partial order; antisymmetry and transitivity are proved.

**Chapter I, p. 71, the set `Norm(G)` (encoding).** It is the set of classes of pairs `(H, V)` with `V` an
orthogonal representation on some `ℝᵐ` and `V^H = {0}`; every pair is equivalent to one of these
(`TopComb.exists_normalPair`). Equivalence is stated by the pairs `(a, L)` of (9.8), which correspond to
the isomorphisms of `G`-bundles.

**I(9.10), Exercise 2, p. 72 (more general).** Only the bundle in which the subbundle lies has to be
numerable. The invariant inner product comes from a numerable covering and the unitary representations of
`G`.

**I(9.10), Exercise 4, p. 72 (more general).** `H` is a compact subgroup of an arbitrary topological group
`G`. The summand is taken in the category of `NH`-vector bundles over `X^H`, since `NH/H` acts on `E^H`,
but in general not on `E|X^H`.

**Chapter I, (9.10) Exercise 1, p. 71, trivial `G`-spaces (restricted).** The isomorphism
`K_G(X) ≅ R(G) ⊗ K(X)` is stated for compact `X`; for arbitrary `X` the homomorphism
`R(G) ⊗ K(X) → K_G(X)` is shown to be injective. The book names no condition on `X`. For arbitrary
`G`-vector bundles over arbitrary `X` one is needed: `exercise_I_9_10_1_trivial_infinite` shows that
the homomorphism is not surjective for `G = S¹` and `X` infinite and discrete, since the sum in (9.5)
can then have infinitely many terms.

**Chapter I, (9.10) Exercise 1, p. 71, trivial `G`-spaces (more general).** `G` is a compact group, not only a
compact Lie group.

**Chapter I, (9.10) Exercise 1, p. 71 (reading).** `R(G)` is `K_G(point)`, the group of `G`-vector bundles over
a one-point space, as in the book. The isomorphisms are isomorphisms of abelian groups; no ring
structure is stated.

**Chapter I, (9.10) Exercise 1, p. 71 (more general).** `K_G(X)` is the Grothendieck group of the
monoid of isomorphism classes of `G`-vector bundles with the Whitney sum. The rank of a bundle may vary. For free
`G`-spaces `X` is arbitrary and `G` is any topological group.

**Chapter I, (9.10) Exercise 5, p. 72 (reading).** The index set printed as `β < α` is read as `β ≤
α`: the relation of p. 71 holds for `β = α`.

**Chapter I, (9.10) Exercise 5, p. 72 (more general).** The strata may be empty; no condition on
`M/G` is needed.

**Chapter I, (9.10) Exercise 6, p. 72 (more general).** `M` is nonempty. The type `γ` is the
greatest normal orbit type of `M`, not only a maximal one, and `M_γ` is the principal orbit bundle
`M_(H)` of (5.14).

**Chapter I, (8.22), pp. 65–66 (encoding).** The structure group acts from the left: the book's right action `e g` is `g⁻¹ e`.
A numerable principal bundle is given by its total space, a `G`-space with a `G`-map to Milnor's `EG`.

**Chapter I, (8.22), pp. 65–66, universal bundles (encoding).** The universal property is stated for bundles in one universe. The
library shows that it is equivalent to a condition on `E` which does not mention a universe.

**Chapter I, (8.22) Exercise 1, p. 65 (restricted).** The groups are compact Lie groups.

**Chapter I, (8.22) Exercise 3, p. 65 (reading).** "Completely regular" includes the Hausdorff property.

**Chapter I, (8.22) Exercise 4, p. 65 (more general).** `Γ` is a compact Lie group; for `G` compact and
Hausdorff is enough.

**Chapter I, (8.22) Exercises 5 and 6, p. 65 (restricted).** `Γ` is a compact Lie group and `G` is Hausdorff.

**Chapter I, (8.22) Exercises 7 and 8, pp. 65–66 (more general).** `G` is any topological group and `H` any
subgroup for which the stated condition on `G → G/H` holds.

**Chapter I, (8.22) Exercise 9 (i), p. 66 (restricted, reading).** `Γ` is a compact Lie group and `G` is
Hausdorff. "`B → B/Γ` numerable" is read as "numerable principal `Γ`-bundle". The morphisms of both
categories are the bundle maps over the identity of the base.

**Chapter I, (8.22) Exercise 9 (ii), p. 66 (more general).** `Γ` is any compact group and `G` any topological group.
Naturality is stated for bundle maps: `EΓ ×_Γ E` is isomorphic to the bundle induced from `EΓ ×_Γ E'` along
`EΓ ×_Γ f`. For a fixed base the library has the functor `TopComb.EquivariantPrincipalBundle.borelFunctor`.

**Chapter I, (8.22) Exercise 9 (iii), p. 66 (encoding, restricted).** `Γ` is compact and `G` is Hausdorff, both in one
universe. `B(Γ, G)` and `BG` are the join models. The transformation `[B, B(Γ, G)]_Γ → [EΓ ×_Γ B, BG]` is given as
`[f] ↦ [u ∘ (EΓ ×_Γ f)]` for a classifying map `u` of `EΓ ×_Γ E(Γ, G)`. The map `γ` is `(p, u)`, and `J` is composed
with the homeomorphism `BΓ × BG ≅ EΓ ×_Γ BG`.

**Chapter I, (8.22) Exercise 10, p. 66 (restricted).** The three groups are compact Lie groups.

**Chapter I, (8.22) Exercise 11, p. 66 (restricted, encoding).** `Γ` is a compact Lie group and `G₂` (and `G₃`) is
Hausdorff. The book's `E ×_{G₁} G₂` is written `G₂ ×_{G₁} E`, with left actions. `B(ρ)` is not a chosen map: the
statements concern all `Γ`-maps which are covered by a `Γ`-map of the total spaces equivariant along `ρ`; this is
shown to be the same as a bundle map from `G₂ ×_{G₁} E₁`.

**Chapter I, (8.22) Exercise 12, p. 66 (restricted).** With `(E(G/H) × EG)/G` as model of `BG`. For principal bundles the
statement that `EG/H` is a model of `BH`, and that the inclusion of the fibre is the only map `Bρ` up to homotopy, uses
that `G → G/H` is numerable. For `(Γ, G)`-bundles `Γ` is a compact Lie group and `G` and `G/H` are Hausdorff; for the
model `E/H` of `B(Γ, H)` and the uniqueness of `B(ρ)` on it, `G` is a compact Lie group and `H` is closed. The inclusion
of the fibre depends on a fixed point `x₀` of `Γ` in `E(Γ, G/H)`; such points exist. The map `BG → B(G/H)` is described
by the equivariant map which covers it.

**Chapter I, (8.22) Exercise 13, p. 66 (restricted, more general).** `G` is a compact Lie group; `Γ` is any Hausdorff
topological group instead of a Lie group. The homomorphism of a point `x` is defined by `g x = ρ(g)⁻¹ x`, since the
structure group acts from the left.

**Chapter I, (8.22) Exercise 14, p. 66 (more general, encoding).** `B : Hom(G, A) → [BG, BA]` is shown to be an isomorphism
for all compact Lie groups `G`, not only for finite or connected ones; `A` is an abelian compact Lie group. The group
structure on `[BG, BA]` is that of the classes of principal `A`-bundles, as for (8.20). `[EG ×_G G/H, BA]` is identified
with `[BH, BA]` by a homotopy equivalence `BH → EG ×_G G/H`. The proof uses the theorem of Lashof, May and Segal, (8.21).

**Chapter I, (8.22) Exercise 15, p. 66 (encoding).** The geometric realization is the quotient of the disjoint union of
the spaces `X_n × Δⁿ` by the relations for faces and degeneracies, with the quotient topology. "`EG`" is read as "a
universal numerable principal `G`-space". The proof uses a `G`-map to a metrizable space of families of matrices, given
by a faithful orthogonal representation; contractibility holds for each topological group.

**Chapter I, (10.14), pp. 76–77 (restricted).** `G` is a compact group.

**Chapter I, (10.14) Exercise 5, p. 77 (reading).** The assumption is that the space of `G`-maps `G/H → X` is
locally path connected and semilocally simply connected.

**Chapter I, (10.14) Exercise 8, p. 77 (more general).** `H` is any closed subgroup.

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

**Chapter I, (11.26)–(11.28), pp. 85–86 (encoding).** The groups `K₁(RΓ)` and `Wh(RΓ)` with the printed relations are
`TopComb.categoryUnreducedKOne R Γ` and `TopComb.categoryUnreducedWhitehead R Γ`, that is `TopComb.UnreducedKGroup w R
Γ` for `w = .one` and `w = .whitehead`. The older names `categoryKOne` and `categoryWhitehead` are the reduced groups.
The class `[id F]` need not vanish: `[F] ↦ [id F]` embeds `K₀(RΓ, free)` as a direct summand, with complement `K̃₁(RΓ)`
or `W̃h(RΓ)`.

**Chapter I, (11.33), (11.34), p. 88 (encoding).** For `K₁` and `Wh` these are stated as formulas for the induced
homomorphisms of the groups. (11.34) gives the component at `y` of the induction of an element from one summand `x`.

**Chapter I, (11.30)–(11.32), pp. 87–88.** The external tensor product of right modules on
two small categories is evaluated objectwise on the product category. The isomorphism for
extension is natural in both inputs. In (11.31) `j` is read as the sum of the maps induced
by inclusion of the singular part in each factor, tensored with the identity on the other
factor. Its source is a binary direct sum, represented by a product. Its image is the
singular part of the tensor product, generated by pairs of arrows with at least one
non-isomorphism. For EI-categories the exact sequence respects the actions at the pair and
gives the natural isomorphism for splitting. This reading is confirmed by the maintainer.

**Chapter I, (11.38)–(11.39), pp. 89–90.** For small categories with an EI source and one
nonzero commutative coefficient ring, `TopComb.KAdmissibleOver` uses finite support up to
isomorphism, finitely generated free modules of irreducible arrows, and unique
factorization through irreducible arrows up to isomorphism. It is proved equivalent to
`TopComb.KAdmissible`, which uses finite orbit sets and free actions on the arrows.
Restriction preserves finitely generated free modules exactly under these conditions,
including for infinite automorphism groups and arbitrary linear bases. To compare ordinary
and stabilizer-weighted orbit counts in positive characteristic, the proof lifts the
matrix entries to a polynomial ring over the integers and applies the Krull intersection
theorem. In (11.39)(ii) the orbit set at each source representative indexes the summands.
This convention is confirmed by the maintainer.

**Chapter I, (10.7)–(10.13), pp. 74–76.** The groups are compact topological groups, and
the spaces of equivariant maps from homogeneous spaces by closed subgroups have the
compact-open topology. The inclusion of the underlying fundamental groupoid assumes the
identity is closed. The algebraic sequences require no local connectivity assumptions. For
the topological group extension in (10.8) and the covering assertion in (10.13), the
mapping space is assumed to be locally path connected and semilocally simply connected.
The path-class cover is based at the indicated point and has image its path component. For
(10.11) and (10.12) the fibre is the full mapping space, based at the indicated map, and
the opposite group encodes right precomposition. In Milnor's join model the proof
identifies the fundamental group maps of the fibre inclusion and projection with the
corresponding arrows of (10.10). For the connecting homomorphism in degree two see the
paragraph on (10.12), p. 76. This encoding is confirmed by the maintainer.

**I(10.12), p. 76, the first square of the diagram (reading).** Let `∂ : π₂(BW) → π₁(W)` be the connecting
isomorphism of `W → EW → BW` for `w ↦ uw`, and form the connecting homomorphism of (10.11) by the same rule
for `y ↦ (u, y)`. Since `(uw, x) = (u, xw⁻¹)` in `EW ×_W X(x)`, the latter is `a ↦ ev((∂a)⁻¹)`, where `ev` is
the first map of (10.10). So the square commutes with `β₁(w) = ∂⁻¹(w⁻¹)`, that is, `β₁` is the inverse of the
boundary morphism up to the sign `-1`. With the identification `w ↦ uw⁻¹` of the fibre the sign disappears. It
does not depend on the orientation of the square, which enters in both connecting homomorphisms, and it does
not affect the exactness.

**I(10.12), p. 76, the diagram (encoding).** As in `proposition_I_10_12`, `EW` is Milnor's join, the fibre is
the full mapping space based at `x`, and the right action of `W` is a left action of the opposite group. `π₂`
is Mathlib's `π_ 2`; its first coordinate is the direction of the lift. The path `ω` from `u` to `uσ` is
chosen in the library; its class is unique, since `EW` is contractible.

**Chapter I, (10.9) and (11.40), pp. 75 and 90–91.** The statements use paths in
compact-open equivariant mapping spaces and endpoint-relative homotopy classes. The
relation in (10.9) concatenates with the endpoint path traced by a varying orbit map. For
(11.40) the groups may be compact topological groups charted on real normed spaces of
equal finite dimension. Invariance of domain makes the subgroup open. The proof also
applies to any closed finite-index subgroup of a compact group. It identifies the subgroup
category with its description in ambient homogeneous coordinates and counts each
restricted orbit once if it contains a point with the required stabilizer and path in the
fixed space. This convention is confirmed by the maintainer.

**Chapter I, (11.42)–(11.43), p. 91.** For small EI-categories, restriction along an
admissible functor acts on all seven K-groups. For the Whitehead quotients the proof uses
signed permutations of orbit bases. Both diagrams of (11.43) are expressed as matrix
formulas in splitting coordinates. The restriction entry at `(x, y)` tensors a generator
at `y` with the irreducible-arrow bimodule and applies its automorphism on the first
factor. The source of `j` in (11.31) and the diagrams of (11.43) are readings of pp. 87
and 91; these readings are confirmed by the maintainer.

**Chapter I, (11.44) Exercise 1, p. 92 (reading, encoding).** The exercise asks for a verification of "(1.7)"; this is read as
the adjunction (11.7), which is `display_I_11_7`. Modules over `Γ × (Λ × Θ)` and over `Λ × Γ` are compared with modules
over `(Γ × Λ) × Θ` and `Γ × Λ` by restriction along the isomorphisms of these categories. Distributivity is stated for
the maps given by the projections, for `⊗_R` and `⊗_Γ` and in both variables. `R` is commutative, as elsewhere in this
section.

**Chapter I, (11.44) Exercise 2, p. 92 (reading).** Condition (iii) is printed as "`Hom_Γ(−, P)` is exact" and
read as "`Hom_Γ(P, −)` is exact"; `exercise_I_11_44_2_iii` shows that the printed functor need not
be exact for a projective module.

**Chapter I, (11.44) Exercise 4, p. 92 (reading, more general).** "Verify (11.40) in detail" is read as (11.40)(i) and
(ii) together with a description of the irreducible morphisms: a morphism from the object induced by `α : H/K → X` to `β
: G/L → X` is irreducible if and only if the restriction `H/K → G/L` of its orbit map is injective. No condition on the
fixed point sets is needed. The library statement holds for a closed subgroup of finite index in a compact group.

**Chapter I, (11.44) Exercise 5, p. 92 (reading).** The groups are as in (11.40): compact manifold groups
`H ≤ G` of the same dimension. The fixed point sets of all closed subgroups are simply connected.
`π₀(Aut)` is the group of `G`-homotopy classes of `G`-automorphisms, and an orbit has type `H/K` if
it contains a point with isotropy group `K`.

**Chapter I, (11.44) Exercise 6, p. 92 (reading).** The statement is proved for the seven `K`-groups of the package, with the
reduced groups `K̃₁` and `W̃h` in the places of `K₁` and `Wh`. For `K₁` and `Wh` see
`display_I_11_41_unreduced`, `display_I_11_42_unreduced` and `proposition_I_11_43_unreduced_induction`, `_restriction`.

**Chapter I, (11.44) Exercise 7, p. 92 (encoding).** The pairings are constructed for all nine triples; those with `K₁`
and `Wh` are in `Section11Unreduced`. The compatibility with the splittings is stated for the splitting functors, for
the extension functors and in the coordinates of (11.29). The product of `[f]` and `[g]` is the class of the
automorphism `f ⊗_R g`. In terms of `K₁ ≅ K̃₁ ⊕ K₀(free)` it is `(a, m)(b, n) = (a n + m b, m n)`, so products of two
elements of `K̃₁` are zero. For the pairings with `K₀(free)` the first two formulas for the splittings are stated; the
pairing is the restriction of the pairing of `K₁` or `Wh` along `[F] ↦ [id F]`, so the formula in coordinates follows
from the one for that pairing.

**Chapter I, (11.44) Exercise 9, p. 93 (reading).** The end of the proof of (11.29) is printed as `S_y(Cok_x M) ≅ Cok_x
M` for `x ≇ y`; this is read as `S_y(Cok_x M) ≅ S_y M`, and the isomorphism is induced by `M → Cok_x M`. The statements
hold for each `RΓ`-module `M` over an EI-category.

**Chapter I, (11.44) Exercise 10, p. 93 (encoding).** `R[x]` is the group ring `R[Aut x]`. Its `K₀` is `TauCeti.KZero`,
the Grothendieck group of the finitely generated projective right modules. Its `K₁` is `GL(S)/[GL(S), GL(S)]` for `S =
R[Aut x]` (`TopComb.KOneOfRing S`, where `GL(S)` is the direct limit of the groups `GL(n, S)`), and is isomorphic to
`K̃₁(R[x])`, as in the book. The group `K₁(R[x])` of (11.26) has the additional summand `K₀(R[x], free)`.

**Display I(2.13)**, real spheres (encoding). `O(n + 1)` is `Matrix.orthogonalGroup (Fin (n + 1)) ℝ` acting on `ℝⁿ⁺¹ =
EuclideanSpace ℝ (Fin (n + 1))` by matrices; the book's `O(n)`, "an isotropy group of a unit
vector", is the isotropy group of the first unit vector `e₀`, with an isomorphism to
`Matrix.orthogonalGroup (Fin n) ℝ` (the lower right block); the isomorphism of `O(n + 1)`-spaces is
an equivariant homeomorphism `O(n + 1)/O(n + 1)_{e₀} ≅ Sⁿ` induced by `A ↦ A e₀`.
This version is confirmed by the maintainer.

**I (2.4), encoding (p. 11).** `Sp(1)` consists of matrices indexed by `Fin 1 ⊕ Fin 1`, `SU(2)` of
matrices indexed by `Fin 2`; `S³` is the group of quaternions of norm one.

**I (2.4), restricted (p. 12).** The splitting of a compact abelian Lie group is stated as an isomorphism
of topological groups.

**I (2.7), more general (p. 13).** The representations are those of compact abelian topological groups.

**I (2.7), encoding (p. 13).** `ℤ/2` is the group `ℤˣ = {1, -1}`.

**I (2.7), manifolds, encoding (p. 13).** The manifold structure of `ℂPⁿ` is a holomorphic atlas on TauCeti's
`ComplexProjectiveSpace n`. The lens space is TauCeti's `LensSpace m ℓ` with the classes `ℓⱼ ∈ (ℤ/m)ˣ` of the integers `aⱼ`. It has
`n + 1` coordinates, so that the dimension is `2 n + 1`. Its manifold structure is characterized by the property that the
projection from the sphere is a local diffeomorphism.

**I (2.11) Theorem 2, encoding (p. 15).** The isometry group is Mathlib's `X ≃ᵢ X`, with the topology induced from `C(X, X)`.

**I (2.7), `ℝPⁿ`, encoding (p. 13).** `ℝPⁿ` is the orbit space of `ℤˣ = {1, -1}` on `Sⁿ`, with TauCeti's manifold structure on orbit
spaces of free, properly discontinuous actions. `O(n + 1)` is the group of the unitary elements of the algebra of the
endomorphisms of `ℝⁿ⁺¹` (the maps with `‖A x‖ = ‖x‖`) with TauCeti's Lie group structure; it is not compared with
`Matrix.orthogonalGroup`, the form used in `display_I_2_13`. The manifold `P(ℝⁿ⁺¹)` of lines is `ℙ ℝ (Fin (n + 1) → ℝ)` with
the affine charts.

**I (2.7), `ℝPⁿ`, more general (p. 13).** The book names the orbit space and the manifold of lines. The statements add the
covering map, the uniqueness of the smooth structure, the analytic class, and the action of `O(n + 1)`, which is not mentioned
on p. 13. The action is stated in class `C^∞`.

**I (2.8), more general (p. 14).** Compact Hausdorff groups take the place of compact Lie groups, and the
decomposition of `P(V)^G` is stated for an arbitrary group `G`.

**I (2.8), reading (p. 14).** `P(V)^G` is the topological disjoint union of finitely many `P(U(χ))`, where
the `U(χ) = {v | g v = χ(g) v}` contain every subspace of `V` in which each line is invariant.

**I (2.13), reading (p. 16).** The unit sphere of complex `n`-space is printed as `U(n+1)/U(n)`; it is
stated as `S²ⁿ⁻¹ ≅ U(n)/U(n-1)`.

**I (2.13), encoding (pp. 16–17).** `n` is written `1 + m` or `k + m`. The flag manifold is that of `ℂⁿ`,
and a flag is indexed by the dimensions `0, …, n-1`. The coordinates of `ℝⁿ⁺¹` are indexed by
`Fin n ⊕ Unit`; the tangent vectors at `x ∈ Q` are the `v` with `B(x, v) = 0`, together with the
derivative of `q`. `SO(n, 1)⁺` is defined as `SO(n, 1) ∩ O(n, 1)⁺`, and that it is the component of the
identity is part of `display_I_2_13_lorentz`. The transitivity of `O(n, 1)` is proved with explicit
reflections in place of Witt's theorem.

**I (2.13), more general (p. 16).** Stiefel and Grassmann manifolds are treated for `𝕜 = ℝ` and `𝕜 = ℂ`
together.

**I (2.13), manifolds, encoding (p. 16).** `n` is written `k + m`. The model space of the Grassmann manifold is the
space of the `k × m` matrices, and `Hom(P, Q)` enters through the maps `T ↦ {x + T x | x ∈ P}`, which are
open embeddings and analytic local diffeomorphisms with image the complements of `Q`.

**I (2.13), manifolds, more general (p. 16).** Real and complex Grassmann manifolds are treated together. The
manifold structure and the action are stated in every class `C^r`, including the analytic class.

**I (2.13), manifolds, restricted (p. 16).** The manifold structure is on the space of subspaces. It is not compared
with a manifold structure on the coset space `U(n)/(U(k) × U(n - k))`; the two spaces are homeomorphic by
`display_I_2_13_grassmann`.

**I (2.13), manifolds, reading (p. 17).** An isometry of `Q` is a smooth diffeomorphism whose differentials preserve
the scalar products of the tangent spaces. Distance-preserving maps are not considered separately.

**I (2.13), flag manifolds, encoding (p. 17).** The complex structure is on the space of flags `Flags n`, not on the coset space
`GL(n, ℂ)/B` itself; the two are homeomorphic as `GL(n, ℂ)`-spaces by `display_I_2_13_flags_gl`. The structure is
identified as the one of the coset space by the property that `GL(n, ℂ) → F(ℂⁿ)` is a holomorphic submersion, which determines
the maximal atlas. The charts are the translates of the cell of the lower triangular matrices with diagonal entries `1`.

**I (2.13), flag manifolds, more general (p. 17).** The statements hold in every class `C^r`, for the submersion and the uniqueness with
`r ≥ 1`.

**I (2.14), reading (p. 18).** The paragraph on invariant theory carries the printed number (2.12) and is
cited as (2.14).

**I (2.14), more general (p. 18).** `G` is any compact topological group; the library version also covers
`𝕜 = ℂ`.

**I (2.14), encoding (p. 18).** Polynomials on `V` are the elements of the algebra of functions generated
by the linear forms.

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

**II(2.3) (reading).** `A` is a closed subset of `X`. "Deformation retract of a neighbourhood" is
read as follows: there are an open neighbourhood `U` of `A` and a homotopy `I × U → X` which begins
with the inclusion, fixes the points of `A` at all times and ends with a map into `A`. The homotopy
may leave `U`. `(Z, Y)` is `n`-connected means that the canonical map `Y → Z` is `n`-connected.

**II(2.8)–(2.10) (encoding).** The statements for finite discrete `G` are in `Section2Suspension.lean`, and
those for compact Lie groups in `Section2SuspensionLie.lean`. (2.8) and the adjunction are stated for every
group acting by homeomorphisms.

**II(2.8) (encoding).** `S^V` is `OnePoint V`, `Σ^V X` is the smash product `S^V ∧ X` with the
quotient topology, and `Ω^V B` is the space of pointed maps `S^V → B` with the compact-open topology
and the action `(g · f)(x) = g f(g⁻¹ x)` of p. 107. The factor `S^V` is always on the left.

**II, p. 108, `Hur(B)` (reading).** `Hur(B)` has values in `{0, 1, 2, …, ∞}`, and `Hur(B) = 0` for
spaces which are not path connected; the book lists the values `1, 2, …, ∞`. The space `B` is
non-empty, and `π_i(B) = 0` is asked for every base point.

**II(2.9) (encoding, more general).** The inequalities are written without subtraction, as
`n(H) + 1 ≤ 2 Hur(Y^H)` and `n(H) + 1 ≤ Hur(Y^K)`. The function `n` may take the value `∞` and need
not be constant on conjugacy classes.

**II(2.10) (reading).** `Y` is a Hausdorff space whose base point has the homotopy extension
property in each `Y^K`. For a pointed `G`-complex both properties are proved
(`theorem_II_2_10_complex`). A pointed `G`-complex is a relative `G`-complex `(X, {x₀})`.

**II.2.11 Exercise 3 (reading, more general).** "Large enough" is the explicit condition
`IsLargeFor_II_2_11_3`: `dim V^H > N + 1`, and `dim V^K > dim V^H + N + 1` for `K ⊂ H`, `K ≠ H`,
where `N ≥ dim X`. It does not depend on `Y`, which need not be finite dimensional. The existence of
such a `V` is `exercise_II_2_11_3_exists`.

**II(2.2), p. 105 (encoding).** `Dᵠ` is the cube `[-1, 1]ᵠ`, the base point of `S^{q-1}` is `(1, …, 1)`,
and `π_q(h, b)` is the set of path components of the space of pointed diagrams.
`display_II_2_2` describes equality by homotopies of diagrams. The group structure and the exact
homotopy sequence are not formalized; the characterization of `n`-connected maps is proved directly.

**II(2.11) Exercises 4 and 5, p. 110 (encoding).** A map or homotopy given on `A` is a function on the
whole space of which only the continuity and equivariance on `A` are used. A `G`-cofibration is a
closed invariant subset with the equivariant homotopy extension property for targets in the
universe of `X`. Numerable free `G`-spaces are those with an equivariant map to the Milnor join
`EG`. In Exercise 5, `X` and `Y` lie in one universe.

**II, p. 105, `π_q(h, b)` (encoding).** The group structure of `π_q(h, b)`, `q ≥ 2`, is transported from the relative homotopy
group of the mapping cylinder of `h` and the copy of `B` in it. The bijection with the classes of the diagrams (2.2) is part of
the statement, and the two maps next to `π_q(h, b)` in the exact sequence are described by representatives.

**II(2.11) Exercise 6, p. 110 (more general).** `G` is a compact group. The hypotheses on `X_H` and on
`G(X^H ∖ X_H) ⊆ G X^H` are needed only for the isotropy groups `H`, and `f^H` is considered only for closed subgroups `H`.

**II(2.11) Exercise 6, p. 110 (reading).** The spaces are Hausdorff. "Numerable free" means that there is an equivariant map to
the Milnor join of `NH/H`.

**II(2.11) Exercise 7, p. 110 (reading).** `π^G_{i+V}(X, A)` is defined with `S^{i-1+V}`, and so it is stated for `i ≥ 1`; the
book has `i ≥ 0`.

**II(2.11) Exercise 7, p. 110 (encoding).** `S^{n+V}` is the one-point compactification of `ℝⁿ ⊕ V`. Maps on `I ∧ S` are maps
on `I × S` with the corresponding conditions. The products follow the order of the factors in Mathlib's homotopy groups.

**II(2.11) Exercise 7, pp. 110–111 (more general).** `G` is any group, and `V` is any locally compact Hausdorff space with an
action of `G`.

**II(2.11) Exercise 8, p. 111 (encoding).** For finite groups see `Section2HomotopyGroups.lean`, for compact Lie groups
`Section2SuspensionLie.lean`.

**II(2.11) Exercise 8, p. 111 (reading).** `X` is the union of `X₁` and `X₂`. The homotopy groups vanish for all base points
and all subgroups `H`. The first statement is for a representation `W = (n + 1) + V` with a trivial summand, since
`π^G_W(X, A)` is defined for these; the second one is for `1 + W` with `W = n + V`, for `n = 0` any representation.

**II.2.11 Exercise 9 (encoding).** `S^{n+rV}` and `S^{rV}` are written as `S^{rV} ∧ S^n` and
`S^{rV} ∧ S⁰`, and the statement is that the suspension map is bijective; the group structure on
the homotopy sets is not part of it.

**II(2.9), (2.10) for compact Lie groups (encoding, more general).** `G` is a compact topological group with
`TopologicalGroup.IsFiniteDimRealLieGroup G`, representations are continuous, and the conditions are asked for
closed subgroups. The hypotheses on `Y` are those of the finite case, for closed `K`: `Y` is Hausdorff and the
base point has the homotopy extension property in `Y^K`. They are proved for pointed `G`-complexes and for
compact pointed `G`-ENRs. The argument of p. 109 uses the cells of `S^V`. Here `S^V` is a compact `G`-ENR, and
the maps are lifted over the orbit types; the number which replaces the dimension of the cells of type `G/K`
is `dim V^K - dim WK`, a bound for the dimension of the set of the orbits of type `(K)`. This gives
`theorem_II_2_10_lie_weylDim`, where (2.9)(ii) is replaced by `n(H) ≤ Hur(Y^K) + dim W_H K - 1` for the
isotropy groups `K = H ∩ G_v`, `v ∉ V^H`. The condition (2.9)(ii) implies this one.

**II(2.10), homotopy sets, compact Lie groups (addition).** Besides the statement for pointed `G`-complexes
`X`, `theorem_II_2_10_spheres_lie` treats `X = S^W` without a `G`-complex structure, with `dim W^K - dim WK`
in place of the dimension.

**II.2.11 Exercise 3 for compact Lie groups (reading, restricted).** The condition `IsLargeFor_II_2_11_3_lie V
U N` is `dim V^H > N + 1` for closed `H` with `dim U^H > 0`, and `dim V^K > dim V^H + N + 1` for closed `K ⊆
H` with `dim U^K > dim U^H`; it refers to `U`. For finite groups the condition `IsLargeFor_II_2_11_3` implies
it for every `U`. For compact Lie groups one representation `V`, the sum of `N + 2` copies of `ℝ ⊕ W`, is
large enough for all subrepresentations `U` of the multiples of a given representation `W`. A single `V` for
all `U` does not exist in general: for `G = O(2)`, `X = Y = S⁰` and every `V` there is a representation `U`
for which `Σ^U` is not bijective (`exercise_II_2_11_3_orthogonalTwo`). The reason is that `V^{D_m} = V^{O(2)}`
for some dihedral group `D_m`, and that the class of `O(2)/D_m` in the Burnside ring gives a stable map with
different degrees at `D_m` and `O(2)`. As for finite groups, `Y` need not be finite dimensional, and finite
orbit type is not used.

**II.2.11 Exercise 8 for compact Lie groups (encoding).** The connectivity of the pairs and the inequality for
`dim W^H` are asked for closed subgroups. The library theorems need the inequality only for the isotropy
groups `K` of the points of `V`, with `dim V^K - dim WK` in place of `dim V^K`.

**II.2.11 Exercise 9 for compact Lie groups (encoding).** As for finite groups: the factor `S^V` is on the
left, `S^{n+rV}` is `S^{rV} ∧ Sⁿ`, and the statement is the bijectivity.

**Exercise II.1.17.2 and II(3.1)–(3.5), pp. 103, 111–113.** For a compact group acting on
a Hausdorff space, the full orbit pair has a relative CW structure with skeleta the images
of the original skeleta. (3.1)–(3.5) are stated for compact locally path-connected groups,
including compact Lie groups. The chains of the original pair are formed from `Hₙ(Xₙ,
Xₙ₋₁; ℤ)`. Translation acts through `G/G₀` by homotopy invariance. Excision and iterated
suspension identify each chain group with the free abelian group on the path components of
the family of disk labels `∐ⱼ G/Hⱼ`. Projection to `X/G₀` preserves these labels up to
path components and induces the chain isomorphism in (3.4). Its pullback on cohomology is
the inverse comparison. The comparison allows arbitrary isotropy. For an action free off
the base the quotient action is free off its base, and cochains are functions on the
original equivariant cells. The library works over any commutative ring and allows an open
path-connected normal subgroup with Hausdorff orbit space. This version is confirmed by
the maintainer.

**Exercise II.1.17.3, p. 103.** The base of a relative `G`-complex is a
`G`-cofibration and a retract of an invariant open neighbourhood. This part uses
the homotopy extension property with no finiteness or separation hypothesis.
Normality and the strong deformation retraction onto the base within a single
open neighbourhood are still open.
This convention is confirmed by the maintainer.

**Chapter II, Section 3, later results (restricted).** The product formulas (3.6)–(3.7)
and the interval product of (3.8) are stated for spaces, without a group. From the
cellular suspension of (3.8)–(3.9) on, `G` is a discrete group (the book: a compact Lie
group), so `G₀ = 1` and the coefficients are `ℤG`-modules (`Rep ℤ G`). Freeness and
connectivity hypotheses are stated at the individual results. This restriction to discrete
groups is confirmed by the maintainer. Compact Lie groups of any dimension are treated in
`Section3Lie.lean`.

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

**Display II(3.8), p. 114.** For spaces in `Type` and the monoidal coefficients of the
product formulas, multiplication by the class of the identity path of the interval agrees
on relative homology with the prism suspension. The first coefficient is the tensor unit,
and the left unitor identifies the product coefficient with the second coefficient. The
identity path has boundary the top vertex minus the bottom vertex. Modulo the bottom and
sides, the boundary of its product induces the inclusion of the top face. The connecting
map of this triple is an isomorphism, which determines the map on homology. For discrete
groups, the underlying map of the equivariant cellular suspension is therefore the
external product followed by inclusion into the skeletal pair. This convention is
confirmed by the maintainer.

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

**II(3.10), (3.13)–(3.17), pp. 115–120.** The cochains use `Hₙ(Y; ℤ)`. The obstruction class is well
defined on the restriction image, natural in both variables and zero on further restrictions. The
converse in (3.10) assumes `n ≥ 2`, a nonempty `(n − 1)`-connected target and free `n`- and `(n +
1)`-cells. The cellular boundary is arbitrary. On free `n`-cells, one can realize any difference
cochain while keeping the lower homotopy prescribed. This uses the Hurewicz theorem on a disk followed
by homotopy extension. The difference cochain uses an arbitrary homotopy on the lower skeleton. With
`∂z = [1] − [0]` it is the negative pullback of the cylinder obstruction, that is, the cochain of p.
117 with the opposite sign, so `δd = c(h₀) − c(h₁)` as printed in (3.14). `difference_II_3_suspension`
applies to maps defined on the whole of `∂I × X`, so both end maps extend over `X`. (3.15) assumes free
relative cells and a nonempty target connected through degree `n − 1`. The primary obstruction is
invariant under homotopies of the base map. Its vanishing is equivalent to extension to the `(n +
1)`-skeleton. With these same hypotheses, (3.16) gives a difference class for two extendable maps with
a prescribed homotopy on the base. It vanishes exactly when this homotopy extends between them on the
`n`-skeleton. In (3.17) a chosen reference map identifies relative homotopy classes with degree-`n`
cohomology in dimension at most `n`. With higher cells the relative homotopy classes on the
`n`-skeleton that extend to the next skeleton are classified. In (3.16) and (3.17) the class is the
difference normalized as in (3.14), which is `(−1)ⁿ⁺¹` times the printed `σ⁻¹γ(F)`; none of these
statements depends on the sign. In (3.13)(iv) and (3.16)(iv) the end map of the prescribed homotopy is
the restriction of a given `G`-map on `Xₙ`, and the realized map agrees with that map on `Xₙ₋₁`. This
version is confirmed by the maintainer.

**II(3.18)–(3.20), p. 121.** For `n ≥ 2` and an `(n − 1)`-connected target,
`TopComb.Fundamental.fundamentalClass` is the unique class in `Hⁿ(Y; πₙ(Y, y))` whose
Kronecker evaluation is the inverse Hurewicz isomorphism. For a relative `G`-complex with
trivial group, an isomorphism of coefficient groups gives an additive equivalence between
cellular and singular cohomology on the entire pair in degrees at least two. For discrete
groups the action is forgotten before evaluating in ordinary singular cohomology. With
free relative cells the primary obstruction maps to `δ(f^*ι)`. In the ordinary case its
vanishing is equivalent to extension over the `(n + 1)`-skeleton. This convention is
confirmed by the maintainer.

**Display II(3.11) and Lemma II(3.12), `n`-simple targets, pp. 114–116 (encoding).** `n = m + 2`; for `n = 1`
see the next paragraph. `Y` is path connected and `n`-simple, without a condition on the homotopy groups below
`n`. The coefficients `πₙ(Y)` are the group `πₙ(Y, y₀)`, on which `g` acts by composition with the translation
on the set `[Sⁿ, Y]` of free homotopy classes. The cochain `c^{n+1}(h)` is defined by its values on the basis
vectors of the cells, as in the description on p. 116. That it agrees with the homomorphism `h_* ∂ ρ⁻¹` on all
maps of pairs `(Dⁿ⁺¹, Sⁿ) → (Xₙ₊₁, Xₙ)` is `TopComb.RelGCWComplex.simpleObstructionCochain_pairs`. The map `h
: Xₙ → Y` is a map, and the independence of its homotopy class is a separate statement.

**Display II(3.11) and Lemma II(3.12), the proof (more general).** The homomorphism `Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)`
is constructed from cubical chains by a deformation of cubes into `Xₙ`. The skeleton `Xₙ` does not have to be
path connected or simply connected.

**II(3.10)–(3.20), pp. 114–121 (encoding).** The statements `…_general` are for `n ≥ 1`, with coefficients
`Hₙ(Y; ℤ)`, and targets with `TopComb.HurewiczTarget Y n`. For `n = 1` these are all path connected `1`-simple
spaces, that is, with commutative fundamental group, and there is no restriction. For `n ≥ 2` they are the `(n
− 1)`-connected spaces. This is the assumption of the book from (3.15) on. For `n`-simple targets in (3.10), (3.13)
and (3.14) see the next paragraphs. For compact Lie groups see
`Section3Lie.lean`.

**II(3.10), (3.13), (3.14), `n`-simple targets, pp. 114-119 (encoding).** `n = m + 2`; `n = 1` is contained in
the statements `…_general` of `Sections35More.lean`. `Y` is path connected and `n`-simple, without a condition
on the homotopy groups below `n`. `G` is discrete; for compact Lie groups see `Section3Lie.lean`. The difference cochain is defined by the obstruction
cocycle on the cylinder, and its value on a cell is the class in `πₙ(Y)` of the map on `∂(I × Dⁿ)`
(`display_II_3_13_simple_cells`). The sign is fixed by (3.14). The naturality of (3.10) in `(X, A)` is stated
for cellular `G`-maps, and the one in `Y` for path connected `n`-simple spaces.

**II(3.10), (3.13)(iv), pp. 115-119 (more general).** `theorem_II_3_10_simple` has the hypothesis of the book
that `G` acts freely on `X ∖ A`. In `theorem_II_3_10_simple_representative` only the cells of dimension `n`
and `n + 1` have to be free, and in `proposition_II_3_13_simple_realization` only the `n`-cells. The other
statements need no hypothesis on the cells.

**II(3.8)–(3.17) for compact Lie groups, the group (more general).** `Section3Lie.lean` uses that `G` is a
topological group and locally path connected. Lie groups have this property (`lieGroup_II_3_lie`). Compactness
of `G` and the Hausdorff property of `X` and `Y` are not used. The library theorems are for a path-connected
normal subgroup `N` with discrete quotient in place of `G₀`.

**II(3.10)–(3.17) for compact Lie groups, coefficients (encoding).** There are two forms. For `n ≥ 2` the
coefficients are `πₙ(Y)`, where `Y` is path connected and `n`-simple; the group is written as `πₙ(Y, y₀)`, and
the coset of `g ∈ G` acts by composition with the translation by `g` on the set `[Sⁿ, Y]` of free homotopy
classes. The subgroup `G₀` acts trivially on it. For `n ≥ 1` there is the form with coefficients `Hₙ(Y; ℤ)`
and targets with `TopComb.HurewiczTarget Y n` (suffix `_homology`). For `n = 1` these are the path connected
spaces with commutative fundamental group, that is, the path connected `1`-simple spaces, and `H₁(Y; ℤ)` is
`π₁(Y)`. The two forms together have the hypotheses of the book.

**II(3.10)–(3.12) for compact Lie groups, the proof (more general).** The homomorphism `h_* ∂ ρ⁻¹` on
`Hₙ₊₁(Xₙ₊₁, Xₙ)` is constructed from singular cubes, which are deformed into `Xₙ` by cellular approximation
for relative `G`-complexes. The skeleton `Xₙ` need not be path connected, so the reduction to path components
on p. 115 is not used. On the class of a characteristic map the homomorphism has the value described on p. 116
(`display_II_3_11_value_lie`).

**II(3.10), (3.11), (3.13)(iv) for compact Lie groups (more general).** The book assumes free action on `X ∖
A`. The library theorems need only free cells of the dimensions `n` and `n + 1` for (3.10), `n + 1` for
(3.11), and `n` for (3.13)(iv). The other parts of (3.10)–(3.14) have no hypothesis on the cells.

**II(3.13)–(3.17) for compact Lie groups, signs (reading).** As for discrete groups, the difference cochain is
normalized by (3.14), `δd(h₀, k, h₁) = c(h₀) − c(h₁)`. With `∂z = [1] − [0]` it is the negative of `c^{n+1}(F)
∘ σ_z`. The class `γ(f₀, k, f₁)` is the class of this cochain, which is `(−1)ⁿ⁺¹ σ⁻¹γ(F)` for the suspension
isomorphism (3.9) (`display_II_3_16_suspension_lie`). The statements (3.16) and (3.17) do not depend on this
sign.

**II(3.16), (3.17) for compact Lie groups (encoding).** The classes `γ(a, k, b)` are defined for a
`G`-homotopy `k` between the restrictions to `Xₙ₋₁`. They depend only on the restriction of `k` to `A`
(`proposition_II_3_16_base_lie`), and every `G`-homotopy on `A` extends to `Xₙ₋₁` by (3.15). In (3.16)(iv) the
homotopy starts at the restriction of `a` to `A` and has an arbitrary end
(`proposition_II_3_16_realization_lie`). (3.17) is stated for `X = Xₙ`, as in the book.

**II(3.16), (3.17) for compact Lie groups, complexes with higher cells (more general).** (3.16) is proved for
relative complexes of any dimension and `G`-maps on `Xₙ` which extend to `Xₙ₊₁`. For these maps
`theorem_II_3_17_image_lie` gives the classification by `𝔥ⁿ_G(X, A; πₙ Y)`. If the dimension of `(X, A)` is at
most `n`, every `G`-map on `Xₙ` has this property.

**II(3.10)–(3.17), relation to discrete groups (addition).** For discrete `G` the obstruction cocycles,
difference cochains and classes over `G/G₀` are those of the ordinary cellular complex of `(X, A)`
(`TopComb/GCW/ObstructionLie/Discrete.lean`). The theorems (3.10), (3.16)(iv), the vanishing criterion of
(3.16) and (3.17) for discrete groups are derived from the general ones in `DiscreteTheorems.lean`. The files
for discrete groups assume that `X` is Hausdorff, because they use the relative CW structure of `(X, A)`.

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

**Chapter II, Section 4, pp. 122–130.** The group `G` is finite; the book works with a compact Lie
group. Then all groups `WK` are finite and every `G`-complex has finite orbit type.
This version is confirmed by the maintainer. Kind: weaker.
The statements for compact Lie groups are in `Section4Lie.lean`; their differences from the book follow below.

**Chapter II, (4.1)–(4.3), p. 123.** The obstruction is defined for `n(H) ≥ 2`, and its coefficients
`πₙ(Y^H)` are written as `Hₙ(Y^H; ℤ)`, isomorphic by the Hurewicz theorem. The condition (4.3) is
that the cells of `(X^H, X^{>H})` have dimension at most `n(H)`.
This version is confirmed by the maintainer. Kind: weaker (`n(H) ≥ 2`), encoding (coefficients).

**Chapter II, (4.4), (4.6)–(4.9), pp. 123–125.** The pair `(U, B)` is written as the pair `(Uₙ, B)`
of the skeletal filtration, with `dim U ≤ n` and `n ≥ 1`, and the identification of `M` with `ℤ` as
an abelian group is an isomorphism.
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter II, (4.8), p. 124.** The hypotheses are `dim B ≤ n - 2` and `Hₙ(U; ℤ) ≅ ℤ`; both are used
in the argument on p. 124 through `Hₙ(U, B) = Hₙ(U) ≅ ℤ`. With `dim B = n - 1` the map `j` need not
be injective: let `W = ℤ/2`, `n = 2`, and let `B` be a graph with one fixed vertex, two loops `y`,
`wy` which are interchanged, and a loop `z` which is reflected. Attach a free orbit of 1-cells
`a`, `wa` at the vertex, a free orbit of 2-cells along `a·wa·y`, and a free orbit of 2-cells along
`z`. For the trivial module `M = ℤ` the group `𝔥²_W(U, B; M)` is `ℤ ⊕ ℤ/2`. This example is a
computation by hand and is not formalized. Proposition (4.9) is proved under the hypotheses of the
book.
This version is confirmed by the maintainer. Kind: weaker.

**Chapter II, (4.10), p. 125.** The dimension of `X^K` is at most `n(K)`. For `n(K) = 0` only
`Y^K ≠ ∅` is assumed, and the conditions on `P(K)`, `M(K)` and `Q(K)` are assumed for `n(K) > 0`.
The set `φ(G, X, Y)` consists of the isotropy groups `K` for which `π_{n(K)}(Y^K)` is not trivial.
The choice of orientations with `d(f^K) = d(f^L)` for conjugate `K` and `L` uses that `n(K)` depends
only on the conjugacy class of `K`.
This encoding is confirmed by the maintainer. Kind: encoding.

**Chapter II, (4.11), p. 126.** Part (i) has no restriction on `n(K)`. Parts (ii) and (iii) are
proved for `n(K) ≥ 2`, and part (iv) if `n(K) ≠ 1` for all `K` in `φ(G, X, Y)`. In (iii) the
condition `dim X^{>K} < n(K)` is not needed.
This version is confirmed by the maintainer. Kind: weaker ((ii)–(iv)), stronger ((iii)).

**II(4.1)-(4.3), pp. 122-123 (encoding).** For `n(K) = 1` the condition (4.1) says that `Y^K` is path
connected with commutative fundamental group. The coefficients `π₁(Y^K)` are written as `H₁(Y^K; ℤ)`. `G` is
finite.

**II(4.11), p. 126, `n(K) = 1`.** The statements with names ending in `_general` treat all `n(K) ≥ 1`. The
book assumes `n(K) > 0` in (ii) and (iii), and the condition `1 + dim X^{>K} < n(K)` in (iv) implies it. If
`n(K) = 1`, then `Y^K` is path connected with `π₁(Y^K) ≅ ℤ`; the higher homotopy groups are arbitrary, so
`Y^K` need not be a homotopy circle. In (iii) the condition `dim X^{>K} < n(K)` is not needed.

**II(4.10), p. 125, `n(K) = 0` (encoding).** `TopComb.ZeroHopfAssumptions` adds the conditions for `n(K) = 0`
to `TopComb.HopfAssumptions`: `H̃⁰(X^K; ℤ) ≅ ℤ`, `π₀(Y^K)` has two elements, and `H̃⁰(Y^K; ℤ) ≅ H̃⁰(X^K; ℤ)`
as `WK`-modules. The reduced group is the cokernel of `H⁰(pt; ℤ) → H⁰(U; ℤ)`. Orientations and degrees for
`n(K) = 0` are `TopComb.ZeroHopfOrientation`; those for `n(K) > 0` remain `TopComb.HopfOrientation`.

**II(4.10)(ii), p. 125, `n(K) = 0` (reading).** The connectivity condition on `Y^K` is printed for `n(K) > 0`.
For `n(K) = 0` it is assumed that `Y^K ≠ ∅` for all isotropy groups `K` of `X`. This is needed for (4.11)(i).

**II(4.11), p. 126, `n(K) = 0` (reading).** (i) contains all groups. (ii) and (iii) are printed for `n(K) >
0`. In (iv) the condition `1 + dim X^{>K} < n(K)` with `dim ∅ = -1` gives `n(K) > 0` for all `K` in `φ(G, X,
Y)`. So the theorem contains no condition on the degrees `d(f^K)` with `n(K) = 0`; other groups `L` with `n(L)
= 0` may occur in (ii) and (iii). `theorem_II_4_11_all` is the printed theorem in this reading, for finite
`G`.

**II(4.11), p. 126, `n(K) = 0` (more general).** For `n(K) = 0` the space `X^K` has two points, `|WK| ≤ 2` and
`d(f^K)` is `-1`, `0` or `1`. The congruence (iii) holds for all `f₀`, `f₁`. The conclusion of (ii) holds for
`d = -1, 0, 1` if `X^{>K} = ∅`; the condition on `d` is needed. In (iv) groups with `n(K) = 0` are admitted if
`π₀(f₀^K) = π₀(f₁^K)` is required for them. This follows from `d(f₀^K) = d(f₁^K)` if `WK ≠ 1` or `d(f₀^K) ≠
0`. Two constant maps of the two-point space with different values have degree `0` and are not homotopic
(`example_II_4_11_iv_zero`).

**II(4.10), p. 125, compact Lie groups (more general).** The topological dimension of `X^K`, the covering
dimension, is at most `n(K)`; the book has equality. For `n(K) = 0` only `Y^K ≠ ∅` is assumed; the conditions
on `P(K)`, `M(K)` and `Q(K)` are assumed for `n(K) > 0`. The spaces `Y^K` are nonempty for all isotropy groups
`K` of `X`, as for finite groups.

**II(4.10), (4.11), pp. 125–126, compact Lie groups (encoding).** `Iso(X)` and `φ(G, X, Y)` are sets of
subgroups (`TopComb.isotropyTypes`, `TopComb.weylSupport`). The degrees are a function on the groups `K` in
`φ(G, X, Y)` with `n(K) > 0`. If `n(K)` depends only on the class of `K`, the orientations can be chosen such
that the degrees are a function on the classes of closed subgroups. The conditions `dim X^{>K} < n(K)` and `1
+ dim X^{>K} < n(K)` with `dim ∅ = -1` are `HasCoveringDimLT (fixedAbove K X) (n K)` and `0 < n(K)` with
`HasCoveringDimLT (fixedAbove K X) (n(K) - 1)`.

**II(4.11)(iii), p. 126, compact Lie groups (more general).** The condition `dim X^{>K} < n(K)` is not needed.

**II(4.1)–(4.3), p. 123, compact Lie groups (encoding).** For finite `WH` the obstruction is defined for all
`n(H) ≥ 1` with the coefficients `Hₙ(Y^H; ℤ) ≅ πₙ(Y^H)`. The finiteness of `WH` is given as "`WH` is
discrete", which is equivalent for closed `H`.

**II(4.1)–(4.3), p. 123, infinite `WH` (reading).** The cells of `(X^H, X^{>H})` have dimension less than
`n(H)` (p. 127), so the obstruction group is zero. The statement is that `f^H` and `h^H` are `WH`-homotopic
relative to `X^{>H}`. The cohomology groups `𝔥ⁿ_{WH}` for infinite `WH` are not defined here.

**II(4.16), (4.18), p. 130, compact Lie groups (encoding).** The products over the classes are products over a
set of representatives, as for finite groups. This set is finite, since `X` has finite orbit type, and it is
in bijection with the set of classes (`TopComb.ConjRepresentatives.equivClasses`).

**II(4.19), pp. 130–131, compact Lie groups (more general, encoding).** The hypotheses (i)–(vii) are
`TopComb.LieCongruenceAssumptions`. The dimension of `X^H` is at most `n(H)`; `A` is not assumed to be finite
dimensional.

**II(4.19), pp. 131–132, the proof (another proof).** The congruence for `(H)` is the congruence for the
trivial subgroup of the finite group `WH` in the theorem for finite groups, applied to the `WH`-spaces `X^H =
Σ(A^H)` and `Y^H`. The degrees at the subgroups of `WH` are integral multiples of degrees `d(f^K)` with `K ⊇
H` in `φ(G, X)`. By (4.18) the congruences describe the image.

**II(4.11) for representation spheres of compact Lie groups (addition).** The library has the theorem for maps
`S^V → Y`, `V` a representation of a compact Lie group
(`lib/TopComb/EquivariantHomotopy/RepresentationSpheresLie/`):
`TopComb.SphereHopfAssumptions.isGHomotopic_iff` and `.isPointedGHomotopic_iff`, for self-maps of `S^V`
`TopComb.sphereSelfMap_homotopic_iff_of_lie`, and for maps `S^V → S^W` `TopComb.sphereMap_homotopic_iff`. It
is used for (8.4). The following notes concern this version.

**II(4.11), pp. 126–127, for `X = S^V` (encoding).** The book uses a `G`-complex `X`. Here `S^V` is a `G`-ENR.
For an isotropy group `K` with finite `WK` the pair of `(S^V)^K` and the points with larger isotropy group is
a finite relative complex for the finite group `WK`, with free cells of dimension at most `dim V^K`. For
infinite `WK` the extension of homotopies uses the extension theorem for one orbit type of a `G`-ENR.

**II(4.10), pp. 125–126, for `X = S^V` (restricted).** The integers are `n(K) = dim V^K`. The conditions on
`Y^K` are required for the isotropy groups `K` of `S^V`, and degrees are defined for finite `WK`, `dim V^K >
0` and `πₙ(Y^K) ≠ 0`.

**II(4.11)(i)–(iii), pp. 126–127, for `X = S^V` (more general).** Maps and homotopies are extended from a
closed invariant subspace `A` which is a `G`-ENR. For the statements on degrees `A ∩ V` is a finite union of
linear subspaces.

**II(4.11)(iv), p. 126, for `X = S^V` (encoding).** The condition `1 + dim X^{>K} < n(K)` is a condition on
the dimensions of the spaces `V^L` for the isotropy groups `L > K` (`TopComb.HasCodimGap`). It holds if the
dimensions `dim V^H` satisfy `TopComb.HasEvenGaps`, for instance for complex representations with `V^G ≠ 0`.

**II(4.11), for `S^V → S^W` (reading).** The degrees are those at the groups `K` with `WK` finite and `dim V^K
= dim W^K`. The condition on the orientations is an isomorphism `Hⁿ((S^W)^K; ℤ) ≅ Hⁿ((S^V)^K; ℤ)` of
`WK`-modules; for complex representations it always holds.

**Chapter II, (4.12), (4.13), pp. 127–128.** In the notation `n = k + 1`, `n ≥ 1`; that the `rᵢ` are
positive is not needed. The spheres `S(r₁, …, rₙ)` are all the unit sphere of `ℂⁿ`, and the degree of
a map between them is `ContinuousMap.sphereDegree`, the degree in reduced integral homology. For `n ≥
2` it is the degree used in (4.11), for the same generator of `H²ⁿ⁻¹` on both sides
(`degree_eq_mapDegree`), and the proof applies (4.11) to a cell structure of `S(r₁, …, rₙ)` with one
free cell in each dimension `0, …, 2n - 1`. For `n = 1` the `ℤ/m`-maps between circles are classified
directly, by lifting to `ℝ → S¹`. The lift of a homotopy equivalence of lens spaces on p. 128
(`lift_II_4_13`) is stated for `n ≥ 2`, where the sphere is simply connected. This encoding is
confirmed by the maintainer. Kind: encoding.

**Chapter II, (4.15), p. 129.** A pointed `G`-complex `A` is a relative `G`-complex `(A, a₀)`, and
`ΣA` is the quotient of `I × A` by `{0, 1} × A ∪ I × a₀`. The group `G` may be any locally compact
group.
This version is confirmed by the maintainer. Kind: stronger.

**Chapter II, (4.16)–(4.18), p. 130.** The hypotheses of (4.11)(iv) are assumed, with `n(K) ≠ 1`,
and `n(K)` depends only on the conjugacy class of `K`. The product over conjugacy classes is a
product over a set of representatives. The group laws of `[ΣA, Y]⁰_G` are derived from the
injectivity and additivity of the degrees, those of `[ΣA_s, Y]⁰_G` from the surjectivity of the
restriction. In (4.17) the group `G` is not trivial, and the trivial group belongs to
`φ(G, ΣA, Y)`.
This version is confirmed by the maintainer. Kind: encoding, weaker (`n(K) ≠ 1`).

**II(4.16)–(4.18), p. 130 (more general).** `n(K) = 1` does not occur: `Y^G` is simply connected and `ΣA` has
a fixed point, and with `1 + dim X^{>K} < n(K)` this gives `n(K) ≠ 1` (`assumption_II_4_16_ne_one`).

**II, p. 129, suspension maps (encoding).** `σX` is `I × X` glued to two points along `{0, 1} × X`, so `σ∅ =
S⁰`, with the base point `0 × X`. `ΣA` is the suspension of (4.15). The degree statement is for orientations
of `X^H` and `Y^H` in a degree `k ≥ 1` and the orientations of the suspensions which correspond to them under
the suspension isomorphisms.

**II, p. 129, suspension maps (more general).** `X` and `Y` are arbitrary `G`-spaces and `G` is a locally
compact group.

**II, p. 129, the hypotheses (4.10) for the suspensions (encoding).** `Σ^{k+2}σX` for `k ≥ 0` in place of
`ΣⁿσX` for `n ≥ 2`. The dimensions of the fixed sets are `n(K) + n + 1` for `X^K ≠ ∅` and `n` for `X^K = ∅`
(`TopComb.suspendedDimension`). `G` is discrete. The groups `K` with `n(K) = 0` are included
(`unnumbered_II_4_p129_hypotheses_zero`); `unnumbered_II_4_p129_hypotheses` needs only
`TopComb.HopfAssumptions` and `n(K) > 0`.

**II, p. 129, `(ΣⁿσX)^G = Sⁿ` for `X^G = ∅` (more general).** The homeomorphism exists for every subgroup `H`
with `X^H = ∅`, all `n ≥ 0`, every `G`-space `X` and every locally compact group `G`. The same generality
applies to the isotropy groups.

**II, p. 130, rational congruence after (4.18) (reading, encoding).** The numbers `a_K`, `K ≠ 1`, are indexed
by a set of representatives of the classes in `φ(G, ΣA, Y)`, `a_1` is set to `0`, and the trivial group
belongs to `φ(G, ΣA, Y)`. The sum `∑ a_K d(f^K)` is an integer for every `f`, and the congruence is between
integers. In `congruence_II_4_18_singular` the group is not trivial.

**II, p. 130, congruences on `[X, Y]_G` (reading).** The book does not write out the congruences. By the
passage to `[Σ²σX, Σ²σY]⁰_G` one gets, for each `K` in a set of representatives of the classes in `φ(G, X,
Y)`, rational numbers `a_L` with `a_K = 0` and `c`, with `d(f^K) ≡ c + ∑ a_L d(f^L)` modulo `|WK|` for all
`G`-maps `f`. If `X^G = Y^G = ∅`, the group `G` belongs to the set `φ` of the suspensions, and the degree of
`(Σ²σf)^G`, which does not depend on `f`, gives the constant `c`. In the other cases `c = 0`. The second
statement is that the differences of the systems of degrees lie in a subgroup of `ℤ^R` of index `∏ |WK|`. The
dimension hypothesis is `1 + dim X^{>K} < n(K)`, as in (4.16), and `G` is finite.

**Chapter II, (4.19), (4.20), pp. 130–132 (restricted, encoding).** `G` is finite, so that `φ(G)` consists
of the classes of all subgroups. The hypotheses (i)–(vii) are the fields of
`TopComb.CongruenceAssumptions`, with "dimension at most `n(H)`" for the complexes `X^H`; the products
over conjugacy classes are products over a set `R` of representatives.

**II(5.4)–(5.5), (5.7)–(5.12), pp. 134–136.** The representation ring is the continuous
one of any compact group. The character of the alternating exterior sum is `det(1 −
ρ(g))`. Character injectivity proves (5.5) in the ring itself. Virtual classes are treated
by formal power series. Evaluation of a quotient at `g` is independent of its presentation
when the denominator is nonzero. This holds for the moving summands of the restrictions to
the closure of the powers of `g`, giving the division step of (5.7). This version is
confirmed by the maintainer.

**II(5.10), p. 136, integrality.** For finite groups, `number V W C` computes `n(V − W, C)` directly from these
moving summands. The proof of (5.10) uses products of coprime Adams transforms
for rationality. Equality of fixed dimensions for all `D ≤ C` implies
integrality by divisibility of the exterior classes on `C`, without a choice
of character exponents or a matching of summands. The printed hypothesis
`dim V_C ≤ dim W_C` alone does not give integrality; see the example under
Lemma II(5.10) below.
This version is confirmed by the maintainer.

**II(5.9), (5.11) and (5.12), pp. 135–136, conditional.** The degree congruences use `DegreeEquation`, the
character identity (5.3) after substituting (5.6). This identity implies (5.9), the exact quotient in (5.11),
and the modulus of (5.12) for zero underlying degree and `l` additional moving complex dimensions. For
equivariant maps of finite groups the identity is proved in `Section5Congruences.lean`, and (5.9), (5.11) and
(5.12) hold there without this hypothesis. This version is confirmed by the maintainer.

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

**II(5.12), p. 136 (restricted).** `example_II_5_12` is for `l ≥ 1`. The number `λ(V - W, G)` is computed in
`display_II_5_12`.

**II(5.12), p. 136 (more general).** The degree of `f^G` is zero, for every map `f`, without equivariance
or base points.

**II(5.12), p. 136 (encoding).** The degree is taken after an identification of `S^W` with a Euclidean unit
sphere.

**II(5.1)–(5.18), pp. 133–139, representations (encoding).** Complex representations are finite-dimensional
complex inner product spaces with a homomorphism to the group of linear isometries. The numbers `n(V − W, C)`
are those of the associated objects `contRep ρ`, `contRep σ`: `number (contRep ρ) (contRep σ) C`.

**II(5.1), p. 133 (restricted, encoding).** `G` is finite. The reduced group is the group of the classes with
restriction zero to the point at infinity; every such class is a unique multiple of `b(V)`.

**II(5.2), (5.3), p. 134 (restricted, more general).** `G` is finite. The K-theory degree `a(f)` is defined
for all pointed `G`-maps `f : S^V → S^W`, for all dimensions of `V^H` and `W^H`. The diagram and the equation
in `R(C)` are stated for each subgroup `C` of `G`; in the book `C` is cyclic.

**II(5.2), p. 134 (encoding).** The groups are `K_C(S^V)`, not reduced; the maps are the ring homomorphisms
induced by `f`, `f^C` and the inclusions of the fixed points. `V_C` is the orthogonal complement of `V^C`, and
`λ(V_C)` is the alternating sum of its exterior powers in `R(C)`. The horizontal maps are given by their
values on the Bott classes, with `d(f^C)` for the lower one.

**II(5.3), p. 134, base points (reading).** `f` is pointed, so that `f^* b(W)` restricts to zero at the base
point and is a multiple of `b(V)`. The congruences (5.9), (5.13) and (5.14) do not need this condition.

**II(5.3), p. 134 (other proof).** The equation is first proved for radial maps. For a pointed map `f` the
degree `d(f)` is defined with a radial map `V ⊕ ℂ → W ⊕ ℂ`; the maps `S^{V ⊕ ℂ} → S^{W ⊕ ℂ}` given by this
radial map and by `f ∧ id` have the same K-theory degree, since they are related by maps `S^{V ⊕ ℂ} → S^{V ⊕
ℂ}` and `S^{W ⊕ ℂ} → S^{W ⊕ ℂ}` which are `G`-homotopic to the identity.

**II(5.6), p. 135 (restricted).** `G` is finite. `proposition_II_5_6_ring` is the statement in `R(C)` for each
subgroup `C`; `proposition_II_5_6` and `proposition_II_5_6_lambda` give the character at a generator of `C`.

**II(5.9), (5.13), (5.14), pp. 135–136 (more general).** The maps `S^V → S^W` need not preserve the base
point. The congruences are proved for maps `S(V) → S(W)` as well.

**II(5.9), p. 135, degrees (encoding).** The degree of a map `S^V → S^W` is the degree of a suspension, a map
of the unit spheres of `V ⊕ ℂ` and `W ⊕ ℂ`, after a complex isometry. It is `0` for different dimensions. For
self-maps of `S^V`, `V ≠ 0`, it is the degree in cohomology. For pointed maps of `S⁰` it is `1` for the
identity and `0` for the constant map. The degree of the map between empty unit spheres is `1`.

**II(5.12), p. 136 (more general).** In `example_II_5_12_character` `W` is an arbitrary representation of the
group of order two.

**II(5.13), (5.14), p. 136 (encoding, more general).** `G` is an arbitrary group and `H` a subgroup for which
`WH = NH/H` is finite; no topology on `G` is used. The groups `K` in (5.13) are the preimages of the subgroups
of `WH`. The sum contains the groups `K` with `K/H` not cyclic, with coefficient `0`. The congruence is an
equation with an integral multiple of `|WH|`; the coefficients are rational. `n(H, K)` is the sum of `n(V^H −
W^H, K'/H)` over the groups `K'` conjugate to `K` with `H` normal in `K'`.

**II(5.14), p. 136, integrality (encoding).** The integers `n(H, K)`, with `n(H, H) = 1`, are stated for
finite `G` (`display_II_5_14_integral`) and for the classes in `φ(G)` of a compact Lie group
(`display_II_5_14_integral_lie`).

**II(5.17), (5.18), p. 138 (encoding).** In `Section5Congruences.lean` `G` is finite; for compact Lie groups
see `Section5Lie.lean`. A function on conjugacy classes is a function on the subgroups which is constant on
conjugacy classes. In (5.18) the subgroups are treated one conjugacy class at a time, for a family of
subgroups which is closed under conjugation and under larger groups; the groups are in the lowest universe
there.

**II(5.15), p. 137 (encoding).** Representations are unitary with continuous orbit maps. The degree of the
map between empty spheres is `1`, and `d(f^H)` is `0` if the dimensions differ.

**II(5.15), p. 137 (reading).** The assumptions used are `dim V^C = dim W^C` and equal numbers of weights.

**II(5.15), p. 137 (more general route).** The proof does not use K-theory. The map is composed with power
maps and compared through the cyclic subgroups of the circle.

**II(5.19) Exercise 1, p. 139, complex representations (encoding).** For real representations see the last paragraphs
on this exercise. `G` is a finite abelian group, in
the "only if" part and in the equivalence in the lowest universe.

**II(5.19) Exercise 1, p. 139 (more general).** The "only if" part holds for all subgroups `H`. If `G/H` is
not cyclic, `V(H) = 0`.

**II(5.19) Exercise 1, p. 139 (encoding).** Representations are unitary, complex and finite-dimensional.
`V(H)` is the sum of the eigenspaces of the characters with kernel `H`, and `S V(H)` is a subspace
of `S(V)`.

**II(5.19) Exercise 1, p. 139, real representations (encoding).** Representations are finite-dimensional real
inner product spaces with a homomorphism to the linear isometries. `V(H)` is the sum of the irreducible
invariant subspaces with kernel `H`. `G` lies in the lowest universe.

**II(5.19) Exercise 1, p. 139, real representations (more general).** The "only if" part holds for all
subgroups `H`.

**II(5.19) Exercise 2, p. 139 (encoding).** The exercise is proved for compact Lie groups in the lowest
universe (`exercise_II_5_19_2_lie`). For finite groups (`exercise_II_5_19_2`) and tori
(`exercise_II_5_19_2_torus`) there are statements in all universes.

**II(5.19) Exercise 2, p. 139 (encoding).** Representations are unitary, complex and finite-dimensional. The
degree of `f^H` is `UnitaryRep.fixedDegree f H`. It is `1` for the map between empty spheres (`V^H = W^H =
0`), so that there is no condition at these `H`, and it is `0` if `dim V^H ≠ dim W^H`.

**II(5.19) Exercise 2, p. 139 (more general).** The converse is included. In the lowest universe a `G`-map
with all degrees one is shown to be a `G`-homotopy equivalence with an inverse of the same kind.

**II (5.13)–(5.19) for compact Lie groups, pp. 136–139 (encoding).** A compact Lie group is a compact
topological group with `TopologicalGroup.IsFiniteDimRealLieGroup G`. Complex representations are
finite-dimensional complex inner product spaces with a homomorphism `ρ` to the linear isometries such that
`(g, v) ↦ ρ g v` is continuous. `φ(G)` is the subspace `finiteWeylClasses G` of the space of conjugacy classes
of closed subgroups, and `C(G)` is `LocallyConstant (finiteWeylClasses G) ℤ`. The sums over `φ(G)` have
finitely many nonzero summands.

**II (5.13), (5.14), compact Lie groups (more general).** The congruences have no condition on the dimensions
of `V^H` and `W^H`, and the maps `S^V → S^W` need not preserve the base point. `V` and `W` may be arbitrary
unitary representations: only the finite group `WH` occurs in the proof, and equivariant K-theory is used for
finite groups only.

**II (5.17), (5.18), compact Lie groups (encoding).** The hypothesis `dim V^H = dim W^H` is stated for the
closed subgroups `H`. The integers `n(H, K)` in condition (i) are those of (5.14); they are given by their
values `n(H, K) = weylCoefficient ρ σ H K`, and `display_II_5_14_integral_lie` gives their existence. The
spaces and the group lie in the lowest universe. In (5.18) one conjugacy class is treated at a time, as in the
statement for finite groups.

**II (5.17), p. 138, continuity (more general).** Condition (iii) implies that `z` is continuous
(`theorem_II_5_17_continuity`), because nearby closed subgroups are subconjugate to a given one. So the
theorem holds for all functions `z : φ(G) → ℤ`.

**II (5.17), p. 138, compact Lie groups (other proof).** The realization is an induction over the finitely
many isotropy types of `S(V)` with finite `WH`. In each step the map is extended over the points with isotropy
group `H`; the extension uses a relative `WH`-complex on `S(V)^H` for the finite group `WH`. The points with
isotropy groups of infinite Weyl group do not contribute to the degrees.

**II (5.17), comparison with finite groups.** For a finite group
`UnitaryRep.exists_fixedDegree_eq_iff_of_lie_of_finite` derives the statement of `theorem_II_5_17` from the
theorem for compact Lie groups, in the lowest universe. `theorem_II_5_17` uses functions on all subgroups
instead of functions on `φ(G)`.

**II §5, p. 137, the sign (more precise).** The sign in `d(f^K) = ± d(f^L)` can be chosen independently of
`f`.

**II (5.19) Exercise 2, compact Lie groups (encoding).** The condition is `d(f^H) = 1` for the closed
subgroups `H`. The dimensions of `V^H` and `W^H` are equal if such a map exists
(`exercise_II_5_19_2_dimensions`, which holds for every group), so no condition on the dimensions is needed.

**II(5.16), p. 137.** The real representations may be continuous representations of any
compact connected abelian group. Their fixed dimensions are compared on closed subgroups.
A torus needs only the finite subgroups. The proof counts the complex weights trivial on
each subgroup by Haar integration. Inverting these counts on the finite set of kernels
recovers the multiplicities up to complex conjugation, which determines the real
character. This version is confirmed by the maintainer.

**II §6, p. 140, `ω₀ᴳ(X; Y)` (encoding).** The direct limit is formed over the complex
representations on the spaces `ℂⁿ`, and each complex representation defines elements of it. Two
elements are identified if and only if they agree after stabilization along isomorphisms
`U ⊕ V ≅ W ≅ U' ⊕ V'`. `independence_II_6` is the independence for fixed `U`, `V`, `W`.

**II(6.3)–(6.6) for the spectrum of spheres (more general in `G`).** `G` is an arbitrary group without
topology; for a finite group this is the book's situation. The representations of `G` are not required to be
continuous, so for a compact Lie group of positive dimension the group differs from that of the book. The
groups over the continuous representations are in `Section6LieStable.lean`.

**II §6, p. 140, `ω₀ᴳ(X; Y)` for compact Lie groups (encoding, more general).** The direct limit is formed
over the continuous finite-dimensional complex representations. The definition and (6.3)–(6.6) are stated for
every topological group `G`; compactness is used only for `limit_II_6_lie`. The actions on `X` and `Y` are not
assumed to be continuous, and the base points are fixed points.

**II §6, p. 140, directed set (encoding).** For a compact Lie group the limit is described by a sequence `V_0,
V_1, …` of continuous representations with `V_{i+1} ≅ V_i ⊕ W_i`. The equality of two elements given over
`V_i` is stated with some isomorphism `U ⊕ V_i ≅ V_j`. The Lie group enters by an atlas of charts, from which
the countable basis of the topology follows.

**II §6, p. 140, the group structure (encoding).** As for `group_II_6`, the sum is defined for the
representations `ℂ ⊕ V`.

**II §6, p. 143, Remark (i) (restricted).** The class of representations is closed under direct sums and
isomorphisms as in the book, and in addition under subrepresentations, and it contains the trivial
representation `ℂ`; the last condition is used for the group structure. `remark_II_6_i_lie` is the statement
for the spectrum of spheres, `remark_II_6_i_spectrum_lie` for all spectra.

**II §6, p. 146, restriction (more general).** The restriction is formed for each continuous homomorphism `H →
G`, not only for the inclusion of a closed subgroup.

**II(6.2), p. 141 (encoding).** A spectrum is `TopComb.IndexedSpectrum G`. The structure maps `φ` are indexed
by `U`, `V`, `W` together with an isomorphism `U ⊕ V ≅ W`, and the equivalences `h` by an isomorphism `V ≅ W`.
Axiom (iii) is stated for targets of the form `V ⊕ W`. `G` is a group without topology.

**II, p. 142, the groups `χ_nᴳ(X; Y)` (encoding).** The direct limit over the complex `G`-modules is a
quotient of the disjoint union of the sets `[S^V ∧ X, E(V) ∧ Y]⁰_G`.

**II(6.3)–(6.6) for general spectra (more general).** `G` is an arbitrary group and the spaces are arbitrary
pointed `G`-spaces.

**II(6.4) for general spectra (restricted).** For an arbitrary group `G` the orbits of the real representation
`A` are assumed to be bounded. This holds for finite `G` (`proposition_II_6_4_spectrum_finite`) and for
trivial representations. For compact groups and continuous representations see
`proposition_II_6_4_spectrum_lie`.

**II(6.5), (6.6) (encoding).** For `n < 0` the map of (6.5) is the identity up to the identification
`S^{-n} = S^{-n-1} ∧ S¹`. (6.6) is indexed by `n` with `m = -(n + 1)`, where `ω_Gᵐ = ω_{-m}ᴳ`.

**II, p. 140, the group structure (encoding).** The sum on `[S^V ∧ X, S^V ∧ Y]⁰_G` is defined for
representations of the form `ℂ ⊕ V`, `ℂ` with trivial action; the book has complex `V` with
`V^G ≠ 0`. Each such representation is isomorphic to one of this form, since the fixed
subspace has an invariant complement; this remark is not stated in Lean.

**II(6.3) (more general).** The group `G` is an arbitrary group without topology, and the spaces are
arbitrary pointed `G`-spaces.

**II, p. 142, the sequence before (6.3) (reading).** The display shows
`[X, A] → [Y, A] → [C(f), A]` with the maps `f*` and `Pf*`. Contravariant maps go in the opposite
direction, as in (6.3). The sequence is used in this direction.

**II(6.7), (6.8) (encoding).** The theories are defined on a full subcategory `C` of the category of
pointed `G`-spaces. The suspension maps are required for `X` such that `X` and its suspension are in
`C`, and exactness for `f` such that the mapping cone is in `C`. Equalities of degrees in the group
`A` of (6.8) appear as canonical isomorphisms.

**II(6.8) (encoding).** In `definition_II_6_8` the group `G` is finite, since `R(G)` is the representation ring of the
library. `definition_II_6_8_lie` is the definition for compact Lie groups.

**II(6.8), axioms (iv) and (v) (reading).** The twist on p. 145 is printed as
`S¹ ∧ S^V → S¹ ∧ S^V`; it is read as the exchange `S¹ ∧ S^V → S^V ∧ S¹`. The diagram on p. 145 has
an entry `h^{a+V}`, which is read as `h_{a+V}`.

**II(6.8), pp. 144–146, stable homotopy as a stable theory (encoding).** In `theory_II_6_8` the group `G` is finite; for
compact Lie groups see `theory_II_6_8_lie`. The spectrum is the spectrum of spheres. The theory is graded over `R(G) × ℤ`, with the two inclusions as the maps `R(G) → A` and `ℤ →
A`; for the gradings over `RO(G)` and `ℤ` see below. For each degree a pair `(U,
V)` of representations with this degree is chosen; the group for each other pair of the same degree is canonically
isomorphic (`TopComb.DegreePair.transition`, `TopComb.stableHomotopyTheoryEquiv`).

**II(6.8), pp. 144–146, stable cohomotopy (encoding).** In `theory_II_6_8_cohomology` the group `G` is finite; for
compact Lie groups see `cohomotopy_II_6_8_lie`. The spectrum is the spectrum of spheres smashed with a pointed `G`-space `Y`. The theory is graded over `R(G) × ℤ`. Its group in
the degree `V - U` is `ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`; for each degree one pair `(U, V)` is chosen, and the group for
each other pair of the same degree is naturally isomorphic.

**II, p. 145, the gradings over `RO(G)` and `ℤ` (reading).** For the maps `R(G) × ℤ → RO(G)` and `R(G) × ℤ →
ℤ`, `V ↦ dim_ℝ V`, the group of the new theory in the degree `b` is the direct sum of the groups in the
degrees over `b`. A theory with single groups needs natural isomorphisms between the groups in degrees with
the same image; if such a theory exists, then `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` for `V`, `W` with the same image.
For the grading over `ℤ` this concerns all `V`, `W` of the same dimension. For `RO(G)` single groups suffice,
see the next paragraph. For `ℤ` see the notes on the grading over `ℤ`. For compact Lie groups see
`theory_II_6_8_gradingRO_lie` and `theory_II_6_8_gradingInt_lie`.

**II, p. 145, the grading over `RO(G)` (reading, encoding).** A theory `h` graded over `R(G) × ℤ` with the two
inclusions as structure maps determines a theory over `RO(G)` with the groups `h_{s(c)}(X)`. The groups in the
degrees with the same image in `RO(G)` are identified by products with units of the graded cohomotopy ring.
The map `s : RO(G) → R(G) × ℤ` and the units (a homomorphism on a free abelian group) are chosen; the
construction is not canonical. `R(G) × ℤ → RO(G)` need not be surjective; in the degrees outside the image the
group is that of a representative of the coset. `C` is a class of pointed `G`-spaces which is closed under
suspensions, mapping cones, homeomorphisms and products with finite `G`-sets, since the action of stable
cohomotopy is used. This paragraph concerns finite groups; for compact Lie groups see the paragraphs on
`Section6GradingsLie.lean`.

**II, p. 145, the grading over `ℤ` (reading, addition).** Let `h` be a theory graded over `R(G) × ℤ`. A theory
`h'` over `ℤ` with natural isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)`, compatible with all suspension
isomorphisms, exists if and only if `h` has a system of Thom isomorphisms: natural isomorphisms `h_a → h_{a +
V - 2|V|}`, `|V| = dim_ℂ V`, for the complex representations `V`, which depend only on the isomorphism class
of `V`, are multiplicative for direct sums and commute with the suspension isomorphisms. The same holds for
cohomology theories. Equivariant K-theory of pointed compact Hausdorff `G`-spaces has such a system, by the
Thom isomorphism and periodicity. Stable equivariant cohomotopy, on a class of spaces which contains `S⁰`, has
one only for `G = 1`: for `G ≠ 1` and a representation `V ≠ 0` with `V^G = 0` the group `ω_G^V(S⁰)` is not
zero and `ω_G^{2|V|}(S⁰) = 0`, so that not even the groups in these two degrees are isomorphic. This paragraph
concerns finite groups; for compact Lie groups see the paragraphs on `Section6GradingsLie.lean`.

**II, p. 145, the grading over `ℤ` (encoding).** `C` is a class of pointed `G`-spaces. For the statements on
K-theory and cohomotopy it is closed under homeomorphisms, suspensions, mapping cones and products with finite
`G`-sets, as for `RO(G)`; the criterion needs no such condition. The theory over `ℤ` depends on the Thom
system.

**II, p. 145, the gradings for compact Lie groups (reading, encoding).** In `Section6GradingsLie.lean` the
stable groups are formed over the continuous complex representations, `R(G)` is their Grothendieck group
`(continuous G).RepGroup`, and `RO(G)` is the Grothendieck group `contRepRing ℝ G` of the continuous real
representations; for a compact group two real representations have the same class if and only if they are
isomorphic (`display_II_6_RO_lie`). As for finite groups the text of the book leaves open how the groups of
the new theory are formed. Both readings are given: sums of the groups in the degrees over `b`, and single
groups. For `RO(G)` single groups suffice for each theory over `R(G) × ℤ` with the two inclusions as structure
maps; the map `s : RO(G) → R(G) × ℤ` and the units are chosen, so that the construction is not canonical. For
`ℤ` single groups suffice if and only if the theory has a system of Thom isomorphisms for the continuous
representations.

**II, p. 145, the gradings for compact Lie groups (more general, encoding).** The statements on units and on
single groups over `RO(G)` use only that `G` is a compact topological group; the statements on sums of groups,
Thom systems and the necessary condition hold for each topological group. The class `C` of pointed `G`-spaces
is closed under homeomorphisms, suspensions with `S¹` and with the continuous complex representations, wedges
`X ∨ X` and mapping cones, and contains the points (`IsGradedActionStable`), since the action of the ring of
stable maps is used. This replaces the closure under products with finite `G`-sets in the statements for
finite groups; the criterion for `ℤ` needs no such condition.

**II, p. 145, stable cohomotopy and the grading over `ℤ` for compact Lie groups (addition).** Stable
equivariant cohomotopy, on a class of spaces which contains `S⁰`, has the same groups as a theory over `ℤ`
only for `G = 1`. A compact Lie group `G ≠ 1` has a continuous representation `V ≠ 0` with `V^G = 0`; the
Euler class in `ω_G^V(S⁰)` is not zero, and `ω_G^n(S⁰) = 0` for `n ≥ 1`. The example of equivariant K-theory
is given for finite groups only (`example_II_6_8_integerGrading_K`), since `K_G` in the degrees different from
zero is not defined in the library for compact Lie groups.

**II, p. 146, additivity (restricted, more general).** `K` is compact; for spaces `K` which are not compact the
statement does not hold in general, since a map of `K` can meet infinitely many summands (this remark is not
formalized). The spaces `X_j` are arbitrary pointed `G`-spaces, with no separation axiom and no cell structure. `additive_II_6_spectrum` is the
statement for each spectrum.

**II, p. 146, relative groups (more general, encoding).** They are formed for each unstable homology theory on
a class `C` of pointed `G`-spaces, and for pairs with a closed `G`-cofibration `A ⊆ X` such that `A⁺`, `X⁺`
and `X/A` are in `C`; a relative `G`-complex is such a pair. For the exact sequence `C` contains the one-point
spaces and is closed under `S¹ ∧ -` and under mapping cones (`TopComb.PointedGSpace.IsConeStable`). Excision
is stated for closed `S`, `A` with `S ∪ A = X`.

**II, p. 146, additivity for general spectra (restricted, more general).** `A` is compact. There is no
condition on the spaces `E(V)` or on the summands of the wedge.

**II(6.2) for compact Lie groups (encoding).** A spectrum is `TopComb.IndexedSpectrumOver (continuous G)`: the
spaces `E(V)` and the maps `φ` and `h` are given only for continuous finite-dimensional complex
representations. As in `definition_II_6_2`, the maps `φ` are indexed by an isomorphism `U ⊕ V ≅ W`, the
equivalences `h` by an isomorphism `V ≅ W`, and axiom (iii) is stated for targets of the form `V ⊕ W`.

**II, pp. 142–146, general spectra for compact Lie groups (more general).** The definition of the groups
`χ_nᴳ(X; Y)`, (6.3), (6.5), (6.6), the theories, the relative groups and the additivity are stated for every
topological group `G`. The actions of `G` on `E(V)`, `X` and `Y` are not assumed to be continuous, and the
base points are fixed points. Compactness is used for (6.4), for Remark (i) and for
`spectrumGroup_II_6_sequence_lie`.

**II(6.4) for general spectra and compact Lie groups (encoding).** The real representation `A` is
finite-dimensional and continuous. The group is compact, so that the orbits in `A` are bounded; this is used
for the map which interchanges the factors `S^A` and `E(V)`.

**II §6, p. 143, Remark (i) for general spectra (restricted).** As for the spectrum of spheres, the class of
representations is closed under direct sums and isomorphisms and in addition under subrepresentations, and it
contains the trivial representation `ℂ`. Its members are continuous representations of a compact group.

**II §6, p. 142, the direct limit over a directed set for general spectra (encoding).** The limit is described
by a sequence `V_0, V_1, …` of continuous representations with `V_{i+1} ≅ V_i ⊕ W_i`, which does not depend on
the spectrum. The equality of two elements given over `V_i` is stated with some isomorphism `U ⊕ V_i ≅ V_j`.
The Lie group enters by an atlas of charts.

**II §6, p. 146, additivity for general spectra and compact Lie groups (reading).** The theory `Y ↦ χ_nᴳ(A;
Y)` is additive for each compact pointed `G`-space `A`; the book has finite-dimensional complexes in the first
variable.

**II(6.9) (more general).** `display_II_6_9` is for finite groups, `display_II_6_9_lie` for closed subgroups of
compact Lie groups. `X` is an arbitrary pointed `H`-space
and `Y` an arbitrary pointed `G`-space; the book has complexes.

**II, p. 147, and II(6.12), first statement (reading).** "Sufficiently large" is made precise: for
`G`-complexes `X` of dimension at most `N` the representation `V` satisfies `dim V^H > N + 1` for all
`H` and `dim V^K > N + 1 + dim V^H` for all `K < H` (real dimensions). Such `V` exist, and each sum
with an arbitrary representation is again large. `Y` is a pointed `H`-complex.

**II, p. 147, the connectivity of `j` (another proof).** The book proves that `j_*` is bijective from
the connectivity of the inclusion of a finite wedge into the product. Here the bijectivity of `j_*`
is derived from the stable form of (6.12) and the stable range. The connectivity of `j` on fixed
point sets is `connectivity_II_6_j`; the proof of the bijectivity does not use it.

**II, p. 147, the inclusion of the wedge into the product (more general; another proof).** The representations
`V_j` may have different dimensions, and the spaces `Y_j` are Hausdorff spaces whose base point is a
`G`-cofibration. "`n`-connected" is `IsNConnected n`; for dimensions at least `d` the statement holds for `n <
2d`. The proof uses general position.

**II, p. 147, the fixed point sets of `Top_H(G, B)` (encoding).** The double cosets `KgH` are written as `H x
K` with `x = g⁻¹`.

**II, p. 147, the connectivity of `j` (encoding).** The minimum of the numbers of the book is expressed by two
families of inequalities for `n`: `n < 2 dim Fix(g⁻¹Kg, V)` for `KgH ∈ D(1)` and `n < dim Fix(g⁻¹Kg ∩ H, V)`
for `KgH ∈ D(2)`.

**II(6.12), second statement (more general).** The isomorphism `ω₀ᴳ(X; G₊ ∧_H Y) ≅ ω₀ᴴ(X; Y)` is
proved for each pointed `G`-space `X` and each pointed `H`-space `Y`, without a condition on the
dimension, with the map `w` of (6.13) as inverse.

**II(6.13), (6.14) (encoding).** In `display_II_6_13` and `proposition_II_6_14` the group `G` is finite; then `L = 0` and
`W = V`. The
representation with an orbit `G/H` is `ℂ^{G/H}`, and `w` is defined by one formula for the composite
on p. 148: the stable class of `f : S^V ∧ X → S^V ∧ Y` is sent to the class of the map which is
`a ∧ z ↦ g (q(g⁻¹a) ∧ i f(g⁻¹z))` on the ball about the point `gH` and constant outside the balls.
For compact Lie groups see
`proposition_II_6_14_lie`.

**II(6.8) for compact Lie groups (encoding, more general).** The suspension isomorphisms are required for the
continuous complex representations. The degrees use the Grothendieck group of the isomorphism classes of these
representations, which is the additive group of the representation ring `R(G)`
(`representationRing_II_6_8_lie`). The definition and the theorems on `ω_aᴳ(K; X)` and `ω_Gᵃ(X; Y)` hold for
each topological group, and in the library for each class of representations which is closed under direct
sums, subrepresentations and isomorphisms and contains the trivial representation. For finite groups the two
definitions agree (`comparison_II_6_8_lie`).

**II(6.8), pp. 144–146, stable homotopy and cohomotopy for compact Lie groups (encoding).** The spectrum is
the spectrum of spheres, smashed with a pointed `G`-space in cohomotopy. The theories are graded over `R(G) ×
ℤ` with the two inclusions. In the degree `U - V` the group is `ω₀ᴳ(S^U ∧ K; S^V ∧ X)`; for each degree one
pair `(U, V)` is chosen, and the groups for the other pairs of the same degree are naturally isomorphic. Two
pairs have the same degree if they become isomorphic after the addition of representations; cancellation of
representations is not used.

**II §6, p. 146, additivity for compact Lie groups (reading).** The theory `X ↦ ω_aᴳ(K; X)` is additive for
each compact space `K`; the book has finite complexes in the first variable and notes that the groups are not
additive in it in general.

**II §7, p. 150, `ω_nᴳ` on pairs for compact Lie groups (encoding, more general).** `G` is a compact group. As
for finite groups, `ω_nᴳ(X, A) = ω_nᴳ(C(A⁺ → X⁺))` for all pairs of `G`-spaces with continuous action, and
excision holds for `G`-subspaces `S` with `closure (X ∖ S) ⊆ interior A`. The proof uses invariant functions
on compact `G`-spaces, given by functions on the orbit space.

**II(6.9) for compact Lie groups (more general).** `G` is a compact Hausdorff group and `H` a closed subgroup.
`X` is a pointed `H`-space, `Y` a pointed `G`-space with continuous action; the book has complexes. The
homeomorphism `S^V ∧ (G₊ ∧_H X) ≅ G₊ ∧_H (S^V ∧ X)` is `TopComb.InducedSpace.smashInducedHomeomorph`. The
isomorphism is stated for `ω₀` as in the book and for `ω_n`, `n ∈ ℤ`.

**II(6.13), (6.14) for compact Lie groups (encoding).** The smooth structure of `G` is given by a model
without boundary. `L` is an `H`-module with an invariant norm and an equivariant isomorphism with the tangent
space of `G/H` at the coset of `1`; the norm need not come from an inner product. The orbit lies in a
representation `V`, `L ⊕ W ≅ V`, and the tubular neighbourhood consists of the points `g(v + w)`, `‖w‖ ≤ 1`:
the radius `r` of the tube is absorbed in the isomorphism `L ⊕ W ≅ V`. The open unit ball of `W` is identified
with `W` by `w ↦ w / (1 - ‖w‖)`. The book uses an open tubular neighbourhood and its one-point
compactification; the map `S^V → G₊ ∧_H S^W` is the same up to homotopy.

**II(6.13) for compact Lie groups (more general).** `X` is any pointed `G`-space and `Y` any pointed `H`-space
with continuous actions. The description of `w` on representatives holds for every choice of `V`, of the
orbit, of `W`, of the tubular neighbourhood and of the representative; this contains the independence of the
choices.

**II(6.14) for compact Lie groups (other proof).** The book proves that the composite of `w` with the
restriction to `H` and the map `p_* : G₊ ∧_H Y → S^L ∧ Y` is an isomorphism, which gives the injectivity of
`w`, and refers to the article of Wirthmüller for the theorem. Here both composites are considered. The
composite above is the homomorphism induced by the reflection `l ↦ -l` of `S^L` (`inverse_II_6_14_lie`). For
the other one, `w` applied to the image of a `G`-map `F` is represented by the composite of `F` with a
self-map of `S^V ∧ (G₊ ∧_H Y)` which does not depend on `F` and which is an involution up to homotopy. The
proof uses no duality and no cell structures.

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

**II §7, Homology theories, p. 150 (encoding).** `TopComb.GHomologyTheory G` is a theory on all pairs of
`G`-spaces with values in abelian groups: long exact sequence, `G`-homotopy invariance, excision.
Additivity (`IsAdditive`) is an axiom on disjoint unions of `G`-spaces, without a subspace; the statement
for pairs is proved from it. The boundary homomorphism of `h[𝔉₁, 𝔉₂]` is natural; its comparison with
other boundary homomorphisms up to sign is not stated. For every subgroup `K` of `G` and
every abelian group `M` the singular homology `(X, A) ↦ H_*(X^K, A^K; M)` of the fixed point sets is an
additive theory in this sense (`TopComb.fixedPointHomology`), with value `M` in degree 0 on a point.
The axioms are those of Eilenberg and Steenrod for pairs of `G`-spaces, together with additivity.

**II §7, Pairs (E𝔉₁, E𝔉₂), p. 150 (more general).** `TopComb.IsFamilyPair` asks that `E𝔉₂` is a halo
retract of `E𝔉₁`. This holds for closed `G`-cofibrations. Existence and uniqueness are stated with closed
`G`-cofibrations, as in the book.

**II §7, (7.1), p. 150 (reading).** `G` is a compact Lie group. The hypothesis is stated for the chosen
pair `familyPair 𝔉₁ 𝔉₂`; by `TopComb.GHomologyTheory.exists_iso_of_isFamilyPair` the theory does not
depend on the choice.

**II §7, (7.3) and (7.4), pp. 151–152 (reading).** In `display_II_7_3` and `proposition_II_7_4` the target is written
with the space `E𝔉₁^H` where the book writes `EW`. `display_II_7_3_universal` and `proposition_II_7_4_universal` have the
target `[X^H, EW⁺ ∧ Y^H]⁰_W` with Milnor's space `EW = W * W * ⋯`, by composition with a `W`-map `E𝔉₁^H → EW`. Such maps
exist, and the map (7.3) does not depend on the choice (`display_II_7_3_existsUnique`).

**II §7, `E𝔉₁^H = EW` and `(E𝔉₁/E𝔉₂)^H = EW⁺`, p. 151 (encoding).** The equalities are read as a
`W`-homotopy equivalence and a pointed `W`-homotopy equivalence, with `EW = W * W * ⋯`. They are proved for
every model, in the second case with `E𝔉₁` Hausdorff and `E𝔉₂` closed. The book reads them off from the
model (7.2); here a numeration of `E𝔉₁` is used.

**II §7, (7.4), p. 152 (reading and more general).** The topological conditions on `X` are hypotheses: `X`
is Hausdorff, `X` and `I × X` are hereditarily paracompact, `X' = G X^H` is a `G`-neighbourhood retract in
`X`, and `I × X' ∪ ∂I × X` is one in `I × X`. `E𝔉₂` is closed in `E𝔉₁`; `E𝔉₁` and `Y` are Hausdorff. No
condition is needed on the base point of `Y`.

**II §7, (7.5), p. 152 (more general).** `G` is a compact group, the join has Milnor's topology, and there
is no condition on the base point of `Y`. The proof uses a contraction with parameters.

**II §7, Exercise 1, p. 155 (encoding).** `exercise_II_7_8_1` shows that every `G`-space which is the union
of closed subspaces `E𝔉₁` and `E𝔉` meeting in `E(𝔉₁ ∩ 𝔉)`, with closed `G`-cofibrations, is a model for
`E(𝔉 ∪ 𝔉₁)`; `exercise_II_7_8_1_exists` gives such a space for all open families. `G` is a compact Lie group.

**II §7, Exercise 2, p. 155 (more general).** The families need not be open, and `G` is any topological
group. The sequence starts with index 0.

**II §7, Exercise 4, p. 155 (reading).** The spaces `A` and `B` are nonempty.

**II §7, (7.2) and Exercise 3, pp. 151 and 155 (encoding).** `G` is a compact Lie group and `𝔉₁` an
open isotropy family; openness of `𝔉₂` is not used. `EW = W * W * ⋯` is Milnor's space, and the joins carry Milnor's
topology. (7.2) is stated as a `G`-homotopy equivalence of `E𝔉₁` with `(G ×_N EW) * E𝔉₂`, for every choice of
the two classifying spaces.

**II §7, (7.6), (7.7), p. 153–154 (restricted).** In `Section7Splitting.lean`
`G` is a finite group with the discrete topology; the statements for compact Lie groups are in
`Section7Lie.lean`. For finite `G` the tangent space `L` of `G/N` at `eN` is zero, so `S^L ∧ EW⁺ ∧ X` is `EW⁺ ∧ X`, and the direct
sum is finite.

**II §7, (7.7), p. 154 (reading).** `X` is a pointed Hausdorff `G`-space on which each element of
`G` acts continuously. No cell structure of `X` and no condition on the base point is needed. The
definition of `ζ_H` and its naturality do not use that `X` is a Hausdorff space.

**II §7, (7.7), p. 154 (reading).** "Natural" is naturality for pointed `G`-maps `X → X'`
(`naturality_II_7`), for each `n ∈ ℤ`. The compatibility with the boundary maps is
`boundary_II_7` and `pairBoundary_II_7`.

**II §7, p. 153, `ζ_H` as a transformation of homology theories (reading, restricted).** In
`transformation_II_7` `G` is finite; for compact Lie groups see `transformation_II_7_lie`. The
theories are unstable theories (6.7) on a class `C` of pointed Hausdorff `G`-spaces, and `EW` is locally
compact or the spaces of `C` are compact (`TopComb.IsWeylClass`). Under these conditions `S¹ ∧ (EW⁺ ∧ X^H) →
EW⁺ ∧ (S¹ ∧ X)^H` and `C(EW⁺ ∧ f^H) → EW⁺ ∧ C(f)^H` are homeomorphisms. The compatibility with the suspension
isomorphisms (`suspension_II_7`) needs no condition on `EW`. `G`, `EW` and the spaces of `C` are in one
universe.

**II §7, p. 150, `ω_nᴳ` as a homology theory on pairs (encoding).** In `stableHomology_II_7` the group `G` is finite with the
discrete topology; `stableHomology_II_7_lie` is the theory for compact Lie groups. `stableHomology_II_7` is defined on all
pairs of `G`-spaces by `ω_nᴳ(X, A) = ω_nᴳ(C(A⁺ → X⁺))`, without conditions on `X` or on `A ⊆ X`. For closed
`G`-cofibrations this is `ω_nᴳ(X/A)`, the group of p. 146 (`stableHomology_II_7_quotient`). Excision holds for
`G`-subspaces `S` with `closure (X ∖ S) ⊆ interior A`. `stablePairs_II_7` is the version for compact Hausdorff
spaces and closed `G`-cofibrations.

**II §7, p. 153, the space `EW` (more general).** `EW` is any classifying space of the family `{1}`
of subgroups of `W = NH/H` with a continuous action; `ζ_H` is defined for every `W`-space in its
place. `G`, the spaces `EW` and `S⁰` are in one universe, `X` is in any universe.

**II §7, (7.6), p. 154 (encoding).** The complete set of representatives is a family `H j`, `j ∈ J`,
such that each subgroup of `G` is conjugate to some `H j`, and `H j` is conjugate to `H j'` only for
`j = j'` (`TopComb.IsConjugacyRepresentatives`).

**II §7, p. 153, the group `ω_nᴳ(X)` (encoding).** It is the group of (6.4) for the pair `(S⁰, X)`:
`ω₀ᴳ(Sⁿ ∧ S⁰; X)` for `n > 0`, `ω₀ᴳ(S⁰; X)` for `n = 0` and `ω₀ᴳ(S⁰; S^{-n} ∧ X)` for `n < 0`. The
isomorphism (6.14), stated for `n = 0`, is extended to all `n` with the homeomorphism `G₊ ∧_N (Sⁿ ∧
Y) ≅ Sⁿ ∧ (G₊ ∧_N Y)`.

**II §7, p. 153, the map (2) (encoding).** The isomorphism (6.14) has values in `ω_nᴳ(G₊ ∧_N (EW⁺ ∧
X))`. It is followed by the isomorphism of the homeomorphism `G₊ ∧_N (EW⁺ ∧ X) → (G ×_N EW)⁺ ∧ X`,
`[g, e ∧ x] ↦ [g, e] ∧ gx`.

**II §7, (7.7), p. 154–155, the proof (encoding).** The proof uses the pointed theory `ω_nᴳ` and not
(7.1) for theories on pairs. For a family `𝔉` with classifying space `E` one shows by induction on
the number of elements of `𝔉` that the sum of the maps for `E⁺ ∧ X` is bijective; (7.7) is the case
of the family of all subgroups, where `E` is a point. The step is the case of adjacent families,
with the exact sequence of the mapping cone of `E𝔉₂⁺ ∧ X → E𝔉₁⁺ ∧ X`. As in the book, a left inverse
is given by passage to the `H`-fixed points; injectivity of this passage replaces the use of (7.4).

**II §7, (7.6), (7.7), p. 153–154, compact Lie groups (encoding).** The stable groups are formed over the
continuous complex representations of `G` and of `W = NH/H`, as in `Section6LieStable.lean`; for finite groups
they are the groups of `Section7Splitting.lean` (`finite_II_7_lie`, `finite_II_7_7_lie`). The representation
`L` is given with an invariant norm and an isomorphism with the tangent space of `G/N` at `eN`
(`TopComb.NormalizerTangent`), and the statements hold for each choice.

**II §7, (7.7), p. 154, compact Lie groups (more general).** `X` is a pointed Hausdorff `G`-space with
continuous action `G × X → X`. No cell structure of `X` and no condition on the base point is needed.
`theorem_II_7_7_complex_lie` is the case of a pointed `G`-complex, which is read as a complex relative to its
base point. The definition of `ζ_H` and its naturality do not use that `X` is a Hausdorff space.

**II §7, (7.6), p. 154, compact Lie groups (reading, encoding).** The sum is over the conjugacy classes of
closed subgroups. A complete set of representatives is a family `H j`, `j ∈ J`, of closed subgroups such that
each closed subgroup of `G` is conjugate to `H j` for exactly one `j`
(`TopComb.IsClosedConjugacyRepresentatives`). The set `J` can be infinite.

**II §7, p. 153, the map (2), compact Lie groups (encoding).** The isomorphism (6.14), stated for `n = 0`, is
extended to all `n ∈ ℤ` with the homeomorphisms `G₊ ∧_N (Sⁿ ∧ Y) ≅ Sⁿ ∧ (G₊ ∧_N Y)`
(`TopComb.GradedStableClassesOver.wirthmullerCompactLie`).

**II §7, p. 153, `ζ_H` as a transformation of homology theories, compact Lie groups (reading).** The
conditions on the class `C` are those for finite groups, and the action on the spaces of `C` is continuous.
`weylClass_II_7_lie` has two classes with these conditions.

**II §7, (7.7), p. 154–155, the proof for compact Lie groups (encoding).** The proof uses the pointed theory
`ω_nᴳ` and not (7.1) for theories on pairs. For a family `𝔉` of closed subgroups which contains with a
subgroup its conjugates and their closed subgroups, one considers the sum of the maps for `E⁺ ∧ X`, where `E`
is a classifying space of `𝔉`. The step from `𝔉₂` to an adjacent family `𝔉₁` uses the exact sequence of the
mapping cone of `E𝔉₂⁺ ∧ X → E𝔉₁⁺ ∧ X`, and unions of increasing sequences of families are treated with
exhaustions by closed subspaces. Since a compact Lie group has countably many conjugacy classes of closed
subgroups, there is a maximal family for which the sum is bijective, and by the descending chain condition it
consists of all closed subgroups. As in the book, a left inverse in the step is given by passage to the
`H`-fixed points; injectivity of this passage, which uses `L^H = {0}`, replaces the use of (7.4).

**II(7.8) Exercise 5, p. 155 (more general).** The isomorphism `T(G/N) ≅ G ×_N L` is stated for every closed subgroup
`N`.

**II(7.8) Exercise 5, p. 155 (different proof).** `L^H = {0}` follows from an equivariant chart of `G/N` at `eN` and the
fact that `eN` is isolated in `(G/N)^H`.

**II §8, The groups (encoding), pp. 156–157.** (8.1)–(8.3), (8.5) and the splitting are proved for finite `G`
in `Section8Splitting.lean` and for compact Lie groups in `Section8SplittingLie.lean`. The degree function,
the index and (8.4) are proved for finite `G` in `Section8Stable.lean` and `Section8Index.lean` and for
compact Lie groups in `Section8Lie.lean`. The ring structure of `ω₀ᴳ` exists for every group. The groups and
the representation spaces have types in the lowest universe.

**II(8.4), p. 157 (restricted).** `display_II_8_4` uses the Grothendieck ring of finite `G`-sets for `A(G)`.
`display_II_8_4_retracts` uses the classes of compact `G`-ENRs, with the equivalence relation of Chapter IV,
p. 230 (equality of all `χ(X^K/NK)`) and not equality of all `χ(X^H)`. The isomorphism of this second version
is defined on the basis of orbits. Its degree function is identified with `(H) ↦ χ(Y^H)` for finite
`G`-complexes `Y`. For the map `f` of a general compact `G`-ENR see `display_II_8_4_index`.

**II §8, The index, pp. 156–157 (encoding).** In `index_independent` the map `f` is constructed for finite
`G`-sets `S`. The set `U` is a union of disjoint balls of radius `ε` about the points, and `r` sends a ball to
its centre. General compact
`G`-ENRs are treated in `Section8Index.lean`.

**II §8, The function `ϱ`, p. 156 (encoding).** In `index_independent`, `ϱ(v) = (ε - ‖v - r(v)‖)⁻¹` in the
open balls. The book takes `ϱ` with values in `[1, ∞[` and equal to `1` near `iX`. In
`Section8Index.lean` `ϱ` is any function as in the book.

**II §8, Independence of the index, p. 157 (encoding).** In `index_independent` the class does not depend on
the embedding or the radius, for complex representations `V` with `V^G ≠ 0`. As in the book, the proof uses
mapping degrees.
In `index_II_8_independent` there is no condition on `V^G`.

**II §8, pp. 156–157, the index of a compact `G`-ENR (restricted, encoding).** In `Section8Index.lean` `G` is a finite
group (compact Lie groups: `Section8Lie.lean`), and the spaces have types in the lowest universe. The data `U`, `i`, `r`, `ϱ` are the structure
`TopComb.RetractionData G X V`; `ϱ : U → [1, ∞[` is a proper invariant function which is equal to `1` near
`iX`. The empty space with `U = ∅` is included. The `G`-ENRs are those of `TopComb.IsGENR` (retracts of open
invariant subsets of orthogonal representations); the complex representation of `index_II_8_exists` is the
complexification.

**II §8, p. 157, `deg f^H = χ(X^H)` (reading).** The formula is stated for the subgroups `H` with `V^H ≠ 0`.
For all `H` it is stated for the degree function of the class of `f` in `ω₀ᴳ`, which is computed after a
suspension.

**II §8, p. 157, `deg f = χ(X)` (more general, other proof).** The formula holds for each map `f : Sⁿ → Sⁿ`,
`n ≥ 2`, which on `U` is homotopic to `u ↦ u - r(u)` through maps without zeros outside `X`. The library
theorem `TopComb.selfMapDegree_eq_lefschetzNumber` has a self-map `φ` of `X` and `u ↦ u - φ(r(u))`, with the
Lefschetz number of `φ`. The proof uses relative cross products and slant products in singular homology with
rational coefficients, and no triangulation. Euler characteristics are those of integral Čech cohomology.

**II §8, p. 157, dependence of `I(X)` on `X` (more general).** `index_II_8_euler` also states the converse:
`I(X) = I(Y)` implies `χ(X^H) = χ(Y^H)` for all `H`. The invariance under `G`-homotopy equivalences,
`index_II_8_homotopy`, is not printed in the book; it follows from the dependence on the numbers `χ(X^H)`.

**II(8.4), p. 157, with the index (restricted, encoding).** In `display_II_8_4_index` `G` is finite and `A(G)`
is the quotient set of the compact `G`-ENRs by the relation of p. 157, as in `display_II_8_4_burnside`.
Bijectivity is taken from there.

**II §8, Exercise 5, p. 160 (reading).** The statement on `[S^V, S^V]⁰_G` is proved for complex `V` with `V^G ≠ 0`. This condition
takes the place of `dim V > 2` in the hint.

**II(8.13) Exercise 6, p. 160 (reading).** The generator of the component of `Wx` in `X/W` is the element `x(f)` of the `W`-map
`f : W → EW × X`, `f(w) = (we, wx)`, for any `e ∈ EW`.

**II(8.13) Exercise 7, p. 160 (encoding).** `G` is a finite group. In `exercise_II_8_13_7_complexes` the basis
is indexed by `TopComb.ComponentClass G X`, the isomorphism classes of objects of `π₀(G, X)`, and its value at
the class of `f : G/H → X` is `f_* tr_H(1)`. In `exercise_II_8_13_7`, for finite `G`-sets `X`, the objects
`G/K → X` are given by the pairs `(K, x)` with `x ∈ X^K`. For compact Lie groups see `exercise_II_8_13_7_lie`.

**II(8.13) Exercise 7, p. 160 (more general).** `exercise_II_8_13_7_spaces` holds for each Hausdorff `G`-space `X` such that the path
components of `X^H` are open in `X^H` for all `H`.

**II(8.13) Exercise 8, p. 160 (reading).** `G` is finite. The basis is indexed by the pairs `(L, x)` with `L ≤
H` and `x ∈ (G/K)^L`, up to conjugation by `H`, and is described by its image in `ω₀ᴴ((G/K)⁺)`. For compact
Lie groups see `exercise_II_8_13_8_lie`.

**II(8.13) Exercise 9, first sentence, p. 160 (encoding).** The first sentence is proved for each group `G` and all pointed
`G`-spaces `X`, `Y`. The module structure is a definition and not a global instance, because `ω₀ᴳ` is also a module over
itself.

**II(8.13) Exercise 9, second sentence, p. 160 (encoding, more general).** The theory is defined on a class `C` of
pointed `G`-spaces which is closed under suspensions, mapping cones and the products `S⁺ ∧ X` with finite `G`-sets `S`
(`IsTransferStable`). All pointed `G`-spaces form such a class. The module structures are definitions
(`TopComb.StableHomologyTheory.stemModule`, `TopComb.StableCohomologyTheory.stemModule`) and not instances. The theory
need not be additive. It is also proved that induced maps and suspension maps are linear.

**II(8.13) Exercise 9 for compact Lie groups (encoding, more general).** The theory is defined on a class `C`
of pointed `G`-spaces which is closed under suspensions with continuous representations, wedges `X ∨ X` and
mapping cones and contains the one-point spaces (`TopComb.IsActionStable`); all pointed `G`-spaces form such a
class. The groups are modules over `ω₀ᴳ` for each topological group `G`. For a compact Lie group the Burnside
ring `A(G)` acts through the isomorphism `A(G) ≅ ω₀ᴳ` of (8.4), so that the class of a compact `G`-ENR acts by
its index; as in `display_II_8_4_lie`, the group lies in the lowest universe there. The module structures are
definitions and not instances. The theory need not be additive. It is also proved that the maps induced by
stable maps, the suspension maps and the natural transformations of theories are linear.

**II(8.4), p. 157 (encoding of the proof).** Bijectivity is proved by the congruences, the "computational proof" of the book.
The congruences are those of IV (5.7).

**II(8.4), p. 157, with the relation of p. 157 (restricted, encoding).** In `display_II_8_4_burnside` `G` is finite, and
`A(G)` is the quotient set of the compact `G`-ENRs by the relation `χ(X^H) = χ(Y^H)` for all subgroups `H`. Sum and product
are described on representatives; no ring structure is defined on the quotient type. Euler characteristics are those of
integral Čech cohomology.

**II(8.5), p. 157, the transfer from `H` to `G` (restricted).** `proposition_II_8_5_transfer` concerns the transfer `ω₀ᴴ → ω₀ᴳ(S⁰; G₊ ∧_H S⁰) → ω₀ᴳ`, made from the map
of (6.13) and the projection. It sends `1` to `I(G/H)`. The group `ω₀^{WH}(EWH⁺)` and the map `ζ_H` do not occur in it;
`proposition_II_8_5` is the statement with `ζ_H`.

**II §8, Basis of `ω₀ᴳ`, p. 156 (restricted).** For finite `G`. The elements `I(G/H)` form a basis; this
follows from the congruences. `basis_II_8` and `proposition_II_8_5` identify them with the `x_H`. For compact
Lie groups see `basis_II_8_splitting_lie`.

**II(8.1)–(8.3), (8.5), pp. 156–158 (encoding).** In `Section8Splitting.lean` `G`, in (8.3) `W`, is a finite
group. So (8.2) is there the case `dim WH = 0`, and the tangent space `M` in (8.3) is zero. For compact Lie
groups see `Section8SplittingLie.lean`.

**II(8.1), (8.2), (8.5) for compact Lie groups (encoding).** The smooth structure of `G` is given by a model
without boundary, and `ω₀ᴳ` is the direct limit over the continuous finite-dimensional complex
representations. (7.7) is stated with `S⁰ = pt⁺`; `zeta_II_8_lie` is `zeta_II_7_lie` for `X = S⁰` and `n = 0`,
followed by the isomorphism of `ω₀ᴳ(pt⁺; pt⁺)` with the ring `ω₀ᴳ` of (8.4). The conditions `dim WH > 0` and
`dim WH = 0` are stated as `WH` infinite and `WH` finite, which is the same for compact Lie groups. The groups
lie in the lowest universe, as in (8.4).

**II(8.2) and (8.13) Exercise 6 for infinite `W` (other proof).** The spectral sequence of (8.3) and the
filtration of `EW` are not used. The statement follows from obstruction theory on the representation spheres:
for a closed subgroup `K` with infinite `NK/K` the orbits of type `G/K` in `S^V` form a set of dimension less
than `dim V^K`, and the homotopy groups of `(S^V ∧ Y⁺)^K` vanish below `dim V^K`. So `ω₀ᴳ(Y⁺) = 0` for each
Hausdorff `G`-space `Y` whose isotropy groups have infinite Weyl groups; for `G = W` this applies to a free
`W`-complex which is a model of `EW`, times `X`.

**II(8.13) Exercise 6 for compact Lie groups (more general).**
`TopComb.LiePlusClasses.eq_zero_of_classifying_prod` holds for Hausdorff `W`-spaces `X`; a cell structure is
not needed.

**II(8.3) for compact Lie groups (encoding).** The groups `ω_q` without action are the groups for the trivial
subgroup of `W`. The isomorphism is stated for each `p` and `q` and described on elements; its compatibility
with the differentials of the spectral sequence is not stated.

**II(8.5) for compact Lie groups (reading).** The element `1_H` is defined for finite `WH`, so the statement
is for closed subgroups `H` with finite `WH`; `H` is closed as everywhere in this section.

**II(8.13) Exercise 7 for compact Lie groups (reading).** The basis is indexed by the isomorphism classes of
the objects `f : G/H → X` of `π₀(G, X)` with finite `NH/H`. The elements `x(f)` with infinite `NH/H` are zero
(`exercise_II_8_13_7_zero_lie`); for example `ω₀ᴳ(G⁺) = 0` for infinite `G`, while `π₀(G, G)` has one
isomorphism class of objects (`exercise_II_8_13_7_free_lie`). For finite groups the condition holds for all
`H`.

**II(8.13) Exercise 7 for compact Lie groups (more general).** `exercise_II_8_13_7_spaces_lie` holds for each
Hausdorff `G`-space `X` such that the path components of `X^H` are open in `X^H` for all `H`.

**II(8.13) Exercise 8 for compact Lie groups (reading).** The basis is indexed by the isomorphism classes of
the `H`-maps `f : H/L → G/K`, `L` a closed subgroup of `H` with finite `N_H L/L`; these are the pairs of `L`
and a path component of `(G/K)^L`, up to conjugation by `H`.

**II(8.2), (8.5), pp. 156–157 (encoding).** `G` is a group in the lowest universe, as in (8.4).

**II(8.1), p. 156 (encoding).** (7.7) is stated with `S⁰ = pt⁺`, and the ring `ω₀ᴳ` of (8.4) with the one-point compactification of
the zero representation. `TopComb.zeroStemEquiv` is an isomorphism of the two groups which sends the class of the identity to
`1`. `zeta_II_8` is `zeta_II_7` for `X = S⁰` and `n = 0`, followed by this isomorphism.

**II(8.2), p. 156 (other proof).** The spectral sequence is not used. The elements `ζ_H(1_H) = I(G/H)` form a basis of `ω₀ᴳ` by
(8.4), and with (8.1) each `ω₀^{WH}(EWH⁺)` is infinite cyclic with generator `1_H`.

**II(8.3), p. 156 (encoding).** The groups `ω_q` without action are the groups for the trivial subgroup of `W`. The compatibility
of the isomorphism with the differentials of the spectral sequence is not stated.

**II(8.5), p. 157, with `ζ_H` (other proof).** Classes in `ω₀ᴴ(S⁰; S⁰)` are compared after restriction to `H` and projection to the
point `eH`, in place of homotopies of transfer maps.

**II(8.4), p. 157, for compact Lie groups (encoding).** `ω₀ᴳ` is the direct limit over the continuous
finite-dimensional complex representations. The groups and the spaces have types in the lowest universe.
`A(G)` appears as the set of classes of compact `G`-ENRs under `χ(X^H) = χ(Y^H)` for all closed `H`
(`display_II_8_4_lie`) and as the ring `LieBurnsideRing G` of Chapter IV (`display_II_8_4_ring_lie`). Euler
characteristics are those of integral Čech cohomology.

**II(8.4), p. 157, the subgroups `H` (reading).** The relation on compact `G`-ENRs is stated for closed
subgroups `H`; in the book `H ⊂ G` is a subgroup of a Lie group, that is, closed.

**II(8.4), p. 157, surjectivity (other proof).** The transfer and (8.5) are not used. The degree function of
each element of `ω₀ᴳ` satisfies the congruences IV(5.6) and is constant along extensions by tori, so that it
lies in `A(G)`; each element of `A(G)` is the class of a compact `G`-ENR, whose index has the required
degrees. This is the comparison with IV, Section 5, mentioned on p. 157.

**II §8, p. 156, `C(G)` (reading).** `C(G)` is the ring of the locally constant functions `φ(G) → ℤ` on the
space `φ(G)` of the classes `(H)` of closed subgroups with finite `NH/H`, as in Chapter IV. That degree
functions are locally constant is part of `degreeFunction_II_8_lie`.

**II §8, p. 156, the degree function (reading).** `deg f^H` is used for `V^H ≠ 0`; for all `H` the number
`d_H[f]` is computed after a suspension with a trivial representation.

**II(8.13) Exercise 5, p. 160, the hint (reading).** `exercise_II_8_13_5_unstable_lie` has the condition `V^G
≠ 0`.

**II §8, pp. 156–157, the index (more general).** The data and the formula `d_H[f] = χ(X^H)` are given for
every topological group `G`, a compact `G`-ENR `X` and each subgroup `H`.

**II, pp. 157–158, the transfer map (restricted).** `M` is a finite `G`-set in a complex representation `V`, and the tubular
neighbourhood is a union of balls. The map goes to `S^V ∧ M⁺`. In `transfer_II_8_projection`, on the index `I(M)`, `V` has a
non-zero fixed vector.

**II(8.6): `G`-ENRs and `G`-modules (encoding).** `G` is a compact topological group. A `G`-ENR
is `TopComb.IsOrthogonalNeighborhoodRetract G X` (an equivariant retract of an invariant open set
of a continuous orthogonal representation on some `ℝᵐ`), and the `G`-module `W` is a continuous
orthogonal representation `ρ' : G → O(k)` on `ℝᵏ`; the book's `G`-modules in §8 are complex
representations. The conclusion gives the invariant open neighbourhood and the equivariant
retraction onto `i X` explicitly. This encoding is confirmed by the maintainer.

**II(8.7), p. 158 (other proof).** Differentiable `G`-manifolds are as in I(5.4): Hausdorff, second countable and
without boundary. The proof uses linear slices and Jaworowski's characterization (8.10) in place of an embedding
into a `G`-module (Wasserman) and an equivariant tubular neighbourhood. The library statement holds for locally smooth
actions on finite-dimensional Hausdorff second countable spaces (`IsLocallySmooth.isGENR`).

**Chapter II, (8.8)–(8.12), pp. 158–159 (reading).** The empty space is an ENR and a `G`-ENR. "Separable
metric" means separable and metrizable, "finite-dimensional" means finite covering dimension, and the
subgroup `H` in (8.11) is closed.

**Chapter II, (8.8)–(8.12), pp. 158–159 (encoding).** A compact Lie group is a compact group with
`TopologicalGroup.IsFiniteDimRealLieGroup G`; the representation containing a `G`-ENR is orthogonal.

**Chapter II, (8.13), Exercise 4, p. 160 (restricted).** `exercise_II_8_13_4` is stated for bundles with a
compact Lie group `W` as structure group and a compact `W`-ENR as typical fibre. The principal bundle over
`Y ∖ B` is given by a compact `W`-ENR over `Y` that is free off the preimage of `B`, a `W`-ENR itself.
`exercise_II_8_13_4_product` is the case of a product.

**Chapter II, (8.13), Exercise 4, p. 160 (encoding).** `χ_c(X ∖ A)` is the Euler characteristic, in Čech
cohomology, of the one-point compactification of `X ∖ A` relative to the point at infinity. It is compared
with `χ(X, A)` for coefficients in `ℤ` and in the fields `𝔽_p`.

**II(8.13), Exercise 4, p. 160: fibrations (restricted).** `Y` is obtained from the closed set `B` by adding
finitely many open cells (`TopComb.IsCellExtension`), for example a finite relative CW-complex. The book has
an arbitrary pair of compact ENRs.

**II(8.13), Exercise 4, p. 160: fibrations (more general).** `F` is a Hurewicz fibration over `Y ∖ B` whose
fibres are homotopy equivalent to a compact ENR `Z`, without a structure group. `X` and `Y` are compact
Hausdorff spaces; `X`, `A` and `B` need not be ENRs. That `A = F⁻¹(B)` follows from `F(A) ⊆ B` and `F(X ∖ A) =
Y ∖ B`. For fibre bundles `Y` is metrizable.

**II(8.13), Exercise 4, p. 160: `χ_c` (encoding).** As for the existing statements, `χ_c(X ∖ A)` is the Euler
characteristic in Čech cohomology of the one-point compactification relative to the point at infinity, for
coefficients in `ℤ` and in the fields `𝔽_p`.

**Chapter II, (8.13), Exercise 3, p. 160 (reading).** A fibre bundle is a map with a local trivialization
at every point of the base. No compactness is needed.

**II(9.1): the excision axiom (reading).** Excision is stated for invariant `A ⊂ U` with the closure
of `A` in the interior of `U`; the page asks for `Ā ⊂ U`. If excision holds for all `Ā ⊂ U`, then
`h_q` vanishes on a point (`remark_II_9_1_excision`, with `X = [0, 1]` and `A = U = {0}`), so the
condition on the interior is needed for `H_0(−; M)` with `M(point) ≠ 0`. This reading is confirmed
by the maintainer. The group is discrete, and the theories are defined on all
pairs `(X, A)` of a `G`-space and an invariant subspace.

**II(9.4)–(9.6): Bredon homology (encoding).** `G` is finite in (9.6) and in Exercise (9.16.1).
`Hom_G(S, X)` has the topology of pointwise convergence, `S` being finite and discrete. The tensor
product and the group of natural transformations are formed over all finite `G`-sets, as on p. 162;
`remark_II_9_4_orbits` shows that the transitive ones suffice. `H_n` and `H^n` are defined for
`n ≥ 0` and extended by zero to negative degrees. Abelian groups are objects of `ModuleCat ℤ`; `G`,
the spaces and the values `M(S)` lie in one universe `Type u`, the groups `H_n(X, A; M)` in
`Type (u + 1)`, since the tensor product is formed over all finite `G`-sets.

**II §9, p. 161: uniqueness of ordinary theories (reading).** The statement is about a given natural
transformation of theories in the sense of (9.1), compatible with the connecting homomorphisms, which is an
isomorphism of the coefficient systems `G/H ↦ h_0(G/H)`: it is an isomorphism on finite relative
`G`-complexes, and on finite-dimensional ones if both theories are additive. For finite `G` the transformation
is constructed from the homomorphism of the coefficient systems in `theorem_II_9_homology_determined` and
`theorem_II_9_cohomology_determined`. `G` is any discrete group.

**II §9, p. 161: ordinary theories and coefficient systems (restricted).** `G` is a finite group. The book
states the fact for the theories of (9.1), before `G` is assumed to be finite. "Determined" is read as
follows: a homomorphism of the coefficient systems is induced by a transformation of theories on the finite
relative `G`-complexes, compatible with the connecting homomorphisms, and it is an isomorphism if the given
homomorphism is one. The book leaves the proof to the reader. For topological groups, in particular
compact Lie groups, see `Section9Lie.lean`.

**II §9, p. 161: coefficient systems (encoding).** A coefficient system is a functor on the category
`TopComb.OrbitSets G` of the transitive finite `G`-sets, which is equivalent to the orbit category.

**II §9, p. 161: uniqueness of the transformation (reading).** `theorem_II_9_homology_unique` and
`theorem_II_9_cohomology_unique` compare transformations that are defined on all pairs of `G`-spaces.
For transformations defined only on the finite relative `G`-complexes uniqueness is
`TopComb.EquivariantHomologyTheory.TransformationOn.eq_of_discrete`; for cohomology it is part of
`theorem_II_9_cohomology_finite`.

**II §9, p. 161: cohomology (restricted).** The cohomology theories are additive. The printed axioms do not
contain additivity. For the target theory the values lie in a universe that contains the one of the spaces.
Without additivity, and with both theories in one arbitrary universe, the statement is
`theorem_II_9_cohomology_finite`.

**II §9, p. 161: existence (more general).** Every coefficient system belongs to an ordinary theory on all
pairs of `G`-spaces, and a homomorphism from it to the coefficient system of an ordinary theory `E` is induced
by a transformation to `E` on all pairs.

**II §9, p. 161: ordinary theories for topological groups (more general, reading).** `G` is any topological
group. "Determined" is read as follows: every homomorphism of the coefficient systems extends to exactly one
natural transformation of theories on the finite `G`-complexes with a subcomplex, compatible with the
connecting homomorphisms, and an isomorphism extends to an isomorphism. The same holds for the finite relative
`G`-complexes `(X, A)` with an arbitrary `G`-space `A`. The theories are not assumed to be additive.

**II §9, p. 161: the orbit category of a topological group (encoding).** The objects are the homogeneous
spaces `G/H` for closed subgroups `H`, the morphisms are the `G`-maps. A coefficient system is a functor from
it to abelian groups; the page has modules over the orbit category. The dimension axiom is required for the
closed subgroups.

**II §9, p. 161: excision (encoding).** Excision is stated for a `G`-subspace `S` of `X` and a `G`-subspace
`B` such that the closure of `X ∖ S` lies in the interior of `B`; the set `X ∖ S` is the set which is removed.

**II §9, p. 161: proof for topological groups (other proof).** The book leaves the proof to the reader. For an ordinary
theory `h` and a closed subgroup `H` the evaluation `G/H × X^H → X` gives a transformation from the singular
homology of `(X^H, A^H)` with coefficients in `h_0(G/H)` to `h`. For two theories the images of all these
transformations generate subgroups of `h_q(X, A) × k_q(X, A)`, which are natural and compatible with the
connecting homomorphisms. On a finite `G`-complex the graph of the transformation is described by these
subgroups for the skeleta. No cellular chain complex over the orbit category is used. The statement for
cohomology follows from the one for homology, applied to the theories `Hom(E^*(X, A), I)` for injective
abelian groups `I`.

**II §9, p. 161: additive theories (more general).** For additive ordinary homology theories the extension
exists and is unique on the `G`-complexes of finite dimension with any number of cells. Complexes of infinite
dimension are not included.

**II(9.9), p. 165: cohomology (reading).** Homology is stated with `M(S) = Abb(S/G, K)`, for all
relative `G`-complexes, and the isomorphisms are part of a transformation of homology theories on all
pairs of `G`-spaces. The cohomological form has the Mackey functor `M'(S) = Hom(Abb(S/G, ℤ), K)`, and
`M` itself if multiplication by `|G|` is an isomorphism of `K`. For cohomology the
compatibility with the connecting homomorphisms is not stated.

**II(9.13), p. 166: `G`-complexes (restricted, encoding).** `proposition_II_9_13_complexes` is the
cohomological form for all relative `G`-complexes, with values in a module `M` over a commutative
ring on which multiplication by `|G|` is an isomorphism; it states that `π^*` is injective with the
invariant elements as image. The homological form remains the one for simplicial complexes
(`proposition_II_9_13`).

**II(9.7), p. 164 (more general).** `(X, A)` need not be relatively free: (i) holds for each relative
`G`-complex of a finite group, and (ii) for each abelian group `M` with trivial action.

**II(9.7), p. 164 (encoding).** The groups on the right are singular cohomology groups of the pairs `(X, A)`
and `(X/G, A/G)`. `K[G]` is the permutation module `G →₀ K`. `X` is a Hausdorff space in the lowest universe.

**II §9, p. 164, Bredon and cellular cohomology (encoding).** For a finite group `G`, a Mackey functor `M` and
a relative `G`-complex on whose cells outside `A` the group acts freely, there is an additive isomorphism
`Hⁿ(X, A; M) ≅ 𝔥ⁿ(X, A; M(G))`. The element `g` acts on `M(G)` by the restriction along the right translation
`x ↦ x g`.

**II(9.14), (9.15), p. 167 (restricted, encoding).** These remarks are on
`display_II_9_14` and `display_II_9_15`. (1) `A = ∅`; for pairs see the next paragraphs. (2) `(DV, SV)` is replaced by the homotopy equivalent pair `(V, V ∖ 0)`. (3)
`V ≠ 0`. (4) The coefficients are a module `M` over a commutative ring `R` in which `|G|` is
invertible, and the class `t(X)` has coefficients in `R`; it belongs to a chosen generator `w` of
`H^{2n}(V, V ∖ 0; R)`, which exists by `display_II_9_14_generator`. The class `t(X)` is characterized
by its image in `H^{2n}(X × V, X × (V ∖ 0); R)` (`display_II_9_14_class`).

**II(9.14), (9.15) for pairs, p. 167 (encoding).** `X` is a `G`-complex and `A` a subcomplex. `(DV, SV)` is
replaced by the homotopy equivalent pair `(V, V₀)`, `V₀ = V ∖ 0`, `V ≠ 0`, and `(DV, SV) × (X, A)` is the pair
`(V × X, V × A ∪ V₀ × X)`. The coefficients are a module `M` over a commutative ring `R` in which `|G|` is
invertible.

**II(9.14) for pairs, p. 167 (reading).** The homomorphism is the multiplication with the class `t(X)` of the
absolute case. The relative cup product of the library is defined for open subsets. A class of `Hᵏ(X/G, A/G)`
is extended to `b ∈ Hᵏ(X/G, U/G)` for an open invariant neighbourhood `U` of `A`, which is possible for a
suitable `U` (`display_II_9_14_neighbourhood`), and the value is the restriction of `q^*b ⌣ t(X)`. There is
exactly one homomorphism with this property (`thomHom_II_9_14_relative_unique`), and it is natural in `(X,
A)`.

**II(9.15) for pairs, p. 167 (more general).** The Gysin sequence is printed for `A = ∅`. It is proved for
pairs `(X, A)`, with the third term `Hᵏ⁺²ⁿ(V₀ ×_G (X, A))` and the multiplication with the Euler class `e(X) ∈
H²ⁿ(X/G; R)`.

**II §9, p. 167: the remark on `S¹`-complexes (encoding).** The rational isomorphism is stated for
every finite subgroup of `S¹` and every relative `S¹`-complex with finitely many isotropy groups of
cells, and given by the projection onto the orbit space. `remark_II_9_15` combines it with the first
part, for `A = ∅` and `X` Hausdorff. The group and the space lie in the universe `Type`. In
`TopComb.bijective_toOrbitPair_circle` the coefficients are any module over a ring in which the order
of the finite group is invertible.

**II(9.16.4), p. 167 (reading).** The first question is (9.9) for `G`-complexes. For the second, `X = {(t, y)
| 0 ≤ t ≤ 1, |y| = |t sin (π/t)|}` with the reflection `(t, y) ↦ (t, -y)` and `K = ℤ/2` give `H_1(X; M) ≇
H_1(X/G; K)`; the space is a compact subset of the plane, and `X/G = [0, 1]`. The indiscrete space with two
points, exchanged by the group with two elements, is a second example.

**II, p. 163, and II(9.16) Exercise 5, p. 168, pairs (encoding).** The groups of a pair `(X, A)` are those of
the mapping cone of `A⁺ → X⁺`; for a closed `G`-cofibration `A ⊂ X` the cone is homotopy equivalent to `X/A`.
`A⁺` and `X⁺` belong to the category on which the theory is defined, and this category is closed under
isomorphisms.

**II, p. 163, additivity of `h[S]` in cohomology (encoding).** It is stated as the bijectivity of the map from
the group of a wedge to the product of the groups.

**II, p. 163, and II(9.16) Exercise 5, p. 168 (encoding).** The theories are defined on pointed `G`-spaces, so `hS`
is `h(S⁺ ∧ X)` in place of `h(S × X, S × A)`. A Mackey structure consists of transformations of stable theories, which
commute with all `σ^V` and `σ_a`. In cohomology the additional functor is covariant in `S`.

**II(9.16) Exercise 5, p. 168 (reading).** "Canonical" is read as: for each embedding of `S` in a complex representation
`V`, given by points with disjoint balls about them, the transfer of `f : S → S'` is the map which is induced by the
collapse map `S^V ∧ S'⁺ ∧ X → S^V ∧ S⁺ ∧ X`. This determines the transfer, since such embeddings exist. A
characterization of the Mackey structure by axioms is not stated.

**II(9.6): the functors in degree zero (encoding).** "`H_0(−; M)` and `H_0^!(−; M)` are, as functors
on `G`-Set, naturally equivalent to `M`" is stated for the Mackey functor `S ↦ H_0(S × P; M)` of the
one-point space `P`; for the covariant functor `S ↦ H_0(S; M)` see `display_II_9_zero`. A Mackey
structure (p. 163) includes that the maps `f^!` commute with the connecting homomorphisms, for the
identification of the subspace `S × A` of `S × X` with `S × (A, ∅)`.

**II(9.10)–(9.13): simplicial complexes and coefficient rings (restricted).** The `G`-complexes
`(X, A)` are regular simplicial `G`-complexes `(K, L)` (`TopComb.Smith.IsRegularAction`) with
simplicial homology, and the coefficient group `K` is a commutative ring `R` (homology with
coefficients in `R`); in (9.13), "multiplication by `|G|` is an isomorphism on `K`" is
`IsUnit (|G| : R)`. The transfer `p^!` is the chain-level transfer of Bredon III.2 (the
elementary derivation the book recommends on p. 166), not the Mackey structure (9.6) of Bredon
homology (`proposition_II_9_6`). The cohomology form of (9.13) (p. 166, "analogous dual results")
is `proposition_II_9_13_cohomology`. This restriction is confirmed by the maintainer.

**II(9.13): "inverse isomorphisms" (encoding).** The statement gives that `p_*` on
`H_*(X, A)^G` and `p^!` into `H_*(X, A)^G` are bijective, with `p_* p^! = |G|` and
`p^! p_* = |G|` on the invariants (`(9.10)` and the line before (9.13)), so that `p_*` and
`|G|⁻¹ p^!` are mutually inverse. This encoding is confirmed by the maintainer.

**II(9.8) (encoding).** `M(S) = Abb(S/G, K)` is the group of functions on
`MulAction.orbitRel.Quotient G S.V`; the quotient `|C| / |f C|` is natural-number division, exact
because every fibre of `C → f C` has `|C| / |f C|` points. This encoding is confirmed by the
maintainer.

**II(10.1)–(10.3), pp. 168–169.** The generalized definition uses conditions (i)–(iii).
`HomotopyRep.Geometric` adds the covering dimension condition (iv), as on p. 171.
`HomotopyRep.Ordinary` also imposes (v) and (vi). `d H` is the index in `X^H ≃
S^{d(H)−1}`, including `d H = 0` for the empty fixed space. The signed dimension on p. 171
is `HomotopyRep.sphereDim d H = d H − 1`. The dimension function is specified on closed
subgroups and proved invariant under conjugacy and equivariant homotopy equivalence. No
topology is imposed on the conjugacy classes. (ii)–(iv) are proved for a compact Lie group
acting on a linear sphere. Condition (v) holds for linear spheres of any group. (vi) is
proved for finite groups in Exercise 3 of (10.28); the exercise's remark that these
properties need not hold for non-finite groups concerns (vi). This version is confirmed by
the maintainer. For compact Lie groups the function is continuous on `ψ(G)` (`definition_II_10_3_lie`).

**II(10.4)–(10.6), p. 169, and Exercises 1 and 5 of (10.28), p. 176.** The join `X * Y` has the
topology of its coordinates and `X * ∅ = X`, as (10.5) and `(X * Y)^H = X^H * Y^H` need for empty
fixed sets. For nonempty factors the join with the quotient topology of p. 169 is G-homotopy equivalent
to it, and homeomorphic to it for compact Hausdorff spaces. The sign `e_{X,H}(w)` is defined as the
determinant of the endomorphism of `H^n(CX^H, X^H; ℤ)`, `n = n(H)`, so that no generator is chosen,
and the statement on the independence of `l_g^*` is proved as an equivalence. (10.5) and (10.6) hold for
every topological group; that `X * Y` has the G-homotopy type of a homotopy representation is proved for
finite groups. In Exercise 1 the isotropy groups are assumed to be closed, as they are for Hausdorff
G-spaces. This version is confirmed by the maintainer.

**II(10.5) for a torus, p. 169 (encoding).** A torus is a compact connected commutative Lie group. The join
has the topology of its coordinates. It has the `T`-homotopy type of a homotopy representation with dimension
function `Dim X + Dim Y`, for each of the classes of (10.1), and of a finite one if `X` and `Y` are finite
complexes.

**II(10.28) Exercise 2, p. 176 (encoding).** An orientation of a homotopy `(n-1)`-sphere is a generator of
`Hⁿ(CX, X; ℤ)`, and an orientation of `X` is a family of such generators for the sets `X^H`, for all subgroups
`H`. The canonical orientation of a join is normalized by chosen generators of the groups `Hⁿ(Dⁿ, Sⁿ⁻¹; ℤ)`,
such that the homeomorphisms `S^{m-1} * S^{n-1} ≅ S^{m+n-1}` have degree one. By
`exercise_II_10_28_2_characterization` it is the only one with this property for which degrees are
multiplicative under joins. In the associativity the numbers `(d + d') + d''` and `d + (d' + d'')` are
identified.

**II(10.28) Exercise 2, p. 176 (more general).** The group `G` is arbitrary for the orientations of p. 169.
The statements on the orientations of p. 172, which are compatible with the inclusions of fixed sets, are for
finite `G` in the lowest universe.

**II(10.7)–(10.11), pp. 170–171.** The categories of complexes are defined for finite groups, and
`V^∞(G)` and `v^∞(G)` accordingly. The linear category, the dimension homomorphism with values in all
integer functions on the conjugacy classes of closed subgroups, and the orientation homomorphisms are
defined for every topological group. This version is confirmed by the maintainer. For compact Lie groups
see the paragraph on (10.7) for compact Lie groups.

**II(10.9), (10.12)–(10.14), pp. 170–172, for linear spheres.** The dimension homomorphism
is defined on the real representation ring. On linear spheres equality of dimensions for
comparable subgroups gives equality of the fixed sets. Their pointwise stabilizer in the
representation is the largest overgroup preserving this dimension. Its realization as a
stabilizer on the sphere assumes a nonzero fixed subspace and finitely many stabilizers in
the representation. This convention is confirmed by the maintainer.

**II(10.12)–(10.14), pp. 171–172 (encoding).** `G` is finite in `Section10Dimension.lean`; for compact Lie
groups see `Section10Lie.lean`. As in the rest of the section, `d(H)`
denotes `n(H) + 1`.

**II(10.14), p. 172 (reading).** The statement that `Ĥ` is an isotropy group is for `X^H ≠ ∅`. If `X^H =
∅`, then `Ĥ = G`, which is not an isotropy group (`proposition_II_10_14_empty`).

**II(10.15), p. 172 (encoding).** An orientation is a family of isomorphisms `H^{n(H)+1}(CX^H, X^H; ℤ) ≅
ℤ`, `n(H) > -1`, where `z(H, X)` restricts to `z(Ĥ, X)` along `X^Ĥ ⊂ X^H`. The sign `e(g, H, X)` is the
degree of `l_g : X^H → X^K` for these generators.

**II(10.16)(i), p. 172.** The signs are compared by the degrees of a `G`-map modulo 2, for subgroups of
2-power index, in place of the dimension formula quoted from III(4.45).

**II(10.17)(ii), p. 173 (reading).** The groups satisfy `H ⊂ K` and `n(H) = n(K)`, as in (10.12). For
(iii), (iv) and the multiplicativity, `G` is an arbitrary discrete group.

**II(10.20), p. 173 (more general).** `c` is any number different from zero, not only a multiple of
`o(G)`. The orientations need not be coherent.

**II(10.20), p. 174, `n(K) = 1`.** The change of the degree by multiples of `|WK|` uses a map `Y^K → S¹`
which is equivariant for a linear action on the circle.

**II(10.21), p. 174 (more general).** `h` is obtained from a map `Y → X` with degrees prime to `c` and the
powers of its composition with `f`. The congruence (10.23) is not needed, and `c ≠ 0` is arbitrary.

**II(10.23), p. 175 (restricted).** In `display_II_10_23` the congruence is stated for the self-maps of a suspension which
satisfies the hypotheses of (4.19), from which the book derives it. For arbitrary
homotopy representations see the next paragraph.

**II(10.23), p. 175 (reading).** The sum runs over the classes `(H) > (K)` of isotropy groups. For the
subgroups `H` with `Y^H = ∅` the degree is `1`; they contribute a constant `c`, which is zero if all `Y^H` are
nonempty. `K` is an arbitrary subgroup. In `display_II_10_23_explicit` the sum runs over all classes of
subgroups, and `-a(H, K)` is the number of the `w ∈ WK` for which `K` and `w` generate a group conjugate to
`H`. The proof uses the Burnside ring in place of (4.19), so no hypothesis on dimensions is needed.

**II(10.24)–(10.27), pp. 175–177 (restricted).** `G` is finite in `Section10Picard.lean`,
`Section10Realization.lean` and `Section10PicardRing.lean`, in the lowest universe. For compact Lie groups see
`Section10PicardLie.lean`.

**II(10.24), (10.26), pp. 175–176 (encoding).** `Pic(G)` is written additively. Degrees are compared up to
the signs given by the orientations.

**II(10.24), p. 175, the Picard group of `A(G)` (restricted, encoding).** `G` is finite. The Picard group of
`A(G)` is Mathlib's `CommRing.Pic`, the group of isomorphism classes of invertible modules. The isomorphism
sends the class of a unit `f` of `C̄` to the class of the submodule `{x ∈ C(G) | x̄ ∈ f̄ Ā}` of `C(G)`.
`Pic(G)` is written additively in `theorem_II_10_27_picard`. For compact Lie groups see
`display_II_10_24_picard_lie`.

**II(10.24), p. 175, the Picard group of `A(G)` (addition).** The book states the isomorphism without proof.
It is the exact sequence of units and Picard groups of the square formed by `A(G) ⊂ C(G)` and the quotients by
the ideal generated by the least common multiple `o(G)` of the orders `|WH|`; the Picard groups of `C(G)`, a
finite product of copies of `ℤ`, and of the finite ring `Ā` are trivial.

**II(10.25), p. 175 (reading).** "Degrees prime to `c`" is read with `c = o(G)`.

**II(10.27), pp. 175–176.** In the proof of the injectivity, degrees are changed with the equivariant Hopf
theorem and Exercise 6. The book uses (4.19). The auxiliary representation is the threefold multiple of
the permutation representation of the disjoint union of all `G/H`.

**II(10.27), p. 175, the surjectivity (addition).** The book proves the injectivity only and cites, for finite
groups, tom Dieck and Petrie, *Homotopy representations of finite groups*. The package contains a proof by
another route. For `u ∈ C(G)` with values prime to `o(G)` there is an idempotent 2 × 2 matrix over the
Burnside ring whose value at each `H` has rank one and image spanned by `(u(H), o(G))`. It defines a self-map
of a countable wedge of copies of one representation sphere; the double suspension of its mapping cone is a
homotopy representation, with a map of degrees `u(H)` to a representation sphere. All subgroups are treated at
the same time.

**II(10.27), realization (encoding).** `theorem_II_10_27_realization` states that the degrees of `f` are the
values of `u` up to signs (`HasDegrees`). Signs do not change the class in `Pic(G)`.

**II(10.27), number of cells (reading).** The complexes `X` with `[X] - [Y] ∈ v^∞(G)` have finite dimension
and in general infinitely many cells, as the definition of `v^∞(G)` permits. The statement does not concern
finite homotopy representations or the obstruction to finiteness.

**II(10.18)–(10.27) for compact Lie groups, the class of spaces (more general).** The join of two
`G`-complexes has cells of the type `G/H × G/K × Dⁿ`, and it is a complex of the group `G × G`, on which `G`
acts through the diagonal. The statements are therefore proved for the class `TopComb.HomotopyRep.HasCellModel
G X d` of the `G`-spaces `X` which are `G`-homotopy equivalent to a finite dimensional complex of a compact
Lie group `Γ`, where `G` acts through a homomorphism `G → Γ`, with the following properties. The set `X^H` is
a homotopy sphere of dimension `d(H) - 1`; a cell of type `Γ/Λ × Dⁿ` satisfies `dim (Γ/Λ)^H + n ≤ d(H) - 1` if
`(Γ/Λ)^H ≠ ∅`; the number of orbit types is finite; for finite `WK` the `WK`-space `X^K` has the `WK`-homotopy
type of a homotopy representation of `WK`. Homotopy representations with (10.1)(i)–(iv) belong to this class
with `Γ = G`, and unit spheres of orthogonal representations with `Γ = O(n)`. The class is closed under joins.

**II(10.7), (10.27) for compact Lie groups, the category (reading).** In the proof of (10.27) the element
`[X] - [Y]` is compared with `[S(V) * X] - [S(V) * Y]`, so the unit sphere `S(V)` has to belong to the
category. In the book this follows from the structure of a `G`-complex on `S(V)`, which the package contains
for finite groups only. `theorem_II_10_27_injective_lie` is for the monoid generated by the homotopy
representations and the unit spheres; `theorem_II_10_27_injective_of_linear_lie` is for every monoid of types
of spaces of the class above which contains the unit spheres. For the homotopy representations with
(10.1)(i)–(iv) alone, `theorem_II_10_27_complex_lie` describes the kernel of `D`: it consists of the elements
which become zero in the group of the larger monoid. If the unit spheres have the structure of a `G`-complex
with (10.1)(iv), this is the injectivity.

**II(10.18), (10.19), p. 173, for compact Lie groups (more general, other proof).** The degrees `d(f^K)` and
`d(f^L)` agree up to sign if `K ⊴ L` is an extension by a torus and `WL` is finite; for self-maps they are
equal, for every closed `L`. For self-maps the map `f^K` is determined up to homotopy by `f^L` after a join
with a trivial sphere, by the homotopy extension property for the cells of `X^K` outside `X^L`. The book uses
III(5.16).

**II(10.20), (10.21), pp. 173–174, for compact Lie groups (more general).** `c` is any number different from
zero. The orientations need not be coherent. (10.22) is stated for all closed subgroups `H`.

**II(10.20), p. 174, `|WK| = ∞` (reading).** The degrees at the groups `K` with infinite `WK` are determined
by the degrees at larger groups with finite `WL`, by (10.18).

**II(10.23), p. 175, for compact Lie groups (encoding).** The sum is taken over the classes `(H) > (K)` in
`φ(G)`, not only over the isotropy groups. The number `-a(H, K)` is the number of the `w ∈ WK` for which `K`
and `w` generate a group conjugate to `H`; it does not depend on `X`. The sum is finite. The proof uses
Exercise 6 for the finite groups `WK` and the congruences of their Burnside rings in place of (4.19), so no
hypothesis on dimensions is needed.

**II(10.24), p. 175, for compact Lie groups (encoding).** `C(G)` is the ring of the locally constant functions
`φ(G) → ℤ` on the compact space `φ(G)`. The number `o(G)` is finite by IV(6.15). For finite groups the
definitions agree with the earlier ones (`display_II_10_24_finite_lie`), and the homomorphisms `D` correspond
to each other (`TopComb.HomotopyRep.lieDegreeInvariant_of_finite`), so that the injectivity for finite groups
is a special case (`TopComb.HomotopyRep.degreeInvariant_injective_of_lie`).

**II(10.24), p. 175, the Picard group of `A(G)`, compact Lie groups (restricted).** `Pic(G)` is identified
with the group of the classes of invertible `A(G)`-modules which become free over `C(G)` and over
`A(G)/o(G)C(G)`. That every invertible module has this property is not part of the statement for infinite `G`.

**II(10.25), p. 175, for compact Lie groups (reading).** "Degrees prime to `c`" is read with `c = o(G)`, as
for finite groups.

**II(10.27), pp. 175–176, for compact Lie groups (other proof).** The representation `V` is chosen so that the
degree function of the `G`-map to be constructed depends only on the largest group `K̂ ≥ K` with `dim X^K̂ =
dim X^K`. A map with degrees `ε(K)` is then constructed by induction over the isotropy groups; the congruences
are taken from Exercise 6. The element `x ∈ v^∞(G)` with `D(x) = 1` satisfies the stronger statement that `X *
S(V)` and `Y * S(V)` are `G`-homotopy equivalent for a representation `V` (`theorem_II_10_27_stable_lie`).

**II(10.18), p. 173 (more general).** The statement is proved for `f^H`, for all closed subgroups `H`. The
spaces lie in the lowest universe; homotopy representations satisfy (i)–(iv) of (10.1).

**II(10.1), (10.12)–(10.17) for compact Lie groups, the class of spaces (more general).** The statements are
proved for the paracompact Hausdorff `G`-spaces with finitely many orbit types such that for every subgroup
`H` the set `X^H` has the homotopy type of a sphere and the covering dimension of this sphere
(`TopComb.HomotopyRep.SphericalSpace`). Homotopy representations with (10.1)(i)–(iv) and unit spheres of
orthogonal representations belong to this class. The structure of a `G`-complex is not used, so the statements
hold for linear spheres without a triangulation. The dimension function of a `G`-complex is specified at
closed subgroups; at other subgroups the value at the closure is taken, since `X^H = X^H̄`.

**II(10.7) for compact Lie groups (encoding).** The join of two `G`-complexes has cells of the type `G/H × G/K
× Dⁿ`, and the book uses that `G/H × G/K` is a finite `G`-complex. In its place there are two monoids.
`definition_II_10_7_infinite_lie` is generated by the types of the homotopy representations.
`definition_II_10_7_lie` consists of the types of the compact `G`-ENRs with spherical fixed sets; it is closed
under the join itself and contains the types of the finite homotopy representations and of the linear spheres.
Each of these types is the type of a `G`-complex. `Dim` is defined on both groups.

**II §10, homotopy types of `G`-ENRs (more general, other proof).** The statement is for every `G`-ENR, `G` a
compact Lie group, and not only for compact differentiable `G`-manifolds. The `G`-complex is constructed by
attaching cells. Neither the finiteness nor the dimension of the complex is part of the statement. The map
from the complex to the `G`-ENR has an equivariant section up to homotopy by the lifting theorem for compact
`G`-ENRs; an open invariant subset of a representation is the union of compact `G`-ENRs, which are superlevel
sets of smooth invariant functions at regular values.

**II(10.14), p. 172, for compact Lie groups (reading).** The statement that `Ĥ` is an isotropy group is for
finite `WĤ` and `X^H ≠ ∅`. If `X^H = ∅`, then `Ĥ = G`, which is not an isotropy group. `Ĥ` is a closed
subgroup.

**II(10.16)(i), p. 172, for compact Lie groups (other proof).** The book quotes III(4.45), Exercise 7. Here
the sign of an element of 2-power order in `WH` is computed from the formula `χ(X) + χ(X^T) = 2 χ(X/T)` for an
involution and the theorem of Floyd. Every component of `WH` contains an element of finite order, and an odd
power of it has 2-power order. The criterion of the proof is `lemma_II_10_16_criterion_lie`.

**II(10.17), p. 173, for compact Lie groups (more precise).** The degree function is defined on all conjugacy
classes of closed subgroups and is continuous on `ψ(G)`. (10.12)–(10.17) are in the lowest universe `Type`, as
the degree theory which they use.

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

**III(2.1)–(2.3): groups, actions and the generator (reading).** Groups act from the left, so the
quotient `ES¹/G` of p. 185 is the orbit space of a left action, and the homeomorphism of (2.3) maps
the orbit of `e` to the class of `(e, 1)`. The class `c` is an Euler class of the universal line
bundle; it is determined up to a unit of the coefficient ring by the choice of a Thom class.

**III(2.3) The bundle `γᵐ` and the group `ℤ/m` (encoding).** The bundle `γᵐ` is given by the `m`-th
powers of the transition functions of `γ`, and its total space is `ES¹ ×_{S¹} Vᵐ` (p. 185). The
group `ℤ/m` is the group `G` of the `m`-th roots of unity, `m ≥ 1`. As in the book `BG` is modelled
by `ES¹/G`; `unnumbered_III_2_p185_model` gives the homotopy equivalence with Milnor's `BG` over
`BS¹`.

**III(2.1)–(2.3): coefficients (more general).** (2.1) and (2.2) hold for every commutative ring `K`,
and the Gysin sequences for all coefficient modules. The description of `H*(Bℤ/m)` on p. 186 holds
for every `K` in which `m` is not a zero divisor, the split sequences for every `K` with `m = 0` in
`K`.

**III(2.2) Proof (reading).** The proof iterates the computation for products with `BS¹` instead of
using the Künneth map of p. 184, which is stated separately (`unnumbered_III_2_p184_kunneth`).

**III.2, p. 184, the Künneth map (more general, encoding).** The map of the book, for a torus, is an
isomorphism for every commutative ring of coefficients. There are two further forms over a field: for the
classifying spaces of topological groups `Gᵢ` with finite dimensional groups `Hᵖ(BGᵢ)`, and for finite
products of spaces with finite dimensional cohomology groups. The tensor product is Mathlib's
`PiTensorProduct`; the ring structure of the tensor product is not part of the statement.

**III (1.19), Exercise 1, p. 183 (restricted, more general, encoding).** Discrete `G` and coefficients in a
field `k` (the book has a principal ideal domain; for these see the next paragraph). The theorem (1.14) for
pairs is stated for an arbitrary fibre pair `(F, A)`, `A` any invariant subset, with finitely many classes in
every degree, over `BG` and over the Borel construction of a `G`-space `X`. In (1.10) the pair is `(V × X, (V
∖ 0) × X)` in place of the disk and sphere bundle; the Thom class is any class that restricts to a generator
on every fibre. Coefficients in a `k`-module `M` are in `display_III_1_10` only. For topological groups see
`Section1LieExercises.lean`.

**III (1.19), Exercise 1, p. 183 (restricted, more general).** `G` is discrete. The homology `H_*(F, A; k)` is
assumed to be finitely generated in every degree, and the given classes restrict to a basis of `H*(F, A; k)`.
The page assumes that `H*(F, A; k)` is finitely generated and free. For infinitely generated homology the two
conditions differ: for `k = ℤ_p` the space `K(ℚ, 1)` has finitely generated cohomology, but not finitely
generated homology. `A` is any invariant subset, and there is no condition on the base. For the Thom
isomorphism (1.10) no hypothesis is needed. For topological groups see
`Section1LieExercises.lean`.

**III (1.19), Exercise 1, p. 183 (different proof).** The theorem over the infinite base `BG` is derived from
local products by a function on `BG` which decomposes the base into countably many bands.

**III (1.19), Exercise 2, p. 183 (restricted).** `G` is a finite group. For every discrete group there is a contractible free
`G`-complex, without a bound for the number of cells. For compact Lie groups see `Section1LieExercises.lean`.

**III (1.19), Exercise 1, p. 183, for topological groups (more general, encoding).** `G` is any topological
group, `EG` is Milnor's join, and the coefficients are any commutative ring `k`; the page has principal ideal
domains. The theorem (1.14) is stated for a pair `(F, A)`, `A` any invariant subset, with finitely many
classes in every degree which restrict to a basis of the cohomology of the fibre. The homology of the fibre
need not be finitely generated. Over `X_G` the condition on the fibres is required for one point in each orbit
of `G` on the path components of `X`. In (1.10) the class restricts to a generator on every fibre; its
existence is part of the statement. The bijectivity is stated for the coefficients `k`; coefficients in any
`k`-module are in `display_III_1_10_topological`. The theorems for discrete groups use another model of `EG`
and are kept.

**III (1.19), Exercise 1, p. 183, for topological groups (different proof).** The singular simplices of the
Borel construction are decomposed according to the orbits of the path components of the base. Over each part
there are charts with explicit cochains. No covering of the base and no numeration is used.

**III (1.19), Exercise 2, p. 183, for compact Lie groups (more precise).** The `G`-complex has finitely many
cells in every dimension, all of the type `G × Dⁿ`, and compact skeleta. It is contractible, and it is a
classifying space for numerable free `G`-spaces.

**III (1.19), Exercise 2, p. 183, for compact Lie groups (other proof).** The complex is constructed by attaching
free cells. A compact free `G`-complex is a Euclidean neighbourhood retract. Hence all maps of `S^{n-1}` into
a stage in which the maps of lower spheres are null-homotopic become null-homotopic after attaching finitely
many cells. Finite generation of homotopy groups is not used.

**III (1.19), Exercise 3, p. 183 (restricted).** In `Section1Exercises.lean` `G` is discrete, the coefficients are a field, `A = ∅`, and `Hᵖ(X)` is
finite-dimensional in every degree; the basis consists of homogeneous classes. The equivalence of (i) and (ii) in (1.18) is
stated for `G = ℤ/p` and `𝔽_p`, where the spectral sequence is that of the periodic resolution of `ℤ/p`.

**III(1.17), (1.18) and (1.19), Exercise 3, pp. 182–183 (restricted, encoding).** `Sections12Pairs.lean`:
discrete groups `G`, coefficients in a field `k`, and pairs `(X, A)` with an arbitrary invariant subset `A`.
The Leray–Serre spectral sequence of `(X, A) → (X_G, A_G) → BG` is the spectral sequence `TopComb.borelTower A
k` of the filtration by the preimages of the skeleta of `BG`. Its differentials are described by the
restriction maps between the relative groups of the filtration; for the pages on cochains and the column
`E₂^{0,*}` see `Section1SpectralSequence.lean`. The direction from total nonhomology to zero to the spectral
sequence uses that every `Hᵖ(X, A; k)` is finite dimensional; the other direction does not. The basis in
(1.18)(iii) consists of homogeneous classes, finitely many in every degree.

**III §1, p. 182: the Leray–Serre spectral sequence (restricted, encoding).** `G` is discrete. The spectral
sequence is that of the filtration of the relative singular cochains of `(X_G, A_G)` by the parts over the
skeleta of `BG`, with pages numbered from `1`. `unnumbered_III_1_p182_pages` describes every page and its
differential by cochains; for `r = 1` it gives `E₁` as the relative cohomology of successive parts, with `d₁`
induced by the coboundary. For `E₁` as equivariant cochains on the simplices of `EG` see
`unnumbered_III_1_p182_firstPage`. For topological groups see `Section1GeneralGroups.lean`.

**III §1, p. 182: `E₂^{0,q}` (encoding).** `E₂^{0,q} ≅ H^q(X, A; k)^G` is stated with the edge homomorphism
(`unnumbered_III_1_p182_secondPage`, `unnumbered_III_1_p182_invariants`). For all `p ≥ 0` see
`Section1SecondPage.lean`. For topological groups see `Section1GeneralGroups.lean`.

**III §1, p. 182: the `E₂`-term (restricted).** `G` is discrete, and the coefficients of the cohomology are a
commutative ring `k`. The book has a topological group, whose component group `π₀(G) ≅ π₁(BG)` acts on `H^q(X,
A)`. The statements are for `p, q ≥ 0`. For topological groups see `Section1GeneralGroups.lean` and
`Section1SecondPageNatural.lean`.

**III §1, p. 182: the action (encoding).** `g ∈ G` acts on `H^q(X, A; k)` as `(l_{g⁻¹})^*`, where `l_g x = g
x`; this is a left action. The local coefficients on `BG` are the bundle `EG ×_G H^q(X, A; k)`.

**III §1, p. 182: `E₁` (encoding).** The simplices are those of Milnor's countable join `EG`, with vertices
ordered by the join coordinate. The value of a relative cochain on a simplex is defined by the characteristic
map of the simplex, up to the sign conventions of the connecting homomorphisms; for `p = 0` it is the
restriction to the fibre over the vertex.

**III §1, p. 182: `E₂` as cohomology of the group (more general).** The book mentions the algebraic cohomology
for finite `G`; the statement holds for every discrete `G`.

**III §1, p. 182: `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}` (reading).** `E₂^{p,0}` is `Hᵖ(BG; H⁰(X, A))`. The display
is read with `Hᵖ(BG; k)` in place of `E₂^{p,0}` in `unnumbered_III_1_p182_tensor`. With `E₂^{p,0}` itself it
is stated under the additional hypothesis `H⁰(X, A; k) ≅ k` (`unnumbered_III_1_p182_tensor_rows`), and for
path connected `X` and `A = ∅`, where this hypothesis is satisfied (`unnumbered_III_1_p182_tensor_connected`).

**III §1, p. 182: `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}` (more general).** Trivial action, freeness and finite
generation are assumed for `H^q(X, A; k)` in the single degree `q` (and in degree `0` for
`unnumbered_III_1_p182_tensor_rows`), not for all of `H*(X, A; k)`.

**III §1, p. 182: the isomorphisms (encoding).** The isomorphisms with `Hᵖ(G; H^q(X, A; k))` are given on
representing cochains. For local coefficients, for trivial action and for the tensor product
`Section1SecondPage.lean` states the existence of a `k`-linear isomorphism. In
`Section1SecondPageNatural.lean` the isomorphisms for the cohomology of the group, for local coefficients and
for trivial action are fixed and natural in `(X, A)`. For topological groups the tensor product form is given
by products and is natural in `(X, A)`, see `Section1ProjectiveSpaces.lean`; for the spectral sequence of
`Section1SpectralSequence.lean` its naturality is not stated.

**III(1.17), p. 182 (more general).** `k` is any commutative ring, and no finiteness is assumed.

**III(1.18), p. 182 (restricted).** In `Section1SpectralSequence.lean` `k` is a principal ideal domain, and
besides `H*(X, A; k)`, which is free and finitely generated in every degree, `H_*(X, A; k)` is assumed to be
finitely generated in every degree; the book assumes a finitely generated free module `H*(X, A)` over the ring
`R`. The implication (ii) ⇒ (i) holds for every commutative ring without these hypotheses. In
`Section1GeneralGroups.lean` `k` is any commutative ring, `G` any topological group, and there is no
hypothesis on homology.

**III(1.18)(iii), p. 182 (encoding).** The bases consist of homogeneous classes, finitely many in every
degree.

**III §1, p. 182: the spectral sequence for topological groups (encoding).** `EG` is Milnor's countable join.
The spectral sequence is that of the filtration of the relative singular cochains of `(X_G, A_G)` by the
skeleta of the singular complex of `BG`: `Fᵖ` consists of the cochains that vanish on the singular simplices
whose image in `BG` factors through a simplex of dimension less than `p`. No CW structure on `BG` is used. The
pages are numbered from `1`. For discrete `G` no comparison with the spectral sequence of
`Section1SpectralSequence.lean`, defined by the skeleta of the CW complex `BG`, is stated.

**III §1, p. 182: the action of `π₀(G)` (encoding).** `π₀(G)` is the quotient of `G` by the path component of
the identity, and `[g]` acts on `H^q(X, A; k)` as `(l_{g⁻¹})^*`. For the identification `π₁(BG) ≅ π₀(G)` see
`Section1SecondPageNatural.lean`.

**III §1, p. 182: `E₂^{p,q}` for topological groups (encoding).** `Section1GeneralGroups.lean` treats trivial
action on `H^q(X, A; k)`, where the coefficients are constant, and states the existence of a `k`-linear
isomorphism. The general case, with local coefficients and all `p, q ≥ 0`, is in
`Section1SecondPageNatural.lean`.

**III §1, p. 182: `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}` for topological groups (reading).** As for discrete groups
the display is read with `Hᵖ(BG; k)` in place of `E₂^{p,0}`. In `unnumbered_III_1_p182_tensor_rows_natural`
`E₂^{p,0}` is taken for the space `X`, that is for the pair `(X, ∅)`, and `X` is path connected. For `A ≠ ∅`
and path connected `X` the group `H⁰(X, A)` and with it `E₂^{*,0}(X, A)` is zero.

**III §1, p. 182: convergence (reading).** Convergence is stated as an isomorphism `E_r^{p,q} ≅ FᵖHⁿ/Fᵖ⁺¹Hⁿ`
for `p + q = n` and all `r ≥ n + 2`, with `F⁰Hⁿ = Hⁿ` and `Fⁿ⁺¹Hⁿ = 0`.

**III §1, p. 182: local coefficients for topological groups (encoding).** The fibre at `b ∈ BG` of the system
of local coefficients consists of the functions `φ` on the fibre of `EG → BG` over `b` with values in `H^q(X,
A; k)` and `φ(g e) = [g] φ(e)`, where `[g] ∈ π₀(G)` acts as `(l_{g⁻¹})^*`. The transport is defined by lifts
of paths to `EG`. The spectral sequence is that of `Section1GeneralGroups.lean`, from the skeleta of the
singular complex of `BG`, and `EG` is Milnor's countable join. `π₀(G)` is the quotient of `G` by the path
component of the identity.

**III §1, p. 182: `π₀(G) ≅ π₁(BG)` (encoding).** The isomorphism `π₁(BG) ≅ π₀(G)` maps the class of the image
of a path of `EG` from `e` to `g e` to the component of `g⁻¹`. The inverse comes from the order of composition
in the fundamental group: `a b` is the path `b` followed by the path `a`.

**III §1, p. 182: naturality (reading).** The page does not mention naturality. A `G`-map of pairs `f : (X, A)
→ (Y, B)` induces a morphism of spectral sequences, and on `E₂` it corresponds to the homomorphism of `Hᵖ(BG;
-)`, for discrete `G` also of `Hᵖ(G; -)`, that is induced by `f^* : H^q(Y, B; k) → H^q(X, A; k)`.

**III §1, p. 182: products (reading).** The page refers to the multiplicative properties of the spectral
sequence. They are stated as follows. For `G`-maps `f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` there are products
`E_r^{p,q}(X₁, A₁) × E_r^{p',q'}(X₂, A₂) → E_r^{p+p',q+q'}(X₃, A₃)`, `r ≥ 1`, represented by `f₁^* x ⌣ f₂^*
y`; the differentials are derivations with the sign `(-1)^{p+q}`, and the product on `E₂` is `(-1)^{q p'}`
times the cup product with local coefficients for the pairing `v ⊗ w ↦ f₁^* v ⌣ f₂^* w`. For `f₁ = f₂ = id`
these are the products of the spectral sequence of one space.

**III §1, p. 182: products of pairs (reading).** In `Section1SecondPageNatural.lean` it is assumed that `f₁`
maps `A₃` to `A₁` or that `f₂` maps `A₃` to `A₂`. This contains `H*(X) ⊗ H*(X, A) → H*(X, A)` and `H*(X, A) ⊗
H*(X, A) → H*(X, A)`. For `H*(X, A₁) ⊗ H*(X, A₂) → H*(X, A₁ ∪ A₂)` with singular cochains the pair `A₁, A₂`
has to be excisive; this product is in `Section1ProjectiveSpaces.lean`. The condition is stated for the
subsets of `X`, not for those of `X_G`. It holds if `A₁` and `A₂` are open in `A₁ ∪ A₂`.

**III §1, p. 182: products of pairs on `E₂` (encoding).** The product `E₂(X, A₁) × E₂(X, A₂) → E₂(X, D)` is
`(-1)^{q p'}` times the cup product with local coefficients for the relative cup product `H^q(X, A₁) ×
H^{q'}(X, A₂) → H^{q+q'}(X, D)`. Its image in the spectral sequence of `(X, C)`, where `C` is contained in
`A₁` or in `A₂`, is the product of `Section1SecondPageNatural.lean`. A comparison with the relative products
of `H*_G` under convergence is not stated.

**III §1, p. 182: products for discrete groups (encoding).** The products are defined on the spectral sequence
from the skeleta of the singular complex of `BG`, for all topological groups, and in particular for discrete
ones. They are not stated for the spectral sequence of `Section1SpectralSequence.lean`, defined by the skeleta
of the CW complex `BG`: the product of singular cochains by front and back faces need not preserve that
filtration, since a singular simplex in the `(p + p' - 1)`-skeleton need not have its front `p`-face in the
`(p - 1)`-skeleton or its back `p'`-face in the `(p' - 1)`-skeleton. A comparison of the two spectral
sequences for discrete `G` is not stated.

**III §1, p. 182: the module structure over `H*(BG)` (encoding).** For `r ≥ 2` the ring `H*(BG; k)` acts on
`E_r^{*,q}(X, A)` from the left by `p^* a ⌣ x`, `p : X_G → BG`, with `d_r (a u) = (-1)^s a d_r u` for `a ∈
H^s(BG; k)`. On `E₂` it is the cup product, without sign.

**III(1.16)–(1.18), p. 182, for topological groups (more general).** `G` is any topological group, not
necessarily a compact Lie group, and `k` any commutative ring. In (1.17) nothing is assumed about `H*(X, A;
k)`. In (1.18) every `H^q(X, A; k)` is free and finitely generated.

**III(1.18)(iii), p. 182, for topological groups (encoding).** The bases consist of homogeneous classes,
finitely many in every degree. In `proposition_III_1_18_topological_free` the ring `k` is not zero, so that
ranks are defined.

**III §1, p. 183: cohomology in even degrees (restricted).** The vanishing of `Hᵖ(BG; k)` for odd `p` is a
hypothesis of the statements, besides connectedness of `G` and the hypotheses on `H*(X, A; k)`. It is used for
the degeneration and does not follow from the other hypotheses: for `SO(3)` acting on `S²` and `k = ℤ` the
group `H³(BSO(3); ℤ)` is `ℤ/2`, while `H*_G(S²; ℤ) ≅ H*(BSO(2); ℤ)` is torsion free, hence not a free
`H*(BSO(3); ℤ)`-module. For this action `unnumbered_III_1_p183_projective_rotation` shows that no class of
`H²_G(S²; ℤ)` restricts to a generator of `H²(S²; ℤ)`; the groups `H³(BSO(3); ℤ)` and `H*_G(S²; ℤ)` are not
computed.

**III §1, p. 183: the cohomology of a projective space (encoding).** That `X` has the cohomology of `ℂPⁿ`
means that there is a class `u ∈ H²(X; k)` such that `1, u, …, uⁿ` is a basis of `H*(X; k)`. The restriction
of `y` is taken to the fibre of `X_G → BG` over the image of any point of `EG`.

**III §1, p. 183: the example (more general).** `G` is any topological group and `k` any commutative ring. For
the basis `1, y, …, yⁿ` and the ring structure neither connectedness of `G` nor vanishing of cohomology of
`BG` is assumed.

**III §1, p. 183: the existence of `y` (restricted).** The existence of `y` is stated under conditions on the
path connected group `G`. For a generator `u` of `H²(X; k)` there is a class `t ∈ H³(BG; k)` with `(n + 1) t =
0` which is zero if and only if `u` is the restriction of a class of `H²_G(X; k)`. Hence `y` exists if
multiplication by `n + 1` is injective on `H³(BG; k)`; if `H²(G; k) = 0`; for `k = ℤ` if `H¹(G; ℤ/(n + 1)) =
0`; and for tori, `U(m)` and `SU(m)`, `m ≥ 1`, for every `k`. These conditions concern only one degree,
whereas the statements on cohomology in even degrees assume that `Hᵖ(BG; k)` is zero for all odd `p`. A
condition is needed: for `SO(3)` acting on `S² = ℂP¹` and `k = ℤ` there is no such `y`, since the group of
diagonal matrices has no fixed point on `S²`.

**III §1, p. 183: connected groups (reading).** Connected means path connected; for Lie groups the two notions
agree.

**III §1, pp. 177–181, for topological groups (encoding).** `EG` is Milnor's countable join with Milnor's
topology, `H*` is singular cohomology, and all spaces lie in the lowest universe. A `G`-space `P` is numerable
and free if there is a `G`-map `P → EG` (`MilnorJoin.IsNumerablePrincipal`).

**III §1, pp. 177–181 (more general).** `G` is any topological group unless stated otherwise. In (1.3), (1.4),
(1.9) and (1.11) the coefficients are arbitrary, in the other items they lie in a commutative ring `k`; the
book assumes a principal ideal domain in (1.12)–(1.15).

**III(1.2) for discrete groups (encoding).** `Section1.lean` uses the weak topology on `EG`. The two models of
`(X_G, A_G)` are compared by a natural map over a map of the two models of `BG`. Both induce isomorphisms in
cohomology, compatible with the `H*(BG)`-module structures (`display_III_1_2_topological_discrete`). The
definitions do not agree by definition.

**III(1.5), p. 178 (reading).** A suitable triad is one for which the sum of the chains of `A_G` and `B_G` has
the homology of `(X_G, (A ∪ B)_G)`. This holds if `A` and `B` are open in `A ∪ B`, if they are closed in `A ∪
B` and `A ∩ B ⊆ A` is a `G`-cofibration, and for subcomplexes of a `G`-complex. Associativity uses the same
condition for three subsets, shown for open subsets and for subcomplexes.

**III(1.5), p. 178, the boundary operator (reading).** For `a ∈ Hᵖ_G(A)` and `b ∈ H^q_G(X, B)` compatibility
means that `δ a ⌣ b` is the boundary of the class in `Hⁿ_G(A ∪ B, B)` which corresponds by excision to `a ⌣
b|(A, A ∩ B)`. The version with the boundary in the second factor is stated for an absolute first factor, with
the sign `(-1)ᵖ`.

**III(1.7), p. 179 (encoding).** For the products of (1.5) the triad is assumed to be excisive for `G` and for
`K`.

**III(1.6), p. 179, `EG` as a model of `EK`, and III(1.9), p. 179 (restricted).** `G → G/K` is assumed to be a
numerable `K`-principal bundle, so that `EG` is a numerable `K`-space. For closed subgroups `K` of a compact
Lie group `G` this is proved. The homeomorphism `EG ×_K X ≅ EG ×_G (G ×_K X)`, the restriction and its
properties hold for all subgroups.

**III(1.10), p. 179 (encoding, more general).** `V` is a finite dimensional complex representation with an
invariant norm. The isomorphism is `a ↦ pr^*(a) ⌣ t` for a class `t ∈ H²ʳ_G(DV × X, SV × X; k)`, `r = dim_ℂ
V`, and coefficients in any `k`-module.

**III(1.11), p. 180 (encoding).** The isomorphism is stated for pairs `(X, A)`. That free actions of a compact
Lie group are numerable is proved for paracompact Hausdorff spaces.

**III §1, p. 180: the Künneth formula for trivial actions (restricted, more general).** The book states the
formula for a field without a finiteness hypothesis. The map `H*(BG) ⊗ H*(X) → H*(BG × X)` need not be
surjective if both factors are infinite dimensional in some degree, so a hypothesis is needed for singular
cohomology: `H*(X, A; k)` is free and finitely generated in every degree (then `k` is any commutative ring),
or `k` is a field and every `H_p(BG; k)` is finite dimensional (then `X` is arbitrary). The isomorphism of
algebras is stated under the first hypothesis for `A = ∅`; under the second hypothesis the statement is
bijectivity in each degree.

**III(1.12)–(1.15), pp. 180–181 (encoding, more general).** A cohomology extension of the fibre is a family of
`k`-linear maps, one in each degree. In (1.14) every `H^q(X, A; k)` is free and finitely generated, without a
condition on the sum over all `q`. In (1.15) projective modules suffice, and the converse is included.

**III (2.7), Exercises 1 and 2, p. 189 (encoding).** `ℤ/m` is the group of `m`-th roots of unity in `S¹`, and the spheres are
indexed as `S(ℂⁿ⁺¹)`. The cohomology groups are given up to isomorphism.

**III (2.7), Exercise 2, p. 189 (encoding).** `H⁰(S(ℂⁿ⁺¹)/G; M) ≅ M` is stated as an isomorphism of abelian groups.

**III (2.7), Exercise 2, p. 189 (reading).** The surjection in cohomology is that of `S(ℂⁿ)/G → EG/G`.

**III (2.7), Exercise 3, p. 189 (more general).** The statement holds for every Euler class of the bundle
`ES³ ×_{S³} ℍ → BS³`, oriented by its complex structure.

**III (2.7), Exercise 4, p. 189 (encoding).** `Bℤ/p` is Milnor's classifying space; the generators `s` and `t` are arbitrary
nonzero classes of the degrees one and two.

**III (2.7), Exercise 5, p. 189 (encoding).** The group `ℤ/m`, `m ≥ 1`, is the group of `m`-th roots of unity, acting on `S^∞`.
The cellular chain complex is isomorphic to the periodic complex by isomorphisms `ℤG ≅ Cₙ` that carry `1` to the basis
vector of a cell up to sign. The characteristic maps are part of a chosen presentation, so the signs are not computed.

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
`H*(BG) → H*_G(G/H)` with discrete orbits. The numerable version uses a partition of unity of
bounded order on the orbit space and finitely many target orbits. Open sets in the same
disjoint family with a common target admit a single equivariant map to that orbit. This gives a
finite invariant open cover and a single denominator that kills every cohomology class. For
finite groups on paracompact Hausdorff spaces the two cover conditions are proved to be
equivalent. This version is confirmed by the maintainer.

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

**III(3.7)–(3.8) and Exercises 1–2 of (3.15), pp. 192–197.** Excision is an isomorphism
before localization. Localization is proved for bounded-dimensional relative complexes of
discrete groups with finitely many isotropy labels. Neither the number of cells nor the
size of the base is bounded. For finite groups finitistic paracompact Hausdorff spaces
with taut closed subspaces are also covered. The orbit-cover argument is applied on closed
subsets away from each neighbourhood of the subspace. Finitisticity of the complement is
unnecessary. In `exercise_III_3_15_1` a finitistic orbit space with all isotropy groups in
`𝔉(S)` gives finite `S`-type; the statements printed in Exercise 1 are in
`Section3Exercises.lean`.

**III (3.15), Exercise 1, p. 196 (reading, more general).** For compact `X` the group is arbitrary. In (ii) `X` is
paracompact Hausdorff.

**III (3.15), Exercise 2, p. 197 (encoding).** In `exercise_III_3_15_2` and `exercise_III_3_15_2_finitistic`
`G` is a finite group; `exercise_III_3_15_2_lie` is for compact Lie groups.

**III (3.15), Exercise 3, p. 197 (more general, encoding).** `G` is a compact Hausdorff topological group (in (iv) any compact
topological group), and `X` lies in the same universe. `H*_G(X; M) = H̄*((EG × X)/G; M)` with Milnor's join `EG` and
Alexander–Spanier cohomology `H̄*`, defined by functions modulo functions that vanish near the diagonal. In (iv) there is no
condition on `X`. Both `colim_V H*_G(V) ≅ H*_G(A)` and the relative form of Definition (3.5) are stated.

**III (3.15), Exercise 4, p. 197 (restricted, encoding).** Discrete `G` and singular Borel cohomology; `h*_G(BH)` is read as
`h*_G(G/H) = H*(BH; M)`. The equality of the families is stated for modules `M` whose trace ideal is the ground ring, in
particular for `M` with the ground ring as a direct summand and for nonzero free modules, and for nonzero `M` over a field; the
inclusion of the family `𝔉(S)` in the family defined by annihilation holds for every `M`. This convention is confirmed by the maintainer for the modules with
the ground ring as a direct summand and for vector spaces. For topological groups see
`Section3Lie.lean`.

**III (3.15), Exercise 4, p. 197 (encoding, more general).** Discrete `G` and singular Borel cohomology. The
family consists of the subgroups `H` for which some `s ∈ S` annihilates `H*_G(G/H; M)`. With this family (3.6)
and (3.8) hold for every commutative ring `k` and every `k`-module `M`. The family can be larger than the
family `𝔉(S)` of (3.2): for `k = ℤ`, `M = ℤ/2` and `S = {2ⁿ}` it consists of all subgroups, and `𝔉(S)` is
empty. For modules over `k/I` whose trace ideal is `k/I` the condition is that of (3.2) with coefficients
`k/I`. For topological groups see `Section3Lie.lean`.

**III (3.15), Exercise 5, p. 197 (more general).** The condition on the inverse limit over the neighbourhoods of `X^𝔉` is not used.
`G` is any topological group, and `𝔉_∞` may be replaced by any set of subgroups (`exercise_III_3_15_5_pair`).

**III §3, pp. 193–195 (encoding).** The statements without the suffix `_lie` are for finite groups, those with
this suffix (`Section3Lie.lean`, `Section3ProductsLie.lean`) for compact Lie groups.

**III §3, p. 194 (encoding).** A class of representations which contains `0` and is closed under
direct sums is a submonoid `S` of the monoid `ComplexRepClass G` of isomorphism classes. It is
closed under isomorphisms by construction.

**III §3, p. 194 (encoding).** `S⁻¹h^*(X)` is the localization of the module `⨁ h^a(X)` over the
monoid ring of `ComplexRepClass G`, on which the class of `V` acts by `e(V)`. The fraction
`x / e(V)` has degree `|x| - V` in cohomology and `|x| + V` in homology.

**III §3, p. 194 (restricted).** The theories are defined on a full subcategory `C` of the pointed
`G`-spaces which is closed under `X ↦ S^V ∧ X` (`IsSuspensionStable`). For (3.10) it also
contains the one-point spaces (`ContainsPoints`). All pointed `G`-spaces form such a category.

**III (3.9), p. 194 (restricted).** `X` is a pointed `G`-complex of finite dimension, and `X` and
`X^S` belong to `C`.

**III (3.9), p. 194 (reading).** For a pointed space `X` the subspace is `X^S` together with the
base point. This is `X^S` itself unless `V ∖ {0}` has a fixed point for some `V` of the class;
in that case `X^S` is empty.

**III (3.9), p. 194 (more general).** `display_III_3_9_relative` holds for each relative
`G`-complex `(X, B)` of finite dimension with `X^S ⊆ B`.

**III §3, p. 195 (reading).** `h_a((DV, SV) × X)` is `h_a(S^V ∧ X)`, since `S^V` is the quotient of
`DV` by `SV`.

**III §3, p. 195 (reading).** The first system is read as `h_{a-V_i}(X) → h_{a-V_{i+1}}(X)`, in
agreement with `V_i ⊕ W_i ≅ V_{i+1}`; the display has the index `i-1` at the second group.

**III §3, p. 195 (reading).** In a cofinal sequence (`CofinalSequence`) each representation of the
class is isomorphic to a direct summand of some `V_i`; the book says subrepresentation. The
sequence is part of the data of the theorems. `cofinal_III_3_11_exists` and `cofinal_III_3_11_directSummand` show that such a
sequence exists and that the two forms agree.

**III (3.12), p. 195 (encoding).** The triangle of (3.12) is stated for homology and for cohomology.

**III §3, p. 194, the graded ring (reading, encoding).** The module structure over the stable cohomotopy of a
point is stated over `TopComb.CohomotopyRing G`: the sum over the classes `a ∈ R(G) × ℤ` of the groups of
stable maps `S^U → S^V`, where `(U, V)` is a chosen pair with `U - V = a`; for every other pair of this class
there is a canonical isomorphism. The product is the composition. An element of the group of `(U, V)` has the
cohomological degree `V - U`.

**III §3, p. 194, module structure (more general, encoding).** `h` is any stable (co)homology theory graded by
an abelian group, on a class of pointed `G`-spaces as in `display_III_3_cohomotopy_action`. `h^*(X)` is the
direct sum of the groups `h^a(X)`. The product `x · z` on cohomology is a right module structure, stated as a
module over the opposite ring; homology is a left module.

**III §3, pp. 193–194, the suspension isomorphism of the line (reading).** For an element `r` of degree `(b,
n)` the isomorphism `σ : h^a(X) ≅ h^{a+1}(S¹ ∧ X)` satisfies `σ(x · r) = (-1)ⁿ σ(x) · r`. The suspension
isomorphisms of the complex representations are linear without a sign.

**III §3, p. 193, module theories (restricted).** The book considers a theory `h*_G` which is a module over a
multiplicative theory `k*_G`. The pairings are constructed and their properties proved for `k*_G` the stable
equivariant cohomotopy, which acts on every stable theory. The general notion of a module over an arbitrary
multiplicative theory is not defined.

**III §3, p. 193, the ring of a space (encoding).** `TopComb.SpaceCohomotopy G X` is the direct sum over `R(G)
× ℤ` of the groups of stable maps `S^U ∧ X⁺ → S^V`; for each class one pair `(U, V)` is chosen, and the group
for each other pair of the class is canonically isomorphic. An element of the group of `(U, V)` has the
cohomological degree `V - U`.

**III §3, p. 193, sides (encoding).** On cohomology the ring acts from the right, stated as a module over the
opposite ring; on homology it acts from the left by cap products. The book writes `k ⊗ h → h`. For the ring of
a point the two sides differ by the sign `(-1)^{mn}` (`display_II_6_cohomotopy_graded_commutative`); for the
ring of a space the graded commutativity is not stated.

**III §3, p. 193, pairs (encoding, more general).** `h(X, A)` is the group of the mapping cone of `A⁺ → X⁺`,
for arbitrary `G`-subspaces. In the relative products the pairs are represented by the quotients `X/A`, `X/B`
and `X/E` for each `E ⊆ A ∪ B`; for closed `G`-cofibrations the quotients agree with the mapping cones up to
homotopy equivalence.

**III §3, p. 193, "compatible with exact sequences" (reading).** The maps `h(X, A) → h(X)` and `h(X) → h(A)`
are linear, and `δ(m · x|A) = (-1)ⁿ δ(m) · x` for `x` of degree `(b, n) ∈ R(G) × ℤ`. The sign comes from the
convention that `δ` uses the suspension coordinate on the left and scalars stand on the right. For homology
theories `∂(x · m) = (-1)ⁿ x|A · ∂(m)` (`display_III_3_space_cohomotopy_module_homology_pair_lie`).

**III §3, pp. 193–194, the rings for compact Lie groups (encoding).** `TopComb.CohomotopyRingOver (continuous
G)` and `TopComb.SpaceCohomotopyOver (continuous G) X` are the direct sums over `R(G) × ℤ` of the groups of
the stable maps `S^U → S^V` and `S^U ∧ X⁺ → S^V`, as for finite groups. The stable maps are formed with the
continuous complex representations of `G`, and `R(G)` is the Grothendieck group of these representations. For
a finite group with the discrete topology the rings are isomorphic to those of `Section3Modules.lean` and
`Section3Products.lean` (`display_III_3_cohomotopy_ring_finite_lie`).

**III §3, pp. 193–194, the theories for compact Lie groups (encoding).** `h` is a stable homology or
cohomology theory of (6.8) over the continuous complex representations, graded by any abelian group, on a full
subcategory `C` of the pointed `G`-spaces. `C` contains the one-point spaces and is closed under
homeomorphisms, mapping cones, the wedge `X ∨ X`, and suspensions with `S¹` and with the continuous
representations (`IsGradedActionStable`). All pointed `G`-spaces form such a category. For the comparison with
the Euler classes and with the operators of `display_III_3_cohomotopy_action_lie` the category `C` is closed
under the suspensions with all complex representations.

**III §3, pp. 193–194, the group (more general).** The statements of `Section3ProductsLie.lean` hold for every
topological group `G`; compactness and the structure of a Lie group are not used.

**III §3, p. 193, the exact sequence of a pair (addition).** `display_III_3_space_cohomotopy_exact_lie` states
that the direct sums of the groups form an exact sequence `h^*(X, A) → h^*(X) → h^*(A) → h^*(X, A)`, and that
`δ` is natural and raises the degree by `1`. The homology theories have the corresponding statement in
`display_III_3_space_cohomotopy_module_homology_pair_lie`.

**III(3.12), p. 195, cohomology (reading, encoding).** The third term of the triangle is the direct limit of
the groups `h^*(S(V_i)⁺ ∧ X)` over Gysin homomorphisms, for a cofinal sequence of representations as in
(3.11); `h^*(S(V) × X)` of the book is `h^*(S(V)⁺ ∧ X)` for a pointed space `X`.

**III (3.11), p. 194 (encoding).** The theories are stable homology theories on a full subcategory `C` of the pointed `G`-spaces.
Additivity is the wedge axiom (`IsAdditive`). `C` is closed under suspensions, mapping cones, wedges and the formation of `E ∧ X`,
and contains the one-point spaces (`IsFamilyStable`). All pointed `G`-spaces form such a category.

**III (3.11), p. 194 (encoding).** `h_a𝔉_∞, 𝔉_S` is the group `h_a(E ∧ X)` of the quotient `E ∧ X` of `E₁ × X` by
`E₂ × X ∪ E₁ × {x₀}`, for any pair `(E₁, E₂)` of classifying spaces with a closed `G`-cofibration `E₂ ⊂ E₁`. `𝔉_∞` is the set of all
subgroups.

**III (3.11), p. 194 (encoding).** A pair `(X, A)` is represented by the mapping cone of `A⁺ → X⁺`; the statements hold for each
pointed `G`-map `A → X`. An isomorphism of homology theories is a family of isomorphisms which commute with the induced maps,
the suspension isomorphisms and the boundary maps. The suspension isomorphisms of `h_*[𝔉_∞, 𝔉_S]` contain the exchange
`S^W ∧ E ∧ X → E ∧ S^W ∧ X`.

**III (3.11), p. 194 (reading).** `𝔉_S` consists of the isotropy groups of the vectors `v ≠ 0` of the representations; each of them
is the isotropy group of a unit vector.

**III (3.11), p. 195 (encoding).** `V_∞` is the direct sum `V_0 ⊕ W_0 ⊕ W_1 ⊕ …` with the topology coinduced by the maps
`V_i → V_∞`, and the spheres are taken for an invariant norm. The map from `h_a(S^{V_i} ∧ X)` to `h_a(E ∧ X)` collapses the vectors
of norm at least 1. The inclusion `(DV_i, SV_i) → (DV_∞, SV_∞)` maps `v` to a positive multiple of `v`.

**III (3.11), p. 195 (other proof).** The Euler classes act by isomorphisms on `h_*𝔉_∞, 𝔉_S`, and each element of
`h_*𝔉_S` is annihilated by one of them. Exactness of the localization then gives the isomorphism. The descriptions by the
direct limit and by `(DV_∞, SV_∞)` are derived afterwards.

**III (3.12), p. 195 (more general).** The excision isomorphism, and with it (3.9) for additive homology theories, holds for
pointed `G`-complexes of arbitrary dimension. The subspace is `X^S` with the base point added.

**III §3, pp. 193–195, for compact Lie groups (encoding).** The theories are those of (6.8) over the
continuous complex representations (`StableHomologyTheoryOver`, `StableCohomologyTheoryOver`), on a class `C`
of pointed `G`-spaces as for finite groups. A class of representations is a submonoid `S` of `ComplexRepClass
G` whose members are continuous. A finite group with the discrete topology is a compact Lie group, each of its
representations is continuous, and each of its spaces has finite orbit type.

**III (3.9), p. 194, for compact Lie groups (reading, more general).** `X` is a pointed `G`-complex of finite
dimension and finite orbit type. `display_III_3_9_relative_lie` is for relative `G`-complexes `(X, B)` with
`X^S ⊆ B` and finitely many orbit types in `X ∖ B`. These statements hold for each topological group if `X^S`
is defined by the isotropy groups: a point `x` lies in the complement if `G_x` fixes a vector `v ≠ 0` of a
representation of the class. For compact groups and Hausdorff spaces this is the definition of the book by
`G`-maps (`definition_III_3_9_localizedSet_lie`). Additive homology theories of compact Lie groups need no
condition on the dimension or the orbit types (`display_III_3_9_additive_lie`).

**III §3, p. 194, stable cohomotopy for compact Lie groups (encoding).** `display_III_3_cohomotopy_action_lie`
states the action of single `G`-maps `S^V → S^W`, and `display_III_3_localized_module_lie` the module
structure over the ring `ω₀ᴳ`.

**III (3.11), p. 194, for compact Lie groups (encoding).** `𝔉_∞` is the set of all subgroups. A pair of
classifying spaces for this set is the same as a pair for the set of the closed subgroups
(`definition_III_3_11_allSubgroups_lie`). `proposition_III_3_11_exists_lie` shows that for each class `S` of
continuous representations a pair as in the proposition exists.

**III (3.11), p. 195, for compact Lie groups (encoding).** The discs and spheres are taken for the invariant
norm `orbitGauge`, the supremum of a norm over the orbit of a vector. In a cofinal sequence each
representation of the class is isomorphic to a direct summand of some `V_i`; `cofinal_III_3_11_inclusions_lie`
starts from inclusions `V_i ⊂ V_{i+1}` and subrepresentations as in the book. Cofinal sequences exist because
a compact Lie group has only countably many isomorphism classes of continuous representations.

**III (3.12), p. 195, cohomology, for compact Lie groups (reading, encoding).** As for finite groups. The
Gysin sequence (`display_III_3_gysin_lie`) holds for each compact group, and the triangle
(`remark_III_3_12_cohomology_lie`) for each compact group and each cofinal sequence of continuous
representations. No additivity is used.

**III (3.15), Exercise 2, p. 197, for compact Lie groups (reading).** `X` is a paracompact Hausdorff space
which is finitistic with respect to coverings by `G`-sets, `A` is closed and taut in `X`, and `X ∖ A` has
finite orbit type with isotropy groups in `𝔉(S)`. For finite groups the orbit type is automatically finite.

**III (3.15), Exercise 4, p. 197, for topological groups (encoding, more general).** Borel cohomology is the
singular cohomology of the Borel construction with Milnor's space `EG`, and `h*_G(BH)` is read as `h*_G(G/H)`.
The family consists of the subgroups `H` for which some `s ∈ S` annihilates `h*_G(G/H)`. With this family
(3.6) and (3.8) hold for each topological group `G`, each commutative ring `k` and each `k`-module `M`. For
discrete groups the statements agree with those of `Section3Exercises` (`exercise_III_3_15_4_discrete_lie`).
`S` is a set of homogeneous classes which contains `1` and is closed under products; `S⁻¹h*_G(X) ≅ S⁻¹h*_G(A)`
is stated elementwise (`JoinBorel.IsLocalIso`) as in (3.6).

**III.(3.9), p. 194, for `K_G` (restricted).** `X` is a pointed compact `G`-complex. The statement
`display_III_3_9_equivariantK_elements` is more precise: one Euler class `λ₋₁(V)`, `V ∈ S`, annihilates the
kernel and the cokernel of the restriction to `X^S` in all degrees `-n`, `n ≥ 0`.

**III.(3.12), p. 195, for `K_G` (addition).** The exact sequence of the pair of the disc and the sphere of `V`
is stated for `K_G` in the degrees `-n`, `n ≥ 0`, with the multiplication by `λ₋₁(V)` in place of the Euler
class of the theory. In the degree `0` it gives that the kernel of `R(G) → K_G(S(V))` is the ideal generated
by `λ₋₁(V)`. The general statement for stable theories (`display_III_3_gysin`) assumes a class of spaces which
contains infinite wedges, so it does not apply to classes of compact spaces, and the sequence is proved
directly.

**III(3.10), p. 194.** The statement uses singular Borel cohomology over a field and
finite-dimensional complex representations of discrete groups. The graph of a nowhere-zero
equivariant map splits the projection from the punctured representation times the space.
This makes the Euler class vanish for every relative input class, in particular a Thom
class. This version is confirmed by the maintainer.

**III(3.13)–(3.14), p. 196.** Products of character classes are inverted for finite
elementary abelian groups, on finitistic paracompact Hausdorff spaces. The localization
theorem (3.13) assumes that the fixed set `X^G` is Borel taut. The fixed-point, section
and injectivity criteria of (3.14) need no tautness assumption. This convention is
confirmed by the maintainer.

**(3.13), (3.14) for a torus (reading).** The torus is `(S¹)ᵏ` and `S` consists of the products of the
classes `c(χ) ∈ H²(BT; K)` of nontrivial characters `χ`, the Euler classes of the complex representations
without trivial summand (pp. 195–196). Finite orbit type means that finitely many subgroups occur as
isotropy groups, and finite-dimensional means that some skeleton is all of `X`.

**(3.13) for a torus (more general).** The statements hold for every field `K`; in characteristic zero the
elements of `S` are not zero. The factor `H*(BT)` stands on the left of the tensor product, and the
isomorphism is one of modules over `S⁻¹H*(BT)`. The space `X^T` is arbitrary.

**(3.14) for a torus (more general).** `K` is any field of characteristic zero; the book uses `ℚ`.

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

**III(4.5), p. 198, for `G = ℤ/m` (more general, encoding).** `display_III_4_5_finite_pair` holds for each
finite group `G`, each pair `(X, A)` of `G`-spaces, each free Hausdorff `G`-space `W` in the place of `SV`,
and coefficients in any module over a commutative ring. There is no condition on the topology of `X` or on `A
⊆ X`. The cohomology is singular cohomology. `display_III_4_5_cyclic_pair` and `display_III_4_5_cyclic` are
the cases of `ℤ/m` acting on the unit circle of `V = ℂ` by the `m`-th roots of unity. `display_III_4_5` is the
version for locally compact Hausdorff `X` and coefficients in a field.

**III(4.5), p. 198, for `G = S¹` (more general, encoding).** The isomorphism is stated for pairs `(X, A)` with
an arbitrary invariant subset `A`, for all coefficient modules, for the unit sphere of any finite dimensional
complex vector space `V` with the action by scalars, and without local compactness of `X`. The cohomology is
singular cohomology. For `V = ℂ` the orbit space of `X × SV` is identified with `X`.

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
Versions for pairs, all coefficients and `G = ℤ/m` are in `Section4PeriodicityPairs`; see below.

**(4.10)–(4.17), (4.20), cyclic Borel cohomology.** These versions concern single spaces with `G = ℤ/p` and `K
= 𝔽_p`. Restriction to fixed points uses the tautness and finite-type hypotheses of (4.9). The evaluation `η`
sends the degree-two generator to one. It sends the degree-one generator to zero for odd primes and to one at
two. Total cohomology is the direct sum over the degrees. The quotient by the balancing relations gives the
specialization in (4.15). On a homogeneous class the map restricts to the fixed points and evaluates the `BG`
factor. It is natural and linear, graded by parity at odd primes and trivially graded at two. The
multiplicative structure is treated in the paragraphs on (4.15) as algebras below. This convention is
confirmed by the maintainer.

**(4.16), equality criteria.** Under bounded, degreewise finite-dimensional cohomology, equality in (4.16)(i)
is equivalent to maximal dimension in all degrees above the bound, to surjectivity onto the fibre, and to
trivial action on cohomology together with degeneration at the second page. For the last criterion the pages
and differentials are constructed with the periodic cyclic resolution on cochains of `EG × X`. The initial
edge is the invariant subspace and the limiting edge is the image of pullback along the covering. The
comparison with the Leray–Serre spectral sequence is in the next paragraph. In (4.17) each Borel Betti number
is bounded by the sum of the invariant dimensions, in turn bounded by the ordinary Betti sum. In (4.20) the
degreewise Leray–Hirsch maps give a graded linear comparison of total ordinary cohomology, natural for
equivariant maps preserving the chosen lifts. This convention is confirmed by the maintainer.

**III(4.16), pp. 199–200, for pairs (encoding).** `G = ℤ/p`, singular cohomology, coefficients in `𝔽_p`. The
book has "`⊕ Hᵏ(X, A)` finite dimensional"; this is the hypothesis here. The localization theorem is assumed
for `X` and for `A`; it holds for Hausdorff spaces with taut fixed point sets and `X ∖ X^G` of finite type,
and for finite dimensional `G`-complexes and subcomplexes with any number of cells. Part (v) is stated with
the spectral sequence of the paragraph above. For `p = 0` (`G = S¹`) see the next
paragraphs.

**III(4.16), pp. 200–202, for `p = 0` (reading).** In (iv) the dimension of `H*(X, A)` is compared with the
sum of the dimensions of `Hʳ_G(X, A)` and `H^{r+1}_G(X, A)` for `r > n`, or, equivalently, with the parts of
`H*(X, A)` in the degrees of the parity of `r`, since `H*(BS¹)` is zero in odd degrees. The condition for the
single groups `Hʳ_G(X, A)` holds only if `H*(X, A) = 0` (`proposition_III_4_16_circle_pair_iv`).

**III(4.16), pp. 200–202, for `p = 0` (more general, encoding).** The equivalences are stated over any field
for which the localization theorem holds for `X` and for `A`. This is proved in characteristic zero for
Hausdorff spaces with taut fixed point sets and `X ∖ X^G` of finite type, and for `S¹`-complexes `X`, `A` of
finite dimension where `X` has finitely many isotropy groups. The Leray–Serre spectral sequence is the
spectral sequence `TopComb.circleTower A K` of the filtration by the preimages of the subspaces `P(ℂᵈ)` of
`BS¹`, in singular cohomology. The identification of its `E₂`-page with `H*(BG; H*(X, A))` is not stated.

**III(4.15) as algebras, `p ≠ 0`, p. 200 (encoding).** The algebra `H_G^(*)(X) ⊗ K_η` over `H^(*)(BG)` is
given as the quotient of `H_G^*(X)` by the two-sided ideal generated by the classes `u - η(u)`,
`u ∈ H^*(BG)`. The localized terms in the middle of the chain (4.15) are not stated as algebras.

**III(4.15) as algebras, `p ≠ 0`, p. 200 (reading).** For odd `p` the grading modulo two is stated for the
homomorphism `H_G^*(X) → H^*(X^G)`: a class of degree `n` is mapped to a sum of classes of degrees
congruent to `n` modulo two. The quotient algebra is not given a grading of its own.

**III(4.15) as algebras, `p ≠ 0`, p. 200 (restricted).** `G = ℤ/p`, `K = 𝔽_p`, `X` is Hausdorff, `A = ∅`,
and singular cohomology is used. The fixed point set is taut in the Borel construction, and its
complement satisfies the finiteness condition of the localization theorem, as in `display_III_4_15`.

**III(4.11)–(4.15) for the circle (restricted).** `K` is a field of characteristic zero ((4.12)–(4.14):
every commutative ring), `X` is a Hausdorff `S¹`-space, the fixed point set is taut for Borel
cohomology (`IsCircleTaut`), and its complement has a finite open invariant cover by sets with
equivariant maps to orbits `S¹/H`, `H` finite (`IsFiniteSubgroupType`). These statements are for
single spaces; for pairs see below. The localized terms in the chain (4.15) are expressed by elements: a
power of `t` annihilates kernel and cokernel of the restriction. The isomorphism is one of
`K`-algebras, and the `ℤ/2`-grading is expressed by the parity of degrees.

**(4.15) for `S¹`-complexes (restricted).** `X` is an `S¹`-complex of bounded dimension with finitely many
isotropy groups. These statements are for single spaces; pairs `(X, A)` are treated in
`Section4CirclePairs.lean`.

**(4.15) for pairs of circle spaces, p. 200 (restricted).** The hypothesis is that the localization
theorem holds for `X^G ⊆ X` and for `A^G ⊆ A`. It is proved, for coefficients in a field of characteristic
zero, if both fixed point sets are taut and `X ∖ X^G` has finite subgroup type, in particular if `X` and
`A` are `S¹`-complexes of bounded dimension and `X` has finitely many isotropy groups. The structures on
`X` and on `A` are independent: `A` is not required to be a subcomplex.

**(4.15) for pairs of circle spaces (encoding).** The composite isomorphism `H*_G(X, A) ⊗ K_η ≅ H*(X^G,
A^G)` is given, not the intermediate terms of the chain. It is an isomorphism of modules over `K`. The
products are separate statements about the map `Θ(x) = e(x ⊗ 1)`: it is compatible with the action of
`H*_G(X)` and with the relative cup product. The `ℤ/2`-grading is recorded by the parity of the degrees.
`A^G` is the subspace `X^G ∩ A` of `X^G`.

**(4.15) for pairs of circle spaces (more general).** Under the hypothesis on localization `K` is any
commutative ring; the book uses `ℚ`.

**(4.6) for pairs, p. 198 (more general).** The lemma is formulated for a space `X`. Here it is stated
for `(X, A)` with an arbitrary invariant subset `A`, over any commutative ring and module of
coefficients; `A = ∅` gives the case of a space.

**(4.6) for pairs, p. 198 (restricted).** `SV` is the unit circle on which a generator of `ℤ/m` acts by
the standard rotation, or on which `S¹` acts by translation. Singular cohomology is used.

**(4.15) for pairs, `p ≠ 0`, p. 200 (restricted).** `G = ℤ/p`, `K = 𝔽_p`, singular cohomology. The
isomorphism is proved from the localization theorem for `X` and for `A`. Sufficient conditions, in
`display_III_4_15_cyclic_pair_hypotheses`: `X` is Hausdorff, `X^G` and `A^G` are taut in `X` and `A`,
and the complement of `X^G` is of finite type. The products, the grading, naturality and the exact
sequences need none of these conditions.

**(4.15) for pairs, `p ≠ 0`, p. 200 (encoding).** The tensor product `H_G^*(X, A) ⊗ K_η` over
`H^*(BG)` is the quotient of `H_G^*(X, A)` by the span of the elements `u x - η(u) x`, `u ∈ H^*(BG)`.
The localized terms in the middle of the chain (4.15) are stated through the restriction map: each
element of its kernel is annihilated by a power of `t`, and each element of the target is carried into
its image by a power of `t`.

**(4.15) for pairs, `p ≠ 0`, p. 200 (reading).** The isomorphism is one of `K`-vector spaces; its
compatibility with products, with classes of `X` and of `(X, A)`, is stated for the homomorphism
`Θ : H_G^*(X, A) → H^*(X^G, A^G)`. For odd `p` the grading modulo two is stated for `Θ`; the quotient
is not given a grading of its own.

**(4.3), (4.4), (4.7), (4.8) for pairs of circle spaces, pp. 198–199 (more general).** `G = S¹`, singular cohomology,
any commutative ring `K` and any `K`-module `M` of coefficients, and any invariant subset `A` of `X`. The book states the
results for a space and remarks on p. 199 that they hold for pairs. In (4.4) the group `Hⁱ_G((X, A) × SV)` is replaced by
`Hⁱ(X, A)`.

**III(4.3), (4.7)–(4.9), pp. 198–199, pairs and `G = ℤ/m` (encoding).** Singular cohomology with coefficients in a
module `M` over a commutative ring `K`; for `K = ℤ` these are all abelian groups. `EG` is Milnor's countable join. The
class `t ∈ H²(BG; K)` is the pullback of the generator of `H²(BS¹; K)` along `ℤ/m ⊆ S¹`, `m ≥ 1`. (4.8) uses the colimit
of the multiplications by `t` from degree `r` on.

**III(4.7), (4.8), pp. 198–199, pairs and `G = ℤ/m` (more general, different proof).** `X` is any space with an action
of `ℤ/m` by homeomorphisms and `A` any invariant subset. The proof passes to the circle space `(X × S¹)/G`.

**III(4.9), p. 199, pairs and `G = ℤ/m` (reading).** The family `𝔉` consists of the subgroups `H` whose order acts
bijectively on `M`; for cyclic groups this means `H̃*(BH; M) = 0`. The equivalence is
`display_III_4_1_family_cyclic`. `F` is the set of the points whose isotropy group is not in `𝔉`.

**III(4.9), p. 199, pairs and `G = ℤ/m` (restricted).** As in (4.2), `X` is a Hausdorff space, `F` is taut in `X` and `F
∩ A` in `A` (for the Borel constructions), and `X ∖ F` is covered by finitely many open invariant sets with maps to
orbits `G/H`, `H ∈ 𝔉`.

**III(4.9), p. 199, pairs and `G = ℤ/m`, coefficients (restricted).** For modules `M ≠ 0` over a ring with `p = 0`, `p`
prime, both assertions are proved. For general `M` the restriction is injective for `r > n`. The surjectivity is proved
if `t` acts injectively on `H^k_G(F, F ∩ A; M)` for `k ≥ r`, and for `r > n` also if `Hⁱ(F, F ∩ A; M) = 0` for `i > n`.
For `M = ℤ` the group `Hʳ_G(F)` can contain classes of `Hʳ(F; ℤ)` of finite order prime to `|G|`; these are annihilated
by `t`, and the hypothesis on `X` does not exclude them. See also the paragraph on
general coefficients below.

**III(4.1), p. 197, the family `𝔉` (encoding).** For `H = S¹` the order is `Nat.card S¹ = 0`, so "the order of
`H` acts bijectively on `M`" means `M = 0`, which is the condition `H̃*(BS¹; M) = 0`. For finite `H` the space
`BH` is the quotient of the infinite simplicial join of copies of `H`; for `S¹` it is Milnor's countable join.

**III(4.9), p. 199, pairs and `G = S¹` (restricted).** As in (4.2), `X` is a Hausdorff space, `F` is taut in
`X` and `F ∩ A` in `A` (for the Borel constructions), and `X ∖ F` is covered by finitely many open invariant
sets with maps to orbits `G/H`, `H ∈ 𝔉`. In the statements for general `M` the orders of the groups in `𝔉` are
units of `K`; this is no restriction for an abelian group `M` (`display_III_4_9_ring`).

**III(4.9), p. 199, pairs and `G = S¹`, coefficients (restricted).** For modules `M ≠ 0` over a ring in which
a prime `p` is zero, or in which the integers `k ≠ 0` are invertible, both assertions are proved, with the
bounds `r > n - 1` and `r > n - 2`. For general `M` the restriction is injective for `r > n - 1`. The
surjectivity is proved if `t` acts injectively on `H^k_G(F, F ∩ A; M)` for `k ≥ r`, and for `r > n - 1` also
if `Hⁱ(F, F ∩ A; M) = 0` for `i > n`. See also the paragraph on
general coefficients below.

**III(4.18)–(4.19), p. 201, circle case.** The cohomology is singular cohomology over any
field, and both Borel spaces are formed with Milnor’s countable join. (4.18) assumes
degreewise finite-dimensional ordinary relative cohomology of `(X,A)`. Neither absolute
cohomology group needs to be finite dimensional, and `A` can be any invariant subspace.
The proof compares the Thom sequences of the associated complex line over the two Borel
spaces. The kernel of restriction in degree `n` and the cokernel in degree `n − 1`
together account for the relative group in degree `n`. A path in the circle gives a
homotopy of pairs, so the invariant and ordinary upper bounds agree. For (4.19) the
projection to the fixed pair splits the two Thom sequences compatibly, giving equality
under the same finiteness assumption on the fixed pair. This convention is confirmed by
the maintainer.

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

**III(4.23)–(4.29), pp. 202–204, for finite dimensional complexes (more general, encoding).** Singular
cohomology with coefficients in `𝔽_p`, any number of cells. Only `X` and `Y` are assumed to be cohomology
spheres. That `X^G` is empty or a cohomology sphere of a dimension `r ≤ n`, with `n - r` even for `p ≠ 2` (`r
= -1` for the empty set), is `theorem_III_4_23_complex`. In the displays the number `r` enters through a
nonzero class of `H̃ʳ(X^G)`, the orientation of the fixed sphere. For the circle see the next paragraph.

**III(4.23)–(4.29), pp. 202–204, for the circle and finite dimensional complexes (more general, encoding).**
Singular cohomology with coefficients in any field of characteristic zero, any number of cells, finitely many
isotropy groups. Only `X` and `Y` are assumed to be cohomology spheres; that `X^G` is empty or a cohomology
sphere of a dimension `r ≤ n` with `n - r` even (`r = -1` for the empty set) is
`theorem_III_4_23_circle_complex`. In the displays the number `r` enters through a nonzero class of
`H̃ʳ(X^G)`. The Thom class is a class of degree `n` in `H*_G(X)/H*(BG)`, as in the statements under hypotheses
on `X^G`. The case `r = -1` is stated separately.

**III(4.24)–(4.29), pp. 203–204, reduced cohomology.** Reduced ordinary cohomology quotients out constants in
degree zero. Reduced Borel cohomology quotients out the image of `H*(BG)`. This includes a fixed zero-sphere.
For the relative Thom classes in degrees `n + 1` and `r + 1` the fibrewise cone is modelled by the mapping
cylinder of `X_G → BG` relative to `X_G`. With chosen orientations and matching dimensions for source and
target, (4.28) gives `d(f^G) e(Y) = d(f) e(X)` in `Hⁿ⁻ʳ(BG)`. Nonvanishing of the Euler classes gives the
equivalence of nonzero degrees, and equal oriented Euler classes give equal degrees. This convention is
confirmed by the maintainer.

**Thom classes for the circle, p. 203 (encoding).** The class `t(X) ∈ H^{n+1}_G(CX, X)` is given as a
class of degree `n` in `H*_G(X)/H*(BG)`, as in the statements for `ℤ/p`. Reduced groups in degree zero are
taken modulo the constant classes. The coefficients are a field, and `X` has a fixed point.

**(4.27), p. 203 (reading).** The second formula is printed with `t(Y)` on the right; it is read as `f^*
t(Y^G) = d(f^G) t(X^G)`, since `f^G` is a map `X^G → Y^G`.

**(4.24)–(4.29) for the circle, p. 203 (encoding).** The Thom class `t(X) ∈ H^{n+1}_G(CX, X)` is given as
a class of degree `n` in `H*_G(X)/H*(BG)`, as in the statements for `ℤ/p`. Reduced groups in degree zero
are taken modulo the constant classes. The Euler class depends on nonzero reduced classes of `X` and of
`X^G`, which take the place of the orientations.

**(4.24)–(4.29) for the circle (reading).** The hypotheses are: `X` and `X^G` have the cohomology of `Sⁿ`
and `Sʳ` with coefficients in the field `K`, and the localization theorem holds for `X^G ⊆ X`. The last
condition is proved for `S¹`-complexes of bounded dimension with finitely many isotropy groups if `K` has
characteristic zero.

**(4.25)–(4.29) for the circle without fixed points (reading).** For `r = -1` the Euler class lies in
`H^{n+1}(BG)`. It is `c · w`, where `w ∈ H^{n-1}(BG)` pulls back to the image of the class of `X` under
the connecting map of the Gysin sequence. The condition is that a power of `t ∈ H²_G(X)` is zero. It is
proved for `S¹`-complexes of bounded dimension with finitely many isotropy groups and no fixed points, in
characteristic zero. The degree `d(f^G)` is taken to be one.

**(4.29) for the circle without fixed points (more general).** The condition is needed only for the target
`Y`.

**III(4.28)–(4.29), p. 204, empty fixed set.** For `r = −1` the fixed degree is read as
one; this convention in (4.28)–(4.29) is confirmed by the maintainer. The transgression in
the periodic resolution gives the class in `Hⁿ⁺¹(BG)` and a relative lift exists on the
cone pair. Finite `S`-type of the target suffices for nonvanishing of the ordinary degree.
This holds in particular for a compact Hausdorff target with empty fixed set.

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

**III(4.32)–(4.34), pp. 204–205.** The cohomology is mod-two singular cohomology of
finitistic paracompact Hausdorff spaces. In (4.32) the fixed sphere is `X^C` for the
central subgroup of order two, which fixes the entire singular set. For a nonempty fixed
sphere Borel tautness is assumed for the action of `C`. The empty case gives `4 ∣ n + 1`.
The proof compares cochain operators for a quaternion subgroup of order eight with those
of its central involution, so it needs no quaternion cohomology ring calculation. The
localization in (4.33) is at powers of any degree-four class, including for closed
invariant pairs, assuming Borel tautness of the central fixed spaces for the full group.
In (4.34) the graded linear equivalence is proved for single spaces with degreewise
finite-dimensional cohomology of `X^C` and a cohomology extension of the fiber for its
residual action, in `Section4Quaternion.lean`; for pairs see
`Section4QuaternionPairs.lean`. A trivial residual action supplies this extension. The evaluation is
constructed from degree-zero rank one, four-periodicity and nilpotence off degrees
divisible by four. These ring properties are proved in `coefficients_III_4_34`. This
convention is confirmed by the maintainer.

**III (4.34), p. 205 (restricted).** The isomorphism `H*_G(X, A) ⊗_{H*(BG)} (𝔽₂)_η ≅ H*(X^C, A^C)` is proved
for groups `Hⁿ(X^C, A^C; 𝔽₂)` of finite dimension if `H*_G(X^C, A^C) → H*(X^C, A^C)` is surjective, in
particular if `G` acts trivially on `X^C`. `X` is a finitistic paracompact Hausdorff space, `A` is closed and
invariant, and `X^C` and `A^C` are taut in `X` and `A`, as in (4.33). A condition on the action is needed. The
natural homomorphism `Θ` from the left to the right side has values in the invariant classes of `G/C`, so that
it is surjective only if `G/C` acts trivially on `H*(X^C, A^C)` (`display_III_4_34_pair_invariants`). For `X =
G/C` the two sides are not isomorphic in the degrees `d ≠ 0` modulo four (`example_III_4_34`). A trivial
action on the cohomology is not sufficient: for an action on the torus `X = X^C = S¹ × S¹` by maps that induce
the identity in cohomology, the two sides are not isomorphic in degree three (`example_III_4_34_torus`).

**III (4.34), p. 205, nontrivial actions (more general).** Three results on the left side do not need the
lifting condition. The restriction to `(X^C, A^C)` is an isomorphism for every action. If each `Hⁿ(X^C, A^C;
𝔽₂)` is a projective module over `𝔽₂[G/C]`, `Θ` is an isomorphism of the part of degree `d` onto the space of
all invariant classes of `H*(X^C, A^C; 𝔽₂)`, for each `d ∈ ℤ/4`. If `Hⁱ(X^C, A^C; 𝔽₂) = 0` for `i > N`, the
product with the class `u ∈ H⁴(BG; 𝔽₂)` with `η(u) = 1` is bijective on `Hⁿ_G(X^C, A^C; 𝔽₂)` for `n > N`, and
for `m > N + 3` the part of degree `m` modulo four is the quotient of `Hᵐ_G(X^C, A^C; 𝔽₂)` by the span of the
products `b x`, where `b` is a class of `BG` of degree not divisible by four.

**III (4.34), p. 205 (encoding).** The tensor product `H*_G(X, A) ⊗_{H*(BG)} (𝔽₂)_η` is the quotient of
`H*_G(X, A)` by the span of the elements `b x - η(b) x`. Its part of degree `d ∈ ℤ/4` consists of the classes
of the elements with components in the degrees congruent to `d`. `η` is a homomorphism of algebras that has
the value one on some class of degree four and vanishes in the degrees not divisible by four.

**III (4.34), p. 205, the grading (reading).** For a trivial action of `G` on `X^C` the homomorphism `Θ`
respects the grading by `ℤ/4`. If the cohomology lifts for a nontrivial action on `X^C`, `Θ` is an
isomorphism, and the isomorphism of graded spaces is a second one, defined by a choice of lifts. `Θ` is
compatible with products, equivariant maps and connecting homomorphisms for every action.

**III (4.34), p. 205, high degrees (other proof).** The periodicity is proved along a chain of subgroups of
index two from `G` to `C`, with the exact transfer sequence of a double cover and the nilpotence of the
classes of degree one of `BG`.

**III(4.35)–(4.40), pp. 205–206.** For a finite elementary abelian group
the dimension function uses mod `p` Čech cohomology, with value `−1` on empty fixed sets. Character products in
singular cohomology and their polynomials give the same denominator tests.
(4.37)–(4.39) are proved in the polynomial and polynomial–exterior models.
For prime `p` see `theorem_III_4_40` and `theorem_III_4_40_finitistic`.
This version is confirmed by the maintainer.

**III(4.35) and (4.40), pp. 205–206.** For a torus acting on a compact Hausdorff rational Čech
sphere the number of isotropy groups is assumed to be finite. The stationary set may be empty, with
dimension `−1`. For a nonempty stationary sphere of dimension `r`, the orbit space of a suitable
circle relative to that sphere has rank one in degrees `r+1, r+3, …, n−1`. The fixed-set rank
theorem and relative Mayer–Vietoris give the dimension sum. In circle coordinates the proof also
applies to paracompact Hausdorff spaces with finitistic subtorus orbit spaces. Half the dimension
rises give the multiplicities in a product of primitive linear forms. The comparison with the
topological Euler class is `theorem_III_4_40_torus_euler`. A continuous real representation realizes
the shifted fixed dimensions on every connected subgroup. This calculation makes no claim for
disconnected subgroups. This version is confirmed by the maintainer.

**III (4.35), p. 205 (encoding).** `X` is a finite dimensional `G`-complex, or a finitistic paracompact
Hausdorff space for which the fixed point sets of `G` and of the subgroups of index `p` are taut and are
cohomology spheres. Singular cohomology is used, and a cohomology sphere of dimension `-1` is the empty set.
For complexes it is proved that the fixed point sets are spheres.

**III, pp. 205–206, `t(X)` and `e` (encoding).** `CX` is the cone, and `t(X) ∈ H^{n+1}_G(CX, X)` is a class
that restricts to a generator on every fibre. The Euler class is any class with `i^* t(X) = e t(X^G)`. The
polynomial part of `H*(BG; 𝔽_p)` is obtained from an isomorphism `G ≅ (ℤ/p)^σ` and the classes of the
coordinate characters. The page gives the generator the degree of the sphere; the degree `n + 1` is that of a
generator of `Hⁿ⁺¹(CX, X)`, and the degree `n - r` of `e` is as on the page.

**III (4.40), p. 206, the degree of `s_H` (encoding).** `n(H) - r = w m_H` with `w = 1` for `p = 2` and `w =
2` for odd `p`, where `m_H` is the exponent of the linear form `s_H` in the polynomial part of `e`.

**III (4.40) for tori, p. 206 (encoding).** `X` is a finite dimensional `T`-complex with finitely many
isotropy groups and a rational singular cohomology sphere. `H` runs through the subtori of codimension one,
and dimensions are shifted by one, so that the empty set has shifted dimension zero. The Euler class is `∏
s_H^{m(H)}` up to a nonzero rational factor, with `2 m(H) = n(H) - r`.

**III(4.36) and (4.40), pp. 205–206.** Restriction to the `H`-fixed pair inverts products
of character classes nonzero on `H`. An orbit belongs to the vanishing family exactly when
its stabilizer does not contain `H`. The relative result is stated for closed invariant
pairs of finitistic paracompact Hausdorff spaces with both fixed sets taut, and for
bounded-dimensional equivariant CW spaces and subspaces without separate tautness
assumptions. For real representation spheres the dimension formula holds in all ranks
directly from the cyclic quotient expansion, including fixed spheres of dimension `−1`.
This version is confirmed by the maintainer.

**III(4.42), p. 207.** A nontrivial semifree action of `ℤ/p × ℤ/p` is constructed in every
dimension `n ≥ 0`. The product of `Sⁿ` with a union of coordinate intervals indexed by the
group is compact Hausdorff of covering dimension at most `n + 1`. Its fixed sphere is an
equivariant deformation retract. Both are mod-`p` Čech cohomology `n`-spheres. Using
projection to the sphere factor for both orientations gives integral degree one on the
fixed inclusion. This realizes a nonzero degree modulo `p`. The construction does not
prescribe arbitrary degrees or supply an equivariant CW structure. This version is
confirmed by the maintainer.

**III(4.44), p. 208.** The sphere dimension is `n > 0`, and the period is `d = n + 1`. The
integral homology sphere version uses a finite-dimensional free `G`-CW structure. The
integral cohomology sphere version assumes finitely generated homology, automatic for
finite complexes. The orientation character calculation uses a finite complex. Successive
connecting maps of the cellular chains define the Euler class. Right cup product by this
class gives periodicity in every Tate degree with arbitrary integral coefficient
representations. Comparison with `BG` gives additive isomorphisms in positive degrees and
a generator of order `|G|` in degree `d`. For the Euler class of the spherical fibration
and for homology which is not finitely generated see the next paragraphs; for the singular
cup product see the paragraphs on periodicity. This version is confirmed by the
maintainer.

**III(4.44), p. 208, the hypothesis (encoding).** The dimension of the sphere is `n > 0`. `X` is a
finite-dimensional free `G`-complex which is path connected and has the integral cohomology of `Sⁿ`, with
trivial action on `Hⁿ(X; ℤ)`, as in the book. No finiteness of the homology or of the number of cells is
assumed.

**III(4.44), p. 208, the Euler class (reading, encoding).** The class `e(X)` is defined by the cellular chains
of `X`. `euler_class_III_4_44_fibration` describes it by the bundle `π : EG ×_G X → BG` with fibre `F` over a
point `b`: it is the only class `u ∈ Hⁿ⁺¹(BG; ℤ)` which is the image of some `ε ∈ Hⁿ⁺¹(BG, b)` such that `π^*
ε ∈ Hⁿ⁺¹(EG ×_G X, F)` is the coboundary of the class of `F ≅ X` which evaluates as the negative of the
orientation. The sign belongs to the convention that the coboundary of a cochain is its composition with the
boundary of chains. The book refers to the Euler class of the sphere bundle without fixing these conventions.
The bundle is not given a Thom class or a Gysin sequence here.

**III(4.44), pp. 207–208, periodicity (encoding, reading).** A periodicity generator is a class `e ∈ Hᵈ(BG;
ℤ)` such that for `i > 0` the cup product `x ↦ e ∪ x` of singular cohomology is bijective `Hⁱ(BG; ℤ) →
Hⁱ⁺ᵈ(BG; ℤ)`. In the definition of periodic cohomology the degree `d` is positive, since `1 ∈ H⁰(BG; ℤ)` has
the property for each group. The product with `e(X)` in Tate cohomology with arbitrary coefficients is
`proposition_III_4_44`.

**III(4.44), the proof (another proof).** By the Leibniz rule for singular cochains of `EG` the product with
`e(X)` is, up to sign, the iterated connecting homomorphism of the exact sequence of cellular chains of `X`;
it is bijective in Tate cohomology.

**III(5.1)–(5.10), pp. 210–214.** Borel–Smith functions are conjugacy-invariant integer
tables on subgroups. The plane relation and the odd-prime, cyclic order-four and
generalized quaternion divisibilities are imposed. The monotonicity condition in (5.1)(iv)
is read as nonnegativity and decrease along normal inclusions with `p`-group quotient,
since the printed "`K/H` is a `p`-group" presupposes `H` normal in `K`. This reading is
confirmed by the maintainer. In (5.2) the rank is proved to be equal to the number of
conjugacy classes of subgroups with cyclic abelianization.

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
power `2n − 1`. (5.12) is stated for real representations, and the normal line `H₀` is not
stated. In (5.12) the inducing subgroup is the normalizer of a line in the normal
elementary abelian plane. It equals the centralizer of the plane and has index `p`. The
inducing representation acts on the fixed vectors of the line. Separation is expressed by
the uniqueness of the decomposition into line-fixed vectors and conjugacy of the lines
giving nonzero summands. In (5.13) and (5.14) the statements are equivalences, including
necessity. In (5.14) all fixed dimensions of complex representations are counted over the
reals, giving twice the complex dimensions. This encoding is confirmed by the maintainer.

**III(5.17), Exercises 1 and 2, pp. 217–218.** In Exercise 1 the groups are the noncyclic
2-groups without a normal plane as in (5.11). The same cyclotomic substitution relates the
two real characters at every group element. Exercise 2 uses the semidihedral presentation
of (5.11). This version is confirmed by the maintainer.

**(6.1)–(6.5), pp. 218–219 (encoding).** A pair of finite-dimensional `G`-complexes is a `G`-complex `X` whose cells have dimensions
less than `e`, with a subcomplex `A`, and the cohomology is singular cohomology. The group `ℤ/p` is `Multiplicative (ZMod p)` and acts
on `S^q ⊆ ℂᵈ`, `q = 2 d - 1`, by the multiplication with the `p`-th roots of unity. The dimensions are elements of `ℕ∞`, and (6.1)(v)
is the hypothesis that the sum of the dimensions of `Hⁱ(X, A; K)` is finite. The integer `k = m - q + dim G` can be negative; the
sums are over the `i ≥ 0` with `i ≥ k`.

**(6.2)–(6.5), p. 219 (reading).** The space `A`, which the book suppresses from the notation, is written out: the pair `(X, X^G)` is
`(X, X^G ∪ A)`, and `(X/G, X^G)` is `(X/G, (X^G ∪ A)/G)`. "For `m` large enough" is made explicit: (6.2) holds for `m > 0` with
`m ≥ e`, (6.5) for `m + 1 ≥ e`, and in (6.3) there is a bound `m₀` that depends on `(X, A)` and not on `q`.

**(6.1)–(6.5), pp. 218–219 (more general).** The number of orbit types need not be finite. (6.4) holds for all `m` and all invariant
subsets of `G`-spaces, and for `p = 0` without (6.1). (6.2) and (6.5) do not use that the sum of the dimensions is finite.

**(6.6), p. 220 (restricted), only for the deduction from (6.2)–(6.5).** The statements `proposition_III_6_6_…_of_displays` are for
pairs of finite-dimensional `G`-complexes and singular cohomology. For `p = 0` the case `k = 0`, without the first term, is stated
separately.

**(6.6), p. 220 (reading).** The spaces are finitistic paracompact Hausdorff spaces with Čech cohomology, as
in (6.7) and (6.12), where the book has finite-dimensional `G`-complexes of finite orbit type; for `G = S¹`
the orbit space is assumed finitistic and the number of orbit types finite.

**(6.6), p. 220 (encoding).** `Hⁱ(X, A)^G` is the submodule of invariants of `TopComb.Cech.cohomologyRep`,
dimensions are `TopComb.rankENat` in `ℕ∞`, and for `p = 0` the first term is `TopComb.Cech.shiftRank`, which
is `0` for `k = 0`. The proof uses the Smith sequences (`p ≠ 0`) and the Smith–Gysin sequence (`p = 0`) in
place of (6.2)–(6.5).

**(6.8) and (6.9), p. 220 (more general).** The book assumes that `G` acts freely on `X ∖ A` and that `K`
has characteristic `p`. The isomorphisms are stated for every finite group, every relative `G`-complex in
a Hausdorff `G`-space and every field `K`; freeness is not used.

**(6.8) and (6.9), p. 220 (encoding).** A relative `G`-complex is a pair `(C, D)` of subsets of a
`G`-space `X`; the orbit pair is the pair of the images of `C` and `D` in the orbit space. The right-hand
sides are relative singular cohomology with coefficients in `K`. The isomorphisms are given in each
degree; naturality is not stated.

**(6.15), p. 222 (encoding).** A finite-dimensional `G`-complex is a `TopComb.GCWComplex` on the whole
space with `K.skeletonLT d = univ` for some `d`. The spaces lie in `Type`. In the proof the induction over
the order of the group is carried out for cyclic groups, where the book uses solvable groups, and (6.12)
is used in cellular form (`TopComb.IncidenceSystem.IsExact.orbit`).

**(6.10) (encoding).** Stated for an arbitrary long exact sequence `U⁰ → V⁰ → W⁰ → U¹ → ⋯` of
vector spaces starting with an injection, in place of the sequence of the coefficient modules
`M₁ → M₂ → M₃`. This encoding is confirmed by the maintainer.

**(6.11) (stronger).** Proved for every finite-dimensional representation of a finite `p`-group
over a field of characteristic `p` (`TopComb.exists_trivialFiltration_of_isPGroup`), and stated for
`𝔽_p[ℤ/p]`. This version is confirmed by the maintainer.

**(6.13), (6.14) (restricted).** `X` is Hausdorff. This restriction is confirmed by the maintainer.

**III(5.16)(i), p. 217.** For two homotopy representations (`theorem_III_5_16_i`) and for a homotopy
representation and a generalized one (`theorem_III_5_16_i_generalized`). The complexes may be infinite. Homotopy
representations satisfy the dimension condition II(10.1)(iv) of p. 171, generalized ones do not have to; the
groups `V(T)` and `V^∞(T)` are formed with all six conditions of II(10.1).

**III(5.16)(i), p. 217, the proof.** For two homotopy representations the maps are constructed cell by cell on the
join with a polydisc of characters, and a map is determined up to homotopy by its restriction to the
stationary set; the degrees of (4.45), Exercise 5, are not needed. For a generalized homotopy
representation the map of degree `±1` on the stationary sets comes from equivariant obstruction theory, as
in the book, and its degrees are `±1` by Exercise 5. That it is then a `T`-homotopy equivalence is an
equivariant theorem of Whitehead for spaces with a lifting property. This class contains the complexes and
their joins with circles, so no cell structure on these joins is needed.

**III(5.16)(i), p. 217 (more general).** The spaces may be joined with unit spheres of sums of nontrivial
characters (`theorem_III_5_16_i_join`).

**III(5.15), p. 217 (encoding).** `V(T)`, `V^∞(T)`, `Ṽ^∞(T)` are the Grothendieck groups of the monoids
generated by the types of the homotopy representations. By II(10.5) the types are closed under joins; this is
proved for finite groups and for tori (`display_III_5_15_types` and the two other statements), and for finite groups the monoids agree with those of Section II.10
(`TorusRep.generatedTypes_eq`). The unit sphere of a representation of `T` is shown to be, up to
homeomorphism, a join of finite homotopy representations: a sphere with trivial action and circles. A
torus is a compact connected abelian Lie group in the lowest universe.

**III(5.16), p. 217 (restricted).** The torus and the spaces lie in the lowest universe. In the library
`V(T) → V^∞(T)` is an isomorphism in every universe (`TorusRep.map_finiteRepTypes_bijective`).

**III(5.16)(ii), (iii), p. 217 (encoding).** `C'(T)` is replaced by the group of all integer functions on the
conjugacy classes of closed subgroups; `Dim` is the homomorphism of II(10.9).

**III(4.9), p. 199, pairs and `G = ℤ/m`, the ring `K` (encoding).** In the statements for general `M` the orders of the
groups in `𝔉` are units of `K`. This is no restriction for an abelian group `M`: one takes for `K` the centre of its
endomorphism ring (`display_III_4_9_ring`).

**III(4.9), p. 199, general coefficients (restricted; the condition is necessary).** The text before (4.9)
uses that `H*_G(F)` is a free module over `H*(BG)`. This holds, for example, for the fixed point set and
coefficients in a field. For an abelian group `M` the restriction is injective for `r > n`, and it is
bijective in all degrees `r ≥ k`, `k > n`, if and only if the multiplication by `t` is injective on `Hʳ_G(F, F
∩ A; M)` for `r ≥ k` (`proposition_III_4_9_cyclic_pair_iff`; for `S¹` with `k > n - 1`:
`proposition_III_4_9_circle_pair_iff`). For `r > n` a nonzero class of finite order prime to `m` in `Hʳ_G(F, F
∩ A; M)` excludes the surjectivity in the degree `r`. `proposition_III_4_9_integral_example` gives a Hausdorff
space `X` with an action of `ℤ/3`, `Hⁱ(X; ℤ) = 0` for `i > n` and `F` closed and taut, for which the
restriction is not surjective in the degree `n + 1` and `Hⁿ⁺¹(F; ℤ) ≠ 0`. So (4.10) for `M = ℤ` needs a
condition on `F` as well.

**III(4.45), Exercise 1, p. 208 (reading).** The Euler class is the cellular Euler class of (4.44), given by the
connecting maps of the cellular chains. The identification depends on conventions. For `g : P_n → ℤ` with `ι ∘ g = φ ∘
d`, where `φ : P → C` is a chain map from a projective resolution, the class of `g` is `e(X)`. The product of the
classes of the short exact sequences of cycles, in the conventions of Mathlib, is `(-1)^(n(n+1)/2) e(X)`.

**III(4.45), Exercise 1, p. 208 (encoding).** `n = m + 2`, so the sphere has dimension at least one; for `n = 1` the
hypotheses hold only for the trivial group. The isomorphism `Extⁿ(ℤ, ℤ) ≅ Hⁿ(BG; ℤ)` is the one given by group
cohomology.

**III(4.45), Exercise 3, p. 208 (reading).** `H*(BG; 𝔽_p) = 𝔽_p[u] ⊗ Λ(v)` with `v` of degree `2q - 1`. The formula
`H*(BG; 𝔽_p) = 𝔽_p[u]` is read as a statement on the classes of even degree, or on the quotient by the nilpotent
elements; both are proved. The homomorphism with `u ↦ 1` is defined on the whole ring, is unique, and is zero on `v`.

**III(4.45), Exercise 3, p. 208 (more general).** `q ≥ 1` is any integer with an injective homomorphism `ℤ/q →
Aut(ℤ/p)`.

**III(4.45), Exercise 3, pp. 208–209, the analogue of (4.34) (reading).** It is `H*_G(X; 𝔽_p) ⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η ≅
H*(X^{ℤ/p}; 𝔽_p)`, stated as a surjective homomorphism of algebras whose kernel is spanned by the elements `b x - η(b)
x`. The grading by `ℤ/2q` corresponds to a grading of `H*(X^{ℤ/p}; 𝔽_p)` that combines the degree with the characters of
`ℤ/q`, because `ℤ/p` is not central.

**III(4.45), Exercise 3, pp. 208–209, the analogue of (4.34) (restricted).** Hausdorff spaces; `X^{ℤ/p}` is
taut and its complement is of finite `S`-type for `ℤ/p`, as in (4.2). For a pair also `A^{ℤ/p}` is taut in
`A`. No condition on the action of `ℤ/q` on `H*(X^{ℤ/p}, A^{ℤ/p}; 𝔽_p)` is needed, because `q` is prime to
`p`; the grading by `ℤ/2q` takes this action into account (`exercise_III_4_45_3_graded`,
`exercise_III_4_45_3_pair_graded`).

**III(4.45), Exercise 3, pp. 208–209, pairs (encoding, other proof).** The statement is `H*_G(X, A; 𝔽_p)
⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η ≅ H*(X^{ℤ/p}, A^{ℤ/p}; 𝔽_p)`, given by a surjective linear map whose kernel is spanned
by the elements `b x - η(b) x`. The theorem for single spaces is applied to the double of `X` along `A`, whose
cohomology ring contains the relative cohomology as a direct summand.

**III(4.45), Exercise 4, p. 209 (restricted).** `G` is nontrivial: for `|G| = 1` one has `X^G = X`,
and the degree is `±1`. The group and the space `X` lie in the lowest universe.

**III(4.45), Exercise 4, p. 209 (reading).** `F₁` and `F₂` are free of countable rank. The complex `X` is of dimension at most
`n + 1`, and in general it has infinitely many cells; the book asks for a finite-dimensional complex.

**III(4.45), Exercise 4, p. 209 (more general).** `X^G` is homeomorphic to `S^n`. The realization of
an isomorphism `φ` holds for arbitrary free modules `F₁`, `F₂` and every nontrivial discrete group.

**III(4.45), Exercise 4, p. 209 (encoding).** `n > 1` is written `n = m + 2`. The degree of
`X^G ⊂ X` is the degree of `f⁻¹ ∘ h : S^n → S^n` for a homotopy equivalence `f : S^n → X` and a
homeomorphism `h : S^n → X^G`. "Dimension at most `n + 1`" is `K.skeletonLT (n + 2) = univ`.

**III(4.45), Exercise 5, p. 209 (more general).** The degree of `f^T` may be `1` or `-1`, and the degrees are taken
for arbitrary orientations.

**III(4.45), Exercise 5, p. 209 (reading).** `p`-groups are finite `p`-groups, for all primes `p`. The hypothesis on
`f^T` is stated for the case that `X^T` and `Y^T` have the same dimension.

**III(4.45), Exercise 5, p. 209 (restricted).** The torus and the spaces lie in the lowest universe.

**III(4.45), Exercise 6, p. 209, for pairs (encoding).** As for `A = ∅`, two isomorphisms are given: one
respects the grading modulo two, the other the products. `A` is an invariant subset with taut fixed point set,
or a subcomplex of a finite dimensional `G`-complex.

**III(4.45), Exercise 6, p. 209 (reading).** `S` is the set of the powers of the class `t`, the image
of the nonzero class of `H¹(BG; 𝔽₂)` under the Bockstein homomorphism, in place of the set of the
Euler classes of the complex representations without trivial direct summand; `t` is the only nonzero
element of `H²(BG; ℤ)`.

**III(4.45), Exercise 6, p. 209 (reading).** Two isomorphisms are given. The first respects the
grading modulo two and carries the cup product to `a b + β(a) β(b)`, `β` the Bockstein operation of
`H*(X^G; 𝔽₂)`. The second is the first one followed by `1 + β`; it preserves cup products, but not
the grading modulo two.

**III(4.45), Exercise 6, p. 209 (encoding).** The localization `S⁻¹H*(BG; ℤ) ≅ 𝔽₂[t, t⁻¹]` is
expressed by a multiplicative homomorphism `H*(BG; ℤ) → 𝔽₂[t, t⁻¹]` with `t ↦ t` whose kernel
consists of the classes annihilated by `t`, such that every Laurent polynomial becomes a value after
multiplication by a power of `t`. The tensor product along `η` is given by generators and relations.

**III(4.45), Exercise 6, p. 209 (more general).** The complexes are finite-dimensional with any
number of cells. With the hypotheses of the localization theorem (`X` Hausdorff, `X^G` taut,
`X ∖ X^G` of finite type for singular cohomology) the isomorphisms hold for all rings with a
reduction to `𝔽₂` in the sense of `TopComb.ResidueTwo`.

**III(4.45), Exercise 7, pp. 209-210 (reading).** Čech cohomology is used; `X` is paracompact
Hausdorff and finitistic, `A` is closed and invariant.

**III(4.45), Exercise 7, pp. 209-210 (encoding).** "Finitely generated homology" is replaced by
finite generation of the cohomology with coefficients `ℤ`, and also `ℤ_(2)` for the first part.

**III(4.45), Exercise 7, pp. 209-210 (more general).** `n > 0` is not needed, and the first part
holds for every group `G`.

**III(4.45), Exercise 7, p. 210 (reading).** The parity is proved by a comparison of Euler
characteristics. The degeneration of the spectral sequence and the freeness of `H*_G(X, A; ℤ_(2))`
in the exercise are not stated separately.

**III(5.16)(ii), p. 217.** The characters are found by solving a triangular system over the kernels, with
the Borel relation for `T/L` on `X^L`; the reduction to `T/S ≅ S¹` is not used. For infinite complexes the Borel
relation is proved with Čech cohomology: the orbit spaces are paracompact and of finite covering dimension.

**III(5.16), p. 217, linear consequences.** For compact connected abelian
groups the dimension function separates virtual real representations. For unit
spheres, equivariant homotopy equivalence implies linear isomorphism of the
representations. Normalization then gives an equivariant homeomorphism of
spheres. These statements do not require that the given equivalence arise
from a linear map.
This convention is confirmed by the maintainer.

**III (6.17), Exercises 1 and 2 (reading, more general).** Alexander–Spanier cohomology with compact
support is read as the Čech cohomology of the pair `(X⁺, ∞)`. The space is a locally compact
Hausdorff space; the book takes a `G`-ENR. In Exercise 1 "finite-dimensional" means the total
cohomology, and the finiteness for `X/G` is part of the statement. In Exercise 2 the finiteness of
`H_c*(X/G; ℚ)` is part of the statement.

**III (6.17), Exercises 3 and 4 (reading, more general).** The cohomology is Čech cohomology.
Exercise 3 is proved for each element of a finite group. `G` and `X` lie in the same universe.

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

**Chapter IV for finite groups and for compact Lie groups.** The statements of Sections 2, 4, 5 and 7 listed
above for finite groups remain in the package. Those for compact Lie groups have names ending in `_lie`,
and they include (2.1)–(2.5), (2.7)–(2.14), (2.16)–(2.21), Section 4, (5.6)–(5.8) and Section 7.

**Chapter IV for compact Lie groups.** For compact Lie groups the package includes the ring `A(G)` defined
as on p. 240, with the items listed in the table under names ending in `_lie`; the next paragraphs describe
them.

**Chapter IV, `A(G)`, p. 240 (encoding).** `A(G)` is defined as the ring of the functions `(H) ↦ χ(X^H)`
on `ψ(G)`, where `X` is a finite `G`-complex. `burnsideRing_IV_2` gives the description of the book: every
element is a class `[X]`, `[X] = [Y]` if and only if `χ(X^H) = χ(Y^H)` for all closed `H`, and sums and
products are given by disjoint unions and cartesian products.

**Chapter IV, products in `A(G)`, p. 240 (reading).** The formula `[Z] = [X][Y]` is stated for a finite
`G`-complex `Z` that is `G`-homeomorphic to `X × Y`.

**Chapter IV, Sections 2, 4, 5 and 7 (restricted).** For the ring `A(G)` the group `G` belongs to the
lowest universe. (3.5), (7.2) and (7.3) are stated in every universe.

**Chapter IV, Sections 2-5 and 7 (encoding).** `χ` is the alternating sum of the ranks of integral Čech
cohomology, as in Section 1 (`eulerChar_eq_singular`). A compact Lie group is a compact group with
`TopologicalGroup.IsFiniteDimRealLieGroup G`.

**Chapter IV, (2.3), (2.4), p. 241 (reading).** The ring `U'(G)` is the ring of compact `G`-ENRs of
(1.13). For `U(G)` the map `v` is stated as a homomorphism of additive groups for compact Lie
groups, and as an isomorphism of rings for finite `G`; the kernel is determined on `U'(G)`, which is
isomorphic to `U(G)` as a group (`EulerClassGroup.universalEquiv`).

**Chapter IV, (2.12)-(2.14), (2.16), pp. 243-244 (reading).** The assignments are given on compact
`G`-ENRs, whose classes in `A(G)` exist by Exercise 1 of (2.22).

**Chapter IV, (2.12), (2.13), p. 243 (restricted).** `α` is a continuous homomorphism of compact Lie
groups. The remarks on the equivariant Euler characteristic `χ_G : A(G) → R(G)` (naturality;
comparison with `V ↦ V^H`) are not included.

**Chapter IV, (2.14), p. 244 (reading).** For the coset `gH ∈ (G/H)^K` the summand is `χ(X^L)` with
`L = g⁻¹Kg ∩ H`; the book writes `gKg⁻¹ ∩ H`.

**Chapter IV, (2.16), p. 244 (more general).** The groups `K(i)` are the isotropy groups `K ∩ gHg⁻¹`
of the `K`-space `G/H`, one for each orbit. "In general not additive" is stated for every `K ≠ G`.

**Chapter IV, p. 244, `I_G` and restriction (restricted).** `G` is finite and `A(G)` is the Burnside ring of finite `G`-sets,
with its maps `ind`, `res`, `fixedPointHom` and `mulInd`; the book allows compact Lie groups. This concerns the compatibility
of `I_G` with (2.12) for homomorphisms of finite groups and with (2.13), the displays (2.15) and (2.17), and Exercise 7 of
(2.22). The groups lie in the lowest universe. For (2.15) and
compact Lie groups see `display_IV_2_15_lie`.

**IV(2.15) for compact Lie groups (encoding).** The extension homomorphism `ẽ` is `TopComb.stemInductionLie
H`. The relation `IsExtension_IV_2_15_lie I H e` is the definition of the book: II(6.9) followed by the
transfer map of `G/H`; exactly one map `e` has this property, and it does not depend on the smooth structure.
The groups lie in the lowest universe, as in `display_II_8_4_lie`.

**IV(2.15) for compact Lie groups (more general).** The degrees of `ẽ(z)` are given for closed subgroups `K`
with finite `NK/K`; on the index of a compact `H`-ENR `X` they are `χ((G ×_H X)^K)` for all subgroups `K`. The
transfer `ω₀ᴴ(X; Y) → ω₀ᴳ(X; Y)` is defined for all pointed `G`-spaces `X`, `Y` in the library
(`TopComb.StableClassesOver.orbitTransferLie`).

**Chapter IV, p. 244, the maps of `ω₀ᴳ` (reading).** The "obvious analogues for stable homotopy groups" of (2.12) and (2.13)
are the maps `[f] ↦ [f]`, with `f` considered as a `K`-map, and `[f] ↦ [f^H]` of the ring `ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)`.

**Chapter IV, p. 244, the maps of `ω₀ᴳ` (encoding).** `f^H` is a self-map `f₀` of `S^U` with `ι f₀ = f ι`, for an injective
linear map `ι : U → V` with image `V^H`; every such `U` may be used, and one exists for each `V`. In (2.15) the pointed
`G`-space `G/H⁺` is `G₊ ∧_H S⁰`.

**Chapter IV, pp. 244–245, the maps of `ω₀ᴳ` (more general).** The degrees of the four maps are given, and each map is
determined by its values on representatives. `m̃` preserves products and the unit.

**Chapter IV, (2.22) Exercise 8, p. 248 (more general).** `G` is a compact topological group and `H` a closed subgroup of
finite index.

**Chapter IV, (4.4), p. 252 (more general).** `K` can be chosen with `(K) ∈ φ(G)`.

**Chapter IV, "extension of a torus by a finite `p`-group", p. 252 (encoding).** This means that
there is a closed subgroup `L` with `H ⊴ L ⊴ K`, `L/H` a torus, and `|K/L|` a power of `p`.

**Chapter IV, (4.5)(ii), (4.7), pp. 252-253 (reading).** "Up to conjugation" means that the
statement holds for a conjugate `gKg⁻¹`, respectively `gHg⁻¹`, of the larger group.

**Chapter IV, (4.7), p. 253 (reading).** `p` is a prime number. The assumption `(H), (K) ∈ φ(G)` is
included in the statement; it gives the meaning of `|WH|`.

**Chapter IV, (4.13)(iii), p. 254 (encoding).** The isomorphism is the map (4.10), stated as
bijectivity of this homomorphism of `ℚ`-algebras.

**Chapter IV, p. 255 (restricted).** That `C(G)/A(G)` is a torsion group is included; the bound for
its exponent, which uses (6.9), is not.

**Chapter IV, (4.15) Exercise 1, p. 255 (reading).** `D_m` is given by explicit matrices, with an
isomorphism to `DihedralGroup m`, for all `m ≥ 1`; the statement on `φ(O(2))` is up to conjugation.

**Chapter IV, (4.15) Exercise 3, p. 256 (encoding).** The integral closure is described in `A(G) ⊗
ℚ`, which is identified with `C(φ(G), ℚ)` by (4.13)(iii).

**Chapter IV, (4.15) Exercise 4, p. 256 (reading).** `N_pT` is the preimage of any given `p`-Sylow
group of `NT/T`. `W` is `N_{G₀}(T)/T`.

**Chapter IV, (7.8), p. 269 (encoding).** `dim` is the covering dimension. It is also stated that
the components are open and finite in number.

**Chapter IV, "`K/H` is a torus", pp. 252-268 (encoding).** This means that there is a continuous
surjective homomorphism `K → (S¹)ⁿ` with kernel `H`; for compact `K` this is equivalent to `H ⊴ K` and
`K/H ≅ (S¹)ⁿ` (`isTorusExtension_iff`). The case `n = 0` is allowed.

**Chapter IV, (5.6), p. 257 (encoding).** `n(H, K)` is defined as the number of the elements `w ∈ NH/H`
such that the subgroup generated by `H` and `w` is conjugate to `K`.

**Chapter IV, (7.3), p. 267 (more general).** The statement is proved for every closed subgroup `H`, not
only for perfect ones.

**Chapter IV, (7.4), p. 268 (reading).** `t(q(H, p))` is the conjugacy class `(H_s)`, an element of `Π`.

**Chapter IV, the map `u`, p. 268 (reading).** `u` is a map from `π₀ Spec A(G)` to `Π`, in accordance with
the condition `u ∘ π₀ = t`.

**IV, p. 269, the perfect subgroups which are not limits of perfect subgroups (reading).** The
condition is read as "`H` is not the limit of a sequence of perfect subgroups which are not conjugate
to `H`", i.e. `(H)` is an isolated point of `Π`. With this reading `(H) ↦ e_H` is a bijection onto the
indecomposable idempotents. If `NH` does not contain `G₀`, then `H` is a limit of perfect subgroups
`K_n ≠ H` conjugate to `H` (`limit_conjugate_IV_7`). If `H` is not a limit of perfect subgroups
different from `H`, then `(H)` is isolated (library, `isOpen_singleton_perfectClasses_of_eventually_eq`).

**IV(7.6) (more general).** Stated also for each compact Lie group with finitely many conjugacy classes of perfect
subgroups.

**Chapter IV, (7.7), p. 269 (reading).** "Solvable" means solvable as an abstract group; for closed
subgroups this agrees with the closed derived series (`solvableResidual_eq_bot_iff`).

**IV (1.1)–(1.11), (2.3), (2.4).** A pointed finite `G`-complex is a relative `G`-complex
`(X, pt)` with finitely many cells, so that `X/A` is again such an object; the base point is a
`0`-cell of type `G/G`. The complexes have underlying spaces in the universe of `G`, and `U(G)` is
the free abelian group on their pointed `G`-homotopy types modulo `[A] - [X] + [X/A]`; it lies one
universe higher, and its universal property covers abelian groups in every universe.
This version is confirmed by the maintainer.

(1.1)–(1.5) are proved for locally compact topological groups `G`, and (1.6)–(1.9) for compact
Hausdorff groups in which `NH` has finitely many orbits on `(G/K)^H` for all closed `H`, `K`; compact
Lie groups are such groups by I(5.10). In (1.2) the sum is over conjugacy classes of closed subgroups,
the types of cells. (1.10), (2.3) and (2.4) are stated for finite groups.
This version is confirmed by the maintainer.

In (1.3) and (1.4) the `G`-complexes `G/H × Dⁿ` and `G/H × S^{n-1}` may have any cell structure. The
formulas are deduced from the count of cells; the middle expression of (1.3), with `Z ∖ Y°`, is
not stated. (1.2) is deduced from (1.5): an invariant `b` as in (1.1)
defines the pointed invariant `b(X) - b(P)`, since `X/A` is `G`-homotopy equivalent to `X ∪ CA`; a
pointed complex with one cell outside the base point is determined up to pointed `G`-homotopy
equivalence by the dimension and the type of the cell. So no subdivision of the attached cell is needed.
In the proof of (1.8) the value `χ_K(u(G/H⁺))` is computed with the orbit space, as in (1.6):
`χ_K(u(G/K⁺)) = χ((G/K)^K/NK) = 1`.
This version is confirmed by the maintainer.

For (1.10) the group `U(G)` is first identified with the Burnside ring `A(G)` of finite `G`-sets by
(1.8); the formula `u(X) u(Y) = u(X ∧ Y)` then follows by counting the cells of `X × Y`, and the
product is shown to be the only biadditive map with this property. (1.11) is shown by the example
`H = 1`, `x = u(G/1⁺)` for a nontrivial finite group: `χ_1(x) = 1` and `χ_1(x²) = |G|`. In (2.3) and
(2.4), `A(G)` is the ring of I(2.18), with `φ_H(ν(u(X⁺))) = χ(X^H)`.
This version is confirmed by the maintainer.

**Chapter IV, (1.12)–(1.14), pp. 230–231 (encoding).** `χ` is the alternating sum of the ranks of integral
Čech cohomology. For ENRs in the lowest universe it agrees with the one of singular cohomology
(`eulerChar_eq_singular`). For finite `G`-complexes `Y` the numbers `χ(Y^H/NH)` agree with the cellular
ones (`FiniteGComplex.fixedOrbitEulerChar_eq_eulerChar`).

**Chapter IV, (1.12), p. 230 (encoding).** `χ_c(X_(H)/G)` is defined as `χ(GX^H/G, GX^{>H}/G)`.

**Chapter IV, (1.12)–(1.14), pp. 230–231 (reading).** The subgroups `H` are closed.

**Chapter IV, additive inverses, p. 230 (restricted).** `group_inverse` allows every compact ENR `K` with
`χ(K) = -1` and is stated in the lowest universe. In every universe `group_classes` gives one such `K`
that serves all `X`.

**Chapter IV, the group `U''(G)`, pp. 230–231 (encoding).** There is no separate type for `U''(G)`: the
class of a finite `G`-complex is taken in `U'(G)`, and `complexes_surjective` shows that every element is
of this form. The isomorphism `ι` is therefore defined on `U'(G)`.

**Chapter IV, (1.10), p. 229, and (1.24), p. 235, compact Lie groups (encoding).** The smash product `X ∧ Y` of finite pointed
`G`-complexes and the product `A × B` are considered as compact `G`-ENRs, not as finite `G`-complexes. Their classes in `U(G)` and
`U(G; X × Y)` are defined by Euler characteristics, through the isomorphisms with the groups of compact `G`-ENRs. They agree with
the classes of finite `G`-complexes, are homotopy invariant and additive. For every finite complex `W` which is `G`-homotopy
equivalent to `X ∧ Y` one has `u(X) u(Y) = u(W)`.

**Chapter IV, Section 1, compact Lie groups (names).** The restrictions to finite groups and to homomorphisms whose image has finite
index, described in this section, concern `proposition_IV_1_10`, `proposition_IV_1_13_finite`, `display_IV_1_22` and `display_IV_1_24`.
The statements with `_lie` in their names hold for all compact Lie groups.

**Chapter IV, (1.10), p. 229, the ring structure (encoding).** For compact Lie groups it is the definition
`UniversalAdditiveGroup.lieCommRing G`; for finite groups it is equal to the one defined by finite complexes.

**Chapter IV, (1.21), p. 235, the inverse (more explicit).** The finite `H`-complex on the preimage of `H ×_H X` is constructed from
the cells of `Z`: an `n`-cell of `Z` gives an `n`-cell of the preimage.

**Chapter IV, (1.22), p. 235, compact Lie groups (encoding).** The restriction of a finite `G`-complex over `X` is a compact
`Γ`-ENR over `X`. `U(φ)` is the only homomorphism with `U(φ)[f] = [f]` in the group of compact `Γ`-ENRs over `X`, for finite
`G`-complexes `f`.

**Chapter IV, (1.27), p. 236 (encoding).** A finite pointed `π(X)`-complex is a `π(X)`-space with the structure of a finite
`G`-complex relative to the base point; that the characteristic maps are `π(X)`-maps `((G/H, α) × Dⁿ)⁺ → Z` is a theorem. The
cofibration sequences in (ii) are `A → Z → Z/A` for pointed subcomplexes `A`, as in (1.5)(ii).

**Chapter IV, (1.14), p. 231 (more general).** `[G/H]ᵏ = 0` for all `k > N`, with one number `N` for all
closed `H` with `NH/H` infinite.

**Chapter IV, (1.15)–(1.17), pp. 232–234 (encoding).** Subgroups are closed. `χ` is formed with Čech
cohomology and `χ_c(U)` with the one-point compactification of `U` relative to infinity. The fibre
`G/H_β^K ∩ β⁻¹(X^K_α)` is the set of the cosets `gH` that are fixed by `K` and mapped into `X^K_α` by `β`.

**Chapter IV, (1.15)(ii), pp. 232–233 (reading).** All four spaces of the pushout diagram are assumed to
be compact `G`-ENRs.

**Chapter IV, (1.17), p. 233 (encoding).** A fibre bundle is described by homeomorphisms over the members
of an open covering of `Z(β)/G`. In (ii) and (iii) one trivialization respects the action of `Aut(α)` and
induces the one of the quotient.

**Chapter IV, (1.25), pp. 235–236 (reading).** "Wedge" means that two different subspaces `Z_α` over the
same `H` meet in the base point only, that they cover `Z^H`, and that a subset of `Z^H` is closed if its
intersections with them are closed. The condition is imposed for closed `H`.

**Chapter IV, (1.25), p. 236 (encoding).** `Hom_G(β, α)`, for `β : G/K → X`, has the topology of a
subspace of `G/H`, by `σ ↦ σ(K)`. The compact-open topology is not compared with it.

**Chapter IV, (1.26), p. 236 (restricted).** One cell is attached to a compact Hausdorff `π(X)`-space, and
the pushout is assumed to be Hausdorff. The library version `ComponentSpace.pushout` allows every
`G`-cofibration of `π(X)`-spaces with closed maps into the pushout.

**IV (1.15)–(1.24).** The book defines `U(G; X)` with maps `f : Z → X` of compact `G`-ENRs `Z` and
passes to finite `G`-complexes from (1.18) on. The statements `proposition_IV_1_15_*`, `proposition_IV_1_16*` and
those from (1.18) on use finite `G`-complexes `Z`; the names with `_retracts` use compact `G`-ENRs, and
`display_IV_1_18_comparison` identifies the two groups. `G` is, as
in (1.6)–(1.9), a compact Hausdorff group in which `NH` has finitely many orbits on `(G/K)^H` for all
closed `H`, `K`; compact Lie groups, their closed subgroups and products of two of them are such groups.
`X` is any `G`-space. `U(G; X)` consists of equivalence classes as on p. 232 and lies one universe above
`G`; its universal property covers abelian groups in every universe. That `Z(f, α)/Aut(α)` has an Euler
characteristic is proved by identifying it with an open and closed part of `Z^H/NH`.

(1.15)(ii) is stated as `[f] + [f₀] = [f₁] + [f₂]`, in the arrangement of (1.19)(ii); the display on
p. 233 is printed with `f` and `f₁` in exchanged places. In (1.16), `χ_c(Z(β)/G)` is expressed by
`χ(Z_{≥β}/G) - χ(Z_{>β}/G)`, where `Z(β)` is the difference of the two subcomplexes `Z_{≥β}` and
`Z_{>β}` of the points whose orbit defines an object receiving a morphism from `β`. The proof does not
use the bundles of (1.17): every additive invariant over `X` counts cells by type, by removing a cell of
maximal dimension, and the independence of the `[α]` follows with the homomorphisms `χ_α` as in the book.

(1.21) is proved for closed subgroups `H` of compact Lie groups `G`. The map is defined with cells, and
it is bijective because it permutes bases: `Is π₀(H, X) → Is π₀(G, G ×_H X)` is a bijection, where paths
in `(G/H)^K` are lifted to the normalizer `NK`. The inverse is described by restriction to `H ×_H X`
when the preimage of `H ×_H X` in `Z` is given as a finite `H`-complex. (1.22) is constructed for
`φ : Γ → G` whose image has finite index in `G`, for example for finite `G` or surjective `φ`: then a cell
of type `G/K` splits into finitely many cells, one for each double coset `φ(Γ) g K`. (1.23) is proved
in general; (1.24) for finite `G`, where the diagonal has finite index, together with the comparison of the
pairing for points with the ring `U(G)`. This version is confirmed by the maintainer.

**IV §3, the set `F(E)` (reading).** The book lets `F(E)` be the set of nonempty subsets of a
bounded metric space `E`. The function `h` vanishes on two subsets exactly when they have the same
closure (`hausdorffMetric_IV_3_eq_zero_iff`), so here `F(E)` is the set of nonempty closed subsets,
on which `h` is a metric. The sentence "Then `r` is a metric" (p. 248) is read for `h`.
This reading is confirmed by the maintainer.

**IV(3.1)–(3.4): the space `S(G)` (encoding, stronger).** `S(G)` has the topology induced from the
Vietoris topology on the nonempty compact subsets of `G`, without a choice of a metric.
`subgroupSpace_IV_3_tendsto_iff` and `proposition_IV_3_2_i` identify it with the topology of the
Hausdorff metric for every metric on `G` that defines its topology, bi-invariant or not. (3.2)(i) is
stated for every compact metrizable group, the continuity in (3.2)(ii) for every compact group, and
(3.4) for every compact group and every `T₁` space with finitely many orbit types; the book has
compact Lie groups. The countability of `ψ(G)`, which the book takes from Exercise I(5.18) 8, is
proved by induction over the closed subgroups.
This version is confirmed by the maintainer.

**IV(3.6) (encoding).** The exact sequence is given by an injective continuous homomorphism of a
compact connected commutative topological group `T` into the compact Lie group `P` and a surjective
homomorphism of `P` onto the finite group `F` with kernel the image of `T`. The convergence is
proved for all closed subgroups `P_n` that project onto `F` and contain the elements of `T` whose
orders divide `m_n`, with `m_n → ∞`.
This encoding is confirmed by the maintainer.

**IV(3.7), p. 250 (reading).** "Semi-simple" is `IsSemisimpleLieGroup`: no nontrivial closed connected commutative
normal subgroup. For a compact connected Lie group this is equivalent to: finite centre; no nontrivial continuous
homomorphism to the circle; dense commutator subgroup; semisimple Lie algebra; trivial radical of the Lie algebra
(`isSemisimpleLieGroup_tfae`). The trivial group is semisimple, so finite groups are not limits of proper subgroups.
Subgroups are closed. "Limit" is the limit of a sequence.

**IV(3.7), p. 250 (encoding of the proof).** No reduction to connected `G` and no subsequences. The identity component
of `H` is normal in `G` for `H` near `G`, by the finiteness of the classes of normalizers; Jordan's theorem modulo this
component also covers the case which the book leaves to the reader (`L(n)/L` infinite).

**IV(3.8) Exercise 3, p. 251 (encoding).** The extension is an exact sequence `1 → T → P → F → 1`, given by `i : T → P`
and `π : P → F` as in (3.6). `P` is a compact Lie group and `T` is a compact connected commutative group.

**IV(3.8) Exercise 4, p. 251 (added condition for the continuity).** `m_S : S(G) → S` is continuous if and only if `S`
is invariant under conjugation by the elements of `G₀`; this equivalence is `exercise_IV_3_8_4`. Without the condition
there are examples in which `m_S` is not continuous (`exercise_IV_3_8_4_example`): `G = O(2)` and `S = {D, G}`, where
`D` is generated by a reflection. The conjugates of `D` by small rotations converge to `D`, but `m_S` sends them to
`G`. The induced map on conjugacy classes is stated for `S` closed with respect to conjugation by all of `G`; it goes
to the subspace of `ψ(G)` of the classes of elements of `S`.

**IV(3.8) Exercise 4, p. 251 (reading).** "Closed under intersections" is needed for two subgroups only. The minimal
element exists for every compact Hausdorff group. `m_T m_S = m_T` for `T ⊆ S` needs no condition on `S` and `T`.

**IV(3.8) Exercise 5, p. 251 (more general).** The statement holds for all compact Hausdorff groups. It includes
`K ⊆ H`.

**IV(3.8) Exercise 6, p. 251 (reading).** "The maximal torus of `NH/H`" is unique exactly when the component of the unit
element of `NH/H` is a torus. There are two versions.
(a) `τ(H)` is the preimage in `NH` of the component of the unit element of `NH/H`. Then `τ : S(G) → S(G)` is
continuous, its values are the `H` with `NH/H` finite, and it induces retractions `S(G) → T(G)` and `ψ(G) → φ(G)`
(`exercise_IV_3_8_6`, `exercise_IV_3_8_6_retractions`). If this component is commutative, it is the only maximal torus,
and `τ(H)` is the subgroup of the book (`exercise_IV_3_8_6_torus`).
(b) `τ(H)` is the preimage of an arbitrary maximal torus of `NH/H`. Then `τ(H)` is determined up to conjugation by `NH`,
and `(H) ↦ (τ(H))` is a well-defined continuous retraction `ψ(G) → φ(G)` (`exercise_IV_3_8_6_maximalTori`).
On `S(G)` itself, (b) has no statement: for `G = SU(3)` and `H` the centre of `S(U(2) × U(1))` there is no continuous
choice of maximal tori on the conjugates of `H` (they form a complex projective plane, over which the orthogonal
complement of the tautological line bundle would split). This remark is not formalized.

**IV(3.8) Exercise 7, p. 251 (encoding).** `FiniteRetractions X` consists of finite subsets `F_0 ⊆ F_1 ⊆ …` of `X` and
continuous retractions `r_n : X → F_n` with `r_m r_n = r_m` for `m ≤ n`. The inverse limit is the subspace of the
product of the `F_n` given by the maps `F_{n+1} → F_n`, and `x ↦ (r_n(x))` is a homeomorphism onto it. The proof works
for all totally disconnected compact Hausdorff spaces with a countable basis (`exists_finiteRetractions`) and does not
use Exercises 4 and 6.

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

**IV(1.34), Exercise 2, p. 239 (more general).** The finiteness is proved for all spaces `(G/H)^k`, `k ≥ 0`, together.

**IV(1.34), Exercise 4, p. 239 (encoding).** The homomorphisms are on `U(G; X)` for compact `G`-ENRs over `X`. The
statements carry the condition `FiniteFixedOrbits` for the groups which occur, as (1.21)–(1.24) in the package; every
compact Lie group satisfies it, by I(5.10) (`TopComb.FiniteFixedOrbits.of_isFiniteDimRealLieGroup`).

**IV(1.34), Exercise 7, p. 239 (reading).** The mapping cone of a map which is not cellular has the homotopy type of a
pointed `G`-complex and need not be a complex. The statements are for classes `C` of pointed `G`-spaces which contain
the point and with `f : X → Y` the mapping cone. The universal invariant itself needs no hypothesis on `C`.

**IV(1.34), Exercise 7, p. 240, the product (restricted).** `C` consists of locally compact spaces and contains `S⁰`,
which gives the unit. The smash product has the quotient topology of `X × Y`.

**IV(1.34), Exercise 7, p. 240, `C₁` (reading, restricted).** The objects are well-pointed; pointed `G`-complexes are
(`TopComb.PointedGSpace.isWellPointed_of_isGComplex`). `G` and the spaces are in `Type 0`.

**IV(1.34), Exercise 8, p. 240 (reading, more general).** `G` is a compact group and `C` a class of pointed
`G`-complexes with finitely many orbit types which with `X` contains `X_U` and `X/X_U` for the upper sets `U` of orbit
types. The instance is the class of finite pointed `G`-complexes. The sum is over the conjugacy classes of closed
subgroups.

**IV(1.34), Exercise 8, p. 240, `X ↦ X^H` (reading).** The isomorphism `K(C) ≅ K(D)` is stated for a class `C` of
`G`-spaces of the type `G/H` and a class `D` of free `WH`-spaces such that `X ↦ X^H` and `Y ↦ G⁺ ∧_{NH} Y` map one to
the other. These functors are inverse to each other up to isomorphism and commute with mapping cones.

**IV(1.34), Exercise 7, p. 240, `𝔄_G` (reading).** `𝔄_G` is the class `IsFiniteTypeGComplex`: pointed
`G`-complexes `X` which are finite-dimensional, with finitely many orbit types on `X ∖ {*}`, and with finitely
generated groups `H_n(X^H; ℤ)` for the closed subgroups `H` of `G`. The mapping cone of a map which is not
cellular is not a complex in general. Therefore condition (ii) is proved in two forms: every map between
objects of `𝔄_G` is homotopic to a map whose mapping cone is an object of `𝔄_G`, and the class
`IsFiniteTypeGSpace` of the pointed `G`-spaces with the pointed `G`-homotopy type of an object of `𝔄_G`
contains the mapping cones of all its maps. Both classes have the same group `K`. Here `G` is a locally
compact group. The spaces, and `G`, lie in the lowest universe.

**IV(1.34), Exercise 7, p. 240, the product for `𝔄_G` (reading).** `X ∧ Y` is formed in the category of
delta-generated spaces. For a finite group it is a `G`-complex for all `G`-complexes `X` and `Y`; with the
product topology this needs a condition such as local compactness, which the objects of `𝔄_G` do not satisfy
in general. If one of the two spaces is locally compact, the two products `X × Y` agree
(`TopComb.DeltaProd.homeomorphProd`). For a compact Lie group `G` the product of two orbits has no given cell
structure. `X ∧ Y` has the pointed `G`-homotopy type of an object `Z` of `𝔄_G`, and the product is `k(X) k(Y)
= k(Z)` for each such `Z` (`exercise_IV_1_34_7_finite_type_ring_lie`). The finite case is
`exercise_IV_1_34_7_finite_type_ring`, where `X ∧ Y` itself is an object of `𝔄_G`.

**IV(1.34), Exercise 7, p. 240, the product for `𝔄_G`, proof (addition).** The product `X × Y` of two
finite-dimensional `G`-complexes with finitely many orbit types is treated by induction over the skeleta. In
each step a union of products of copies of finitely many compact `G`-ENRs with disks is attached; the result
is dominated by a finite-dimensional `G`-complex with finitely many orbit types, and a telescope gives a
complex of the same `G`-homotopy type. The pointed statement follows from `X ≃ C({x₀}⁺ → X⁺)`, `S ∧ C(f) ≅ C(S
∧ f)` and `A⁺ ∧ B⁺ ≅ (A × B)⁺`.

**IV(1.34), Exercise 7, p. 240, `𝔄₁` (more general).** The isomorphism `K(𝔄₁) ≅ K(𝔄_G)` and the extension of
the universal invariant are proved for `𝔄_G` itself, not only for the class closed under homotopy type. The
proof only uses that the class contains suspensions.

**IV(1.34), Exercise 8, p. 240, `𝔄_G` (encoding).** `Section1ExercisesMore.lean` has the statements for finite `G`,
`Section1ExercisesLie.lean` those for compact Lie groups, which include the finite groups. In the second form
all groups and spaces are in `Type 0`. For the finite `G`-complexes the statement on `X ↦ X^H` is for compact
groups for which `NH` has finitely many orbits on the sets `(G/K)^H`, in particular for compact Lie groups.

**IV, remark on p. 240 (reading).** The book states `K(𝔄_G(1)) ≅ K₀(ℤ(G/G₀))` without a description of the
isomorphism. `remark_IV_1_34_isomorphism_lie` gives it for every compact Lie group `G` with its values: for
`X` in `𝔄_G(1)` the orbit space `X/G₀` is an object of `𝔄_{G/G₀}(1)`, and `k(X)` corresponds to the class of
the reduced singular chains of `X/G₀`, which is the alternating sum of the modules of a bounded complex of
finitely generated projective modules quasi-isomorphic to these chains, and `(-1)ⁿ [P]` if the reduced
homology of `X/G₀` is concentrated in degree `n` and isomorphic to the finitely generated projective module
`P`. `K₀(ℤπ)` is the Grothendieck group of the finitely generated projective left modules. For a finite group
`X/G₀ = X`, and `remark_IV_1_34_isomorphism` is the statement without orbit spaces. `G` and the spaces are in
`Type 0`.

**IV, remark on p. 240, proof (addition).** Since `G₀` is path connected, `H̃_q(X) = 0` for `q < m` if and
only if `H̃_q(X/G₀) = 0` for `q < m`, for finite-dimensional free `X`, and then `H̃_m(X) → H̃_m(X/G₀)` is
surjective. Hence homomorphisms of free modules into the lowest homology group of `X/G₀` are realized by
`G`-maps `Σᵐ(J × G)⁺ → X`, and if the homology groups of `X/G₀` are finitely generated, then so are those of
`X`. With these two facts the proof for finite groups applies to `X/G₀`.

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
These readings are confirmed by the maintainer. The category `Ω(G)` for a compact Lie
group is `TopComb.RetractSpans G`, see `Section8StableOrbitsLie.lean` for (8.1)–(8.3) and
`Section8InductionLie.lean` for (8.4)–(8.13).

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

**IV(10.1)–(10.7), (10.16)–(10.17) for finite groups.** For a fixed argument an equivariant theory is
given by a Mackey functor on finite `G`-sets. Its values on the point and on `G/H` give the two
groups. The augmented complexes use the powers of `G/H`, and stability means that the two pullbacks to
its square coincide. The family terms are algebraic. The ideal `A(G; F)` acts on the `p`-local module,
and for a pair of families the quotient of the two resulting submodules is taken. Restriction to the
stable quotient is natural and split by a weighted transfer. (10.1) and (10.2) are stated for `U = G`,
and `p` is a prime throughout, so the case `q(H, 0)` is not covered. This version is confirmed by the
maintainer. For additive stable equivariant homology theories the statements with the groups `h_*F₁,
F₂` of classifying spaces are in `Section10Families.lean`, and `comparison_IV_10_16` identifies
the two versions for the families `F_H`, `F'_H`.

**IV(10.3), (10.16), (10.17) and (10.22), Exercise 4, pp. 286–292 (restricted).** In `Section10Families.lean` `G` is finite, `h` is an
additive stable equivariant homology theory in the sense of II.(6.8) on a category of pointed `G`-spaces closed under suspensions,
mapping cones, wedges and products with classifying spaces, and `p` is a prime. The case `q(H, 0)` and cohomology theories are in the
next paragraphs. Proposition (10.3) for compact Lie
groups and theories on pairs of `G`-spaces is in `Section10FamiliesLie.lean`.

**IV(10.3), (10.16), (10.17) and (10.22), Exercise 4, `q(H, 0)` (restricted).** `Section10Rational.lean`: `G`
is finite, and the homology theory is additive, as for `q(H, p)`. `NH/H` is finite for all `H`, so
(10.17)(iii) is a product over all conjugacy classes.

**IV(10.3), (10.16), (10.17) and (10.22), Exercise 4, cohomology theories (more general).** The book states
these results for homology theories. `Section10Cohomology.lean` has versions for stable cohomology theories
and finite `G`, with two hypotheses: the theory is additive (wedges go to products), and the groups `h^a(X)`
have no torsion prime to `p` (for `p = 0`: no torsion). The second condition holds if the groups are modules
over `ℤ_(p)`, respectively over `ℚ`. It is used because `E₁` and `E₂` are infinite complexes whose cohomology
is computed by infinite products, and localization does not commute with these. There is no finiteness
condition on `X`.
Some condition of this kind is needed, also if `X` is a point: let `G` be cyclic of prime order `l ≠ p`, `H =
1`, `F₁ = {1}`, `F₂ = ∅`, and let `h^*` be equivariant K-theory. By the theorem of Atiyah on `K(BG)` the group
`K_G^0(EG)` is `ℤ ⊕ I ⊗ ℤ_l`, `I` the augmentation ideal of `R(G)`. The element `[G]` does not lie in `q(1,
p)`, and it acts as zero on `I ⊗ ℤ_l`. This example is not formalized.

**IV(10.16), cohomology (encoding).** The map of the pair is `j : h_H^aF_H, F'_H → h_H^a(X)`, opposite to
homology. It is injective after localization at `(p)`, and `r_H` is determined by `j(r_H(x)) = e(H) res_H(x)`.
The compatibility with suspensions is stated for the desuspension isomorphisms.

**IV(10.16)-(10.17)(ii), Exercise 4, cohomology (encoding).** One statement for `IsPrimeBlock H p D₀ D e`,
which comprises `p` prime with `p ∤ |NH/H|` and `p = 0` (`block_IV_10_cohomology`).

**IV(10.3), (10.16), (10.17), pp. 286–291 (encoding).** The Mackey structure is `S ↦ h_a(S⁺ ∧ X)` on finite `G`-sets.
`h^H_a(X)` is the value at `G/H`, and the invariant part `h^H_a(X)^inv` consists of the elements whose images under the
two projections `G/H × G/H → G/H` coincide. `h_aF₁, F₂` is `h_a(E ∧ X)` for any pair `E = (E₁, E₂)` of classifying
spaces with a closed `G`-cofibration `E₂ ⊆ E₁`. `A(G)_(p)` and the modules over it are localized at the integers prime
to `p`.

**IV(10.3), p. 286 (more general).** The hypothesis that `NH/H` has order prime to `p` is not used, and the statement is
given for the groups `h_a[F₁, F₂](S⁺ ∧ X)` with a finite `G`-set `S`.

**IV(10.3), p. 286 (other proof).** For `y ∉ q(H, p)` the Mackey functor of `E ∧ X` is shown to be `y`-torsion by
induction over the marks of the elements of `A(G)`, first for spaces with a map to a disjoint union of orbits, then for
numerable `G`-spaces by a decomposition into slabs of a numeration. The reduction to adjacent families and the spectral
sequence of the skeleton filtration are not used.

**IV(10.1)–(10.3), pp. 285–286, for compact Lie groups (encoding).** `h` is an additive homology theory on the
pairs of `G`-spaces, and `h^U(X, A) = h(G/U × (X, A))`, as in the book. The structure `OrbitTransfers`
consists of the actions of `A(G)` on `h(X, A)` and of `A(U)` on `h^U(X, A)` and of the restrictions `r : h^U →
h^K`, all natural in `(X, A)`, with (10.1) and (10.2); the action of `A(G)` commutes with the boundary
homomorphisms (p. 287: multiplication by `y` is a natural transformation of homology theories). `h[F₁, F₂](X,
A)` is `h(E × (X, A))` for any pair `E = (E₁, E₂)` of classifying spaces such that `E₂` is a halo retract of
`E₁`. The index `(p)` is the localization at the integers which are not divisible by `p`. Multiplication by
`y` is an automorphism of the homology theory `h[F₁, F₂]_(p)`, which is constructed as a homology theory. For stable
theories the structure is constructed in `Section10TransfersLie.lean`.

**IV(10.3), p. 287, for compact Lie groups (reading).** The proof expresses the action of `y ∈ A(G)` on `h(G/K
× Z) = h^K(Z)` by the restriction `s(y) ∈ A(K)`. This is the hypothesis `IsRestrictionCompatible`: `y` acts on
`h(G/U × (X, A)) = h^U(X, A)` as `s(y) ∈ A(U)`. It is stated separately, since it is not a consequence of the
conditions displayed on p. 285 (`remark_IV_10_3_compatibility_lie`): each homology theory has a structure for
which `x ∈ A(U)` acts by multiplication by the integer `φ_U(x)`, `r` is zero for `K ≠ U`, and (10.1), (10.2)
hold; for a finite group `G ≠ 1`, `p` prime to the order of `G`, `H = 1`, `F₁ = {1}`, `F₂ = ∅` and singular
homology the element `y = [G/1] ∉ q(H, p)` then acts as zero, while `h[F₁, F₂]_(p)` is not zero. For the
stable theories, for finite groups and for compact Lie groups, the actions and the restrictions are
constructed from the transfers, and the condition holds (`Section10TransfersLie.lean`).

**IV(10.3), p. 286, for compact Lie groups (more general).** `F₁` consists of closed subgroups and contains
the closed subgroups of its members. No condition on `F₂` and no invariance under conjugation is used, and the
condition that `NH/H` is finite of order prime to `p` is not used; it is the condition for `[G/H] ∉ q(H, p)`
(`recall_IV_10_3_lie`). The prime ideals `q(H, 0)` are included.

**IV(10.3), pp. 286–287, for compact Lie groups (other proof).** There is `e ∈ A(G)`, a polynomial in `y`,
with `e² = n e`, `n` prime to `p`, such that `φ_K(e) = n` if `p ∤ φ_K(y)` and `φ_K(e) = 0` otherwise, and such
that `y` divides a multiple `m e`, `m` prime to `p`. As in the book, `s(e) - n` is on `h(G/K × E × (X, A))` a
combination of elements `[K/K_j]`, `K_j ≠ K`, and the groups for `K ∈ F₂` are zero. By induction over the
closed subgroups `e - n` has values in the torsion prime to `p` for all orbits, and hence for all numerable
`G`-spaces. The reduction to adjacent families and the spectral sequence of the filtration of `EW` are not
used.

**IV(10.3), cohomology theories and compact Lie groups (addition).** The book states (10.3) for homology
theories. For cohomology theories the restriction is induced by `G/K → G/U`, the transfer `h^K → h^U` belongs
to the structure, and the groups `h^q[F₁, F₂](X, A)` are assumed to have no torsion prime to `p`, as for
finite groups. The statement is for the groups `h^q[F₁, F₂](X, A)_(p)`; multiplication by `y` is natural in
`(X, A)` and commutes with the connecting homomorphisms of `h`.

**IV(10.1), (10.2), p. 285, stable theories for compact Lie groups (encoding).** Stable equivariant homotopy
is the theory `h_n(X, A) = ω_nᴳ(K; C(A⁺ → X⁺))` on the pairs of `G`-spaces, `K` a compact Hausdorff pointed
`G`-space, over the continuous complex representations of `G`. The ring `A(G) ≅ ω₀ᴳ` acts by composition with
`f ∧ id`. The mapping cone of `G/U × (X, A)` is a model of the induced space `G₊ ∧_U Z`, `Z = C(A⁺ → X⁺)`. By
II(6.9) a stable `G`-map from this space is given by its restriction to `Z`, a stable `U`-map. For `y ∈ A(U)`
the action is the stable `G`-map which restricts to `y` on `Z`, followed by the inclusion of `Z`. The transfer
map of `G/K → G/U` is the stable `G`-map which restricts to `Z → U₊ ∧_K Z → G₊ ∧_K Z`, where the first map is
the transfer of the orbit `U/K` (the image of the inclusion of the origin of the tangent representation under
the isomorphism II(6.14)). For finite groups `Section10Families.lean` uses pointed `G`-spaces and the transfer
of `Section9StableTheories.lean`; the two transfers are not compared.

**IV(10.1), (10.2), p. 285, stable theories for compact Lie groups (other proof).** The book refers to II.8.
In Lean (10.1) follows from the fact that the elements of `ω₀` commute with all stable maps, and from (6.9)
for `K ∩ U = K ⊆ U`. (10.2) follows from the statement that the composite `Z → U₊ ∧_K Z → Z` of the transfer
of `U/K` with the action map is multiplication by `[U/K] ∈ A(U)`. For `Z = S⁰` this is the case `e(1)` of
IV(2.15), and the general case is reduced to it by the compatibility of the transfer with the product by
`id_Z`. The transfer of the orbit `U/K` is constructed with a choice of an embedding of the orbit, a
complement of the tangent space and a tube.

**IV(10.3), p. 286, stable theories for compact Lie groups (more general).** For stable equivariant homotopy
no condition on transfers or on additivity is needed. For an arbitrary stable homology or cohomology theory
`T`, graded over a group `A`, the theory on pairs is `T_{a+n}(C(A⁺ → X⁺))` for a fixed `a ∈ A`. It is a theory
on all pairs if `T` satisfies excision for the mapping cones of pairs; this condition and additivity are
hypotheses. The structure with transfers is constructed in all cases, and the condition that `y ∈ A(G)` acts
on `h(G/U × (X, A))` as its restriction to `A(U)` is proved.

**IV(10.1)–(10.3), stable cohomology theories for compact Lie groups (addition).** The book states the results
for homology theories. For cohomology the restriction is induced by `G/K → G/U` and the transfer `h^K → h^U`
by the transfer map; (10.1) is the statement that the map of `G/K → G/U` is linear over `A(U)`. The condition
on torsion in (10.3) is the one of `proposition_IV_10_3_cohomology_lie`. No cohomology theory which satisfies
the excision hypothesis is given as an example.

**IV(10.16), p. 290 (encoding).** `r_H` is the restriction `h_a(X) → h_a((G/H)⁺ ∧ X)`, followed by the inverse of the
isomorphism `h_a((G/H)⁺ ∧ (E₁⁺ ∧ X)) ≅ h_a((G/H)⁺ ∧ X)` and by the map to `h_a((G/H)⁺ ∧ (E ∧ X))`. It is natural in `X`
and commutes with the suspension isomorphisms.

**IV(10.17), p. 290 (other proof).** (i)–(iii) are deduced from the algebraic statements for `h_a(X)_(p)` through the
isomorphism `comparison_IV_10_16`. In (i) the target of `r_H` is itself local at `q(H, p)`, and `r_H` is the
localization map.

**IV(2.6) (restricted, more general).** For finite `G` and finite `G`-complexes `X`: `L(l_g) =
χ(X^g)`, where `X^g` is the fixed point set of the subgroup generated by `g`. The Lefschetz number
is formed with singular homology over an arbitrary field, and the Euler characteristic is read in
this field. The proof counts the cells which `l_g` carries to themselves; it does not pass to a
manifold.

**IV(2.7) (restricted, encoding).** For finite `G` and finite `G`-complexes. The class of `X` in
`A(G)` is the element with the marks `χ(X^H)`, equivalently the sum of `(-1)ⁿ [G/H]` over the cells
`G/H × Dⁿ`. `display_IV_2_7_homology` says that there is exactly one ring homomorphism
`A(G) → R(G)` with `χ_G(x) = ∑ (-1)ⁱ [Hᵢ(X; ℂ)]` for each `X` with class `x`; here the underlying
type of `G` lies in the lowest universe, as `ℂ` does. `display_IV_2_7_comparison` identifies the map
with the permutation representation homomorphism, over every field of characteristic zero in the
universe of `G`.

**IV(2.10) (restricted, encoding).** For finite `G`. The class `[S(V)]` is the element of `A(G)`
with the marks `χ(S(V)^H)`; it is unique, and its existence is proved from the congruences of (5.7),
through `(-1)^(dim V^f) = (-1)^(dim V) det f` for a linear map `f` of finite order. A `G`-complex
structure on `S(V)` is not constructed; if a finite `G`-complex `X` has `X^H ≃ S(V)^H` for all `H`,
then `[S(V)]` is the class of `X` (`display_IV_2_10_complex`, `V` in the universe of `G`). `S(V)` is
formed for orthogonal representations, and `e(V)` is defined for all real representations by
`φ_H(e(V)) = (-1)^(dim V^H)`. The homomorphism `ν` starts from the additive group of the real
representation ring.

**IV(2.6) for compact Lie groups (encoding, more general).** For compact `G`-ENRs, and from this for finite `G`-complexes.
The Lefschetz number is formed with singular homology over a field of characteristic zero in the
lowest universe, the Euler characteristic with integral Čech cohomology. `X` lies in the lowest
universe, and in `lemma_IV_2_6_lie` also `G`. The proof does not pass to a manifold: `l_g` is
homotopic to a translation of finite order with the same Euler characteristic of the fixed point
set.

**IV(2.7), (2.22) Exercise 5 for compact Lie groups (restricted, encoding).** These statements do not use the ring `A(G)`. They
say that `χ_G` respects the relation `χ(X^H) = χ(Y^H)` for all closed `H`, and carries disjoint
unions, products and the point to sums, products and `1`; the homomorphism on `A(G)` itself is
`display_IV_2_7_ring_lie`. `R(G)` is the ring of continuous finite-dimensional representations. `X` lies in the lowest
universe.

**IV(2.10) for compact Lie groups (restricted, encoding).** `e(V)` is the function `H ↦ 1 - χ(S(V)^H)` on the closed
subgroups; the unit `e(V)` of `A(G)` is in `display_IV_2_10_ring_lie`. `S(V)` is formed for orthogonal representations and is shown to
be a compact `G`-ENR; a `G`-complex structure is not constructed. `ν` takes values in the functions
with values `1` and `-1`.

**IV(2.7), (2.12), (2.22) Exercise 5 on the ring `A(G)`, compact Lie `G` (encoding, more general).** `R(G)` is the ring of the continuous
finite-dimensional complex representations. The library has `χ_G` over every topological field of
characteristic zero, and the homomorphism `A(G) → R(G/G₀; k)` over every field `k` of characteristic
zero. `G` and `k` lie in the lowest universe. The Euler characteristics are those of Čech
cohomology, and the representations are formed with singular homology.

**IV(2.10) on the ring `A(G)`, compact Lie `G` (encoding, more general).** `ν` is characterized by `ν(V) = 1 - [S(W)]` for each orthogonal
representation `W` isomorphic to `V`; `S(W)` is a compact `G`-ENR, and a `G`-complex structure is not
constructed. In the library `e(V)` (`LieBurnsideRing.representationUnit`) is defined for every
continuous real representation `V`, by its values `(-1)^(dim V^H)`.

**IV(2.11), p. 243 (encoding).** `ν` is the homomorphism `unitHom G` of (2.10), from the additive group of the
Grothendieck ring `repRing ℝ G` of the finite-dimensional real representations to the group of units of
`A(G)`, which is written additively. `theorem_IV_2_11_representations` states the result without the
representation ring: for each unit `u` of `A(G)` there is an orthogonal representation `V = ℝᵐ` of `G` with `u
= 1 - [S(V)]`, that is `φ_H(u) = 1 - χ(S(V)^H) = (-1)^(dim V^H)` for all subgroups `H`. As in (2.10) for
finite `G`, `[S(V)]` is the element of `A(G)` with the marks `χ(S(V)^H)`.

**IV(2.11), p. 243 (addition).** The book states the theorem without proof and refers to Tornehave [1984]. The
proof in the library is an induction on `|G|` which uses the congruences between the marks and elementary
group theory; it was not compared with the proof of Tornehave. If `G` has a central subgroup `ℤ/2 × ℤ/2`, then
each unit is the product of three units which come from the quotients by its subgroups of order 2. If `G` has
a normal subgroup `E ≅ ℤ/2 × ℤ/2` which is not central, then each unit is the product of a unit which comes
from a quotient and the unit `e(V)` of a representation `V` which is induced from the centralizer of `E`, a
subgroup of index 2. If `G` has no normal subgroup `ℤ/2 × ℤ/2`, then `G` has a cyclic subgroup of index at
most 2, and the congruence for the cyclic subgroups of `G` leaves, up to a unit which comes from a quotient,
only `1`, a unit for `|G| = 2`, and the unit `e(V)` of a 2-dimensional irreducible representation `V` of a
dihedral group.

**IV(2.11), p. 243, compact Lie groups (addition).** `theorem_IV_2_11_lie` is the statement for the ring
`A(G)` of compact Lie groups, which is defined by finite `G`-complexes, and the ring of continuous real
representations, for a finite 2-group `G` in the lowest universe. It follows from `theorem_IV_2_11`, since the
two Burnside rings of a finite group are isomorphic.

**IV(2.8), (2.9), p. 242 (encoding).** `R(G; ℚ)` is the Grothendieck ring `repRing ℚ G` of the
finite-dimensional rational representations with the relations `[V ⊕ W] = [V] + [W]`; since rational
representations of finite groups are semisimple, exact sequences give the same ring. `χ_G` is the ring
homomorphism `linearization ℚ G` of (2.8). `proposition_IV_2_9_representations` states the result without
Grothendieck rings: for each finite-dimensional rational representation `V` there are finite `G`-sets `S` and
`T` with `V ⊕ ℚ(S) ≅ ℚ(T)`; here the vector space `V` lies in the lowest universe.

**IV(2.9), p. 242 (addition).** The book refers to Ritter [1972], Segal [1972] and tom Dieck [1979]
for the proof. The proof in the library is an induction on `|G|`. A representation which is not faithful comes
from a quotient; if `G` has a normal subgroup `ℤ/p × ℤ/p`, a faithful irreducible representation is induced
from a proper subgroup, III (5.12); the remaining groups are given by III (5.11), and for them the class of a
faithful irreducible representation is a difference of two classes `[ℚ(G/H)]`.

**IV(2.9), p. 242 (more general).** `proposition_IV_2_9_lie` is stated for a compact Lie group `G`
whose group of components `G/G₀` is a `p`-group, with the homomorphism `A(G) → R(G/G₀; ℚ)` of the remark after
(2.7). For a finite `p`-group considered as a compact Lie group this is (2.9). The group `G` lies in the
lowest universe.

**Remark after IV(2.13) (more general).** The book gives the dimensions `|S^H|` and `|S/H|` for a
finite `G`-set. It is proved in addition that `ρ_H χ_G = χ_{WH} φ̃_H` holds for all closed `H` if and
only if `G` is a torus.

**IV(2.22) Exercise 6 (encoding, more general).** "The direct product of a torus and a finite cyclic
group" is `(Fin k → Circle) × Multiplicative (ZMod n)` with `n ≠ 0`, and isomorphisms are isomorphisms
of topological groups. The condition is already necessary for `χ_G` to be injective, over any field of
characteristic zero.

**IV(2.19), (2.20) (restricted, reading, encoding).** For finite `G`, with finite `G`-sets in place
of compact `G`-ENRs. The symbol `S^r` in (2.19) is read as the symmetric group `S_r`. The map
`X ↦ X^r` is not additive (`remark_IV_2_20`), so that a map which is "induced" by a construction
that is not additive in `X` is described as follows: a map between Burnside rings is polynomial if
its marks are rational polynomials in additive maps `A(G) → ℤ`; a polynomial map is determined by
its values on classes of `G`-sets, and the maps of (2.19) and (2.20) are the only polynomial maps in
the variable `X`, additive in `M`, with the given values.

**IV(2.21) (restricted, reading, encoding).** For finite `G`. The product `∘` is biadditive; `a * c`
and `a · b` are additive in `a` and polynomial in the second variable. The first argument `a` is an
arbitrary element of `A = ⨁ A(S_r)`, the second argument `c` of `*` is homogeneous. In the
definition of `X ⊛ Y`, `S_t ≀ S_r` acts on `{1, …, r} × {1, …, t}`, identified with `{1, …, rt}`
(p. 246). The identity `b * 1 = b` (p. 247) is stated for the element `1` of `A(S_1)`; for
`1 ∈ A(S_0)`, the unit of `∘`, the element `b * 1` lies in `A(S_0)` (`remark_IV_2_21_unit`). The
formula `(a₁ ∘ a₂) · b = (a₁ ∘ b) · (a₂ ∘ b)` is read as `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)`, the
product in `A(G)`. The identities are derived from the operations: an element of `A(S_r)` is
determined by its operations on the Burnside rings of all finite groups (`remark_IV_2_21_faithful`).

**IV(2.18) for compact Lie groups, p. 245 (more general).** The book has a finite normal subgroup `L`. The statement is
for a surjective homomorphism `Γ → G` of compact Lie groups with finite kernel, and for all compact ENRs. For infinite
`G` and `L = G` the assignment `X ↦ X/G` does not induce a map `A(G) → A(1)` (`remark_IV_2_18_lie`): the class of the
free orbit `G` is zero, and `χ(G/G) = 1`.

**IV(2.19), (2.20) for compact Lie groups, pp. 245–246 (reading).** The map `A(S_r) × A(G) → A(G)` is additive in the
first variable; the map `X ↦ X^r/Π` is a map of sets `A(G) → A(G)`.

**IV, p. 244 and (2.17), the isomorphisms `I_G` for compact Lie groups (reading).** The statements of
`Section2LieMore.lean` are formulated without the ring `ω₀ᴳ`: the relation `I_G(x) = [f]` is expressed by
degrees: `HasMarkDegrees x f` says that `deg f^H = φ_H(x)` for all closed subgroups `H`, `V^H ≠ 0`. The
element `x` is determined by `f`, and for finite `G` the relation is equivalent to `I_G(x) = [f]`
(`index_IV_2_lie`). The compatibility with (2.12), (2.13) and (2.17) is proved for this relation, in (2.17)
for closed subgroups of finite index as in (2.16). By `index_IV_2_stable_lie` the relation `HasMarkDegrees x
f` is equivalent to `I_G(x) = [f]` for each continuous `V` with all `V^H ≠ 0`; the statements on the rings
`ω₀ᴳ` are in `Section2StableLie.lean`.

**IV, p. 244, the maps of `ω₀ᴳ` for compact Lie groups (reading, encoding).** The maps are `[f] ↦ [f]`, with
`f` considered as a `K`-map, and `[f] ↦ [f^H]`, as for finite groups. `α` is a continuous homomorphism of
compact Lie groups, and `H` is a closed subgroup. `f^H` is a self-map of `S^U`, where `ι : U → V` identifies
the representation `U` of `WH` with `V^H`; `U` is then continuous.

**IV(2.17), p. 245, for compact Lie groups (encoding).** `K` is closed of finite index, as in (2.16). `m V =
Hom_K(G, V)` is described by the values at representatives of the right cosets, and `m f` by `y ↦ f ∘ y` on
functions `y : G → S^V`.

**IV, pp. 244–245, for compact Lie groups (more general).** The degrees of the three maps are given, and each
map is characterized by its values on representatives.

**IV(2.7), (2.8), (2.22) Exercise 5 and (10.18)–(10.21).** For a finite group,
linearization sends a finite `G`-set to its permutation representation. This linearization
is taken as the homomorphism `χ_G` of (2.7), and `display_IV_2_7` records that its complex
and rational characters agree. The character at `g` is the mark at the cyclic subgroup
generated by `g`. Cartan subgroups are defined topologically and reduce to cyclic
subgroups for finite groups. In (10.19) the slice theorem for conjugation gives finiteness
of the Cartan conjugacy classes of an arbitrary compact Lie group, including the
disconnected case. This version is confirmed by the maintainer.

**IV(10.20)–(10.21), splittings.** For (10.20) the complex representation ring of a finite group
is localized at `q(H,p)`, including `q(H,0)`, where `H₀ = H` and no regularity condition is
imposed. For (10.21) the splitting is proved for modules over this representation ring and in
degree zero for discrete `G`-sets. Vector bundles are functors from the action groupoid to
finite-dimensional complex vector spaces. The splitting is natural for pullback. For finite
`G`-sets a factor is nonzero precisely when the corresponding subgroup fixes a point. This
convention is confirmed by the maintainer.

**IV(10.21), compact spaces (finite group, degree zero).** For a finite group acting
continuously on a compact Hausdorff space, the splitting is proved for the split
Grothendieck ring of locally trivial complex equivariant bundles. Charts may have
different ranks. Square roots of a partition of unity and finite averaging realize each
bundle as a continuous equivariant retract of a product. Conversely, comparing nearby
idempotents gives local trivializations. These constructions give an equivalence of
categories and an isomorphism of K⁰ rings. For Mathlib vector bundles with a fixed model
fibre the equivariant embedding and retraction are also constructed on the given total
spaces, and continuous bundle maps are characterized. The splitting is natural under
continuous equivariant pullback. Homotopy invariance is proved, and the retract model is
identified with `DiscreteK` on finite discrete bases. This version is confirmed by the
maintainer.

**IV(10.21), the degrees `-n` (encoding).** `K_G^{-n}(X, A)` is defined as `K̃_G(Sⁿ ∧ X/A)`, the kernel of the
restriction to the base point, with `X/∅` the space `X` with a disjoint base point, and `Sⁿ` the one-point
compactification of `ℝⁿ` with trivial action. `K_G` is the group of equivariant retracts of product bundles,
which for compact Hausdorff spaces are all `G`-bundles. If `X` is compact Hausdorff and `A` is closed, then
`Sⁿ ∧ X/A` is compact Hausdorff.

**IV(10.21), the degrees `-n` (more general).** The splitting and its naturality hold for all pairs of
`G`-spaces, because they hold for all modules over `R(G)`. `K_G^0(X) ≅ K_G(X)` holds for all `G`-spaces `X`.
Homotopy invariance is for compact `X`.

**IV(10.21), the degrees `-n` (restricted).** `G` is finite. (10.21) states an isomorphism of rings, for
`K_G(X)`; for `n > 0` and for pairs the statement here is an isomorphism of modules over `A(G)`. For the
products between the degrees see `product_IV_10_21_integral`, and for the graded rings
`corollary_IV_10_21_graded`.

**IV(10.21), exact sequences (addition).** The book uses that `K_G` is a cohomology theory. The sequence is
proved for a compact Hausdorff `G`-space `X` and a closed `G`-subspace `A`, in the degrees `-n`, `n ≥ 0`, up
to `K_G^0(X) → K_G^0(A)`.

**IV(10.21), periodicity (addition).** The book uses that `K_G` is a cohomology theory with periodicity. The
product theorem `K_G(X) ⊗ K(S²) ≅ K_G(X × S²)` and the isomorphisms `K_G^{-n}(X, A) ≅ K_G^{-n-2}(X, A)` are
proved for a compact Hausdorff `G`-space `X` and a closed `G`-subspace `A`, with arbitrary action on `X` and
trivial action on `S²`. The isomorphisms are products with the Bott class; they are linear over `R(G)`,
natural, and commute with the connecting homomorphisms. The proof follows Atiyah's argument with an index
homomorphism `K_G(X × S²) → K_G(X)`, here constructed from the projections onto the homogeneous polynomials of
degree `m` in `L²(S³)` for large `m`; no clutching of bundles is used.

**IV(10.21), periodicity (restricted).** `G` is finite, and `X` is compact Hausdorff.

**IV(10.21), periodicity (encoding).** The product with the Bott class is stated as follows: the pullback of
the image of `y` along `(Sⁿ ∧ X/A) × S² → S² ∧ Sⁿ ∧ X/A ≅ Sⁿ⁺² ∧ X/A` is the external product of `y` and `b =
[H] - 1`. This pullback is injective, so the formula determines the image.

**IV(10.21), integral degrees (encoding).** `K_G^m(X, A)` is `K_G^{-|m|}(X, A)`: for `m > 0` this is the group
in the degree `m - 2m`. For `m ≥ 0` the connecting homomorphism `K_G^m(A) → K_G^{m+1}(X, A)` is the composite
of `K_G^{-m}(A) ≅ K_G^{-m-2}(A)` and the connecting homomorphism `K_G^{-m-2}(A) → K_G^{-m-1}(X, A)`.

**IV(10.21), integral degrees (restricted).** (10.21) states an isomorphism of rings, for `K_G(X)`. In a
single degree `m ≠ 0` and for pairs the statement `corollary_IV_10_21_integral` is an isomorphism of modules
over `A(G)`. For the sum `K_G^*(X)` of all degrees the statement `corollary_IV_10_21_graded` is an isomorphism
of graded rings. In degree zero and for `A = ∅` it is an isomorphism of rings, see
`corollary_IV_10_21_continuous`.

**IV, Section 10, p. 291, Thom isomorphism (addition).** The book cites G. Segal, *Equivariant K-theory*, for
the fact that `K_G` is part of a stable equivariant cohomology theory. The suspension isomorphisms `K̃_G(Y) ≅
K̃_G(S^V ∧ Y)` are proved for every complex representation `V` of a finite group `G`. They are the products
with a Bott class `b_V ∈ K̃_G(S^V)`; they are linear over `R(G)` and over `K_G(Y)`, and natural. The
restriction of `b_V` to the fixed point `0` is `λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`. For `V` without trivial direct
summand this is an element of the set of Euler classes of (10.22), Exercise 7. The proof follows Atiyah's
argument with an index homomorphism `K_G(X × P(V ⊕ ℂ)) → K_G(X)`, here constructed from the projections onto
the homogeneous polynomials of degree `m` in `L²` of the unit sphere of `V ⊕ ℂ` for large `m`.

**IV, Section 10, p. 291, Thom isomorphism (restricted).** `G` is finite, and `Y` is compact Hausdorff. The
statements for pairs and in the degrees `m ∈ ℤ` are for unitary representations; each complex representation
is isomorphic to a unitary one (`unitary_model_IV_10`). The stable theory is `stable_theory_IV_10`, see below.

**IV, Section 10, p. 291, Thom isomorphism (encoding).** The product with the Bott class is stated as follows:
the pullback of the image of `y` along `Y × S^V → S^V ∧ Y` is the external product `y × b_V`. This pullback is
injective, so the formula determines the image. The class `b_V` is chosen with the pullback `∑ᵢ (-1)ⁱ [Λⁱ V]
[Lᵢ]` to `P(V ⊕ ℂ)`, for the `i`-th power `Lᵢ` of the conjugate of the tautological line bundle, and with the
restriction zero to `∞`.

**IV, Section 10, p. 291, integral degrees (encoding).** `K̃_G^m(S^V ∧ X/A)` is `K̃_G(S^|m| ∧ S^V ∧ X/A)`, as
for `K_G^m(X, A)`. The Thom isomorphisms commute with the connecting homomorphisms and with the periodicity
isomorphisms, without signs for this order of the smash factors.

**IV, Section 10, p. 291, the stable theory (addition).** The book cites G. Segal, *Equivariant K-theory*, for
the fact that `K_G` is part of a stable equivariant cohomology theory. Here the theory is constructed for
finite groups, as an instance of the definition used for (II.6.8). The suspension isomorphisms for the complex
representations are the Thom isomorphisms. The proof that the Bott classes are multiplicative is by extension
of the group: `b_V × b_U = r b_{U ⊕ V}` with `r ∈ R(G)`, and the same holds for `G × ℤ/m`, where `ℤ/m` acts on
the representations by scalars. At `(g, ζ)` with `ζ` no eigenvalue of `g⁻¹` the Euler class `λ₋₁` does not
vanish, so the extension of `r` has the value `1` there. For `m = k|G| + 1` this holds for all `ζ ≠ 1`, hence
`r - 1` is divisible by `m` for all `k`, and `r = 1`. The same argument shows that `b_V` is natural for linear
isomorphisms and does not depend on the inner product.

**IV, Section 10, p. 291, the stable theory (restricted).** `G` is finite, and the theory is defined on
classes of pointed compact Hausdorff `G`-spaces. The product of the theory is not part of the definition of a
stable theory; the groups are modules over `R(G)`, and the suspension isomorphisms for complex representations
are linear over `R(G)`.

**IV, Section 10, p. 291, the stable theory (encoding).** The group in the degree `(r, m)`, `r ∈ R(G)`, `m ∈
ℤ`, is `K̃_G^m(X) = K̃_G(S^{|m|} ∧ X)`; it does not depend on `r`. The degree of a representation `V` is `(V,
0)` and not `(0, dim_ℝ V)`; the two choices differ by the periodicity isomorphisms. The suspension map
`K̃_G^m(X) → K̃_G^{m+1}(S¹ ∧ X)` is for `m < 0` the homeomorphism `Sⁿ ∧ S¹ ∧ X ≅ Sⁿ⁺¹ ∧ X` and contains for `m
≥ 0` in addition the periodicity isomorphism.

**IV(10.21), p. 291, for graded rings (restricted).** `G` is finite, `X` is a compact Hausdorff `G`-space, and
`G` and `X` have types in the same universe. For compact Lie groups see `corollary_IV_10_21_continuous` and
the statements on finitely generated modules.

**IV(10.21), p. 291, for graded rings (encoding).** `K_G^*(X)` is the direct sum of the groups `K_G^m(X)`, `m
∈ ℤ`. The elements of `A(G)` have degree zero, and the localizations of `K_G^*(X)` are graded by the images of
the localizations of the summands (`localization_IV_10_21_graded`). The isomorphism of rings is the canonical
map, and it is an isomorphism of graded rings since an element is homogeneous of degree `m` exactly if all its
components are.

**IV, Section 10, p. 291, the products (encoding).** The product in the degrees `-m`, `-n` is the external
product of `K_G(Sᵐ ∧ X)` and `K_G(Sⁿ ∧ Y)`, followed by the exchange of `X` and `Sⁿ`; the first `m`
coordinates of `Sᵐ⁺ⁿ` are those of the first factor. The groups of positive degree are identified with groups
of non-positive degree by periodicity, as in `definition_IV_10_21_integral`, and the products are extended
accordingly.

**IV, Section 10, p. 291, the signs (encoding).** The products are graded commutative with the sign
`(-1)^{mn}`. The periodicity isomorphisms and the Thom isomorphisms commute with products from both sides
without signs. The connecting homomorphisms are defined with the cone coordinate as the last coordinate of
`Sⁿ⁺¹`; so `δ(y · a) = y · δ(a)`, and `δ(a · y) = (-1)ⁿ δ(a) · y` for `y` of degree `n`.

**IV, Section 10, p. 291, the products (addition).** The products, the module structure of `K_G^*(X, A)`, the
periodicity as the multiplication by the unit `b ∈ K_G^{-2}(X)`, and the ring `K_G^*(pt) = R(G)[b, b⁻¹]` are
not mentioned on this page. The vanishing of `K_G^{-1}(pt)` is proved by a homotopy of clutching functions:
each automorphism of a finite-dimensional complex representation is joined to the identity by a path of
automorphisms.

**IV, Section 10, p. 291, and II.(9.16), Exercise 5, the transfer (addition).** Two homomorphisms `K̃_G^m(S⁺ ∧
X) → K̃_G^m(X)` for a finite `G`-set `S` are compared: the transfer of the stable theory, by collapse maps,
and the direct image of bundles `E ↦ ⨁ₛ E_{(s, x)}`. They agree. The library statement
`TopComb.EquivariantStable.pull_transfer_stableK` is for maps `S → T` and the fixed points of `T`.

**IV(10.22), Exercise 6, p. 292 (reading).** The action of `A(G)` which comes from the stability of the theory
is the action of `ω₀ᴳ` on every stable cohomology theory, composed with the isomorphism `A(G) ≅ ω₀ᴳ`. The
statement holds for the groups `K̃_G^m(X)`, `m ∈ ℤ`, of pointed compact Hausdorff `G`-spaces, and so also for
`K_G(X)`.

**IV(10.22), Exercise 6, p. 292 (addition).** For a pointed `G`-map `f : S^V → S^V` with `f^* b_V = r b_V` the
character of `r` at `g` is the degree of `f` on the fixed point set of `g`, if this set contains a non-zero
vector (`exercise_IV_10_22_6_character`).

**IV(10.22), Exercise 6, p. 292 (restricted).** For the statement with the stable action, `G` is a finite
group in the universe `Type 0`.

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

**IV(6.2), (6.3), p. 261 (reading).** Subgroups are closed, as in the book's convention; closedness
is a hypothesis.

**IV(6.2), p. 261 (encoding of the proof).** The normalizer of a closed connected subgroup is the
commutant of the orthogonal projection onto its Lie algebra under the adjoint representation, in
place of a point of the projective space of the exterior algebra.

**IV(6.3), p. 261 (more general in the library).** `finite_orbitType_centralizers` treats
centralizers of arbitrary subsets. The proof uses a faithful representation of `G` and the action by
conjugation on families of matrices, in place of the conjugation action of `G` on itself.

**IV(6.4), p. 261 (more general).** The number `j` serves all groups of dimension `d` with at most
`c` components. The proof does not use (6.5): it applies the commutator argument to the adjoint
representation.

**IV.6, p. 263 (more general).** The statement on exact sequences is for Hausdorff topological
groups; the homomorphisms need not be continuous. "Solvable" is also shown to agree with abstract
solvability.

**IV(6.7)(i), p. 263 (reading).** "Minimal normal subgroup" is taken among closed subgroups, and
`H_s` is shown to be the least one.

**IV(6.7)(iii), p. 263 (reading).** "Characteristic" refers to automorphisms of the topological
group.

**IV(6.7)(iv)-(vi), p. 263 (more general).** For closed subgroups of any topological group ((v): any
subgroups), with `H_s` the intersection of the closed derived series.

**IV(6.8), p. 264 (encoding of the proof).** Jordan's theorem is applied to the groups `N/K_0`,
whose dimensions and numbers of components are bounded, in place of an induction.

**Chapter IV, (6.13), p. 265 (reading).** "Chain of normal subgroups" is taken as printed: each `A_i` is
normal in `A`.

**Chapter IV, (6.13), p. 265 (more general).** The trivial group counts as a torus. A finite cyclic factor
`A_i/A_{i+1}` carries no condition on its topology, and `A` is not assumed to be closed. `G` need not be
connected; a maximal torus is a maximal compact connected commutative subgroup.

**IV(6.6), p. 263 (reading).** Subgroups are closed. The rank of a closed subgroup is the dimension
of a maximal torus, `lieRank`.

**IV(6.6), p. 263 (encoding of the proof).** The book refers to the literature. Here the theorem
follows from (6.2) and (6.10): a closed connected subgroup of maximal rank is the identity component
of its normalizer. `G` need not be connected.

**IV(6.9), IV(6.12), pp. 264-265 (reading).** Subgroups are closed. The statements include that the
indices are finite.

**IV(6.9), pp. 264-266 (encoding of the proof).** (6.5) is not used. The bound for `|WH|` with `H`
and `WH` finite depends only on `|G/G_0|` and `dim G` (`theorem_IV_6_9_finite`), so the case of a
closed subgroup `H` follows in one step from the groups `N(H_0)/H_0`, without an induction. In the
finite case the estimate of the group `U` through the centre of `ZU` is replaced by an estimate of
the exponent of `ZH`.

**IV(6.9), p. 265 (encoding of the proof).** The bound `a(G/G_0, dim G)` of the book is stated for all `G`
with `|G/G_0| ≤ k` and `dim G ≤ d`, for given numbers `k` and `d` (`theorem_IV_6_9_bddAbove_uniform`). The
finiteness theorem (6.5) is not used: the number of components of `N(H_0)` is bounded through the adjoint
representation in `O(dim G)`. There is also a bound for a single group `G` (`theorem_IV_6_9_bddAbove`).

**IV(6.14), p. 266 (encoding).** "Depending only on `|G/G_0|` and `dim G`" means: `c` is a function
of these two numbers. The function is `k (k (3^d)!)^d + 1` for `k = |G/G_0|`, `d = dim G`.

**IV(6.14), p. 266 (encoding of the proof).** The bound for centres of semisimple groups is not
used. A central element `a` in a maximal torus `T` satisfies `a^|NT/T| = 1` if the centre is finite,
and `|NT/T|` is bounded by the action of `NT` on the elements `t` of `T` with `t^3 = 1`.

**IV(6.15), p. 266 (encoding).** "Exponent `n`" means: `k C(G)` lies in the image of `A(G)` if and
only if `n` divides `k`. That the least common multiple `n` exists is part of the statement.

**IV(7.6): the bijection (encoding).** The bijection is stated on the conjugacy classes `(P)` with
`[P, P] = P`, sending `(P)` to the idempotent with `φ_H = 1` exactly when `(H_s) = (P)`.
"Indecomposable" is: nonzero, and every idempotent `e'` with `e' e = e'` is `0` or `e`. This
encoding is confirmed by the maintainer.

**IV(5.11), Exercise 1, p. 259 (reading).** Subgroups are closed. The list is stated as: every closed
subgroup of `SO(3)` is conjugate to exactly one group of the list.

**IV(5.11), Exercise 1, p. 259 (encoding).** The groups of the list are given by names
(`StandardSubgroup`) and fixed subgroups of `SO(3)` in the matrix group: `SO(2)` and `O(2)` are the
rotations which fix, respectively preserve, the last coordinate axis, and the polyhedral groups are
the rotations which preserve the vertices of a tetrahedron, an octahedron and an icosahedron.

**IV(5.11), Exercise 1, p. 259 (reading).** The equalities `N D_2 = S(4)`, `N S(4) = S(4)` hold for the
chosen subgroups. `N A(4) = S(4)` is stated up to conjugation, since the vertices of the chosen
tetrahedron are not in the position which belongs to the chosen octahedron. The printed equality
`N A(5) = N A(5)` is read as `N A(5) = A(5)`.

**IV(5.11), Exercise 2, p. 259 (encoding).** `C(G)` is the ring of the locally constant functions
`φ(G) → ℤ`. The classes in `φ(SO(3))` are given by the names `WeylSubgroup`, and
`exercise_IV_5_11_2_classes` shows that every class has exactly one name.

**IV(5.11), Exercise 2, p. 259 (reading).** The condition `n ≠ 2` in (ii) means `n ≥ 3`, since the
groups `D_n` of the list have `n ≥ 2`. Item (i) states that there is no congruence for these groups;
it is contained in the equivalence.

**IV(5.11), Exercise 2, p. 260 (more general in the library).** `eventually_apply_dihedral_eq` treats
all sequences `n_i → ∞` in place of `2^j n`. The limit is stated as equality for all large `j`.

**IV(5.11), Exercise 3, p. 260 (encoding).** The irreducible representation of dimension `2n + 1`
enters through its character `1 + 2 Σ_{k=1}^{n} cos(kθ)` on a rotation by `θ`
(`HasIrreducibleCharacter`).

**IV(5.11), Exercise 3, p. 260 (reading).** The entries for the tetrahedral, octahedral and
icosahedral groups are stated for the finite subgroups with pole types `(2, 3, 3)`, `(2, 3, 4)` and
`(2, 3, 5)`.

**IV(5.11), Exercise 3, p. 260 (reading).** In the row of the dihedral groups `(−½)^n` is read as `(−1)^n/2`: the dimension is
`k + 1/2 + (−1)^n/2`.

**IV(5.11), Exercise 4, p. 260 (encoding).** The idempotents are listed together with `0` and `1`, and
their number is `2³`; hence the elements of the list are different.

**IV(5.11), Exercise 4, p. 260 (reading).** Perfect subgroups are closed and equal to the closure of
their commutator subgroup (p. 263). In `SO(3)` these are the closed subgroups which are perfect as
abstract groups (`isPerfect_iff_exists_conj`).

**IV(5.11), Exercise 5, p. 260 (more general in the library).** `mark_unitHom_mul` gives a relation for
all units in the image of (2.10): the product of the values at `A(5)`, `S(4)`, `D_4` and `D_5` is `1`.

**IV(7.9), Exercise 1, p. 270 (reading).** Subgroups are closed, and `P` is perfect if it is the
closure of its commutator subgroup (p. 263).

**IV(7.9), Exercise 1, p. 270 (more general).** `G` is a Hausdorff topological group; compactness
follows. If `F/F'` is solvable, then the number of perfect subgroups is finite, not only the number
of their conjugacy classes; otherwise the orders of the finite perfect subgroups are not bounded.

**IV(8.14), Exercise 2, p. 278 (more general in the library).** `IsGENR.pullback` treats the
pullback over any Hausdorff homogeneous space, and the `G`-ENRs need not be compact.

**IV(8.14), Exercise 3, p. 278 (encoding).** `G` is a finite group in the universe `Type 0`. The orbits `G/H`
are represented by their subgroups `H`. For compact Lie
groups see `exercise_IV_8_14_3_lie`.

**IV(8.1)–(8.3) for compact Lie groups (encoding).** The objects of `TopComb.RetractSpans G` are the closed
subgroups `H` in place of the orbits `G/H`. The composition is defined by (8.3), where the steps (3) and (4)
are written as the induction to `U(G; G ×_{H₂} (G/H₁ × G/H₃))` followed by the map `[g, (x, y)] ↦ (g x, g y)`.
The description (8.2) by the pullback holds for all representatives which are compact `G`-ENRs, not only for
suitable ones. For (8.4)–(8.13) see the next paragraphs.

**IV(8.4)–(8.13) for compact Lie groups (encoding).** The groups lie in `Type 0`, as in (8.1)–(8.3) for
compact Lie groups. The equivalence of diagrams in (8.4) is the relation of the book, an isomorphism `G/L ≅
G/L'` which makes the diagram commutative up to `G`-homotopy. `π₀ Or(G)` is the quotient of the orbit category
by `G`-homotopy (`TopComb.HomotopyOrbitCat`). The isomorphism of categories in (8.8) is given by a functor to
the opposite category which is the identity on objects, with the two equalities of functors; the equivalence
of categories is `RetractSpans.dualEquivalence` in the library.

**IV §8, pp. 274–275, Mackey functors for compact Lie groups (encoding).** `TopComb.OrbitMackeyFunctor G R` is
the category of additive functors `Ω(G)ᵒᵖ ⥤+ ModuleCat R` for a commutative ring `R`. The remark of the book
that `R`-Mod can be replaced by any abelian category is formalized in `Section8AbelianMackey.lean`, see the
next paragraph. The finite case in `Section8.lean` uses bifunctors on finite `G`-sets
(`TopComb.MackeyFunctor`) instead.

**IV §8, p. 274, Mackey functors with values in an abelian category (more general, encoding).**
`TopComb.OrbitMackeyFunctorIn G 𝒜` is the category of additive functors `Ω(G)ᵒᵖ ⥤+ 𝒜` for a preadditive
category `𝒜`; abelian categories are a special case, and are assumed only where kernels and cokernels are
used. For `𝒜 = ModuleCat R` it is by definition the category `TopComb.OrbitMackeyFunctor G R`. Since `M(G/H)`
is an object without elements, the pairing of (8.12) is stated in two forms: as the homomorphism of rings
`U(G; G/H) → End(M(G/H))`, `x ↦ M(δ(x))`, with the relations (8.9) as equalities of morphisms, and as the
structure of a `U`-module on the Mackey functor of abelian groups `Hom(A, M(-))` for every object `A` of `𝒜`.
Pairings and Green functors with values in `𝒜`, for which a tensor product on `𝒜` is needed, are not
considered; the book has no statement on them.

**IV(8.10), p. 275, the functor `U` on morphisms (encoding).** The book considers `U(G; G/H)` as the set of
morphisms from `G/G` to `G/H`, and `U(G; G/H × G/K)` as the set of morphisms from `G/K` to `G/H`. In the
library `U(G; G/H)` is identified with the morphisms from `G/H` to `G/G`, and `U` acts by composition in
`Ω(G)`. The two descriptions correspond to each other by the duality (8.8), and on the basic morphisms both
give the pullback `β^*` and the composition `α_*`.

**IV(8.10), p. 276 (reading).** In the description of `α_*` by spaces the book writes `α : G/L → G/K` with
`α(eL) = uH`; the statement is for `α : G/L → G/H`.

**IV(8.11) for compact Lie groups (encoding).** The multiplication of `CategoryTheory.End` is `u * v`, first
`v` and then `u`. It is proved that `δ(x y)` is the composite of `δ(x)` and `δ(y)` in both orders, so that `δ`
is a homomorphism of rings for both conventions.

**IV(8.12), (8.13) for compact Lie groups (more general).** The action of `U(G; G/H)` on `M(G/H)` and the
homomorphism `h` are also treated for functors with values in the category of `R`-modules. `h` commutes with
the homomorphisms of all morphisms of `Ω(G)`. For values in the category of abelian groups `h` is the only
natural transformation of Green functors from `U` (`proposition_IV_8_13_universal_lie`), which makes the word
"universal" of p. 275 precise.

**IV(8.14), Exercise 3, for compact Lie groups (encoding).** The quotient category is expressed by the functor
`TopComb.RetractSpans.toStable G`, which is additive, the identity on objects and surjective on morphisms. The
morphisms which are mapped to zero are described in `exercise_IV_8_14_3_kernel_lie`: under `U(G; G/H × G/K) ≅
U(H; G/K)` they are the combinations of the classes of the `H`-maps `H/L → G/K` with infinite `N_H L/L`.

**IV(8.14), Exercise 3, for compact Lie groups (more general).** For a finite group the functor is bijective on
morphisms (`exercise_IV_8_14_3_finite_lie`), in accordance with `exercise_IV_8_14_3`. The category
`TopComb.RetractSpans G` for finite `G` is built from compact `G`-ENRs and `TopComb.OrbitSpans G` from finite
`G`-sets; a comparison of the two categories is not stated.

**IV(8.14), Exercise 3, p. 278 (more general).** For finite `G` the functor from the induction category is bijective on
morphisms, so the quotient category is the induction category itself and the kernel is zero. The same holds for the
category of all finite `G`-sets, where the functor sends the span `S ← Z → T` to the transfer of `Z → S` followed by the
map `Z⁺ → T⁺`.

**IV(8.14), Exercise 4, p. 278 (restricted).** `G` and `H` are finite groups, and the finite
`(G, H)`-complexes with free right action of `H` are finite `(G, H)`-sets. Compact Lie
groups and the description by compact `(G, H)`-ENRs are in `Section8ExercisesLie.lean`.

**IV(8.14), Exercise 4, p. 278 (encoding).** `U(G, H)` is the subgroup of the classes with free action of `H` in the
group `U'(G × H)` of compact `(G × H)`-ENRs; it has the universal property for finite `(G, H)`-complexes.

**IV(8.14), Exercises 5 and 6, p. 278 (restricted).** The objects of `Ω` are the finite groups. The
name global Mackey functor is explained by the factorization of the basis elements of `U(G, H)`
into an induction morphism and a restriction morphism. Compact Lie groups are treated in
`Section8ExercisesLie.lean`.

**IV(8.14), Exercise 7, p. 279 (restricted).** The objects of `Ω` are the finite groups in `Type 0`, and `E` is a finite
`(G, H)`-set with free right action of `H`, as in Exercises 4–6.

**IV(8.14), Exercise 7, p. 279 (encoding).** `R(G)` is the Grothendieck group of the finite dimensional complex
representations for direct sums. `K_G(E/H)` is the Grothendieck group of `G`-vector bundles over the finite discrete
`G`-space `E/H`.

**IV(8.14), Exercise 7, p. 279 (reading).** The transfer `K_G(E/H) → R(G)` of the finite covering `E/H → Point` is the
direct image of bundles: a bundle is sent to the representation of `G` on its space of sections.

**IV(8.14), Exercise 7, p. 279 (more general).** The functor is constructed over an arbitrary field in the library
(`BisetSections.globalRepresentationRing`).

**IV(10.22), Exercises 1, 2, 5, 6 and 9, pp. 292–293 (restricted).** For finite `G`. In Exercise 6 the
statements `exercise_IV_10_22_6` and `exercise_IV_10_22_6_unique` are for discrete `G`-sets `X` and the action
by restriction and transfer; for compact Hausdorff `G`-spaces and the action which comes from the stability of
the theory see `exercise_IV_10_22_6_stable`.

**IV(10.22), Exercise 3, p. 292 (restricted).** `G` is a finite group in the universe `Type 0`. The group `ω₀ᴳ[F₁, F₂]`
is `ω₀ᴳ(E ∧ S⁰)` for the theory `ω_*ᴳ` of the library, and `ω₀ᴳ(S⁰) ≅ A(G)` is II.(8.4).

**IV(10.22), Exercise 3, p. 292 (more general).** The isomorphism is described: `ω₀ᴳ(E₁⁺) → ω₀ᴳ ≅ A(G)` is injective
with image `A(G; F₁)`, and the class of `x ∈ A(G; F₁)` corresponds to the image of the element of `ω₀ᴳ(E₁⁺)` with index
`x`.

**IV(10.22), Exercise 5, p. 292 (reading).** The relative term is the quotient by the transfers from
proper subgroups.

**IV(10.22), Exercise 8, p. 292 (reading).** The second isomorphism is stated with the hypothesis that `p` does not divide the
order `m` of the cyclic group; it holds if and only if this is so.

**IV(10.22), Exercise 10 (more general).** The book has finite `G`-complexes. The isomorphism is proved for
all compact Hausdorff `G`-spaces, and finite `G`-complexes are a corollary. The proof uses neither periodicity
nor an induction over cells: elements of `K_G(X)` are transferred from the products of `X` with finite
`G`-sets, and the restriction `K_C(X) → K_C(X^C)` is an isomorphism after inversion of the Euler classes.

**IV(10.22), Exercise 10 (reading).** The order `m` of `G` is inverted on both sides, as in the case of finite
`G`-sets. For `C = 1` the factor is `K(X)^G`, on which multiplication by `m` is in general not bijective; see
`exercise_IV_10_22_10_order`.

**IV(10.22), Exercise 10 (encoding).** `K_G` is the group of equivariant retracts of product bundles, which
for compact Hausdorff spaces are all `G`-bundles, and `K(Y) = ComplexK Y` is the case of the trivial group.
For compact `Y` in the lowest universe it is identified with the K-theory ring of families of projection
matrices. The invariants under `WC` are the invariants under the normalizer `NC`, on which `C` acts trivially.
The isomorphism is one of modules over `ℤ[m⁻¹]`; it is induced by a homomorphism of rings.

**IV(10.20), p. 291, compact Lie groups (restricted; the condition is necessary).** For infinite `G` the
statement is proved under the condition that the Weyl group of `H_p` is finite. This holds if `NH/H` is finite
of order prime to `p`, and every ideal `q(H, p)` is given by such a subgroup `H`. Without a condition:
`R(G)_{q(H, p)} ≠ 0` if and only if `q(H, p) = q(S, p)` for a `p`-regular Cartan subgroup `S`
(`proposition_IV_10_20_general_lie`). For `H = 1` in an infinite group `G`, the localization is nonzero, but
`H_p = 1` is not a Cartan subgroup, since `NH/H = G` is infinite. It is not sufficient that `NH/H` is finite:
let `H` be generated by a reflection in `O(2)` and `p = 2`; then `|NH/H| = 2`.

**IV(10.20), `q(H, 0)` (restricted, addition).** If `NH/H` is finite, then `R(G)_{q(H, 0)} ≠ 0` if and only if
`H` is a Cartan subgroup (`proposition_IV_10_20_zero_lie`).

**IV(10.20), (10.21), the subgroup `H_p` (encoding).** `H_p` is the intersection of the normal subgroups of
`H` whose index is a power of `p`; the subgroups are not assumed to be closed. It is proved that `H_p` is
closed and has `p`-power index.

**IV(10.20), (10.21), the module structure (encoding).** `R(G)` is the Grothendieck ring of the continuous
finite-dimensional complex representations. `R(G)` and `K_G(X)` are algebras over `A(G)` by the equivariant
Euler characteristic `χ_G : A(G) → R(G)`.

**IV(10.21), p. 291, compact Lie groups (restricted, encoding).** The statement is proved in degree zero.
`K_G(X)` is the Grothendieck ring of the equivariant retracts of the product bundles `X × V`, where `V` is a
continuous representation. For a compact Hausdorff space `X` its additive group is isomorphic to the
Grothendieck group of all complex `G`-vector bundles over `X` (`equivariantK_IV_10_lie`); this uses that each
such bundle is a retract of a product bundle (G. Segal, *Equivariant K-theory*, Proposition 2.4). The product
is the tensor product of the presented bundles. The library has no tensor product of general `G`-vector
bundles, so the comparison is stated for the groups.

**IV(10.21), compact Lie groups (more general).** The isomorphism holds for the retracts of product bundles
over all `G`-spaces and for all modules over `R(G)` (`corollary_IV_10_21_module_lie`).

**IV(10.21), nonzero factors, compact Lie groups (addition).** For finite `G` a factor is nonzero if and only
if `S` has a fixed point (`corollary_IV_10_21_factor`, finite `G`-sets). For infinite `G` a fixed point is
sufficient, but not necessary: for the free orbit `X = G` the localization at `q(S, p) = q(1, p)` is nonzero
for a suitable `p`-regular Cartan subgroup `S`, and `S` has no fixed point (`example_IV_10_21_factor_lie`).

**IV §10, compact Lie groups (restricted).** `G` is a group in the lowest universe, as in the other statements
on `A(G)`.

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
  `G`-sets, morphisms `A(G; S × T)`, preadditive), in the library; for compact Lie groups
  `TopComb.RetractSpans G`.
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
(2.10), (2.11) Theorem 1,
(2.12) Theorem and the first
part of (2.12) (Montgomery–Zippin, Myers–Steenrod, space forms, symmetric spaces: not planned);
(6.16) (a remark on other constructions of
classifying spaces for families).

Chapter I, Sections 7–11. All numbered items are covered, as described above.

### Chapter II


Chapter II, Sections 3–5, open items:

* II §4: (4.14), quoted from Löffler (not planned); for compact Lie groups of positive dimension the obstruction class (4.2) in
  `𝔥ⁿ_{WH}` for infinite `WH` (the group is zero) and the maps `[X, Y]_G → [ΣⁿσX, ΣⁿσY]⁰_G` of pp. 129–130 with the congruences on
  `[X, Y]_G`.
* II §5: (5.1)–(5.7) for compact Lie groups of positive dimension.

Chapter II, Sections 6–10, open items:

* II §9: an ordinary theory for every coefficient system of an infinite topological group (p. 161, cited there); additive
  homology theories on `G`-complexes of infinite dimension, and additive cohomology theories on complexes with infinitely many
  cells, for infinite `G`.
* II §8: the differentials of the spectral sequence of (8.3); Exercise 4 of (8.13) for bundles or fibrations without compact structure group over pairs `(Y, B)` of compact ENRs which are not
  obtained by adding finitely many cells.
* II §10, for compact Lie groups: finite `G`-complexes on linear spheres in (10.2), with the map
  `J(G, 𝔏) → J(G, 𝔥)` of (10.8); that the join of two homotopy representations has the `G`-homotopy type of a
  `G`-complex with the dimension condition (iv); the surjectivity in (10.27); that `Pic(G)` is the whole Picard
  group of `A(G)`.

### Chapter III

* III §3, p. 193: module theories over a general multiplicative theory. The page describes this setting without a
  numbered statement; its particular instance, the stable theories over stable cohomotopy, is formalized.

* III(1.9), and `EG` as a model of `EK`, for subgroups `K` for which `G → G/K` is not known to be a numerable bundle.
* III §1, p. 182: the products for excisive pairs and the relative products of `H*_G` under convergence; associativity
  and commutativity of these products.
* III §1, p. 183: `H*(BSO(3); ℤ)` and `H*_{SO(3)}(S²; ℤ)`; the existence of `y` for further groups by name, for example
  `Sp(m)`.
* the left side of III(4.34) for a nontrivial action of `G` on `X^C` if `H*(X^C)` is nonzero in infinitely many degrees, does not
  lift to `H*_G(X^C)` and is not projective over `𝔽₂[G/C]`; the Euler class in
  (4.40) for tori acting on spaces which are not complexes.

* III(6.16), the theorem of Oliver, which the book cites, that an action of a compact Lie group on a Euclidean space has a
  contractible orbit space.

### Chapter IV

Chapter IV, open items:

* IV §1, for compact Lie groups of positive dimension: a finite `Γ`-CW structure on the restriction of `G/K` along
  `φ : Γ → G`, and on `G/H × G/K` with the diagonal action; (1.10), (1.22) and (1.24) are proved with compact `G`-ENRs in
  place of these structures.
* IV §7, p. 269: the theorem of Oliver, which the book cites, that each idempotent of `A(G)` is the difference of two
  idempotents `[X]`.
* IV(6.5).
* IV(8.14), Exercise 7, for compact Lie groups.
* IV(10.21) for compact Lie groups in the degrees `≠ 0`, and the tensor product of `G`-vector bundles which are not given as
  retracts of product bundles.
* IV §10, p. 291, for finite groups: (10.3), (10.16) and (10.17) for `K_G`, which need `K_G` on infinite complexes.

IV §10: from p. 289 to (10.17) the book assumes that `G` is finite, so (10.16), (10.17) and Exercises 3 and 4
of (10.22), which use them, are not open items; Exercise 10 contains the order of `G`.

## Building and checking

```bash
scripts/verify.sh
```

## License and authorship

Apache 2.0 (see `LICENSE`). The Lean code was written by AI coding agents under the direction of
Florian Frick.
