# Introduction to Compact Transformation Groups

> G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
> Academic Press, New York and London, 1972; Library of Congress Catalog Card Number 75-180794.

Results of Chapters 0–III of the book, stated in the book's form and named by its numbering with
Roman chapter numerals (`theorem_III_5_1` is Theorem III.5.1); the proofs are in the shared
library. The formalization covers topological groups and the Haar integral (Chapter 0, Sections 1,
3 and 6), group actions, orbit spaces and homogeneous spaces (Chapter I, Sections 1–4), twisted
products, tubes and slices (Chapter II, Sections 2–4), and the homological theory of finite group
actions on simplicial complexes (Chapter III, Sections 1–5): regular `G`-complexes, the transfer,
the Smith sequences, Floyd's theorems, Smith's theorems on homology spheres and disks, and acyclic
orbit spaces, with their topological forms in singular homology and the fixed-point theorem for
`p`-groups. Of the 165 numbered results of Chapters 0–III, 60 are formalized; the rest is listed
under "Not formalized". The transfer is stated for coefficients in a commutative ring, and two
statements on p. 117 are formalized in a precise reading, as explained under "Differences from
the book". Page numbers are those of the 1972 edition.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`CompactTransformationGroups`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

### Chapter 0

Chapter 0: 24 of 41 numbered results.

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
| Lemma 0.6.1, `Aut T` is discrete | `lemma_0_6_1` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.2, the Weyl group is finite | `corollary_0_6_2` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Theorem 0.6.4, conjugation into a maximal torus | `theorem_0_6_4` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.5, maximal tori are conjugate | `corollary_0_6_5` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.6 | `corollary_0_6_6` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |
| Corollary 0.6.7 | `corollary_0_6_7` | [`Chapter0Section6.lean`](CompactTransformationGroups/Chapter0Section6.lean) |

**Not formalized:**

* Sections 0.2, 0.4 and 0.5 (results 0.2.1–0.2.4: the exponential map and the classical matrix
  groups; 0.4.1–0.4.5: approximation by representations; 0.5.1–0.5.4: compact Lie groups as closed
  subgroups of orthogonal groups, connected abelian Lie groups): they rest on the approximation of
  compact groups by representations, of Peter–Weyl type, and on compact Lie groups as matrix groups,
  which the library does not provide.
* Proposition 0.6.3 (`χ(G/N(T)) = 1` and `χ(G/T) = |W|`): it needs Euler characteristics of
  compact manifolds and a Lefschetz-type fixed-point count, which the library does not have.
* Corollary 0.6.8 and Theorems 0.6.9, 0.6.10 (the centralizer of a torus, compact connected Lie
  groups as finite central quotients, compactness of the universal covering group in the semisimple
  case): they need the structure theory of compact Lie groups (roots and the fundamental group),
  which is not formalized.

### Chapter I

Chapter I: 13 of 21 numbered results.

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

Chapter II: 12 of 53 numbered results, and Definition II.4.1 (`TopComb.IsSlice`, see
"Definitions").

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

**Not formalized:**

* Section II.1 and results II.2.4–II.2.8 (principal bundles, bundles with structure group and
  associated bundles): bundles with structure group are not formalized in the library.
* Section II.5 (the existence of tubes, with the slice theorem II.5.4): it needs a faithful
  orthogonal representation of a compact Lie group and a representation with a prescribed isotropy
  group (Theorems 0.5.1 and 0.5.2), which are not formalized; it is planned as the next part of
  this formalization.
* Sections II.6–II.10 (orbit paths, covering homotopy, conical neighborhoods, the classification
  of `G`-spaces with one orbit type, equivariant embeddings): they rest on the slice theorem, and
  Sections II.9 and II.10 also on covering dimension, which is in neither Mathlib nor the library.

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
linear isomorphism to `EuclideanSpace ℝ (Fin n)` that makes every `π(g)` preserve the inner
product; "completely reducible" means that the `ℝ[G]`-module is spanned by an independent family
of simple submodules. In Theorem I.2.3, `ρ : G →* GL(n, ℝ)` is a continuous homomorphism.

**Compact-open topologies.** The compact-open topology on `Homeo_G(G/H)` (Corollary I.4.3) and on
`Aut T` (Lemma 0.6.1) is the subspace topology of the space of continuous maps `C(X, X)` with the
compact-open topology: Corollary I.4.3 states the isomorphism `N(H)/H ≅ Homeo_G(G/H)` together
with the fact that its composite with `Homeo_G(G/H) → C(G/H, G/H)` is a topological embedding,
and Lemma 0.6.1 states that the image of `T ≃ₜ* T` in `C(T, T)` is discrete.

**Lie groups.** Section 0.6 uses Mathlib's model of a Lie group: a group with a chosen smooth
structure `LieGroup I ∞ G` modelled on a finite-dimensional real space, while the book treats
being a Lie group as a property of the topological group (p. 23). Such a group is Hausdorff and a
topological group, so the standing assumptions hold. Tori and maximal tori are TauCeti's
`IsTorus` (a compact connected commutative subgroup) and `IsMaximalTorus`.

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

## Beyond the numbered results

| Result | Lean | File |
| --- | --- | --- |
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
library modules listed in `lib/README.md` under "Compact transformation groups" and "Simplicial
`G`-complexes and Smith theory", which build on TauCeti's balanced products, Haar measures,
compact representations, maximal tori, ordered simplicial chains, realizations, subdivisions and
the comparison of simplicial with singular homology, and on the vendored PaperLib's equivariant
maps and simplicial quotients.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
and the audit file of each module (`AuditChapter0.lean`, `AuditChapter0Section6.lean`,
`AuditChapterI.lean`, `AuditChapterII.lean`, `AuditChapterIIISection1.lean` …
`AuditChapterIIISection5.lean`, `AuditChapterIIITopologicalForms.lean`: the statement of every
result and a `#print axioms` guard for each), and replays the modules of this package through
Lean's kernel with `leanchecker`. [`verification.log`](verification.log) is the output of a run.

## Layout

```
CompactTransformationGroups/Chapter0.lean                    Chapter 0, Sections 1 and 3
CompactTransformationGroups/Chapter0Section6.lean            Chapter 0, Section 6: maximal tori
CompactTransformationGroups/ChapterI.lean                    Chapter I, Sections 1–4
CompactTransformationGroups/ChapterII.lean                   Chapter II, Sections 2–4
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
