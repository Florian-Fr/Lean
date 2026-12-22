# TopComb: the shared Lean library

`TopComb` is the shared Lean 4 / Mathlib library of the formalizations in this repository. It holds
the methods, results and definitions that are not specific to one paper: equivariant topology and
Tverberg-type theory, PL topology, obstruction theory, convex and metric geometry, simplicial
complexes and fair division.

Much of it is the general part of the formalization of arXiv:2612.02152 (Blagojević, Frick,
Sadovek, *The admissible-prescribable conjecture*, `papers/2612.02152`). That paper's own theorems,
the model of `hocolim(G)` of its Theorem 1.3 and their proofs are in its package, which requires
this library.

* Lake package `topcomb` (this directory), library `TopComb`, namespace `TopComb`;
* Lean `v4.36.0`, Mathlib `fc4f59e5`, [TauCeti](https://github.com/TauCetiProject/TauCeti)
  `d91980bd` (the revisions used by `google-deepmind/formal-papers`);
* 3,275 modules, about 789,000 lines, plus 199 vendored PaperLib modules;
* one vendored TopCombDG module (from DifferentialGeometry) for equivariant triangulations;
* no `sorry`, no `axiom`: every result depends only on `propext`, `Classical.choice` and
  `Quot.sound` (the files `Audit/*.lean` check the main results; `scripts/verify.sh` replays every
  module through Lean's kernel).

## Contents

Paths are relative to `TopComb/`. A statement from the literature that the parts from
arXiv:2612.02152 first took as an input is a `Prop` named `…Statement`, and a theorem with a
descriptive name proves it (`PorStatement`, `exists_dense_occurs_of_colorful`). The former names
`…Input` (`PorInput`, `porInput`) are deprecated aliases; `MWInput` and `MWPosInput` keep theirs.

### Equivariant maps and the basic spaces

* `Basic/Defs.lean`: the basic definitions. The action `tupAct` of `𝔖_r` on `r`-tuples,
  `𝔖_r`-maps `IsSrMap`, the representation `W r d = W_r^{⊕d}` and its sphere `SW r d`, supports
  `supp`, the simplex `Simplex N = Δ_N`, the deleted product `X r N k = (sk_k Δ_N)^{×r}_Δ`, the
  deleted join `J r N = (Δ_N)^{*r}_Δ`, `Cone`, `Join`, geometric realizations `Realization`, and
  the statements `OzaydinStatement` and `AKSStatement`. It imports only the parts of Mathlib it
  uses (1,434 of its 8,713 modules), as do `Basic/Continuity.lean` and
  `LinAlg/GeneralPosition.lean`; a file that needs more of Mathlib imports it explicitly.
* `Basic/`: `Action.lean` (lemmas on `tupAct`, `IsSrMap`, `supp`), `Rep.lean` (`pr`, `Wne`,
  `normalize`), `Average.lean` (averaging; `exists_equivariant_extension`), `AverageGroup.lean`
  (averaging over a finite group acting through functions `IsGroupAct`, `IsLinearGroupAct`;
  equivariant extension from a closed invariant set into an invariant subspace by Tietze's
  theorem and averaging, `exists_equivariant_extension_group`), `Continuity.lean`,
  `PGroupFixed.lean` (Özaydin's Lemma 2.1: for `r ≥ 2` not a prime power, every `p`-subgroup of
  `𝔖_r` fixes a point of `S(W_r^{⊕D})`, `exists_fixed_mem_SW_of_isPGroup`).
* `Spaces/`: `Basic.lean` (closedness, compactness, invariance of `X`, `J`), `Deleted.lean`
  (symmetrized deleted products `PiSet` and chessboard spaces `SigmaSet`), `Join.lean` (join
  coordinates), `Chessboard.lean` (the chessboard complex `sigmaCx`, `isPure_sigmaCx`),
  `JoinLift.lean` (the deleted-join lift `exists_srMap_Sigma_of_Pi`,
  `exists_srMap_SigmaK_of_PiK`), `Constraint.lean` (the constraint map `exists_constraint_map`),
  `ConstraintGeneral.lean` and `BlockConstraint.lean` (the support constraints of Lemma 4.2 of
  arXiv:1809.03268, with lower threshold zero allowed and restrictions to vertex blocks:
  `ConstraintGeneral.phi`, `BlockConstraint.phi`, `BlockConstraint.phi_eq_zero_iff`; audit
  `Audit/BlockConstraint.lean`),
  `CycleJoin.lean` (the joins `C_{2r}^{*k} ⊆ [r]^{*2k}` of cycles of arXiv:1702.05466, after
  Theorem 4.4, and arXiv:2612.02152, §9.1: the precomplex `cycPre`, its connectivity
  `isConnBelow_poly_cycPre`, the subset `CycleJoin` of `J r n`, invariant under `ℤ/r` and proper
  for `r ≥ 3`; for Theorem 1.7 of arXiv:2310.17065, cycles with a permutation conjugate to
  `finRotate r` in each pair of coordinates and a free last coordinate: `cycPermPre`, its
  connectivity `isConnBelow_poly_cycPermPre` and `isConnBelow_poly_cycPre_of_le`, the subset
  `CycleJoinPerm`, the action `cycPermSpaceMulAction`).
* `Decomp/Superlevel.lean`: the superlevel decomposition `lam` (coordinates in the barycentric
  subdivision).

### Tverberg-type theory and prescribable dimensions

* `Tverberg/JoinTestMap.lean`: the join `SimplexJoin p n = (Δ_n)^{*p}` of `p` copies of a simplex
  (the supports need not be disjoint) and the test map `simplexJoinTestMap f`,
  `λ₁x₁ + ⋯ + λ_p x_p ↦ (λᵢ, λᵢ f(xᵢ))ᵢ`, of arXiv:2005.05251 (proof of Theorem 4.3): continuity,
  equivariance, and nonempty faces with meeting images where its entries agree
  (`imagesMeet_of_simplexJoinTestMap_eq`). With Dold's theorem, `exists_imagesMeet_of_cyclic`
  gives such faces, with supports from the space, for every `((p−1)(d+1) − 1)`-connected
  `ℤ/p`-space over `(Δ_n)^{*p}`. The audit is `Audit/JoinTestMap.lean`.
* `Tverberg/NumberBasic.lean`, `Number.lean`, `NumberLower.lean`: the Tverberg property
  `TverbergAt`, its actual least simplex dimension `tverbergNumber`, deletion of vertices,
  the prime-power upper bound, the affine lower bound and exact prime-power values, and
  multiplicative growth under join powers (arXiv:1510.07984, §5).
* `Tverberg/VanKampenFlores.lean`: generalized van Kampen–Flores in all target dimensions;
  the constraint implication is proved from Tverberg in one higher dimension without assuming
  that the multiplicity is a prime power.
* `Tverberg/AffineColored.lean`: Tverberg's theorem for a finite set `X ⊆ ℝ^d` of at least
  `(r−1)(d+1)+1` points: `X` is the union of `r` pairwise disjoint subsets whose convex hulls meet
  (`exists_tverberg_partition_finset`, from `Convex.tverberg_partition` for the family of the
  points); the colored Tverberg theorem for points: `d + 1` pairwise disjoint sets of at least
  `2r − 2` points of `ℝ^d` admit `r` pairwise disjoint rainbow sets with exactly one point of each
  color whose convex hulls meet (`colored_tverberg_affine`, from `colored_tverberg_two_mul` by
  padding disjoint rainbow sets with unused points, `exists_rainbow_completion`). Theorems 5.1.3,
  6.4.1 and 6.8.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*; the audit is
  `Audit/AffineColoredTverberg.lean`.
* `Tverberg/Constraints/RainbowComplex.lean`: the finite complex of nonempty rainbow faces and
  its dimension bound.
* `NumberTheory/BertrandSharp.lean`: a prime in `(n, 2n−3]` for `n ≥ 5`, supplying the printed
  numerical bound after Theorem 5.1 of arXiv:1510.07984. The audit of these modules is
  `Audit/TverbergNumbers.lean`.

* `Prescribable/Defs.lean`: subcomplexes `Cx N` of `Δ_N`, `face`, `PiK`, `SigmaK`, `DisjFaces`,
  `ImagesMeet`; topological and affine prescribability (`TopPrescribable`, `TopPrescribableAt`,
  `AffPrescribable`, `AffPrescribableAt`), `Admissible`, `Balanced`, and the AP-conjectures
  `TopAPConjecture`, `AffAPConjecture`.
* `Prescribable/Exact.lean`: exact dimensions `dim σᵢ = dᵢ` (`DisjFacesEq`, `TopPrescribableEq`,
  `TopPrescribableEqAt`, `AffPrescribableEq`, `AffPrescribableEqAt`) and their equivalence with the
  `≤`-forms (`topPrescribableEq_iff`, `affPrescribableEq_iff`); face inclusions `pushVert`,
  `pushJ` along injections of vertex sets; monotonicity of prescribability in `N`
  (`TopPrescribableAt.mono`, …); padding of faces (`exists_pad`); the point-set form of affine
  prescribability (`affPrescribableEq_iff_points`).
* `Prescribable/Balanced.lean`: the chessboard complex of a balanced tuple depends only on its
  sum, `Σ^dd_N = Σ^{lower r T}_N` (`SigmaSet_eq_lower_of_balanced`).
* `Prescribable/Complex.lean`: the space `|K|` (`Cx.isClosed_space`, `Cx.space_eq_biUnion`,
  `Cx.full_space`), skeleta `Cx.skel`, `PiK_skel`, and the test map on `Π(K)`:
  `isSrMap_testPi_PiK`.
* `Prescribable/TestMap.lean`: the deleted-product test map `testPi`.
* `Prescribable/Inputs.lean`: `NoCoincidence`, and the statements `MWInput`, `MWPosInput`
  (Skopenkov's theorem, case `∑ dᵢ > (r-1)d`; proved by `mwPosInput`, `MW/Main/LMLFinal.lean`),
  `PerlesSigronStatement`, `PorStatement`, `OzaydinCyclicStatement`, `VolovikovStatement`.
* `Combinatorics/Tuple.lean` (`dhat`, `lower`, `Fits`), `Combinatorics/Colorful.lean`
  (`exists_colorful`: colorful partitions with prescribed class sizes).
* `Combinatorics/Chessboard/`: the multiple chessboard complex `multiChessCx`, the rook-face
  predicate `Chessboard.legalPre`, extension to facets, and shellability under
  `m ≥ ∑ i, k i + n - 1` (`isShellable_multiChessCx`, Theorem 3.1 of arXiv:1702.05466).
  The proof uses a recursive facet order and a single-rook exchange. Zero capacities are
  permitted; the abstract complex uses the squares in positive-capacity columns as vertices.
  `isShellable_of_ordered_facets` and `isShellable_of_keyed_facets` give the finite ordered
  facet criterion used in the proof. Balanced symmetric complexes satisfy the same bound
  (`isShellable_symmetricMultiChessCx`, Theorem 3.2); `isShellable_sigmaCx` gives the result in
  the indexed-join model with capacities `e i + 1`. The bridge proves equality of the face
  predicates under the vertex bijection. `Connectivity.lean`: the chessboard complex `Δ_{m,n}`
  is `(min {m, n, ⌊(m + n + 1)/3⌋} - 2)`-connected (Björner–Lovász–Vrećica–Živaljević; Theorem 1.1
  of arXiv:math/0409054), for the rook placements `Chessboard.rookPre e R C` on given rows and
  columns (`Chessboard.isConnBelow_poly_rookPre`) and for `sigmaCx r N 0`
  (`connGE_sigmaCx_zero`). The proof covers the board by the closed stars of the squares of one
  row, which meet in smaller chessboard complexes, and applies `isConnBelow_poly_biSup`. The
  axiom checks are in `Audit/Chessboard.lean` (shellability) and `Audit/Connectivity.lean`
  (connectivity).
* `Combinatorics/RankSelected.lean`: the rank-selected Boolean lattices. The order complex of the
  subsets of `Fin n` with `a` to `a + d` elements (`RankSelected.Layer n a (a + d)`) is shellable
  of dimension `d` (`RankSelected.isShellable`, through `isShellable_of_keyed_facets`: maximal
  chains in the lexicographic order, colex on each level, following Björner's lexicographic
  shellings, Trans. Amer. Math. Soc. 260 (1980), 159–183; rank selection preserves shellability
  by its Theorem 4.1, pp. 170–171), hence `(b - a - 1)`-connected for
  `a ≤ b ≤ n` (`RankSelected.connGE_layer`). It gives the connectivity of the neighbourhood
  complexes of Kneser graphs (`Nerve/NeighborhoodComplex.lean`). The axiom checks are in
  `Audit/Chessboard.lean`.
* [`ColoredTverberg/`](TopComb/ColoredTverberg/README.md): the optimal colored Tverberg theorem
  of Blagojević–Matschke–Ziegler (`optimal_colored_tverberg`), its standard-coloring theorem
  (`bmz_core`), the whole-simplex interface (`exists_colored_tverberg_partition`), the
  prime-successor corollary, and the factor-two bound for arbitrary multiplicity
  (`colored_tverberg_two_mul`). The proof constructs the reference map, verifies its intersection
  signs, and evaluates the equivariant obstruction on the full rainbow deleted product. The main
  theorem includes `d=0`, arbitrary color types, larger simplices, and maps continuous only on the
  rainbow complex.

### Kneser hypergraphs and color constraints

* `Kneser/Family.lean`: family hypergraphs, `FamilyColorable`, `familyChromatic`, the
  reduction to inclusion-minimal members, and the bridge to `SimpleGraph` when `r = 2`.
* `Kneser/Complex.lean`: minimal nonfaces, complexes defined by forbidden families, and the
  missing-face description of simplex skeleta.
* `Tverberg/Constraints/Ambient.lean`: the ambient intersection property `TverbergCx`, combinatorial
  unavoidability, continuous zero-set constraints, and `exists_tverberg_of_unavoidable`.
* `Kneser/Sarkaria.lean`: the generalized Sarkaria theorem
  `exists_tverberg_of_kgColorable`, its cover form `sarkaria`, and the prime-power chromatic
  lower bound `le_familyChromatic_of_noCoincidence` (arXiv:1607.01003, Sections 3–4).
* `Kneser/Hypergraph.lean`: the chromatic number of Kneser hypergraphs `KG^r(N + 1, n)` for prime
  powers `r`, `le_familyChromatic_kneserHypergraph`, from Corollary 4.7 of arXiv:1607.01003 and a
  general-position map of a skeleton (`papers/1607.01003`, `IntersectionPatterns/Kneser.lean`).
  The exact value is `familyChromatic_kSets_of_isPrimePow` in `Kneser/AFL.lean`.
* `Kneser/Greedy.lean`: cardinality criteria for one-colorability and the greedy coloring from
  a sufficiently large face (Remark 4.10 of arXiv:1607.01003).
* `Kneser/Stable.lean`: `k`-subsets `kSets`, `s`-stable, almost stable and transversal sets
  (`IsStable`, `IsAlmostStable`, `IsTransversal`), unions, images and preimages of colorings, and
  the chromatic number `⌈a/(r - 1)⌉` from matching bounds (`familyChromatic_eq_of_bounds`).
* `Kneser/Stretched.lean`: the affine map onto the stretched moment curve; disjoint faces with at
  most `(r - 1)(d + 1)` vertices have disjoint images (`not_imagesMeet_affMap_stretched`), and
  meeting images contain a colorful tuple
  (`exists_isColorfulTuple_of_imagesMeet_affMap_stretched`).
* `Kneser/Defect.lean`: witnesses for the topological `r`-colorability defect (`TcdWitness`) and
  the lower bound `χ ≥ ⌈tcd^r(F)/(r - 1)⌉` for prime powers `r`
  (`not_familyColorable_of_tcdWitness`, Theorem 4.6 of arXiv:1710.09434).
* `Kneser/Transversal.lean`: the same bound for the members of `F` transversal to a partition into
  parts of size at most `r - 1`, `r` prime (`not_familyColorable_transversal_of_tcdWitness`,
  Theorem 4.7 of arXiv:1710.09434, Lemma 2.1 of arXiv:1712.03456), from the optimal colored
  Tverberg theorem.
* `Kneser/AFL.lean`: the Alon–Frankl–Lovász theorem: the greedy coloring of the `k`-subsets of
  `[n]` with `⌈(n - r(k - 1))/(r - 1)⌉` colors (`familyColorable_kSets`), the witness
  `tcd^r ≥ n - r(k - 1)` (`tcdWitness_kSets`), and the chromatic number for prime powers
  (`familyChromatic_kSets_of_isPrimePow`) and for every `r ≥ 2` (`familyChromatic_kSets`).
* `Kneser/Schrijver.lean`: Schrijver's theorem for family hypergraphs
  (`not_familyColorable_two_cyclicallyStableSubsets`, `not_familyColorable_two_stable`), from the
  vendored PaperLib proof.
* `Kneser/ColorabilityDefect.lean`: the ordinary defect on a finite ground set and on a prescribed
  subset, its maximizing tuples, and the topological witness `tcdWitness_colorabilityDefect`.
* `Kneser/UniformDefect.lean`: the formula `colorabilityDefect_kSets`, including ground sets
  smaller than `r * (k - 1)` through natural-number subtraction.
* `Kneser/Restriction.lean` and `Kneser/DefectRestriction.lean`: restrictions to members contained
  in a subset, renumbering in its induced order, preservation of defect, and cyclic stability
  under increasing embeddings.
* `Kneser/Product.lean`: the product step `not_familyColorable_mul` and Kříž's defect bound
  for every `r ≥ 2`, `not_familyColorable_of_colorabilityDefect`.
* `Kneser/AlmostBounds.lean`: the almost stable graph bound and the prime transversal equality.
* `Kneser/ColorfulStable.lean` and `Kneser/AlmostDefect.lean`: almost stability of colorful parts
  and a topological-defect witness for almost stable members at the ordinary defect of the family.
* `Kneser/StableProduct.lean`: the product reduction for stable uniform families,
  `stableKneserBound_mul` (Lemma 3.5 of arXiv:1710.09434).
* `Kneser/StableBounds.lean`: the stable-family defect bound for every `r ≥ 3` and the
  `2`-stable Kneser chromatic equality for every `r ≥ 2`.
* `Tverberg/ChessboardGraph.lean`, `Tverberg/MatchingPartition.lean`, and
  `Tverberg/HellMatching.lean`: connectivity of matching-constrained joins and Hell's theorem
  `tverbergCx_avoidMatching` for prime powers `r ≥ 3`; `Tverberg/GraphTverberg.lean` generalizes
  it from matchings to arbitrary graph constraints.
* `Tverberg/GraphConstraint.lean`: independence complexes (`IndCx.indCx`) and their induced
  subcomplexes, Engström's reductions 1 and 2 (`IndCx.isConnBelow_of_link`,
  `IndCx.isConnBelow_of_clique_nbhd`, arXiv:1002.3447, §3), the box product `G □ K_q`
  (`IndCx.boxGraph`) and one level of Engström's induction (`IndCx.boxConn_level`).
* `Tverberg/Engstrom.lean`: Engström's local criterion (Theorem 3.7 of arXiv:1002.3447): if
  `2|N(v)| + |N²(v)| < q` for every vertex `v` of `G`, then `Ind(G □ K_q)` is `(n - 2)`-connected
  (`IndCx.isConnBelow_indCx_boxGraph_of_engstrom`).
* `Tverberg/HellPaths.lean`: Hell's connectivity lemma for disjoint unions of paths and `q ≥ 4`
  (`IndCx.isConnBelow_indCx_boxGraph_of_paths`, arXiv:0704.2713), with paths given by an
  injective rank (`IndCx.pathConditions_of_rank`).
* `Tverberg/GraphTverberg.lean`: Tverberg's theorem with graph constraints. The equivariant
  obstruction `not_exists_srMap_deletedJoin_avoidEdges` and Hell's reduction `tverbergCx_avoidGraph`
  give Engström's theorem `tverbergCx_engstrom` (Theorem 4.8 of arXiv:1710.09434), graphs of maximum
  degree two for `r ≥ 7`, as a case of Engström's theorem (`tverbergCx_avoidMaxDegTwo`;
  `Tverberg/HellCycles.lean` proves this for `r ≥ 5`) and Hell's theorem for paths and `r ≥ 4`
  (`tverbergCx_avoidPaths`, `tverbergCx_avoidLinearForest`).
* `Tverberg/HellCycles.lean`: Hell's connectivity lemma for cycles (arXiv:0704.2713, Lemma
  "conn-constr-comp-cycle"): for a graph `G` of maximum degree at most two (a disjoint union of
  paths and cycles) on `n` vertices and `q ≥ 5`, `Ind(G □ K_q)` is `(n - 2)`-connected
  (`IndCx.isConnBelow_indCx_boxGraph_of_maxDeg_two`). Hell's proof applies the nerve theorem to
  a decomposition of the complex. Here the proof uses the level step of Engström's induction
  (`IndCx.boxConn_level`), as for paths in `Tverberg/HellPaths.lean`, with the invariant
  `IndCx.CycleInv`, and treats all cycle lengths alike. With Hell's reduction this gives Theorem
  3.3 of arXiv:1710.09434 for vertex-disjoint unions of cycles and paths and prime powers `r ≥ 5`
  (`tverbergCx_avoidMaxDegTwo_of_five_le`, `tverbergCx_avoidDegreeTwo`). The audit is
  `Audit/HellCycles.lean`.
* `Kneser/StableDefect.lean`: the `s`-stable defect bound for prime powers `r > 6s - 6`
  (`not_familyColorable_stable_of_tcdWitness`, Theorem 4.9 of arXiv:1710.09434) and the
  chromatic number of `s`-stable Kneser hypergraphs (`familyChromatic_stable_kSets`, Corollary
  4.10).
* `Kneser/ThreeStable.lean`: the chromatic number of `3`-stable Kneser hypergraphs for `r ≥ 4`,
  `r ∉ {6, 12}` (`familyChromatic_threeStable_kSets`, Theorem 3.8 of arXiv:1710.09434).
* `Kneser/Box.lean`: finite hypergraph colorings, the box-complex realization and its equivariant
  linear map from a coloring, the connectivity lower bound for chromatic number, and the
  chromatic number of complete uniform hypergraphs.
* `Kneser/CompleteBox.lean`: the affine equivariant-map obstruction for the box complexes of
  complete uniform hypergraphs, from colorful Carathéodory; the deleted join `(Δ_V)^{*G}_Δ` with
  parts indexed by a finite group (`groupDeletedJoin`, `partShift`) and Sarkaria's linear
  Borsuk–Ulam theorem `exists_zero_of_affine_groupDeletedJoin` (Theorem 2.3 of arXiv:2310.17065).
* `Kneser/DeletedJoinConstraint.lean` and `Kneser/DeletedJoinMap.lean`: continuous color
  constraints on deleted joins, equivariant extension by finite-group averaging, the pairing of
  the extension with any constraint whose zeros lie in the smaller deleted join
  (`exists_deletedJoinMap_of_constraint`, used for Lemma 4.1 of arXiv:2310.17065), and the
  nonzero map into the sum of the given representation and the color representation.
* `Kneser/CyclicSphere.lean` and `Kneser/SphereTransfer.lean`: free actions of prime cyclic
  groups on the sum representation and `exists_deletedJoin_sphereMap`, with target sphere
  dimension `N + (r - 1) * c`.
* `Kneser/KrizWidth.lean`: Kříž's `r`-width `krizWidth` (unions of `r` sets, not necessarily
  disjoint, containing no member of the family), its equality with the colorability defect
  (`krizWidth_eq_colorabilityDefect`), and Kříž's theorem in this form
  (`krizWidth_le_familyChromatic`, Theorem 4.3 of arXiv:1607.01003).
* `Kneser/StableConjecture.lean`: the stable Kneser conjecture `StableKneserConjecture`
  (Conjecture 6.1 of arXiv:1607.01003, Conjecture 3.9 of arXiv:1710.09434), the product step of
  Alon, Drewnowski and Łuczak (`stableKneserBound_mul_stable`, `stableKneserConjecture_mul`,
  with `IsStable.map_orderEmbOfFin_mul`), its case `r = 2` (Schrijver), powers of two, and the
  reduction to primes (`stableKneserConjecture_of_prime`).
* `Kneser/SchrijverCritical.lean`: Schrijver's vertex-criticality (Theorem 5.1 of
  arXiv:1607.01003): for a `2`-stable `n`-subset `S` of `ℤ/m`, the other `2`-stable `n`-subsets
  are `(m + 1 - 2n)`-colorable (`familyColorable_isStable_ne`, `familyColorable_stable_ne`), by
  an explicit cover with stars and majority classes of triples.
* `Kneser/SphereKneser.lean`: the cone over a complex (`Cx.cone`, same minimal nonfaces),
  monotonicity of the chromatic number in the complex (`Cx.familyChromatic_minNonfaces_anti`), the
  embedding of the cone over a sphere into `ℝ^d`, large faces of triangulated spheres
  (`exists_face_card_ge_of_homeomorph_sphere`, by Baire's theorem and invariance of domain), and
  Theorem 5.3 of arXiv:1607.01003, `familyChromatic_minNonfaces_of_homeomorph_sphere`:
  `χ(KG²(K, Δ_N)) = N + 1 - d` if `|K| ≅ S^{d-1}`.

`Audit/Kneser.lean` checks these results and guards their axioms.

**Zero-sum sequences.** `Combinatorics/HallZeroSum.lean`: M. Hall's theorem (*A combinatorial
problem on abelian groups*, Proc. Amer. Math. Soc. 3 (1952)) for a finite abelian group `G`: a
family `a : ι → G` with `|ι| = |G|` sums to zero if and only if `a i = b i − c i` for two
bijections `b, c : ι ≃ G` (`HallZeroSum.sum_eq_zero_iff_exists_equiv_sub`); equivalently some
`π : G ≃ ι` makes `g ↦ a (π g) + g` bijective (`HallZeroSum.exists_equiv_bijective_add`). The
proof is Hall's exchange step `HallZeroSum.exists_injective_of_two_change`, along a cycle of the
permutation `HallZeroSum.exchPerm`, with the splitting of a cycle by a transposition
(`HallZeroSum.not_sameCycle_swap_mul`). Used for Theorems 1.4 and 5.6 of arXiv:2310.17065.
`Audit/ZeroSum.lean` guards these results.

### Equivariant topology: Dold, Özaydin, Volovikov, Avvakumov–Karasev–Skopenkov

* `Prime/`: Dold's theorem for `r` prime (`lemma_9_6_cyclic`, `ozaydinInput_of_prime`,
  `volovikovInput_prime`), the regular embedding `(ℤ/p)^α ↪ 𝔖_r` (`exists_regular_subgroup`),
  and `not_isNConnected_of_map_Wne`; `Prime/Cyclic.lean`: Dold's theorem for `ℤ/p` acting by
  cyclic shift on `W_p^{⊕D}`, every `ℤ/p`-map from a `((p−1)D − 1)`-connected space to
  `W_p^{⊕D}` has a zero (`exists_eq_zero_of_cyclic_map`, `not_isNConnected_of_cyclic_map_Wne`;
  arXiv:1411.4417, Lemma 4, in the form used there); `Prime/TargetComplex.lean`: the join of `d`
  copies of the boundary of the simplex on any label type (`joinBoundaryCx`), with trivial
  stabilizers for groups some power of whose nontrivial elements moves any label to any other
  (`joinBoundaryCx_trivial_stabilizer`), and its case `targetCx` on `[r]` (Blueprint C.2).
* `Volovikov/`: Volovikov's theorem `Volovikov.not_equivariant_of_isNConnected` (characters of
  elementary abelian subgroups, Borel constructions, Künneth, periodicity of `H*(B(ℤ/p); 𝔽_p)`);
  `Volovikov/CharacterFamily.lean`: its form for any family of nontrivial characters,
  `Volovikov.exists_common_zero` (continuous `φ_j` on a `(|ι| n − 1)`-connected `G`-space,
  `φ_j` transforming by `χ_j`, have a common zero; `n = 1` for `p = 2`, `n = 2` otherwise);
  `Volovikov/FreeRepresentation.lean`: the splitting of a free real representation of `ℤ/q`,
  `q` prime, into nontrivial characters (`Volovikov.exists_family`), and Dold's theorem for free
  linear representations, every `G`-map from an `n`-connected space to a real representation of
  dimension at most `n + 1` that is free on `V ∖ 0` has a zero, for `G` nontrivial and finite
  (`exists_eq_zero_of_freeRepresentation`; arXiv:1411.4417, Lemma 4);
  `Volovikov/Representation.lean`: the splitting of a real representation of a finite elementary
  abelian `p`-group without fixed vectors into nontrivial characters
  (`Volovikov.exists_charFamily`), and Volovikov's lemma for linear representation spheres, every
  `G`-map from a `(dim V − 1)`-connected space to such a representation `V` has a zero
  (`exists_eq_zero_of_representation`; arXiv:1702.05466, Lemma 3.3);
  [`Volovikov/CohomologySphere.lean`](TopComb/Volovikov/CohomologySphere.lean) and
  [`Volovikov/FinitisticSphere.lean`](TopComb/Volovikov/FinitisticSphere.lean) give the
  mod-`p` singular cohomology version of Volovikov's lemma (arXiv:1702.05466, Lemma 3.3,
  and arXiv:1710.09434, Lemma 5.1). For a finite elementary abelian `p`-group, there is no
  equivariant map from a nonempty space with vanishing reduced cohomology through degree `n`
  to a finitistic paracompact Hausdorff cohomology `n`-sphere without a global fixed point.
  This includes compact Hausdorff targets. In fact, only vanishing above degree `n` is
  required on the target. [`InfiniteExample.lean`](TopComb/Volovikov/InfiniteExample.lean)
  gives a counterexample for unrestricted targets, the inclusion of `EG` in `EG × Sⁿ`.
  `Volovikov/Ozaydin.lean`: Özaydin's theorem for prime powers `not_exists_srMap_of_isPrimePow`, and
  the connectivity lemmas `isConnBelow_succ_iff_isNConnected`, `isNConnected_of_homotopyEquiv`,
  `isNConnected_of_isShellable` (Kozlov).
* [`Volovikov/SerreRows.lean`](TopComb/Volovikov/SerreRows.lean) treats homological Serre
  sequences for arbitrary bases with fiber homology supported in degrees `0` and `n`.
  Only the classical differential `d_{n+1}` can be nonzero from the second page on.
  The next page computes the graded pieces of the abutment. `BorelSerre` specializes
  this calculation to Borel projections. The skeletal comparison in `SerreEdge` and
  `SerreEdgeBorel` yields the index bound `n+2 ≤ i_G(X)` for a mod-`p` acyclic source
  through degree `n`. `AcyclicRepresentation` applies the bound to character families
  and linear representations.
* [`Volovikov/SphereIndex.lean`](TopComb/Volovikov/SphereIndex.lean) proves that for a
  positive-dimensional mod-`p` cohomology sphere the only possible finite index is `n+1`.
  The degree-`n+1` cocycle in `PrimaryObstruction` controls extension of an equivariant
  chain comparison. If Borel pullback is injective in that degree, the comparison supplies
  a homology section in every degree. For finitistic paracompact Hausdorff targets,
  `CharacterRefinement` and `FinitisticSphere` show that the index is infinite exactly
  when there is a global fixed point. For a cohomology sphere with no such point the
  index is exactly `n+1`, including `n = 0` by [`ZeroSphere.lean`](TopComb/Volovikov/ZeroSphere.lean).
* `AKS/`: Avvakumov–Karasev–Skopenkov, Theorem 2.2 (`r` not a prime power):
  `AKS.exists_srMap_offDiag_of_not_isPrimePow`.
* `AKS/DeletedProduct.lean` (namespace `TopComb.AKS`): the Avvakumov–Karasev–Skopenkov theorem
  for deleted products. If `r ≥ 2` is not a prime power, every deleted product
  `X r N k = (sk_k Δ_N)^{×r}_Δ` has an `𝔖_r`-map to `(ℝ²)^r` minus the diagonal
  (`exists_srMap_X_offDiag_of_not_isPrimePow`), and, for `d ≥ 2`, to `W_r^{⊕d} ∖ 0` and to
  `S(W_r^{⊕d})` (`exists_srMap_X_Wne_of_not_isPrimePow`, `exists_srMap_X_SW_of_not_isPrimePow`).
  The deleted product maps into a free simplicial complex by staircase coordinates
  (`Spaces/Staircase.lean`; `exists_srMap_X_of_staircase`), to which
  `AKS.exists_srMap_offDiag_of_not_isPrimePow` applies. Used by arXiv:2612.02152.
* `AKS/Ozaydin.lean` (namespace `TopComb.AKS`): Özaydin's existence theorem for `𝔖_r`, in the form
  of Theorem 3.3 of arXiv:1605.05141 (from
  `TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed` with the representation `wsubRep` on
  `W_r^{⊕d}`): for `r ≥ 2` not a prime power and `d ≥ 1`, a free complex whose faces meet each orbit
  at most once and have at most `(r − 1) d + 1` vertices has an `𝔖_r`-map to `W_r^{⊕d} ∖ 0`
  (`exists_srMap_Wne_of_card_le`); so has every deleted product `X r N k` with `N ≤ (r − 1)(d + 1)`,
  also to `S(W_r^{⊕d})` (`exists_srMap_X_Wne_of_not_isPrimePow_of_one_le`,
  `exists_srMap_X_SW_of_not_isPrimePow_of_one_le`). Used by Proposition 4.7 and Lemma 4.8 of
  arXiv:2511.07636 and Example 5.3 of arXiv:1710.09434. Checked in `Audit/AKSDeletedProduct.lean`.
* `Spaces/StaircaseAction.lean`: the deleted staircase complex as an abstract simplicial complex
  (`complex r N`) whose realization carries a free `𝔖_r`-action
  (`isFreeAction_complex_realization`), of dimension at most `N + 1 − r`
  (`complex_dimension_le`), with an equivariant continuous map `thetaRealization` from the
  deleted product (`continuous_thetaRealization`, `thetaRealization_tupAct`). Used by
  `papers/2511.07636` (Lemma 4.8).
* `Spaces/Staircase.lean` (namespace `TopComb.Staircase`): the staircase coordinates
  `Θ(A)(w) = (min_i Σ_{u ≤ w i} A i u − max_i Σ_{u < w i} A i u)₊` of the staircase
  triangulation of `(Δ_N)^r` (`Theta`; continuous, `continuous_Theta`; equivariant,
  `Theta_tupAct_apply`; summing to the common row sum, `sum_Theta`; supported on a chain,
  `isChain_Theta_pos`), and the deleted staircase complex `faces r N` of nonempty chains with
  pairwise disjoint coordinate projections, a simplicial complex with a free `𝔖_r`-action
  (`IsFace.mono`, `IsFace.map`, `IsFace.eq_one_of_map_eq`) whose realization contains `Θ` of the
  deleted product (`Theta_mem_realization`). This follows the staircase coordinates of
  `papers/2612.02152` (`AdmissiblePrescribable.Theta`, `IsStairFace`); a face has at most
  `N + 2 − r` vertices (`IsFace.card_add_le`).
* `Cyclic/`: Özaydin's `ℤ/r`-map for composite `r`: `exists_cyclic_equivariant_map_of_not_prime`.

### Borsuk–Ulam for a single sphere

`BorsukUlam.lean` (namespace `TopComb.BorsukUlam`) is the small import for the ordinary
Borsuk–Ulam theorem on the unit sphere `Examples.Sphere n` of `EuclideanSpace ℝ (Fin (n + 1))`. It
imports only the vendored `PaperLib.Topology.BorsukUlam.OctahedralTucker` (2,194 Mathlib modules
and no other library module) and wraps its root-level theorems for continuous maps; the sphere
`Examples.Sphere n`, the antipodal map `Examples.antipode n` and `sphere_nonempty` are defined
here. Prefer it to the index or product theorems when a proof needs only one sphere:

```lean
open TopComb TopComb.Examples in
example {n : ℕ} (f : C(Sphere n, EuclideanSpace ℝ (Fin n))) : ∃ x, f x = f (-x) :=
  BorsukUlam.exists_antipodal_eq_euclidean le_rfl f.continuous
```

| Result | Lean name |
|---|---|
| A continuous odd map `Sⁿ → ℝᵏ`, `k ≤ n`, has a zero; targets `Fin k → ℝ`, `EuclideanSpace ℝ (Fin k)`, real normed spaces of dimension `≤ n` | `BorsukUlam.exists_zero_of_odd`, `BorsukUlam.exists_zero_of_odd_euclidean`, `BorsukUlam.exists_zero_of_odd_finrank` |
| Every continuous map `Sⁿ → ℝᵏ`, `k ≤ n`, identifies an antipodal pair; the same targets | `BorsukUlam.exists_antipodal_eq`, `BorsukUlam.exists_antipodal_eq_euclidean`, `BorsukUlam.exists_antipodal_eq_finrank` |
| No continuous odd map `Sᵈ → Sᵏ` for `k < d` | `BorsukUlam.no_odd_map` |
| Every continuous odd self-map of `Sᵈ` is surjective | `BorsukUlam.surjective_of_odd` (`BorsukUlamSurjective.lean`) |

The index facts for spheres (`sphere_obstruction`, `CoindexGE.exists_eq`, `Index/Sphere.lean`),
the group-action form `Z2.CoindexGE.exists_zero` (`Index/Use.lean`), the motion-planning forms
(`MotionPlanning/BorsukUlam.lean`) and the covering theorem `exists_pattern_of_odd`
(`Index/Crosspolytope.lean`) are applications. Other domains keep their own proofs: the sup-norm
cube (`PaperLib.Configuration.borsuk_ulam`), the crosspolytope with continuity on the boundary
only (`borsuk_ulam_crosspolytope`) and products of spheres (below). `Audit/BorsukUlam.lean`
guards the axioms.

**Borsuk's odd-degree theorem.** `Index/BorsukDegree.lean` (namespace `TopComb.BorsukDegree`)
draws three consequences from the vendored `BrouwerDegree.brouwerDegree_odd_of_odd_on` (the
Brouwer degree at `0` of a map on a bounded symmetric open neighbourhood of `0` that is odd on
the boundary and avoids `0` there is odd). An odd self-map of the unit sphere is extended radially
to the ball (`coneMap`), whose Brouwer degree is the degree of the boundary map
(`brouwerDegree_ball_eq_normalizedSphereDegree`). For zero counts the map is read in the graph
chart `Products.chartB` of the upper hemisphere, where it is odd on the boundary of the ball, and
`odd_brouwerDegree_iff` counts the zeros. `Simplicial/SphereFaces.lean` bounds the faces of a
complex embedded in a sphere, by invariance of domain.

| Result | Lean name | File |
|---|---|---|
| Borsuk: an odd self-map of the unit sphere of a finite-dimensional real normed space has odd degree (`ContinuousMap.sphereDegree`) | `BorsukDegree.odd_sphereDegree_of_odd` | `Index/BorsukDegree.lean` |
| The same on `Hₘ₊₁(Sᵐ⁺¹; ℤ)`: multiplication by an odd integer | `BorsukDegree.exists_odd_singularHomologyMap_eq_smul` | `Index/BorsukDegree.lean` |
| An odd map `Sᵐ → E`, `dim E = m`, without zeros on the equator, injective near its finitely many zeros, has an odd number of zeros in the open upper hemisphere | `BorsukDegree.odd_ncard_zeros_upper` | `Index/BorsukDegree.lean` |
| Such a map (no condition on the equator) has `2k` zeros with `k` odd | `BorsukDegree.exists_odd_ncard_zeros_eq_two_mul` | `Index/BorsukDegree.lean` |
| Borsuk's theorem for the Brouwer degree (vendored) and its nonvanishing form | `BrouwerDegree.brouwerDegree_odd_of_odd_on`, `BrouwerDegree.brouwerDegree_ne_zero_of_odd_on` | `Vendor/PaperLib/Analysis/BrouwerDegree/Borsuk.lean` |
| If `|K|` maps continuously and injectively into `Sᵈ`, every face of `K` has at most `d + 1` vertices; faces of a centrally symmetric triangulation of `Sᵈ` | `AbstractSimplicialComplex.card_le_of_injective_sphere`, `CSTriangulation.card_le` | `Simplicial/SphereFaces.lean` |

These are used by [`papers/2509.07247`](../papers/2509.07247/README.md) (Theorem 2.2 and the
count of Remark 2.3) and [`papers/2309.14539`](../papers/2309.14539/README.md) (Theorem 2.1(b)).
`Audit/BorsukDegree.lean` checks these results and guards their axioms.

### Borsuk–Ulam for products of spheres

The group `(ℤ/2)^k` acts on `S^{n₀} × ⋯ × S^{n_{k-1}}`, generator `i` antipodally on factor `i`;
a target `ℝ^N` is a sum of one-dimensional characters `χ_j ⊆ {0, …, k-1}` (coordinate `j` changes
sign under generator `i` if and only if `i ∈ χ_j`). If `N = ∑ nᵢ` and the coefficient of
`u₀^{n₀} ⋯ u_{k-1}^{n_{k-1}}` in `∏ⱼ ∑_{i ∈ χ_j} uᵢ` is odd, every continuous equivariant map has a
zero. The proof covers the base `∏ ℝP^{nᵢ}` by the images of the sets `{F_j ≠ 0}`, on which the
classes of the characters vanish, and compares the resulting product of classes with its Künneth
expansion. Namespace `TopComb.Products` for the main theorems, `TopComb` for the corollaries.
For a single sphere, the smaller `BorsukUlam.lean` above suffices.

| Result | Lean name | File |
|---|---|---|
| Free `ℤ/2`-spaces whose `w₁` have exact cup-heights `hᵢ`, character targets, odd count | `Products.exists_zero_of_heights` | `Index/Products/Basic.lean` |
| Products of spheres, `S⁰` factors included | `Products.exists_zero_sphere` | `Index/Products/Spheres.lean` |
| Fewer coordinates: some multidegree `α ≤ n` of total degree `N` has odd count | `Products.exists_zero_sphere_le` | `Index/Products/Spheres.lean` |
| Hopf for `k` spheres with pairwise disjoint binary digits (arXiv:2010.11996, Prop. 3.2) | `hopf_multi`, `hopf_heights` | `Index/Products/Hopf.lean` |
| Hopf for two and three spheres (arXiv:2109.05985, Lemma 6 and the three-factor lemma) | `hopf`, `hopf3`, `oddSphere_zero` | `Index/Products/Hopf.lean` |
| Hopf on a configuration space `Conf₂ X` (arXiv:2109.05985, Corollary 7) | `hopf_conf₂` | `Index/Products/Hopf.lean` |
| Ramos's mixed lemma (arXiv:2010.11996, Lemma 3.3; arXiv:2107.09816, Lemma 4.2) | `ramos_mixed` | `Index/Products/Hopf.lean` |
| Hopf for two free `ℤ/2`-spaces of heights at least `p`, `q` with disjoint binary digits (used for arXiv:2010.11996, Lemma 5.2) | `hopf_heightGE`, `Height.binomial_mono_ne_zero` | `Index/Products/HeightGE.lean` |

* `Combinatorics/Binary.lean`: `DisjointBits`, Lucas's theorem `odd_choose_iff_disjointBits` and
  its multinomial form `odd_multinomial_iff`; `DisjointBits.mul_two_pow` shifts both numbers.
* `Index/Products/Count.lean`: the number `choiceCount h χ` of choice functions, its expansion
  `prod_sum_eq_choiceCount_smul`, its coefficient form `choiceCount_eq_coeff`, and the values
  `choiceCount_univ` (multinomial) and `choiceCount_two` (two factors, characters `{0,1}`, `{0}`,
  `{1}`).
* `Cohomology/ModTwo/CupProducts.lean`: the unit class `Height.one`, powers `Height.mono` with
  `a⁰ = 1` and `aᵐ⁺¹ = a ⌣ aᵐ` (`Height.mono_succ`), products `Height.prod` of degree-one classes
  and their vanishing on covers `Height.prod_zero_of_cover`; degree-zero classes are idempotent
  (`Height.cup_self_zero`, `Height.mono_cup_of_eq`), and `Height.singularCup_rho` identifies
  TauCeti's cup product with the right unitor with `Height.cup`.
* `Cohomology/DoubleCover/Characters.lean`: the class `charClass` of a character on a product of
  double covers and its local vanishing `res_charClass_eq_zero`.
* `Cohomology/ModTwo/Monomials.lean`: the Künneth top term `Height.topMonomial_ne_zero` and
  `Height.prod_sum_pull_ne_zero`.
* `Cohomology/ModTwo/CrossDetection.lean`: a homology class of `X × Y` on which
  `pr₁^* a ⌣ pr₂^* b` evaluates to `⟨a, x⟩⟨b, y⟩` in one bidegree and to zero in the others,
  `TopCat.exists_singularKronecker_singularCup_detect`.

**The Fadell–Husseini criterion and the parity lemma.** In `𝔽₂[u₀, …, u_{k-1}]`, the
cohomology of `B(ℤ/2)^k`, the Fadell–Husseini index of `∏ S^{nᵢ}` is `⟨uᵢ^{nᵢ+1}⟩`, and the
sphere of a sum of characters has the index generated by `∏ⱼ ∑_{i ∈ χ j} uᵢ`. The criterion
"this product is not in `⟨uᵢ^{nᵢ+1}⟩`" is the parity condition above in ideal form. The Walsh
transform splits the reduced regular representation `U_k` of `(ℤ/2)^k`, the target of the test
maps for mass partitions by hyperplanes, into the nontrivial characters; its Euler class is the
product `D_k = nonzeroForms k` of all nonzero linear forms over `𝔽₂` (the top Dickson invariant,
not Mathlib's `Polynomial.dickson`). Write `j = 2^t + r` with `r < 2^t`. The bound
`Δ(2^t + r, k) ≤ 2^{t+k-1} + r` of P. Mani-Levitska, S. Vrećica, R. Živaljević
(arXiv:math/0310377; Theorem 3.2 of arXiv:1502.02975) rests on a monomial of `D_k^j` with odd
coefficient and all exponents at most `2^{t+k-1} + r` (`Dickson.AdmissibleOdd`). The library
proves this for all `k`, `t` and `r < 2^t`, splitting off one variable at a time: the
coefficient of `u₀^{2^{t+k}+r}` in `D_{k+1}^{2^t+r}` is `D_k^{2^t+2r}`.

| Result | Lean name | File |
|---|---|---|
| `D_{k+1} = D_k(u₁, …, u_k) · L_k(u₀)`, `L_m(x) = ∏_{S ⊆ [m]} (x + ∑_{l ∈ S} uₗ)` additive, supported on the powers `x^{2^i}` | `Dickson.finSuccEquiv_nonzeroForms`, `Dickson.linForms_eval_add`, `Dickson.coeff_linForms_eq_zero` | `Combinatorics/Dickson.lean` |
| The coefficient of `x^{2^{t+m}+r}` in `L_m^{2^t+r}` is `D_m^r` for `r < 2^t` | `Dickson.coeff_linForms_pow` | `Combinatorics/Dickson.lean` |
| The parity lemma of arXiv:math/0310377 | `Dickson.admissibleOdd_mlvz` | `Combinatorics/MLVZ.lean` |
| The parity lemma for `k = 2` and for `j = 2^t` | `Dickson.admissibleOdd_two`, `Dickson.admissibleOdd_two_pow` | `Combinatorics/MLVZ.lean` |
| Ideal form of the parity condition; shift by a monomial | `Products.not_mem_span_iff`, `Products.not_mem_span_mul_iff` | `Index/Products/Ideal.lean` |
| The Fadell–Husseini criterion for products of spheres, targets indexed by a finite type | `Products.exists_zero_of_not_mem_span` | `Index/Products/Ideal.lean` |
| Walsh transform: translation acts by characters; inversion | `Products.walsh_translate`, `Products.eq_zero_of_walsh` | `Index/Products/Regular.lean` |
| Maps `∏ S^{nᵢ} → U_k^{⊕j} ⊕ ⨁ₘ ℝ_{ψ m}` have a zero if `D_k^j ∏ₘ ∑_{i ∈ ψ m} uᵢ ∉ ⟨uᵢ^{nᵢ+1}⟩`; maps `(S^d)^k → U_k^{⊕j}` under `AdmissibleOdd k j d` | `Products.exists_zero_regular`, `Products.exists_zero_regular_of_admissibleOdd` | `Index/Products/Regular.lean` |
| Maps `(S^d)^k → U_k^{⊕j}` for `j = 2^t + r`, `d = 2^{t+k-1} + r` have a zero (the topological part of arXiv:math/0310377) | `Products.exists_zero_regular_mlvz` | `Index/Products/Regular.lean` |

**Stiefel manifolds.** Generator `i` of `(ℤ/2)^k` acts on the Stiefel manifold `V_k(ℝ^n)`
(`Z2.Stiefel k n`) by negating the `i`-th vector (`Z2.Stiefel.negAt`). `V_k(ℝ^n)` is the subset of
`(S^{n-1})^k` where the coordinates `⟨vᵢ, vⱼ⟩`, `i < j`, of character `{i, j}` vanish. An
equivariant map on `V_k(ℝ^n)` extends equivariantly to `(S^{n-1})^k` (Tietze extension, averaged
over the group), so the Fadell–Husseini criterion applies to the Euler class times
`∏_{i<j} (uᵢ + uⱼ)` (Y. H. Chan, S. Chen, F. Frick, J. T. Hull, arXiv:1902.00935, Theorem 3.3).
Over `𝔽₂` that product is a Vandermonde determinant, with coefficient one at
`u₁ u₂² ⋯ u_{k-1}^{k-1}`.

| Result | Lean name | File |
|---|---|---|
| `∏_{i<j} (uᵢ + uⱼ) ∉ ⟨uᵢ^{i+1}⟩` (arXiv:1902.00935, Lemma 3.2, ideal form, dimensions in reverse order) | `Products.pairProd_not_mem_span`, `Products.coeff_pairProd` | `Index/Products/Stiefel.lean` |
| Maps `V_k(ℝ^n) → ⨁ⱼ V_{χ j}` have a zero if `(∏ⱼ ∑_{i ∈ χ j} uᵢ) ∏_{i<j} (uᵢ + uⱼ) ∉ ⟨uᵢⁿ⟩` (arXiv:1902.00935, Theorem 3.3, ideal form) | `Products.exists_zero_stiefel_of_not_mem_span` | `Index/Products/Stiefel.lean` |
| Maps `V_k(ℝ^n) → ℝ^{n-1} ⊕ ⋯ ⊕ ℝ^{n-k}`, generator `j` acting on the `j`-th summand, have a zero (arXiv:1902.00935, Theorem 1.1); fewer coordinates | `Products.exists_zero_stiefel`, `Products.exists_zero_stiefel_le` | `Index/Products/Stiefel.lean` |
| Maps `V_k(ℝ^n) → (V_{ε₀} ⊕ ⋯ ⊕ V_{ε_{k-1}})^{⊕(n-k)}` have a zero (Fadell–Husseini; arXiv:1902.00935, Theorem 3.1) | `Products.exists_zero_stiefel_fadellHusseini` | `Index/Products/Stiefel.lean` |

`Audit/Products.lean` guards these results.

**The Fadell–Husseini ideal and Volovikov's index.** For `G = (ℤ/2)^k` acting on `X`, the
ideal `FadellHusseini.index X ⊆ 𝔽₂[u₀, …, u_{k-1}]` consists of the polynomials `p` with
`p(π^* u) = 0` in `H^*(X_G; 𝔽₂)`, where the variable `uᵢ` stands for the class
`uᵢ = (B prᵢ)^* e ∈ H¹(BG; 𝔽₂)` and `π : X_G → BG` is the Borel projection (E. Fadell,
S. Husseini, Ergodic Theory Dynam. Systems 8 (1988)). The ideal is taken through the classes
`uᵢ`; the index of a point is `0`, so `p ↦ p(u)` is injective. On spheres, `ℤ/2` acts
antipodally through the instance `FadellHusseini.instMulActionSphere`, and `(ℤ/2)^k` acts on
`∏ S^{nᵢ}` factorwise. For a prime `p` and any group `G`, Volovikov's index `i_G(X) ∈ ℕ∞` is the
least degree in which `π^* : H^*(BG; 𝔽_p) → H^*(X_G; 𝔽_p)` is not injective (A. Yu. Volovikov,
Sb. Math. 191 (2000)). Volovikov, Math. Notes 59 (1996), §3, takes instead the last degree through
which `π^*` is injective, one less when finite; the library keeps the first degree of failure.
`FadellHusseini.mono_sphereClass_ne_zero` (through the Borel
construction) parallels `Products.mono_antipodalClass_ne_zero` (through `w₁`,
`Index/Products/Spheres.lean`), and `Products.exists_zero_of_not_mem_span` is the contrapositive
of `euler_mem_index` together with `index_spheres`.

| Result | Lean name | File |
|---|---|---|
| Degree-one classes add along products of characters: `(B(χχ'))^* c = (Bχ)^* c + (Bχ')^* c` | `FadellHusseini.pb_classifyingSpaceMap_mul` | `Index/FadellHusseini/Linear.lean` |
| The index ideal; an equivariant map `X → Y` gives `index Y ≤ index X` | `FadellHusseini.index`, `FadellHusseini.mem_index_iff_pullTotal`, `FadellHusseini.index_anti` | `Index/FadellHusseini/Ideal.lean` |
| Euler classes: functions `φⱼ` without a common zero, `φⱼ` transforming by `χ_{Sⱼ}`, give `∏ⱼ ∑_{i ∈ Sⱼ} uᵢ ∈ index X` | `FadellHusseini.euler_mem_index` | `Index/FadellHusseini/Euler.lean` |
| Finite products of quotient coverings; restriction along an isomorphism of groups | `IsQuotientCoveringMap.pi`, `IsQuotientCoveringMap.of_monoidHom` | `Index/FadellHusseini/Covering.lean` |
| `index (∏ S^{nᵢ}) = ⟨uᵢ^{nᵢ+1}⟩` (Fadell–Husseini); `index pt = 0` | `FadellHusseini.index_spheres`, `FadellHusseini.index_punit`, `FadellHusseini.classOf_eq_zero_iff` | `Index/FadellHusseini/Spheres.lean` |
| Volovikov's index: monotone; `≥ 1` for nonempty `X`, `≥ d + 2` for `d`-connected `X` | `Volovikov.volovikovIndex`, `Volovikov.volovikovIndex_anti`, `Volovikov.one_le_volovikovIndex`, `Volovikov.le_volovikovIndex_of_isNConnected` | `Index/FadellHusseini/VolovikovIndex.lean` |
| `i_G(X) ≤ mn` for an elementary abelian `p`-group if `m` functions `φⱼ` transforming by nontrivial characters have no common zero (`n = 1` for `p = 2`, `n = 2` otherwise); equality for `(mn - 2)`-connected `X`; `i_{ℤ/2}(Sⁿ) = n + 1` | `Volovikov.volovikovIndex_le_of_characters`, `Volovikov.volovikovIndex_eq_of_characters`, `Volovikov.volovikovIndex_sphere` | `Index/FadellHusseini/VolovikovIndex.lean` |

`Audit/FadellHusseini.lean` guards these results.

**Ramos parity.** `Products.ramosParity n χ` is the coefficient of `uⁿ` in
`∏ j, ∑ i ∈ χ j, uᵢ` over `ZMod 2`, for a finite character index type: the parity of E. A. Ramos
(*Equipartition of mass distributions by hyperplanes*, Discrete Comput. Geom. 15 (1996)). Its
recursion omits terms whose sphere dimension is zero. For every admissible equivariant map, the
degree parity on the product of upper hemispheres equals this coefficient. The comparison uses a
paired radial collar and a moment-curve reference map with regular zeros.

| Result | Lean name | File |
|---|---|---|
| Coefficient parity equals the choice count modulo two | `Products.ramosParity_eq_choiceCount` | `Index/Products/Ramos.lean` |
| Reindexing character summands and sphere factors | `Products.ramosParity_reindex`, `Products.ramosParity_reindex_factors` | `Index/Products/Ramos.lean` |
| Ramos recursion, singleton characters and zero-dimensional factors | `Products.ramosParity_snoc`, `Products.ramosParity_snoc_singleton`, `Products.ramosParity_snoc_singleton_zero`, `Products.ramosParity_zero_factor` | `Index/Products/Ramos.lean` |
| Parity one implies a zero of every equivariant representation-valued map | `Products.exists_zero_of_ramosParity` | `Index/Products/Ramos.lean` |
| Equivariant extension from a closed invariant subset of a Stiefel manifold | `Z2.Stiefel.exists_equivariant_extension` | `Index/Products/StiefelExtension.lean` |
| Product of upper hemispheres as a norm ball; boundary-degree and zero-count formulas | `Products.closedBallHomeomorphB`, `Products.degParity_eq_boundaryDegree`, `Products.degParity_eq_ncard_zeros` | `Index/Products/RamosDegree/Chart.lean`, `Index/Products/RamosDegree/Basic.lean` |
| Brouwer degree as a finite sum of local homological indices | `brouwerLocalIndex`, `brouwerDegree_eq_sum_localIndex` | `Obstruction/LocalIndex.lean` |
| Degree parity is independent of the admissible map | `Products.degParity_eq_of_admissible` | `Index/Products/RamosDegree/Invariant.lean` |
| Degree parity equals the Ramos coefficient | `Products.degParity_eq_ramosParity` | `Index/Products/RamosDegreeComparison.lean` |
| Equivariant avoidance for products of spheres (from `Hyperoctahedral.GrpAct.exists_avoid`) | `Products.RamosAvoid.exists_avoiding_homotopy` | `Index/Products/RamosDegree/Avoid.lean` |
| Dimension bounds for coordinate strata of sphere products | `Products.SphereStratum.dimH_image_Icc_prod_le` | `Index/Products/SphereStrata.lean` |
| Degree comparison by paired radial collar pieces | `RadialCollar.even_sub_degrees`, `Products.RamosCollar.even_degree_difference` | `Obstruction/RadialCollar.lean`, `Index/Products/RamosInvariance.lean` |
| Reference zeros, local homeomorphisms and degree parity | `Products.RamosReference.ncard_referenceZeros`, `Products.RamosReference.isLocalHomeomorphOn_referenceMap_chartB`, `Products.RamosReference.degParity_referenceMap_eq_ramosParity` | `Index/Products/RamosReference.lean`, `Index/Products/RamosReferenceRegular.lean`, `Index/Products/RamosReferenceDegree.lean` |

`Audit/Ramos.lean` and `Audit/RamosDegree.lean` guard these results. The numbered statements and
restricted frame space of Corollary 3.5 are in
[`papers/1902.00935`](../papers/1902.00935/README.md).

### Topological K-theory and odd families of invertible matrices

`Adams/` (namespace `TopComb.Adams`) proves that an odd continuous family `S^{q-1} → GL_q(ℝ)`
exists only for `q ∈ {1, 2, 4, 8}` (J. F. Adams, *On the non-existence of elements of Hopf
invariant one*, 1960, and *Vector fields on spheres*, 1962), by the complex K-theory of
`ℝP^{2k+1}` (M. F. Atiyah, *K-Theory*, §2.7; Adams–Atiyah, *K-theory and the Hopf invariant*,
1966). `KTheory/` (namespace `TopComb.KTheory`) builds complex topological K-theory of compact
Hausdorff spaces from continuous families of projections, with relative groups, excision and
clutching. The modules for the main theorem are used by `papers/2210.13981` (Lemma 2.3 and
Theorem 1.2 for `d = 2n + 1`). Bott periodicity is proved as the Thom isomorphism for complex
line bundles and as the product isomorphism `K(X) ⊗[ℤ] K(S²) ≅ K(X × S²)` (Atiyah–Bott, *On the
periodicity theorem for complex vector bundles*, 1964). The sphere formulas `K̃(S^{2r}) ≅ ℤ`
(also for `r = 1`) and `K̃(S^{2r+1}) = 0` are not stated.

| Result | Lean name | File |
|---|---|---|
| Odd families `S^{q-1} → GL_q(ℝ)` force `q` to be a power of two (H. Hopf, 1941) | `Adams.exists_eq_two_pow_of_oddGL` | `Adams/Hopf.lean` |
| Odd families `S^{2k+1} → GL_a(ℂ)` force `2ᵏ ∣ a` | `Adams.two_pow_dvd_of_oddGL_complex` | `Adams/OddGL.lean` |
| Odd families `S^{q-1} → GL_q(ℝ)` force `q ∈ {1, 2, 4, 8}`; likewise bilinear maps without zero divisors; `n` odd independent tangent fields on `Sⁿ` force `n ∈ {0, 1, 3, 7}` | `Adams.eq_one_or_two_or_four_or_eight_of_oddGL`, `Adams.eq_one_or_two_or_four_or_eight_of_bilinear`, `Adams.eq_zero_or_one_or_three_or_seven_of_frame` | `Adams/OddGL.lean` |
| `K(X × S²)` is generated over `K(X)` by `1` and `[H]`, with `([H] - 1)² = 0` | `KTheory.K_prod_sphere_generated` | `KTheory/Clutching/Generation.lean` |
| Unique coefficients in the basis `1, [H] - 1` of `K(X × S²)` over `K(X)` | `KTheory.bottSplitEquiv`, `KTheory.bottSplit_unique` | `KTheory/Bott.lean` |
| The external product is a natural ring isomorphism `K(X) ⊗[ℤ] K(S²) ≅ K(X × S²)` | `KTheory.bottTensorEquiv`, `KTheory.bottTensorEquiv_natural` | `KTheory/BottTensor.lean` |
| Every fixed-rank complex bundle core is isomorphic to a projection range bundle | `KTheory.BundleBridge.exists_iso_rangeCore` | `KTheory/BundleRange.lean` |
| Bundle classes are independent of projection presentations and additive under Whitney sum | `KTheory.bundleToK_eq`, `KTheory.bundleToK_whitneySum` | `KTheory/BundleClass.lean`, `KTheory/BundleSum.lean` |
| Thom isomorphism `K(X) ≅ K(D(V), S(V))`, `a ↦ π^* a · λ_V`, for a complex line bundle `V` | `KTheory.thomHom_bijective` | `KTheory/Thom.lean` |
| `K(ℂPᵏ) ≅ ℤ[y]/(y^{k+1})`, `y = [H] - 1` | `KTheory.cpRingEquiv` | `KTheory/ComplexProjectiveRing.lean` |
| `[L_ℂ] - 1` has additive order `2ᵏ` in `K(ℝP^{2k+1})` | `KTheory.addOrderOf_rpLineC_sub_one` | `KTheory/RealProjective.lean` |

**Odd families of invertible matrices.** `Adams/Hopf.lean` proves Hopf's theorem for odd
families `S^{q-1} → GL_q(ℝ)` (`Adams.OddGL ℝ (q - 1) q`), for maps `S^{q-1} × S^{q-1} → ℝ^q ∖ 0`
odd in each variable (`Adams.exists_eq_two_pow_of_odd_odd`) and for bilinear maps
`ℝ^q × ℝ^q → ℝ^q` without zero divisors (`Adams.exists_eq_two_pow_of_bilinear`): for
`q = 2^t + r` with `0 < r < 2^t`, the map `(u, x) ↦ M u x` restricted to equatorial subspheres
`S^{2^t} × S^r` contradicts `hopf`. `Adams/Arithmetic.lean` proves that for even `q > 0`,
`2^{q/2 - 1} ∣ q` iff `q ∈ {2, 4, 8}` (`Adams.two_pow_half_sub_one_dvd_iff`,
`Adams.eq_one_or_two_or_four_or_eight_of_oddGL_of_dvd`). `Adams/Families.lean` constructs odd
families: the complexification (`Adams.OddGL.complexify`, `OddGL.toComplexOdd` onto `S^{2k+1}`),
`u ↦ μ(u, ·)` for a bilinear map without zero divisors (`OddGL.ofBilinear`), and
`u ↦ [v₁(u) ⋯ vₙ(u) | u]` for odd, pointwise independent tangent fields on `Sⁿ`
(`OddGL.ofFrame`). `Adams/OddGL.lean` combines these with the order of `[L_ℂ] - 1` in
`K(ℝP^{2k+1})`.

**The K-ring.** `KTheory/Projection.lean` defines continuous families of orthogonal projections
`P : X → M_N(ℂ)` (`KTheory.Proj X N`), the model of complex vector bundles, and their homotopies
(`KTheory.Proj.Homotopic`); `KTheory/Homotopy.lean` shows that homotopy is an equivalence
relation compatible with pullback. `KTheory/Retract.lean` retracts near-projections onto
projections by continuous functional calculus (`KTheory.Proj.ofNear`), so families with
`‖P x - Q x‖ ≤ 1/2` are homotopic (`Proj.homotopic_of_norm_sub_le`). `KTheory/MvN.lean`:
Murray–von Neumann equivalence `KTheory.MvNEquiv` (`p = vᴴ v`, `q = v vᴴ`), block sums
`Proj.blockSum` and Kronecker products `Proj.kron` with their laws up to equivalence,
`P ⊕ (1 - P) ~ 1`, and the rotation trick (`Proj.homotopic_blockSum_zero_of_mvnEquiv`).
`KTheory/Polar.lean`: by the polar decomposition, homotopic families on a compact space are
equivalent (`Proj.Homotopic.mvnEquiv`), and stable homotopy `Proj.StablyHomotopic` is
Murray–von Neumann equivalence (`Proj.stablyHomotopic_iff_mvnEquiv`).

`KTheory/Monoid.lean` gives the commutative semiring `KTheory.Vect X` of equivalence classes under
block sum and Kronecker product, and `KTheory/Basic.lean` the K-ring `KTheory.K X`, its
Grothendieck ring (TauCeti's `Algebra.GrothendieckAddGroup` ring structure), with classes
`Proj.toK`: `[P] = [Q]` iff `P ⊕ 1_n ~ Q ⊕ 1_n` (`Proj.toK_eq_toK_iff`), homotopy invariance on
compact spaces (`Proj.Homotopic.toK_eq`), and every class is `[P] - n`
(`K.exists_eq_toK_sub_natCast`). `KTheory/Pull.lean`: the ring homomorphisms `KTheory.pull f`,
functorial and homotopy invariant on compact spaces (`pull_eq_of_homotopic`), the rank
`K.rankAt x : K X →+* ℤ`, and the reduced group `KTheory.Ktilde x₀`. `KTheory/OddMap.lean`: an
odd family `Sᵏ → GL_a(ℂ)` (or its real form) gives, with the unitary part `M (Mᴴ M)^{-1/2}`
(`KTheory.unitaryPart`), an equivalence between `L_ℂ ⊗ 1_a` and `1_a` on `ℝPᵏ`
(`Adams.OddGL.mvnEquiv_rpLineC_kronecker`), hence `a · ([L_ℂ] − 1) = 0` in `K(ℝPᵏ)`
(`Adams.OddGL.natCast_mul_rpLineC_sub_one`, `natCast_mul_rpLineC_sub_one_real`).

**Vector bundles and projection classes.** `KTheory/BundlePresentation.lean` represents every
complex `TauCeti.FiniteRankBundleCore` over a compact Hausdorff base as a direct summand of a
finite trivial bundle. A `BundleBridge.ProjectionPresentation A P` consists of continuous bundle
maps whose composites are the identity of `A` and the orthogonal projection `P`.
`KTheory/BundleRange.lean` identifies this presentation with TauCeti's `rangeVectorBundle`:
`BundleBridge.ProjectionPresentation.rangeIso` is an isomorphism of bundle cores, compatible
with their inclusions into the trivial ambient bundle. `KTheory/BundleClass.lean` defines
`bundleToVect` and `bundleToK`, independent of the presentation and invariant under bundle
isomorphism. `KTheory/BundleSum.lean` proves their Whitney-sum and trivial-bundle formulas.
TauCeti's core has one fixed rank on the whole base. The projection model also permits ranks
that vary across clopen components; the bundle bridge is stated for the fixed-rank cores.

**Relative groups and excision.** `KTheory/Relative.lean` defines `KTheory.KRel X A` by
difference elements (`KTheory.Triple`: families of projections `p`, `q` on `X` with a family of
partial isometries `v` from `p` to `q` on `A`), modulo isomorphism and trivial elements (those
whose `v` extends to `X`), with `KRel.toK : K(X, A) → K(X)`, `[p, q, v] ↦ [p] - [q]`,
half-exactness of `K(X, A) → K(X) → K(A)` (`KRel.range_toK`), pullback along maps of pairs
(`KRel.pull`), and the `K(X)`-module structure (`KRel.toK_smul`). `KTheory/Excision.lean`: on a
normal space with closed `A`, inverses (`Triple.cls_neg`: `[q, p, vᴴ] = -[p, q, v]`, via
Whitehead's lemma for partial isometries), so every element is one class (`KRel.exists_eq_cls`);
extension of isometric embeddings (`exists_partialIsometry_extension`); and excision for a closed
cover `X = B ∪ C`, `KRel.excision : K(X, C) ≃+ K(B, B ∩ C)`. `KTheory/DiscBundle.lean`: for the
disc and sphere bundles `D(V)`, `S(V)` of a bundle on a compact space, `K(X) ≃+* K(D(V))`
(`Proj.discRingEquiv`) and the exactness of `K(D(V), S(V)) → K(X) → K(S(V))`
(`Proj.range_toKZero`). `KTheory/Contractible.lean`: on a compact contractible space every class
is its rank (`KTheory.K.eq_rankAt_of_contractible`); for a closed contractible subspace `A` of a
normal space, `K(X, A) → K(X)` is injective (`KTheory.KRel.toK_injective_of_contractible`) and
`K(X) ≃+ ℤ × K(X, A)` (`KTheory.KRel.contractibleSplit`).

**Clutching over `X × S²`.** `KTheory/Clutching/` proves `KTheory.K_prod_sphere_generated`
(Atiyah, *K-Theory*, Theorem 2.2.1; Atiyah–Bott, 1964) with idempotent families
`X → M_α(ℂ)` (`KTheory.IdemFamily`, `Clutching/Idempotent.lean`: algebraic equivalence and the
Kaplansky projection; their classes `IdemFamily.toK` in `Clutching/Class.lean`).
`Clutching/Lifting.lean` lifts paths of idempotents to paths of invertible matrices
(`KTheory.exists_lift_idem`); `Clutching/Sphere.lean` writes `S²` as the suspension of the circle
(`KTheory.descendS2`); `Clutching/Construction.lean` defines clutching paths
`KTheory.ClutchPath`, shows that every family is clutched (`ClutchPath.exists_idem_eq`) and
reduces every clutching to a standard one `KTheory.clutch G`
(`ClutchPath.equivalent_clutch_reduce`).
`Clutching/Laurent.lean` (Stone–Weierstrass, `KTheory.exists_poly_homotopy`),
`Clutching/Polynomial.lean` (degree reduction, `KTheory.exists_polyFun_reduce`),
`Clutching/Riesz.lean` (Riesz projections of pencils, `KTheory.rieszProj_mul_rieszProj`) and
`Clutching/Linear.lean` (`KTheory.exists_toK_clutch_linear`) reduce to linear clutching;
`Clutching/Product.lean` gives the Bott class `KTheory.bottK` with `([H] - 1)² = 0`
(`bottK_sub_one_sq`), and `Clutching/Generation.lean` the theorem, with `[H]` pulled back from
`S²` (`KTheory.bottK_eq_pull`).

**Product Bott periodicity.** `KTheory/Bott.lean` gives the unique expression
`π* a + π* b · ([H] - 1)` for every class in `K(X × S²)` (`bottSplit_unique`), and the additive
equivalence `bottSplitEquiv : K(X) × K(X) ≃+ K(X × S²)`, natural under pullback of the base.
`KTheory/BottDifference.lean` constructs relative difference classes of maps agreeing on a
subspace. Applying it to the disc quotient and the north section sends `[H] - 1` to the Thom
class, whose coefficient is determined by the Thom isomorphism. `KTheory/BottClutching.lean`
supplies the unitary clutching identities for this comparison.
`KTheory/ExternalProduct.lean` defines the canonical external product and proves its naturality;
`KTheory/BottTensor.lean` proves that this map is an isomorphism of rings
(`bottTensorEquiv`). Its sphere generator `sphereBott` satisfies `sphereBott_sq`.

**The Thom isomorphism.** For a line bundle `V` (`KTheory.Proj.IsLine`), the modules
`KTheory/Clutching/Twisted*.lean` describe `K(D(V), S(V))` by clutching data over `S(V)`:
`TwistedBasic.lean` (difference elements `KTheory.SIso`, homotopy invariance, `SIso.cls_comp`),
`TwistedPolar.lean` (injective clutching functions `KTheory.SMap`, normalised by
`KTheory.polarPart`), `TwistedNormal.lean` (every element is such a class,
`KTheory.SMap.exists_eq_cls`), `TwistedLinear.lean` (the Thom class `KTheory.thomClass`, the Thom
homomorphism `KTheory.thomHom`, and linear clutching data in its image,
`KTheory.SMap.cls_mem_range_of_linear`), `TwistedPoly.lean` (polynomial and tame functions by
Stone–Weierstrass, `KTheory.SMap.cls_mem_range`), `TwistedPull.lean` (pullback,
`KTheory.SIso.cls_pull`), `TwistedTrivial.lean` (class zero gives a homotopy to data constant on
the fibres, `KTheory.SIso.exists_homotopy_const_of_cls_eq_zero`), `TwistedRiesz.lean` (Riesz
projections of matrix pencils, `KTheory.rieszPt`), `TwistedNu.lean` (the Atiyah–Bott index `ν`,
`KTheory.SMap.nuLin`), `TwistedDegree.lean` (degree along the fibre rotations,
`KTheory.Proj.hdeg`) and `TwistedReduce.lean` (the reduction `[[0, (v̂ q)], [-T, 1]]`,
`KTheory.SMap.lin`, and the invariance of `ν` along chains of homotopies,
`KTheory.SMap.nuLin_eq_of_joined_true`). `KTheory/Thom.lean`: the Thom class restricts to
`1 - [V]` on the zero section (`KTheory.toKZero_thomClass`), every element of `K(D(V), S(V))` is
`π^* a · λ_V` (`KTheory.exists_eq_smul_thomClass`), the kernel of `K(X) → K(S(V))` consists of
the multiples of `1 - [V]` (`KTheory.pull_sphereProj_eq_zero_iff_of_isLine`), and the Thom
homomorphism is bijective (`KTheory.thomHom_bijective`).

**Projective spaces.** `KTheory/LineBundles.lean` gives the line bundles as rank-one projection
families (`KTheory.rankOne`, `KTheory.Proj.ofUnitVec`): the tautological real line bundle on
`ℝPⁿ` (`KTheory.rpLine`) and its complexification `L_ℂ` (`KTheory.rpLineC`), the tautological
bundle `H` on `ℂPⁿ` (`KTheory.cpLine`) and `H² = H ⊗ H` (`KTheory.cpLineSq`), and the disc and
sphere bundles of a projection family (`KTheory.Proj.discBundle`, `Proj.sphereBundle`), with the
disc bundle deformation retracting onto the zero section (`Proj.discHomotopyEquiv`).
`KTheory/RealProjectiveGeometry.lean` identifies `ℝP^{2k+1}` with the circle bundle `S(H²)` over
`ℂPᵏ` (`KTheory.rpSphereBundleHomeomorph`), with the pullback of `H` equivalent to `L_ℂ`
(`KTheory.rpLinePartialIsometry`). `KTheory/ComplexProjectiveGeometry.lean` trivializes `H` on
the affine charts (`KTheory.cpChartSection`) and decomposes `ℂP^{k+1}` into a contractible cap
(`KTheory.cpCapHomeomorph`) and a tube homeomorphic to the disc bundle `D(H)` over `ℂPᵏ`
(`KTheory.cpTubeHomeomorph`).

`KTheory/ComplexProjective.lean`: excision `KTheory.cpExcision k : K(ℂP^{k+1}, cap) ≃+
K(D(H), S(H))`, compatible with the module structures (`cpExcision_smul`), the splitting
`KTheory.cpCellSplit k`, and `y^{k+1} = 0` in `K(ℂPᵏ)` for `y = [H] - 1`
(`KTheory.cpY_pow_eq_zero`). `KTheory/ComplexProjectiveRing.lean`: excision sends the cap class
to the Thom class of `H` (`KTheory.cpExcision_cpCapClass`), whose image in `K(ℂP^{k+1})` is `-y`
(`KTheory.cpRelToK_thomClass`), so `K(ℂPᵏ)` is generated by `y` (`KTheory.cpPolyHom_surjective`)
with the single relation `y^{k+1} = 0` (`KTheory.cpEval_eq_zero_iff`), and
`KTheory.cpRingEquiv k : ℤ[y]/(y^{k+1}) ≃+* K(ℂPᵏ)` sends `y` to `[H] - 1`.
`KTheory/RealProjective.lean`: along `π : ℝP^{2k+1} → ℂPᵏ`, `π^* [H] = [L_ℂ]`
(`KTheory.pull_rpToCP_cpLine`) and `[L_ℂ]² = 1` (`KTheory.toK_rpLineC_sq`); by the Gysin
sequence the kernel of `π^*` is the ideal `(2y + y²)`
(`KTheory.pull_rpToCP_eq_zero_iff_exists_mul`), so `n ([L_ℂ] - 1) = 0` forces `2ᵏ ∣ n`
(`KTheory.two_pow_dvd_of_intCast_mul_rpLineC_sub_one`) and `[L_ℂ] - 1` has order exactly `2ᵏ`
(`KTheory.addOrderOf_rpLineC_sub_one`). `KTheory/ProjectiveAlgebra.lean` supplies the algebra:
the class of `y` in `ℤ[y]/(y^{k+1}, 2y + y²)` has additive order `2ᵏ`
(`KTheory.addOrderOf_X_quot`, `KTheory.addOrderOf_eq_two_pow_of_ker_eq`,
`KTheory.two_pow_dvd_of_intCast_mul_mem_span`).

`Audit/Adams.lean` guards the theorems of `Adams/Hopf.lean` and `Adams/OddGL.lean`;
`Audit/AdamsProjective.lean` the arithmetic, the odd families and the geometry of projective
spaces; `Audit/KTheoryCore.lean` the K-ring; `Audit/KTheoryRelative.lean` the relative groups and
excision; `Audit/Clutching.lean` the generation theorem for `X × S²`;
`Audit/TwistedClutching.lean` and `Audit/Thom.lean` the Thom isomorphism;
`Audit/KTheoryComplexProjective.lean` the K-theory of `ℂPᵏ`; and
`Audit/KTheoryRealProjective.lean` that of `ℝP^{2k+1}`. `Audit/KTheoryBott.lean` and
`Audit/KTheoryExternalProduct.lean` guard product Bott periodicity, and
`Audit/KTheoryBundle.lean` guards the vector-bundle bridge.

### The crosspolytope boundary and Fan-type covering theorems

* `Index/Crosspolytope.lean` (arXiv:2010.11996 and arXiv:2509.07247): constructions on the
  boundary `{z | ∑ |zᵢ| = 1}` of the crosspolytope, the deleted join `(Δ_M)^{*2}_Δ`. Supports
  `posSupp`, `negSupp` and normalized positive parts `(posMass z)⁻¹ • posCoords z`; the radial
  projection `crossNormalize`; `sphereToDeletedJoin`, equivariant for interchange of the two join
  factors, and `boundarySphereMap`, whose antipodal values have disjoint supports
  (arXiv:2010.11996); the odd join map `simplexJoinMap` of a map of the simplex, whose zeros give
  disjoint faces with meeting images (`simplexJoinMap_eq_zero`); the covering map `coverMap` of
  closed sets and their images under an involution, with the limit `exists_of_forall_thickening`
  over thinner thickenings; and the covering theorem `exists_pattern_of_odd`: for closed
  `Aᵢ ⊆ Sⁿ` with `Aᵢ ∩ −Aᵢ = ∅` whose copies `±Aᵢ` cover `Sⁿ`, and an odd map
  `f : ℝ^{M+1} ∖ 0 → ℝⁿ`, some zero of `f` has sign pattern `(S, T)` with
  `⋂_S Aᵢ ∩ ⋂_T (−Aᵢ) ≠ ∅` (arXiv:2509.07247), from the single-sphere theorem
  `BorsukUlam.exists_zero_of_odd`. `sum_abs_pos` is in
  `Tverberg/Constraints/Crosspolytope.lean`. The audit is `Audit/Crosspolytope.lean`.
* `Index/LabelingComplex.lean` (namespace `TopComb.LabelingComplex`): the labeling complex
  `Λ(K, f)` on `V ⊕ V` of a labeled complex (Section 4.1 of arXiv:2509.07247,
  `labelingComplex`, used by `papers/2509.07247` as `FanCovering.labelingComplex`), its simp
  lemmas and sign exchange (`image_swap_mem_labelingComplex_iff`), and Corollary 4.6(iii) of
  arXiv:2509.07247 with `Λ(K, f)` (`exists_image_eq_univ_of_map`): an equivariant map
  `S^{n−1} → |Λ(K, f)|` for `f : V → [n]` gives a face of `K` with all `n` labels (Borsuk–Ulam
  for the consecutive differences of the label weights). `Audit/LabelingComplex.lean` guards it.
* `Index/CarrierExtension.lean` (namespace `TopComb.CarrierExtension`): equivariant maps with
  connected carriers (`exists_equivariant`): for a finite complex `K` with a free simplicial
  involution and sets `C s` of a space `Y`, monotone in the face `s`, with `C s` nonempty for a
  vertex and every map `Sⁿ → C s` null-homotopic when `|s| = n + 2`, and an involution `τ` of `Y`
  compatible with `C`, there is an equivariant map `h : |K| → Y` with `h p ∈ C (supp p)`. The map
  is built over the skeleta: on a face it extends the map on the boundary sphere over TauCeti's
  ball model of the closed simplex (`exists_ballHomeomorph`, `exists_extension_face`), one face of
  each antipodal pair is extended and the other is defined by symmetry, and the pieces glue over
  the finite closed cover by closed faces (`continuousOn_skel`).
* `Index/TopologicalHall.lean` (namespace `TopComb.TopologicalHall`): Lemma 4.9 of
  arXiv:2509.07247 (`exists_equivariant_map_of_hallCondition`): if the subcomplexes `K[f⁻¹(A)]`
  (`Nerve.fullSub`) induced on the vertices with labels in `A` are `(|A| − 2)`-connected for all
  nonempty `A ⊆ [n]` (`HallCondition`), there is an equivariant map `S^{n−1} → |Λ(K, f)|`;
  and the topological Hall theorem of Aharoni–Haxell and Meshulam (`exists_image_eq_univ`,
  Theorem 4.4 of arXiv:2509.07247): some face carries all labels. The domain is the boundary of
  the crosspolytope (`crossCx`, the `Fin n ⊕ Fin n` encoding of `Nerve.crossBoundary`, with the
  odd radial map `crossPoint` from the sphere, through `crossNormalize`); the carrier of a face
  `Ã` is the join of the subcomplexes induced on its positive and negative labels
  (`carrier_eq_poly`), `(|Ã| − 2)`-connected by `isConnBelow_poly_join` (`isConnBelow_carrier`).
  Vertex types are in `Type` (as in `Connectivity/Join.lean`). `Audit/TopologicalHall.lean`
  guards these results and those of `Index/CarrierExtension.lean`.
* `Index/KneserBoxComplex.lean`: the box complex of the Kneser graph `KG(F)` (`kneserGraph`) of a
  family `F` of nonempty subsets of a finite set (Remark 4.7 of arXiv:2509.07247, for its
  Theorem 4.2 of Simonyi–Tardos). If the colorability defect `cd(F) = colorabilityDefect 2 F` is
  at least `e + 1`, there is an equivariant map `Sᵉ → B₀(KG(F))`
  (`BoxComplex.coindexGE_kneserGraph`): the points `a` get distinct parameters `tₐ`, a point `x`
  of the sphere gives the values `ℓₐ(x) = ∑ₖ xₖ tₐᵏ` of a nonzero polynomial of degree at most
  `e` (at most `e` of them vanish, `card_filter_sum_mul_pow_eq_zero_le`), and a member `S` gets
  the weights `∏_{a ∈ S} max(±ℓₐ(x), 0)` on the two sides. Also the printed form of the defect,
  `n − max{|A ∪ B| : no member of F in A or in B}` with `A`, `B` not necessarily disjoint
  (`isGreatest_card_union_colorabilityDefect`). `Audit/KneserBoxComplex.lean` guards them. For
  the Kneser graphs `KG(n, k)` of `k`-subsets, `B₀(KG(n, k))` is `(n - 2k)`-connected through the
  neighbourhood complex (`NeighborhoodComplex.connGE_points`, `NeighborhoodComplex.connGE_kneser`,
  `Nerve/NeighborhoodComplex.lean`), and `Index/SchrijverBoxComplex.lean` gives a second odd map
  `S^{n-2k+1} → B₀(KG(n, k))` through Gale's lemma and the Schrijver graph
  (`BoxComplex.coindexGE_kneserGraph_gale`; see "Known duplicates").
* `AntipodalCoincidence/` (namespace `TopComb.AntipodalCoincidence`): the antipodal coincidence
  theorem for maps of spheres into complexes (`exists_antipodal_coincidence`) and rainbow points of
  cross-disjoint coverings, Corollary 3.3 of arXiv:2509.07247 as printed (`exists_rainbow`; see
  [below](#the-antipodal-coincidence-theorem-and-rainbow-points-of-coverings-from-arxiv250907247)).
* `Index/BorsukDegree.lean` (namespace `TopComb.BorsukDegree`): Borsuk's odd-degree theorem for
  odd self-maps of spheres and the parity of the number of zeros of an odd map `Sᵐ → ℝᵐ`, used for
  Theorem 2.2 and the count of Remark 2.3 of arXiv:2509.07247; with `Simplicial/SphereFaces.lean`
  (faces of a complex embedded in `Sᵈ`; see "Borsuk–Ulam for a single sphere").

### Convex geometry and linear algebra

* `Por/`: Pór's theorem, occurrence direction: `exists_dense_occurs_of_colorful`,
  `occurs_of_generic`, with universality (`universal`, `stage`, `plines`), the finite Ramsey theorem
  (`ramsey_fin`) and density of general position (`dense_generic`); `Por/Occurs.lean`: the limiting
  argument `isClosed_occurs`. `Por/Theorem.lean`: both halves of Pór's theorem (Theorem 1.6 of
  arXiv:1805.07197) for generic sequences: every colorful partition occurs in every long enough
  generic sequence (`por_occurs`), every other partition fails to occur in generic sequences of
  every length (`por_not_occurs`, from the stretched moment curve), and `por_iff`.
* `Por/StretchedSeq.lean`, `Por/StretchedLeading.lean`, `Por/StretchedColorful.lean`,
  `Por/LevelGreedy.lean`, `Por/LevelPair.lean`, `Por/StretchedBridge.lean`,
  `Por/StretchedConverse.lean`, `Por/StretchedTuples.lean`: the stretched moment curve, whose
  Tverberg partitions are exactly the colorful ones (see
  [below](#colorful-tverberg-partitions-of-the-stretched-moment-curve)).
* `Por/StablePattern.lean`, `Por/StablePair.lean`, `Por/Dominance.lean`,
  `Por/DominantTerm.lean`, `Por/DominantConverse.lean`, `Por/GenericLinear.lean`,
  `Por/TverbergUniversal.lean`: Pór's Theorem 1.7 (arXiv:1805.07197) for points in general
  position, all numbers of parts at once (`exists_subseq_isColorfulTuple_iff`; see
  [below](#pórs-universality-of-tverberg-partitions-arxiv180507197-theorem-17)).
* `Convex/Kirchberger.lean`: the multipartite Kirchberger theorem
  (`exists_isTverbergTuple_card_le`).
* `Convex/StrongGeneralPosition.lean`: strong general position and full independence of finite
  sets in `ℝ^d` (Definition 10 of arXiv:2205.04776; `StrongGeneralPosition`, `FullyIndependent`,
  with projective hulls as spans of the lifts `(x, 1)` in `ℝ^{d+1}`); Lemma 1 of Doignon and
  Valette (`LinearFullyIndependent.insert`: a vector outside finitely many proper subspaces keeps
  a set fully independent); Theorem 11 of arXiv:2205.04776: every large set in general position
  contains `n` points in strong general position that are fully independent
  (`exists_subset_strongGeneralPosition_fullyIndependent`). `Audit/Convex.lean` guards these
  results.
* `Convex/MomentCurve.lean` (namespace `TopComb.MomentCurve`): points of the moment curve
  `point d s = (s, …, s^d)`; weights annihilating the polynomials of degree at most `d` need
  `d + 2` points (`card_le_of_sum_eq_zero`) and alternate in sign on `d + 2` points
  (`mul_neg_of_consecutive`); Lemma 6.3 of arXiv:1607.01003 (`exists_alternating`): meeting
  convex hulls of disjoint point sets on the moment curve contain alternating subsets of sizes
  `⌊d/2⌋ + 1` and `⌈d/2⌉ + 1` with meeting hulls. `Polytope.momentPt` is `point` as a vector of
  `EuclideanSpace ℝ (Fin d)`. `Audit/Convex.lean` guards these results.
* `Convex/MomentRadon.lean` (namespace `TopComb.MomentCurve`): Gale's evenness condition for
  Radon pairs on the moment curve (`exists_strictMono_alternating`): meeting convex hulls of
  disjoint finite point sets on the moment curve in `ℝ^d` contain parameters
  `t₀ < ⋯ < t_{d+1}` alternating between the two sets, whose two classes have meeting hulls; it
  reads `exists_alternating` along the curve and is the form used for Fan's theorem
  (Theorem 1.1 of arXiv:2509.07247). `Audit/MomentRadon.lean` guards it.
* `Convex/Gale.lean` (namespace `TopComb.Gale`): Gale duality for finite point configurations,
  from Section 2.1 of arXiv:2210.15423. A Gale transform is described by its coordinate rows,
  which form a basis of the space of affine relations of the dual configuration
  (`IsGaleDual`); `IsGaleDual.affRel_iff_exists_inner` identifies those relations with linear
  evaluations on the Gale points, `gale_from_complement` constructs a dual pair from
  complementary row spans in a zero-sum hyperplane, `exists_isGaleDual` realizes every centered
  configuration with independent rows as a Gale transform, and
  `linearIndependent_coordinateRows_of_span` supplies row independence for spanning
  configurations. It depends only on Mathlib; `Audit/Gale.lean` guards these results. The
  hyperplane-transversal applications are in [`papers/2210.15423`](../papers/2210.15423/README.md).
* `LinAlg/GeneralPosition.lean`: equivariant general position.
* `LinAlg/PerlesSigron.lean`: Perles–Sigron, strong general position exists:
  `exists_strongGenPos`.
* `LinAlg/StrongGenPosFaces.lean`: the codimension count for affine maps in strong general
  position: `r` pairwise disjoint faces with fewer than `(r - 1) d + r` vertices have images
  without a common point (`StrongGenPos.not_imagesMeet_affMap`, `exists_affMap_not_imagesMeet`;
  the comparison after Corollary 4.7 of arXiv:1607.01003). `Audit/Convex.lean` guards it.

### Polytopes and barycenters

Polytopes are convex hulls of finite sets (`Convex.IsPolytope`) in a finite-dimensional real
normed space; faces are exposed subsets (`Convex.IsFace`), dimension is the dimension of the
affine span (`Convex.affineDim`), and the face theory (Minkowski–Weyl, minimal faces, relative
interiors) is the vendored PaperLib (see "Vendored code"). The `k`-skeleton `skeleton P k` is the
union of the nonempty faces of dimension at most `k`. Namespace `TopComb.Polytope`, except the
constraint lemma (`TopComb`); the results about triangulations of convex sets are in
`TopComb.Polytope.Triangulation`.

| Result | Lean name | File |
|---|---|---|
| Membership in `P^{(k)}` through the minimal face; skeleta of faces; affine invariance | `mem_skeleton_iff`, `skeleton_subset_of_isFace`, `image_skeleton` | `Polytope/Skeleton.lean` |
| The relative frontier of a polytope is the union of its proper faces | `intrinsicFrontier_eq_sUnion` | `Polytope/Skeleton.lean` |
| Products: `P ×ˢ Q` is a polytope, minimal faces and dimensions of products, `(x, y) ∈ (P × Q)^{(m)}` iff `dim σ_x + dim σ_y ≤ m` | `isPolytope_prod`, `isFace_prod`, `minimalFace_prod`, `affineDim_prod`, `mem_skeleton_prod_iff` | `Polytope/Product.lean` |
| The simplex `Δ_N` is a polytope of dimension `N`; the minimal face of `x ∈ Δ_N` has dimension `#(supp x) − 1`, so `x ∈ Δ_N^{(m)}` iff `#(supp x) ≤ m + 1`; `Δ_N^{(0)}` is the vertex set; `Δ_N^{(m)}` is the realization of `sk_m Δ_N` | `isPolytope_simplex`, `affineDim_simplex`, `affineDim_minimalFace_simplex`, `mem_skeleton_simplex_iff`, `mem_skeleton_zero_simplex_iff`, `skeleton_simplex_eq` | `Polytope/Simplex.lean` |
| Images under affine maps: images of polytopes are polytopes; injective affine maps preserve dimensions, faces and skeleta, `g '' P^{(k)} = (g '' P)^{(k)}` | `isPolytope_image_affineMap`, `affineDim_image_of_injective`, `isFace_image_of_injective`, `isFace_inter_preimage`, `image_skeleton_of_injective` | `Polytope/Image.lean` |
| A compact convex set of dimension `m` is a closed `m`-cell | `exists_partialEquiv_ball` | `Polytope/Cells.lean` |
| A polytope is a finite CW complex whose cells are its faces; its skeleta are `P^{(k)}` | `cwComplex`, `finite_cwComplex`, `skeletonLT_cwComplex` | `Polytope/Cells.lean` |
| The `(k+1)`-skeleton of a nonempty polytope is `k`-connected (from Hatcher, Cor. 4.12, in TauCeti) | `isNConnected_skeleton` | `Polytope/Connectivity.lean` |
| Pebble families: a polytope of dimension `e` with `n` vertices carries `n − e` points, off finitely many prescribed affine subspaces, no two in one simplex spanned by vertices | `IsPebbleFamily`, `exists_pebbles` | `Polytope/Pebbles.lean` |
| A map continuous on a convex body that does not decrease any linear functional at its maximizers covers the body | `surjOn_of_le_supporting` | `Polytope/Sperner.lean` |
| Polytopal Sperner lemma of De Loera, Peterson and Su: a Sperner colored triangulation of a polytope with nonempty interior, `n` vertices and dimension `d` has at least `n − d` rainbow facets (arXiv:1701.04955, Theorem 4.1) | `polytopal_sperner` | `Polytope/Sperner.lean` |
| A finite geometric triangulation of a convex set of dimension `k` is a pure weak `k`-pseudomanifold; a ridge lies in one facet iff it lies in a proper exposed face of the space | `Triangulation.isPure`, `Triangulation.isWeakPseudomanifold`, `Triangulation.isBoundaryRidge_iff`, `Triangulation.restrict`, `Triangulation.space_restrict` | `Polytope/Triangulation.lean` |
| Simplicial polytopes and their boundary complexes; the boundary of a triangulation of a simplicial polytope is a carried subdivision of the boundary complex, the carrier of a vertex being the vertex set of its minimal face; Sperner colorings; facets of the boundary complex are facets of the polytope (arXiv:1701.04955, Section 4) | `IsSimplicial`, `boundaryComplex`, `faceCarrier`, `isCarriedSubdivision_boundaryComplex`, `isSpernerColoringWrt_of_faces`, `numFacets_boundaryComplex` | `Polytope/BoundaryComplex.lean` |
| The boundary complex of a simplicial polytope of dimension `d ≥ 1` is a combinatorial `(d − 1)`-sphere (Bruggesser–Mani in PaperLib, through the barycentric subdivision) and a closed `(d − 1)`-pseudomanifold with connected links; it subdivides the boundary of a `d`-simplex with a given facet `H` as a facet of the simplex (arXiv:1701.04955, Theorem 4.2) | `map_barycentricSubdivision_boundaryComplex`, `isCombinatorialSphere_boundaryComplex`, `isClosedPseudomanifold_boundaryComplex`, `exists_isFaceCarriedSubdivision_boundaryComplex` | `Polytope/BoundarySphere.lean` |
| A Sperner colored triangulation of a simplicial `(n + 1)`-polytope with `f` facets has `N` rainbow color sets with `f ≤ n N + 2`, `f + 1 ≤ n N + 2` without stacking vertices unless `P` is a simplex, and at least `f / (n + 2)` rainbow facets (arXiv:1701.04955, Theorem 4.4, from Theorem 4.7) | `numFacets_le_rainbowColorSets`, `numFacets_succ_le_rainbowColorSets`, `numFacets_le_mul_rainbowColorSets` | `Polytope/RainbowFacets.lean` |
| Polytopes given by their points `p`: the boundary complex `boundaryCx p` (vertex sets in a supporting hyperplane) maps onto the frontier; for a simplicial polytope with interior points `bary p` is a homeomorphism from its realization onto the frontier, which is homeomorphic to the unit sphere; a `d`-neighborly polytope in dimension `2d` is simplicial (arXiv:1607.01003, §5) | `boundaryCx`, `IsSimplicialConfig`, `IsNeighborly`, `image_bary_space`, `injOn_bary_space`, `baryHomeomorph`, `nonempty_homeomorph_sphere`, `isSimplicialConfig_of_isNeighborly` | `Polytope/BoundaryCx.lean` |
| Cyclic polytopes `C_D(N + 1)` on the moment curve: simplicial and full-dimensional; Gale's evenness criterion; `C_{2d}(N + 1)` is `d`-neighborly, cyclic intervals of `2d` vertices are faces, and for `N + 1 ≥ 2d + 2` its minimal nonfaces are the `2`-stable `(d + 1)`-sets (arXiv:1607.01003, §5) | `cyclicPts`, `isSimplicialConfig_cyclicPts`, `interior_hull_cyclicPts_nonempty`, `gale_evenness`, `isNeighborly_cyclicPts`, `isExactFace_cyclicPts_interval`, `not_mem_boundaryCx_cyclicPts_of_stable`, `mem_boundaryCx_cyclicPts_iff`, `minNonfaces_boundaryCx_cyclicPts` | `Polytope/Cyclic.lean` |
| Even block sets on `ℤ/n` (disjoint unions of `d` sets `{i, i + 1}`); for `2d + 1 ≤ n` a set lies in one iff it is proper without `2`-stable `(d + 1)`-subsets; the faces of `C_{2d}(N + 1)` are the nonempty subsets of even block sets (the facets in Gale's evenness condition, cyclic form; from arXiv:1410.4336, §5) | `IsEvenBlockSet`, `exists_isEvenBlockSet_superset_iff`, `mem_boundaryCx_cyclicPts_iff_stable`, `mem_boundaryCx_cyclicPts_iff_evenBlock` | `Polytope/EvenBlocks.lean` |
| Coordinates identify the polyhedron of a precomplex on `Fin (N + 1)` with the realization of a `Cx N` with the same faces; for a simplicial polytope with `0` in its interior, the barycentric map is a homotopy equivalence from the realization of the boundary complex to `E ∖ {0}` (radial projection along the gauge; from arXiv:1410.4336, proof of Theorem 5.9) | `polyHomeomorphSpace`, `frontierHomotopyEquiv`, `exists_homotopyEquiv_bary` | `Polytope/BoundaryPoly.lean` |
| Shemer's theorem: the missing faces of a `d`-neighborly `2d`-polytope with at least `2d + 2` vertices have `d + 1` vertices (arXiv:1607.01003, Lemma 5.2), proved with affine dependences in place of Gale diagrams; the face criterion for simplicial polytopes | `card_eq_of_mem_minNonfaces`, `eq_zero_of_nonneg_off_face`, `exists_affDep_of_not_mem_faces`, `exists_affDep_ne_zero` | `Polytope/Neighborly.lean` |
| A continuous self-map of a polytope mapping every face into itself is surjective (Brouwer and the nearest-point projection); a face containing a relative interior point of `S ⊆ P` contains `S` | `surjOn_of_mem_minimalFace`, `nearestPt`, `dist_nearestPt_le`, `subset_of_isFace_of_mem_intrinsicInterior` | `Polytope/Surjective.lean` |
| Fine triangulations of a polytope with its faces as subcomplexes | `exists_fine_triangulation_of_isPolytope` | `Polytope/FineTriangulation.lean` |
| Colored derived subdivisions: coloring the centroid of `s` by `card s − 1` is injective on every simplex | `exists_derived_coloring` | `Polytope/DerivedColoring.lean` |
| Polytopal Sperner–Shapley theorem; colorful polytopal KKMS theorem for every nonempty face, points in the faces and any target point, for closed sets and for sets open in `P` (arXiv:1710.07722, Theorems 1.1, 2.1, 2.2, general form) | `NonemptyFace`, `exists_mem_convexHull_image`, `colorful_komiya`, `colorful_komiya_isOpen` | `Polytope/ColorfulKomiya.lean` |
| Constrained zero sums, for prime powers (arXiv:1411.4417, Theorem 5) | `exists_mem_forall_mem_of_constraint`, `exists_sum_eq_zero_of_constraint` | `Barycenter/Constraint.lean` |
| The configuration polytope `{x ∈ Pⁿ \| ∑ xᵢ = n • p}` and its dimension count | `isPolytope_config`, `sum_affineDim_minimalFace_le`, `exists_mem_skeleton_of_mem_skeleton_config` | `Barycenter/Config.lean` |
| Dobbins' theorem: if `dim P ≤ n k`, every `p ∈ P` is the barycenter of `n` points of `P^{(k)}` (arXiv:1312.4411, Theorem 1; arXiv:1411.4417, Theorem 2; arXiv:1510.07984, Theorem 2.1) | `exists_sum_mem_skeleton_eq`, `exists_barycenter_mem_skeleton` | `Barycenter/Dobbins.lean` |
| Its Minkowski form `n P = P^{(k)} + ⋯ + P^{(k)}` (arXiv:1312.4411, Theorem 1) | `smul_eq_nsmul_skeleton` | `Barycenter/Dobbins.lean` |

The proof of Dobbins' theorem is the constraint method of P. V. M. Blagojević, F. Frick,
G. M. Ziegler (arXiv:1411.4417, arXiv:1510.07984). For `n` a prime power, the `(n−1)`-skeleton
of `config P n p` is `(n−2)`-connected and `𝔖_n`-invariant, and by a dimension count each of its
points has a coordinate in `P^{(k)}`; Volovikov's theorem (`not_isNConnected_of_map_Wne`) applied
to the distances of the coordinates to `P^{(k)}` gives a point with all coordinates in `P^{(k)}`.
General `n` follows by induction over the factorization. The statements hold for every polytope
with `dim P ≤ n k` and all `n`, `k`; the constraint lemma and Dobbins' theorem assume `E : Type`,
the universe of `VolovikovStatement`. `Audit/Polytope.lean` guards these results.

The pebble families are built by induction on the dimension: the pebbles of a facet `H`, generic
with respect to the affine spans of sets of vertices of `H`, are pushed slightly into `P`, all but
one of them, and the remaining one `q₀` gives a pebble `(1 − ε) w + ε q₀` near each vertex `w` off
`H`; barycentric coordinates rule out simplices containing two pebbles. The polytopal Sperner lemma
maps `P` onto itself by the piecewise affine interpolation of the coloring (`vertexInterpolation`)
and takes the facets carrying preimages of `n − d` generic pebbles. `Audit/PolytopeSperner.lean`
guards these results.

A triangulation `T` of a convex set (a finite Mathlib geometric simplicial complex) is pure of
the dimension of its space, and a ridge of `T` lies in at most two facets: two facets on the same
side of the ridge coincide, since their apexes are separated by an affine function vanishing on
the ridge. A ridge lies in exactly one facet iff it lies in a proper exposed face of the space.
For a simplicial polytope `P` the triangulation `Triangulation.restrict T (conv τ)` induced on the
simplex
spanned by a face `τ` of the boundary complex is again a weak pseudomanifold whose boundary is
induced on the facets of the simplex; this gives `isCarriedSubdivision_boundaryComplex`, the
geometric input of Theorem 4.4 of arXiv:1701.04955. `Audit/PolytopeBoundary.lean` guards these
results.

The boundary complex of a simplicial polytope `P` is a combinatorial sphere: sending a face to its
convex hull identifies its barycentric subdivision with PaperLib's order complex of the nonempty
proper faces of `P`, a combinatorial sphere by the theorem of Bruggesser and Mani, and a finite
complex is stellar equivalent to its barycentric subdivision. Combinatorial spheres are closed
pseudomanifolds with connected links (`Combinatorics/Pseudomanifold/Sphere.lean`), which with
`isCarriedSubdivision_boundaryComplex` and Theorem 4.7 gives Theorem 4.4. The subdivision of the
boundary of a simplex by `∂P` (Theorem 4.2) is `exists_isFaceCarriedSubdivision_simplexBoundary`
applied to the boundary complex. `Audit/PolytopeSphere.lean` guards these results.

The colorful polytopal KKMS theorem (arXiv:1710.07722) follows the paper: a fine triangulation
of `P` (from `exists_triangulation_cells` with a grid of boxes), its barycentric derived
subdivision colored by dimension, a labeling of its vertices by faces whose sets contain them,
and the piecewise affine interpolation of the labels, which maps every face of `P` into itself
and is therefore onto (`surjOn_of_mem_minimalFace`, in place of the paper's degree argument); a
compactness argument over the finitely many possible data gives the common point. The open
version shrinks the sets by a Lebesgue number. `Audit/PolytopeKomiya.lean` guards these results.

### Simplex maps and fair division

* `FairDivision/Basic.lean`, `Surjectivity.lean`: barycenters and surjectivity of continuous
  face-preserving simplex maps, proved directly from Tau Ceti Brouwer.
* `FairDivision/Weighted.lean`: strict Hall counting for rectangular stochastic matrices
  and positive matchings after any one room is removed.
* `FairDivision/ClosedCover.lean`, `OpenCover.lean`: robust matchings for closed and open
  preference covers, including the empty-set and whole-space distance conventions.
* `FairDivision/Interpolation.lean`, `Sperner.lean`: common barycentric coordinates for
  piecewise affine interpolation, simplex-face cardinality, weighted-labeling surjectivity,
  and the fully labeled facet form of Sperner existence.
* `FairDivision/Demand.lean`: demand sets on the price simplex; every free room is acceptable
  under closed, nonempty, miserly demand (`free_mem_demand`); completing a matching that avoids
  any one room to a permutation (`exists_perm_of_secretive`).
* `FairDivision/KKM.lean`: KKM and dual KKM covers (`IsKKMCover`, `IsDualKKMCover`, faces
  `simplexFace`); the strong colorful KKM theorem and its dual (`strong_colorful_kkm`,
  `strong_dual_colorful_kkm`; arXiv:1701.04955, Theorems 3.6 and 3.8), and the colorful KKM
  theorem (`colorful_kkm`, Gale; ibid., Theorem 3.3) and its dual (`dual_colorful_kkm`). The
  cover sets live in the ambient coordinate space, and closedness is required there.
* `FairDivision/Pseudomanifold.lean`: a finite geometric triangulation of the standard simplex
  is pure (`exists_face_card_eq_of_supportedIn`, also inside each coordinate face), every ridge
  lies in at most two facets (`encard_incidentFacets_le_two`), a ridge in only one facet lies in
  a coordinate hyperplane (`exists_coord_eq_zero_of_isBoundaryRidge`), and the boundary ridges in
  a coordinate hyperplane triangulate that facet of the simplex (`space_facetBoundaryComplex`).
  So it is a PaperLib `Geometry.SimplexTriangulation` (`toSimplexTriangulation`), and Sperner's
  lemma holds in its parity form: an odd number of fully labeled facets
  (`odd_ncard_fullyLabeled`; arXiv:1702.07325, §2, and arXiv:1701.04955, Lemma 3.1).
* `FairDivision/Bapat.lean`: Bapat's colorful Sperner lemma with its count. For `n + 1` Sperner
  labelings of a triangulation of `Δ_n`, at least `(n + 1)!` pairs of a facet and an ordering
  `v₀, …, v_n` of its vertices have `{c₀(v₀), …, c_n(v_n)}` all colors
  (`factorial_le_ncard_colorful`, `exists_colorful_facet`; arXiv:1701.04955, Theorem 3.5). The
  proof is oriented: a combinatorial Stokes formula for vertex maps to vectors with constant
  coordinate sum (`sum_sign_mul_det`; interior ridges pair off with opposite orientations,
  `det_cons_mul_det_cons_neg`), and inclusion–exclusion over subsets of the labelings, which
  makes the signed count of colorful orderings exactly `(n + 1)!` (`sum_sign_mul_colorDet`).
* `FairDivision/FineTriangulation.lean`: finite triangulations of the standard simplex with all
  faces of diameter at most any `ε > 0` (`exists_fine_triangulation`), by repeated subdivision
  from the centroids, each of which shrinks the diameters by the factor `n / (n + 1)`
  (`exists_subdivision_mesh_le`).

These modules are in namespace `TopComb.FairDivision` and are used by
[`papers/1702.07325`](../papers/1702.07325/README.md) and `papers/1701.04955` (§3).
`Audit/FairDivision.lean` checks their main results.

### Pseudomanifolds, carried subdivisions and rainbow facets

* `Combinatorics/Pseudomanifold/Basic.lean`: connected complexes, links of faces of codimension at
  least two connected (`HasConnectedLinks`), pseudomanifolds with boundary and closed
  pseudomanifolds in the sense of arXiv:1701.04955, §4 (`IsPseudomanifoldWithBoundary`,
  `IsClosedPseudomanifold`, on top of PaperLib's `IsPseudomanifold`), the degree of a vertex
  (`degree`) and the number of facets (`numFacets`).
* `Combinatorics/Pseudomanifold/Normal.lean`: normal pseudomanifolds in the sense of
  arXiv:1602.04131, Section 6 (`IsNormalPseudomanifold K d`: a closed weak `d`-pseudomanifold
  with `IsConnectedComplex` and `HasConnectedLinks`, no finiteness assumed); the link of a vertex
  of a `d`-dimensional normal pseudomanifold, `d ≥ 2`, is a `(d − 1)`-dimensional normal
  pseudomanifold (`IsNormalPseudomanifold.link_singleton`, through
  `incidentFacets_link_singleton`).
* `Combinatorics/Pseudomanifold/Carried.lean`: carried subdivisions (`IsCarriedSubdivision L B
  κ`: the vertex `x` of `L` subdivides the face `κ x` of `B`, and the faces carried by each face
  `τ` of `B` form a weak `(dim τ)`-pseudomanifold whose boundary is carried by the facets of
  `τ`), Sperner colorings with respect to `B` (`IsSpernerColoringWrt`), rainbow facets and their
  color sets (`IsRainbowFacet`, `rainbowColorSets`); Sperner parity on every piece
  (`IsCarriedSubdivision.odd_ncard_rainbow`); every facet of `B` is exhibited by a rainbow facet
  of a weak pseudomanifold `K` with `∂K` carried by `B` (`exists_rainbowFacet_superset`;
  arXiv:1701.04955, Lemma 4.6), by recoloring and PaperLib's parity of panchromatic facets; and
  gluing pieces along a weak pseudomanifold of faces of `B`
  (`IsCarriedSubdivision.isWeakPseudomanifold_carriedSub_restrictTo`).
* `Combinatorics/Pseudomanifold/Stacking.lean`: `n + 1` facets on `n + 2` vertices force a vertex
  whose link is the boundary of a simplex (`exists_link_eq_simplexBoundary`,
  `exists_degree_eq_of_facets`; ibid., Lemma 4.3); stacked complexes (`IsStacked`, by TauCeti's
  stellar subdivisions) are combinatorial spheres (`IsStacked.isCombinatorialSphere`); unstacking
  a vertex of degree `n + 1` (`unstack`) gives a closed pseudomanifold with connected links
  (`isClosedPseudomanifold_unstack`, `stellarSubdivision_unstack`), so such a vertex is a stacking
  vertex unless the complex is the boundary of a simplex (`isStackingVertex_of_degree_eq`).
* `Combinatorics/Pseudomanifold/Rainbow.lean`: a carried subdivision of `B` is one of the
  unstacked complex (`IsCarriedSubdivision.unstack`), and the quantitative Sperner lemma for
  pseudomanifolds (`numFacets_le_of_carriedSubdivision`: `f ≤ n N + 2`, and `f + 1 ≤ n N + 2`
  unless `B` is stacked, for the `N` color sets of rainbow facets; ibid., Theorem 4.7).
* `Combinatorics/Pseudomanifold/Barycentric.lean`: the barycentric subdivision as the complex of
  chains of faces (`chainSubdivision`) of a weak pseudomanifold is a weak pseudomanifold whose
  boundary is the subdivision of the boundary (`isWeakPseudomanifold_chainSubdivision`,
  `pseudomanifoldBoundary_chainSubdivision`); carried subdivisions pass to it
  (`IsCarriedSubdivision.chainSubdivision`); the colorful quantitative Sperner lemma
  (`numFacets_le_colorful`; ibid., Theorem 4.8).
* `Combinatorics/Pseudomanifold/KKM.lean`: a finite complex is a carried subdivision of itself
  (`isCarriedSubdivision_self`); iterated barycentric subdivisions with vertices at barycenters
  have mesh at most `(1 - 1 / (n + 2)) ^ r` times that of `K` (`IsFineSubdivision`,
  `exists_isFineSubdivision`); the colorful quantitative KKM theorem for pseudomanifolds with
  KKM covers of a realization of `K` in a normed space (`IsKKMCover`, `kkmColorSets`,
  `numFacets_le_kkm`; ibid., Theorem 4.9).
* `Combinatorics/Pseudomanifold/PathFollowing.lean`: facewise affine maps `f : K → ℝ^d` in
  barycentric coordinates (`IsPointOf`, `affineValue`), non-degeneracy in general position
  (`IsNondegenerate`: no zero of `f` on a face with at most `d` vertices, no common zero of the
  first `d - 1` components on a face with at most `d - 1` vertices); in each facet, the number of
  zeros of `f` and the number of ridges with a zero of the first `d - 1` components at which the
  last component is positive have the same parity (`even_facet`), and for a finite
  weak `d`-pseudomanifold the number of zeros of `f` and the number of zeros of the first `d - 1`
  components in `∂K` with positive last component have the same parity
  (`even_ncard_zeroSet_add_ncard_posBoundarySet`; ibid., Lemma 4.5, after Ramos).
* `Combinatorics/Pseudomanifold/Sphere.lean`: a combinatorial `n`-sphere (TauCeti's
  `IsCombinatorialSphere`) is a closed `n`-pseudomanifold with connected links
  (`IsCombinatorialSphere.isClosedPseudomanifold`), from PaperLib's strong connectivity and
  links of spheres; a stacked complex other than the boundary of a simplex has a stacking vertex
  (`IsStacked.exists_isStackingVertex`).
* `Combinatorics/Pseudomanifold/Subdivision.lean`: subdivisions with face carriers
  (`IsFaceCarriedSubdivision L B κ`: the face `ρ` of `L` subdivides the face `κ ρ` of `B`, `κ` is
  monotone, and the faces over each face `τ` of `B` (`faceCarriedSub`) form a combinatorial
  `(|τ| − 1)`-ball whose boundary consists of the faces over the facets of `τ`); with `κ ρ` the
  union of the carriers of the vertices of `ρ` this is a carried subdivision
  (`IsFaceCarriedSubdivision.isCarriedSubdivision`); the antistar of a vertex of a combinatorial
  sphere is a ball with the link as boundary (`IsCombinatorialSphere.isCombinatorialBall_deletion`,
  `IsCombinatorialSphere.pseudomanifoldBoundary_deletion`, by Newman's theorem in PaperLib); a
  combinatorial `n`-sphere with a facet `σ` subdivides the boundary of the simplex on `σ ∪ {w}`
  with `σ` a facet of the simplex (`exists_isFaceCarriedSubdivision_simplexBoundary`; ibid.,
  Theorem 4.2), by induction on `n` through the link and the antistar of a vertex of `σ`.

These modules are in namespace `TopComb.Pseudomanifold` and are used by `papers/1701.04955`
(§4); `Normal.lean` is used by `papers/1602.04131` (Section 6). `Audit/Pseudomanifold.lean`
checks their main results, `Audit/PolytopeSphere.lean` those of `Sphere.lean` and
`Subdivision.lean`, and `Audit/NormalPseudomanifold.lean` those of `Normal.lean`.

### PL topology

* `PL/`: cells and equivariant cellular cochains of `Π_r^{d₁,…,d_r}(K)`, the coboundary
  `cobdry`, general position `IsGP` and strong general position `IsStrongGP`, local signs
  `localSign`, the intersection cochain `phi`; the statements `PLApproxStatement`,
  `ObstructionStatement`, `FingerMove` and `GlobalDisjunction`; `corollary_5_2`,
  `exists_noCoincidence_of_phi_eq_zero`.
* `PLApprox/`, `CoreLemma/`: PL approximation in strong general position. The Core Lemma
  (`TransverseStatement`, proved by `CoreLemma.coreLemma_dense`), `plApprox_of_transverse`;
  `PLApprox/Unconditional.lean`: `dense_transverseAt`, `exists_isGP_isStrongGP_approx`, and the
  `r`-fold finger move `fingerMove_unconditional`.
* `PLGen/`, `RelCore/`: relative general position: the relative Core Lemma `RelCore.relCore`,
  extension into a ball `exists_pl_extension_into_ball` (C4′, `PLGen/C4.lean`) and relative
  approximation `exists_gpOn_approx_rel` (C5, `PLGen/C5.lean`).
* `RegNbhd/`: regular neighbourhoods of cone disks: `exists_regNbhd_of_isConeDisk`.
* `PLTop/`: the finger move (`fingerConstruction`, `fingerMove_of_dc_pl`); global disjunction of
  `r`-fold points (an `r`-fold Whitney trick; Theorem 6.1 of 2612.02152): `GlobalDisjunctionStmt`,
  `globalDisjunctionStmt_of_inputs`, `globalDisjunction_of_inputs`; surgery of intersection
  `surgeryCone` (`PLTop/Surgery/`) and the Whitney move `whitneyCone` (`PLTop/Whitney/`), which are
  Avvakumov–Mabillard–Skopenkov–Wagner, Lemma 2.1 (a), (b), in the forms Theorem 6.1 uses;
  `PLTop/PLKit/`: algebra of PL maps, frames, polygons.
* `PLTop/Whitney/`, injective Whitney moves (for Theorem 1.7(b) of arXiv:2107.09816): the injective Whitney move `WhitneyConeInj` (statement,
  `PLTop/Whitney/InjStatement.lean`, proved as `whitneyConeInj`; the box map of `whitneyCone` is not
  injective) with the facts on sweeps it uses, `injOn_sweep` and `exists_isOpen_injOn_of_locally`
  (`PLTop/Whitney/Sweep.lean`), and thin tubes over a core with point-dependent frames,
  `exists_injOn_thin_tube` (`PLTop/Whitney/ThinTube.lean`); the Whitney move for two embedded cells
  `WhitneyMoveCells`, proved from `WhitneyConeInj` (`whitneyMoveCells_of_whitneyConeInj`, with PL
  sublevel neighbourhoods `exists_pl_sublevel_nbhd`, `PLTop/Whitney/Cells.lean`); building blocks
  for its proof: generic parameters by a dimension count, `exists_mem_forall_notMem_image`
  (`PLTop/Whitney/InjGeneric.lean`), and the box of `F` as a tube with linear slices,
  `WallBox.exists_fbox` (`PLTop/Whitney/FBox.lean`: a generic two-segment path straightened by a
  bend, `exists_straight_path`, and slices sheared parallel to the walls, `exists_wall_box`); secant
  approximation of `C¹` sheets on cubes by Kuhn interpolation, `exists_pl_sheet`
  (`PLTop/Whitney/SheetApprox.lean`; the `C¹` error estimate `norm_kuhnErr_sub_le`,
  `PLTop/Whitney/KuhnLip.lean`); the Whitney moves of a map with Whitney pairs in chart form,
  `exists_injective_of_whitneyChartPairs` (`PLTop/Whitney/GlobalMove.lean`), from the PL move for
  cells `WhitneyMoveCellsIn` (a statement, `PLTop/Whitney/LocalMoveStatement.lean`). The
  box of `F` from `WallBox.exists_fbox` comes with frames matching the push-off along `G` at its
  affine ends, `InjMove.exists_fbox_ends` (`PLTop/Whitney/FBoxEnds.lean`, end frames
  `exists_end_frame`, `PLTop/Whitney/EndFrame.lean`), and the slab along `G` with a frame linear in
  the normal directions, `InjMove.exists_slab` (`PLTop/Whitney/Slab.lean`), and thin tubes over rail
  surfaces with point-dependent frames, `InjMove.injOn_railTube` (`PLTop/Whitney/RailTube.lean`:
  exact two-piece secants, uniform margins of compact families), with its pointwise condition at the
  planar ends (`InjMove.planar_frameMap_eq_zero`, injectivity of the planar core `injOn_planarCore`)
  and on the slab band (`InjMove.slab_frameMap_eq_zero`, margins at mixtures of one-sided slopes
  `margin_of_mix`, `PLTop/Whitney/RailCore.lean`); the transversality of the core arc of the box of
  `F` to its slices (in `exists_fbox` and `exists_fbox_ends`), generic injectivity of a
  two-parameter family of surfaces, `InjMove.exists_bad_injOn` (`PLTop/Whitney/GenericCore.lean`),
  and the `c`-rail leaving the plane of the slab, `InjMove.injOn_liftCore` and
  `InjMove.lift_frameMap_eq_zero` (`PLTop/Whitney/RailLift.lean`); the generic segment rail in the
  middle (`PLTop/Whitney/RailMid.lean`): the pointwise condition on the edges `σ = 0` and `σ = 2`
  (`frameMap_eq_zero_of_notMem`, `frameMap_mix_eq_zero`, `mix_transverse`) outside a set of
  parameters of small dimension (`InjMove.exists_bad_rail`, via `dimH_image_lin_le`), and at the
  junctions with the lifted rail (`junction_frameMap_eq_zero`, `exists_bad_junction`); common
  breakpoints of the rails, `InjMove.exists_common_pieces` and `slope_eq_of_local`
  (`PLTop/Whitney/RailPieces.lean`); generic frames over the core
  (`PLTop/Whitney/FrameGeneric.lean`): the frame map is injective when the columns avoid the earlier
  spans (`frameMap_eq_zero_of_cols`), generic columns chosen one after the other
  (`InjMove.exists_generic_cols`, via `dimH_image_inv_lin_le`), and independence of the two
  directions of the core for generic segment parameters (`InjMove.exists_bad_indep`); avoidance by
  the thin tube (`PLTop/Whitney/TubeAvoid.lean`): a thin tube misses the closed sets its core misses
  and stays in open sublevel sets (`InjMove.exists_tube_avoid`, `exists_tube_neg`), a thinner tube
  meets an injective tube of fixed radius only at matching points (`tube_eq_of_injOn`), and generic
  segment points avoid a Lipschitz family (`InjMove.dimH_bad_point_le`); the core near the planar
  ends (`PLTop/Whitney/PlanarAvoid.lean`): the plane of the slab meets the sheet of `F` in the
  `n`-line and the sheet of `G` in the `g`-line (`InjMove.planeTube_eq_fsheet`,
  `planeTube_eq_gsheet`, `planeLift_eq_gsheet`), so the lifted planar core meets them only on the
  edge `σ = 0` and where the lift vanishes (`liftCore_eq_fsheet`, `liftCore_eq_gsheet`); continuity
  of the moved sheet (`PLTop/Whitney/MoveCont.lean`): the sheet equal to `Φ ∘ χ⁻¹` on the image of a
  compact box chart and to `F` off it is continuous where `F` is, if `Φ = F ∘ χ` near the boundary
  of the box (`InjMove.continuousOn_moved`, by TauCeti's invariance of domain); the concrete rails
  of the core (`PLTop/Whitney/CoreRails.lean`: the `F`-arc, the `c`-rail lifted near the ends and a
  segment in the middle, the slab rails with their depth), affine on the pieces of one partition
  through their corners (`InjMove.exists_core_pieces`, from functions affine off finitely many
  points, `affOff_of_pl`, and partitions through given points, `exists_partition`,
  `PLTop/Whitney/RailPieces.lean`); generic independence of the two directions of the core in the
  middle (`InjMove.exists_bad_mid_indep`, `PLTop/Whitney/MidIndep.lean`: a dimension count on the
  two-dimensional strata of the bands); generic choices for the middle
  (`PLTop/Whitney/MidCols.lean`): columns of the frame correction on the same strata
  (`InjMove.exists_strata_cols`), a point of a ball outside finitely many sets of small dimension
  (`exists_mem_ball_notMem`), the junction at the far end of the segment rail
  (`exists_bad_junction_shift`); the pointwise condition of the thin tube in the middle of the core,
  on the edges `σ = 0` (the arc of `F`), `σ = 2` (the slab) and the open bands, for a generic
  segment rail in a given ball and generic frame columns (`InjMove.exists_generic_mid`,
  `PLTop/Whitney/MidGeneric.lean`); injectivity of the core for a generic segment rail
  (`InjMove.exists_bad_core_inj`, `PLTop/Whitney/CoreInj.lean`: the `c`-rail is affine in the
  parameter, `cRail_eq_lam`, and the separation of `exists_bad_injOn` reduces to the rigid part, the
  two lift regions and `A₂ ≠ α` in the middle); the rigid part of the core in global coordinates
  (`InjMove.injOn_globCore`) and the injectivity of the core from that of the arc of `F` and of the
  thin slab (`InjMove.exists_bad_core_inj_slab`, `PLTop/Whitney/RigidCore.lean`); the thin slab is
  injective (`InjMove.exists_thin_slab`), an injective map is on its affine sheet near a point
  (`InjMove.exists_sheet`), and the arc of `F` meets the thin slab only at its planar ends
  (`InjMove.slab_eq_arc`, `PLTop/Whitney/SlabArc.lean`); generic lift directions and the avoidance
  of a Lipschitz image by the open bands of the core (`InjMove.exists_bad_lift`,
  `InjMove.exists_bad_band`, `PLTop/Whitney/CoreBad.lean`); the sweep across the thin tube over the
  core: the moved sheet is continuous and injective, equal to `F` off the box and on the box a point
  of the thin tube (`InjMove.exists_sweep`, `PLTop/Whitney/SweepMove.lean`); avoidance by the
  concrete core: for a generic segment rail the core meets a Lipschitz image only on its rigid part
  (`InjMove.exists_bad_core_avoid`), the rigid part off the arc lies in the thin slab
  (`InjMove.rigid_eq_slab`), which meets the points of `F` only at its ends
  (`InjMove.slab_mem_fset`), a thin tube over a slab-exact core misses the points of `G` off the
  core (`InjMove.exists_tube_avoid_slab`), and the core lies near the cone over the Whitney circle
  (`InjMove.railW_near_cone`, `PLTop/Whitney/CoreAvoid.lean`); the pointwise condition at the ends
  of the core, lifted planar rails with lift and segment pieces (`InjMove.end_frameMap_eq_zero`,
  `PLTop/Whitney/CoreEnds.lean`); the data of the injective move and the scale of the core
  (`InjMove.InjSetup`, `InjMove.InjParams`, `PLTop/Whitney/InjSetup.lean`), rails affine on pieces
  are Lipschitz (`InjMove.exists_lip_rails`) and the frame of the core (`InjMove.InjParams.frame`,
  `PLTop/Whitney/InjCore.lean`), and the pointwise condition of the thin tube over the whole core
  (`InjMove.InjParams.pointwise`, `PLTop/Whitney/InjPoint.lean`); the generic core with its
  injective thin tube (`InjMove.InjParams.exists_tube`, `PLTop/Whitney/InjTube.lean`) and the
  injective move from the data: a continuous injection `F'` on `A`, equal to `F` where `h ∘ F = 0`,
  with `h ∘ F' ≤ 0`, missing `G(K)` (`InjMove.InjParams.exists_move`,
  `PLTop/Whitney/InjSweep.lean`), for every `InjSetup` (`InjMove.InjSetup.exists_params`,
  `InjMove.InjSetup.exists_move`, `PLTop/Whitney/InjParamsExist.lean`); the `InjSetup` from the
  hypotheses of `WhitneyConeInj`, which proves it, `whitneyConeInj`, and the Whitney move for two
  embedded cells, `whitneyMoveCells : WhitneyMoveCells d` (`PLTop/Whitney/InjProof.lean`; the box
  chart of `exists_fbox_ends` is continuous and its core arc piecewise affine); the PL move for
  cells inside a neighbourhood of the cone, `whitneyMoveCellsIn : WhitneyMoveCellsIn d`
  (`whitneyMoveCellsIn_of_whitneyConeInj`, `PLTop/Whitney/LocalMove.lean`), which with the chart
  form `StrongWhitney.exists_whitneyChartPairs` gives the continuous injections of
  `Manifold/StrongWhitney/Injection.lean`.
* `Planar/SimplePolygon.lean`: closed polygons `polygon p` with edges `edge p i` and their
  piecewise linear parametrization `polygonPath`; simple polygons `IsSimplePolygon` (at least
  three distinct vertices, distinct edges meet only in common vertices). A simple polygon is an
  `O`-arc (`IsSimplePolygon.isOArc`), so the vendored Jordan curve theorem applies
  (`IsSimplePolygon.jordan`), and every point of a simple polygon in the plane is a limit of
  points of the bounded component of the complement
  (`IsSimplePolygon.exists_isBounded_connectedComponentIn`); compactness, connectedness and the
  edges near a point (`exists_ball_inter_polygon_subset`). Used by `papers/1602.04131`
  (Lemma 6.1); `Audit/SimplePolygon.lean` guards these results.
* `Planar/Angle.lean`, `Planar/Winding.lean`, `Planar/SimpleLoop.lean`, `Planar/JordanIndex.lean`:
  winding of continuous planar paths about a point through integer increments of lifted angles,
  additive under concatenation and around the boundary of a square
  (`angleIncrement_square`, `angleIncrement_of_disjoint_paths`); simple closed paths are Jordan
  curves (`IsSimpleLoop.isJordanCurve`); with TauCeti's Schoenflies theorem, a simple loop has
  winding number `±1` about the points it encloses and `0` about the others
  (`IsSimpleLoop.isUnit_winding_of_mem_filledHull`, `winding_eq_zero_of_notMem_filledHull`,
  `winding_odd_iff`). Used by `papers/2005.05251` (Corollary 1.2); `Audit/PlanarWinding.lean`
  guards these results.
* `HW/Statement.lean` (namespace `TopComb.HW`): the PL Haefliger–Weber theorem. Odd maps
  `OddSphereMap X d` (`Conf₂ X → S^{d-1}`), PL embeddings `PLEmbeds K d`, the statement
  `WeberStmt` of Weber's theorem (range `3n + 3 ≤ 2d`; not proved) and the statements
  `NondegAEStmt`, `FKTStmt` of the two steps of its proof (not proved); the easy direction
  `oddSphereMap_of_plEmbeds`, the restriction `exists_srMap_PiK_of_oddSphereMap` to the
  simplicial deleted product, the moment-curve embedding `plEmbeds_of_two_mul_add_one_le`
  (`2n + 1 ≤ d`) and the reduction `weber_of`. Used by `papers/2511.07636` (Theorem 3.1,
  Corollary 3.4); `Audit/HWM0.lean` guards these results.

### PL manifolds, unknotting and homotopy

* `PLMfd/`: compact polyhedra and convex cells (`IsConvexCell`), PL maps and PL equivalences of
  subsets of finite-dimensional spaces, PL balls and spheres (`IsPLBallE`, `IsPLSphere`), cones
  and joins, links and their invariance, PL manifolds and their boundaries, collapses, derived
  subdivisions and derived neighbourhoods. It overlaps in part with `PLTop/` and `RegNbhd/`.
* `PLMfd/EquivariantTriangulation.lean`: finite geometric triangulations of a compact
  polyhedron compatible with an affine involution and finitely many compact subpolyhedra,
  with arbitrarily small mesh (`IsCompactPolyhedron.exists_fine_affineInvolution`). The
  subpolyhedra need not be invariant. Freeness of the involution implies disjointness of each
  closed simplex from its image. The case `A = id` gives fine triangulations of any compact
  polyhedron with given subpolyhedra as subcomplexes
  (`IsCompactPolyhedron.exists_fine_triangulation`; for polytopes see
  `Polytope/FineTriangulation.lean`). `DGBridge` identifies the subdivision, restriction and
  compact-polyhedron definitions with the extracted DifferentialGeometry definitions. Fine
  antipodal triangulations of this kind appear in the proof of Theorem 3.3 of arXiv:2309.14539.
  The proofs use DifferentialGeometry at `260d78bd`; provenance is in
  [`Vendor/TopCombDG/NOTICE`](Vendor/TopCombDG/NOTICE), and
  `Audit/EquivariantTriangulation.lean` checks the main results.
* `PLMfd/AntipodalMesh.lean`: antipodal triangulations with simultaneous mesh control before
  and after a continuous map, including radial normalization.
* `PLMfd/CrossSphereMesh.lean`: the cross-polytope boundary in every dimension, with Euclidean
  mesh bounds after radial projection.
* `Unknot/`: Zeeman's unknotting of ball pairs in codimension `≥ 3` in all dimensions
  (`TopComb.MW.unknotBallStmt_all'` assembles it), collars, the PL annulus theorem, the complement
  of a ball in a sphere, and Zeeman's Lemma 23; `Unknot/FaceGlue.lean`: two PL balls meeting in
  a common face of their boundaries form a PL ball (`TopComb.IsPLBallE.union_of_face`, with its
  boundary; `exists_halfChart`, `plBoundary_halfCrossBall`).
* `Unknot/SignedCut.lean`, `Unknot/SignedCutBase.lean`, `Unknot/SignedCutBall.lean`: signed cuts,
  Lemma 1 of the single-ball proof of Step B of the Haefliger–Weber theorem (first part). Embedded
  cones `IsPLCone`, full subcomplexes `IsFullSub`, signed functions `IsSignedFn` and their facts
  on simplices (`IsSignedFn.inter_nonneg`, `IsSignedFn.restrict`); the statements
  `SignedCutSphereStmt m` and `SignedCutBallStmt`; the case without zero vertices
  (`signedCutSphere_of_noZero`, through the level comparison `IsSublevelBall.of_level`); the ball
  case from the sphere case (`signedCutBallStmt_of_sphere`, by coning off the boundary).
  `Unknot/SignedCutInduct.lean`: the induction on the zero vertices
  (`signedCutSphereStmt_of_exchange`, `signedCutSphereStmt_all`, `signedCutBallStmt_of_exchange`),
  from the star exchange at one zero vertex, the statement `SignedCutExchangeStmt`; spans of
  vertex sets are full (`isFullSub_restrict`). `Unknot/SignedCutStar.lean`: the star exchange
  (`isSublevelBall_of_starExchange`, from the model `exists_plEquiv_coneExchange` in a cone; the
  boundary of a cone on a ball, `plBoundary_coneSet_of_isPLBall`). `Unknot/SignedCutLink.lean`:
  links of cone complexes (`space_faceLink_cone`), full triangulations on which a PL map is affine
  (`exists_triangulation_full_affine`), cone neighbourhoods along such maps
  (`isConeNbhd_image_faceLink`), and the dimension of a link (`dimLE_inter_faceLink`).
  `Unknot/SignedCutExchange.lean`: the link of an embedded cone at a base vertex is an embedded
  cone (`exists_isPLCone_inter_faceLink`), the exchange `signedCutExchangeStmt_succ`, and Lemma 1
  in full: `signedCutSphereStmt`, `signedCutBallStmt`. `Unknot/SignedCutFamily.lean`: one
  triangulation with a finite family of subpolyhedra as full subcomplexes
  (`exists_triangulation_full_family`, `triangFullFamily`). `Unknot/SignedCutPullback.lean`:
  the pullback of a signed function along a map injective and affine on simplices, with full
  preimages (`signedPullback`, `isFullSub_preimage`), and triangulations of a source complex and
  a target for which such a map is simplicial, with given subpolyhedra as (full) subcomplexes
  (`simplicialTri`; `exists_isFullIn_derived`). `Audit/HWSB1.lean` guards them.
* `Homotopy/`: Freudenthal's suspension theorem for spheres (`Homotopy/Freudenthal/`), join
  suspensions, cubes and slabs, low connectivity of products, maps to the off-diagonal
  `OffDiag`; `Homotopy/Triad.lean`: `0`- and `1`-connected maps (`IsZeroConnected`,
  `IsOneConnected`: surjective on path components; bijective on path components and surjective
  on fundamental groups at every basepoint), lifting classes of paths along them, and the triad
  lemma for `1`-connected maps (tom Dieck 6.7.9 for `k = 1`; arXiv:1602.04131, Proposition 2.3)
  for a map `X = A ∪ B → C ∪ D` into a subset of a real normed space covered by finitely many
  closed convex sets, each in `C` or in `D` (`isOneConnected_of_triad_convexCover`; used by
  `papers/1602.04131`, Theorem I; `Audit/Triad.lean`); `Homotopy/Backport/`: Tau Ceti files
  newer than the pin, backported with small adaptations (namespace `TauCeti`; see their
  `NOTICE`), and the pin's cylinder pair `Homotopy/Backport/Cylinder.lean` (namespace
  `TopComb.CylinderPair`, not built in the shared package directory).
* `Homotopy/LineRetract.lean`: a straight-line deformation retraction of `Q` onto `P ⊆ Q` in a
  real normed space is a homotopy equivalence (`TopComb.nonempty_homotopyEquiv_of_lineRetract`;
  from the deleted products of `Connectivity/DeletedProduct.lean`). `Audit/Connectivity.lean`
  guards it.
* `Homotopy/SphereFactor.lean`: if `S` and `X` are homotopy equivalent to a sphere of dimension
  `≥ 1` and `g ∘ f : S → Y` is a homotopy equivalence, then `f` is a homotopy equivalence
  (`TopComb.exists_homotopyEquiv_of_comp`; degrees and the Hopf classification; from the proof of
  Theorem 5.9 of arXiv:1410.4336). `Audit/TrigCyclic.lean` guards it.
* `Tverberg/`: the topological Tverberg theorem for prime powers (`topological_tverberg`) and the
  `r`-fold van Kampen–Flores theorem (`van_kampen_flores`); almost
  `r`-embeddings `IsAlmostEmb`, the constraint lemma (`constraint_lemma`), join powers of almost
  embeddings (Blagojević–Frick–Ziegler).
* `Tverberg/MultiRadon.lean`: `k` Radon pairs of a continuous map `Δ_n → ℝ^d` such that no member
  of a family `F` with `χ(KG^{2^k}(F)) ≤ m` lies in an intersection `σ_1^± ∩ ⋯ ∩ σ_k^±`
  (`exists_radonPairs_of_admissibleOdd`, Theorem 4.1 of arXiv:2210.15423), from the
  Fadell–Husseini criterion of `Index/Products/`. The test map is in lemmas: the family part
  `familyMap`, the Radon part `radonCoord`, and the step from a zero to the Radon pairs
  (`radonPairs_of_zero`). `Audit/Tverberg.lean` guards it.
* `Tverberg/MultiRadonDihedral.lean`: two Radon pairs avoiding a family with `χ(KG^4(F)) ≤ m`
  for `Dihedral.Admissible m c` and `n ≥ d + c + 1` (`exists_two_radonPairs_dihedral`, Theorems 5.1
  and 6.1 of arXiv:2210.15423; from any zero principle for shielded `D₄`-maps:
  `exists_two_radonPairs_of_exists_zero`; at `m = 2^s`: `exists_two_radonPairs_two_pow`), by the
  `D₄` theorem `Dihedral.exists_zero`: the same test map on `(S^{c+d+1})²` is equivariant for the
  swap of the factors and satisfies the sign shield. `Audit/Tverberg.lean` guards it.
* `Tverberg/Constraints/`: the full constraint method of arXiv:1401.0690:
  unavoidable subcomplexes, weak colored results, sharp uniform and nonuniform dimensions,
  j-wise disjoint partitions, affine constraints for all multiplicities, equal barycentric
  coordinates, and the crosspolytope Borsuk–Ulam corollary. The generic mixed-color and
  colored-dimension deductions take `BMZStatement` as a hypothesis, which
  `TopComb.exists_colored_tverberg_partition` (`ColoredTverberg/Main.lean`) proves for every prime
  `r`; the numbered results of `papers/1401.0690` use it. `Tverberg/Constraints/Sarkaria.lean`:
  Sarkaria's configuration (`exists_sarkaria_config`, `exists_sarkaria_config_two`), which shows the
  bounds for `j`-wise disjoint faces of dimension less than `d` to be necessary (arXiv:1401.0690,
  before Theorem 6.3) and `(r−1)(d+2)+1` points to be optimal (arXiv:2612.02152, before Problem
  9.3). The audit is `Audit/TverbergConstraints.lean`.

### Results of J. Matoušek, *Using the Borsuk–Ulam Theorem*

The library results behind Chapters 1–6 of J. Matoušek, *Using the Borsuk–Ulam Theorem*
(Universitext, Springer, 2003; corrected 2nd printing 2008). The section "J. Matoušek, *Using the
Borsuk–Ulam Theorem*: results by number" below lists them by the book's numbering; the Lean names
carry no book numbers.

* `Simplicial/Geometric.lean`, `Simplicial/AffineExtension.lean`: Mathlib's geometric complexes
  `Geometry.SimplicialComplex ℝ E`; augmented vectors and affine independence, the faces of a
  simplex, geometric realizations (`IsGeometricRealization`, also in `ℝ^{2d+1}` with vertices on
  the moment curve), and the affine extension of a simplicial map, defined through barycentric
  weights on any face containing the point (independent of the face by `inter_subset_convexHull`),
  continuous on each closed simplex and on the finite union, injective and a homeomorphism for
  isomorphisms.
* `MassPartition/MomentCurve/StandardDegree.lean`: for `2(n + 1) = 3j + 1`, the degree of the
  normalized test map of the standard configuration of `j` masses on the moment curve, restricted
  to pairs of linear hyperplanes, `(Sⁿ)² → S(U₂^{⊕j})` (`degree_restrictedTestMap`;
  arXiv:1502.02975, Lemma 5.6). Used by `papers/2210.15423` (Lemma 5.2); `Audit/StandardDegree.lean`.
* `MassPartition/MomentCurve/Crossing.lean`: a hyperplane meets the moment curve in at most `d`
  points, and if it meets it in `d` points, these are simple roots of `curvePoly` and the curve
  crosses the hyperplane at each of them.
* `Simplicial/MonotoneFaceMap.lean`: a monotone face assignment as TauCeti's `orderComplexMap` on
  the barycentric subdivisions, conjugated by `barycentricSubdivisionRealizationHomeomorph`.
* `BorsukUlamBall.lean`: no map `Bⁿ → Sⁿ⁻¹` antipodal on the boundary, by doubling the ball
  across the equator into an odd map `Sⁿ → Sⁿ⁻¹` (`no_odd_map`); `n = 0` included.
* `BorsukUlamLyusternikShnirelman.lean`: the Lyusternik–Shnirel'man theorem for closed covers
  from the Borsuk–Ulam theorem with the distances to the first `n` sets, and for open covers by
  the shrinking lemma.
* `Simplicial/Tucker.lean`: `BallTriangulation n V` (an abstract complex, a homeomorphism of its
  realization with `Bⁿ`, a boundary subcomplex whose realization is the part sent to `Sⁿ⁻¹`, and a
  vertex map `ν` of the boundary realizing `x ↦ -x`); Tucker's lemma for triangulated balls: the
  labels `±i` go to `±eᵢ` (`labelVec`), their linear extension (`labelMap`) has no zero on faces
  without complementary labels (`labelMap_ne_zero`), and its normalization contradicts the
  Borsuk–Ulam theorem for the ball.
* `Convex/HyperplaneTransversal.lean`: the ham sandwich theorem for finite point sets and
  hyperplane transversals of families of polytopes, from the lifting of point sets to measures;
  the same content as `TransversalEquipartitions.Lifting`, `.Finite` and the first two theorems of
  `.Polytopes` in `papers/2210.15423` (`proposition_2_2` is `exists_transversal_of_familyColorable`,
  `theorem_1_2` is `exists_common_transversal_polytopes`, `theorem_1_1` is
  `exists_bisecting_hyperplane`).
* `Convex/GeneralPositionBisection.lean`: the ham sandwich theorem in general position; a
  bisecting hyperplane is tilted to `⟪u + εw, x⟫ = c - εe`, where `x ↦ ⟪w, x⟫ + e` takes the
  values `1, -1, 0` chosen for the affinely independent points on the hyperplane
  (`exists_inner_add_eq`, through an affine basis extending them);
  `inGeneralPosition_of_card_hyperplane_le` derives the affine independence of small subsets from
  "at most `d` points on a hyperplane" when there are at least `d + 1` points.
* `Convex/RainbowPartition.lean`: the Akiyama–Alon theorem, by induction on the number of points
  with the general position ham sandwich theorem; tuples from the two sides have convex hulls in
  the two open half-spaces.
* `Convex/TransversalCompact.lean`: hyperplane transversals of intersecting families of compact
  convex sets: finite families through points in the pairwise intersections and
  `exists_common_transversal_polytopes`, arbitrary families by compactness of the unit normals and
  offsets of hyperplanes meeting a fixed member.
* `Necklace/Beads.lean`, `Necklace/BeadRounding.lean`: the discrete necklace theorem for `q`
  thieves (`exists_isSplitting`, with the rounding lemma `exists_isSplitting_of_classIncr`); the
  package `papers/1701.04955` uses them (`FairDivisionKKM.Necklace.Defs` and `.Rounding` export
  them under its names; `theorem_2_1` and `lemma_2_3`).
* `Necklace/Measures.lean`: the distribution function of a probability measure on `ℝ` without
  point masses (`NullSingletonClass`) is continuous, and closed intervals have the increments as
  measure; with `Necklace.splits` this gives the necklace theorem for `q` thieves and the
  Hobby–Rice theorem with signs, also for measures on `unitInterval`.
* `Kneser/GaleHemisphere.lean`: Gale's lemma on `S^d`, through the normalized vectors
  `(-1)^i (1, i, …, i^d)` and PaperLib's `exists_cyclicallyStable_in_open_hemisphere`. Its stable
  form gives the maps from spheres to the box complexes of Schrijver graphs in
  `Index/SchrijverBoxComplex.lean`.
* `Spaces/GeometricJoin.lean`: the join `X ∗ Y` of spaces as the quotient `QuotientJoin X Y` of
  `X × Y × [0, 1]`; for compact subsets of skew affine subspaces (`IsSkewPair`), the union
  `segmentJoin X Y` of the segments is homeomorphic to the join (`exists_homeomorph_segmentJoin`):
  skewness makes the parameters of `t x + (1 - t) y` unique (`IsSkewPair.eq_of_combination_eq`).
* `Connectivity/Skeleton.lean`: an `n`-connected map transfers `IsConnBelow m` both ways for
  `m ≤ n`; TauCeti's skeleton inclusion of the CW structure of a realization is `m`-connected, and
  its `m`-skeleton is the realization of the simplicial `m`-skeleton, so a complex is
  `(m - 1)`-connected if and only if its `m`-skeleton is (`isConnBelow_realization_iff_skeleton`).
* `Index/QuotientJoinIndex.lean`: the diagonal action of a group on `QuotientJoin X Y` and, for
  `ℤ₂`-spaces, `ind (X ∗ Y) ≤ ind X + ind Y + 1` (`Z2.ind_quotientJoin_succ_le`, additively through
  `WithBot.succ`), by descending the join of two sphere maps (`indexLE_of_joinQuotient`).
* `Index/FreeComplexIndex.lean`: a free finite simplicial `ℤ₂`-complex (simplicial action of `ℤˣ`
  on the vertices, free on the realization) has `ind ≤ dim`
  (`Z2.ind_realization_le_of_isFreeAction`, `Z2.indexLE_realization_of_isFreeAction`), and no face
  contains `v` and `(-1) • v` (`Z2.neg_one_smul_not_mem_of_isFreeAction`).
* `Index/DeletedProductTest.lean`: the deleted product test. For `K ⊆ Δ_N`, `Z2.DeletedProduct K`
  is `‖K‖²_Δ`, the pairs of points of `‖K‖` with disjoint supports, with the exchange; if
  `ind ‖K‖²_Δ ≥ d`, every continuous map `‖K‖ → ℝ^d` identifies two points with disjoint supports
  and is not injective (`Z2.exists_disjoint_supp_eq_of_le_ind`, `Z2.not_injective_of_le_ind`).
* `Index/CrosspolytopeHomeomorph.lean`: `(Δ_N)^{*2}_Δ ≅ S^N` by a homeomorphism taking the exchange
  of the factors to the antipodal map, `z ↦ (z₀ − z₁)/‖z₀ − z₁‖` with inverse
  `sphereToDeletedJoin` (`Z2.deletedJoinHomeomorph`, `Z2.deletedJoinHomeomorph_smul`).
* `Index/EuclideanDeletedJoin.lean`: the join `X * X` of a space with itself as the quotient of
  `X × X × [0, 1]` (`Z2.SelfJoin`) with the exchange `t x ⊕ (1 − t) y ↦ (1 − t) y ⊕ t x`; the
  deleted join `(ℝ^d)^{*2}_Δ` (`Z2.EuclideanDeletedJoin`, the join without the points
  `½ y ⊕ ½ y`) has `ind ≤ d`, by the odd map `t x ⊕ (1 − t) y ↦ (2t − 1, t x − (1 − t) y)`
  (`Z2.ind_euclideanDeletedJoin_le`).
* `Index/SarkariaInequality.lean` (namespace `TopComb.Sarkaria`): `FacesIn L₀ S` is the poset of
  the faces of `L₀` in a family `S` of vertex sets; for a family closed under a group action
  (`IsInvariant G S`) its order complex is a simplicial `G`-complex. The canonical simplicial
  embedding `sd L₀ → Δ₀(L₀ ∩ S) * Δ₀(L₀ ∖ S)` (`splitMap`, `splitMap_injective`), equivariant for
  invariant `S` (`split_smul`, `splitEquivariantMap`). An invariant subcomplex is a precomplex
  whose faces form an invariant family; its polyhedron `polyhedron G L₀ L` is the invariant subspace
  of `|L₀|` of the points supported on faces of `L`. Sarkaria's inequality, additively:
  `s (ind L₀) ≤ s (ind ‖L‖) + s (ind Δ(L₀ ∖ L))` with `s = WithBot.succ` (`succ_ind_le_add`), from
  `splitEquivariantMap`, the join bound `Z2.ind_join_succ_le` and the equivariant map
  `|Δ₀(L)| → |sd L₀| → ‖L‖` (`toPolyhedron`).
* `Kneser/SarkariaIndex.lean` (namespace `TopComb.Sarkaria`): the index form of Sarkaria's
  coloring theorem. `deletedJoinCx W` is the deleted join `(σ^W)^{*2}_Δ` as a simplicial
  `ℤ₂`-complex on `Fin 2 × W` and `deletedJoinSub K` the subcomplex `K^{*2}_Δ`; a proper coloring of
  the Kneser graph of the minimal nonfaces with `m` colors gives an equivariant monotone map from
  `(σ^N)^{*2}_Δ ∖ K^{*2}_Δ` to the face poset of `(σ^{m-1})^{*2}_Δ` (`colorMap`), whence
  `ind Δ((σ^N)^{*2}_Δ ∖ K^{*2}_Δ) + 1 ≤ χ(KG(F))` (`succ_ind_complement_le_chromaticNumber`). With
  Sarkaria's inequality and maps between the simplicial and the coordinate models of the deleted
  joins (`simplexDeletedJoinMap`, `polyhedronDeletedJoinMap`) this gives
  `N + 1 ≤ s (ind K^{*2}_Δ) + χ(KG(F))` for `Z2.complexDeletedJoin K`
  (`natCast_le_succ_ind_add_chromaticNumber`), and with the deleted join test
  `aemb_eq_empty_of_add_chromaticNumber_le`. The coincidence form for prime powers is
  `exists_tverberg_of_kgColorable_simplex` (`Kneser/Sarkaria.lean`).
* `Index/HomComplex.lean` (namespace `TopComb.HomComplex`): `Hom(Kₘ, G)` for `m = m' + 2`
  (`HomK m' G`), as the tuples of probability vectors on the vertices of `G` (`homSet`) with
  `G.Adj u w` whenever `x a u ≠ 0`, `x b w ≠ 0` and `a ≠ b`, a subspace of a product of simplices.
  The exchange of the first two vertices of `Kₘ` is a free `ℤˣ`-action (`neg_one_smul_ne`), and a
  graph homomorphism pushes forward (`mapEquivariant`). For `n = m + d` the index, coindex and
  height of `Hom(Kₘ, Kₙ)` are `d` (`ind_complete`, `coind_complete`, `ht_complete`): the moment
  vectors of `x₀ − x₁` give the index bound, the positive and negative parts of `(z, −Σ z)` the
  coindex bound. With the pushforward this gives Babson–Kozlov's bound `χ(G) ≥ k + m` when
  `ht Hom(Kₘ, G) ≥ k` (`le_chromaticNumber_of_heightGE`, `le_chromaticNumber_of_coindexGE`;
  Theorem 1.7 of arXiv:math/0310056, Kozlov, *Combinatorial Algebraic Topology*, Theorem 19.12).
  `Audit/HomComplex.lean` guards these results.
* `Index/HomComplexConn.lean` (namespaces `TopComb.HomComplex` and `TopComb.DeletedProduct`):
  `Hom(Kₘ, Kₙ)` is the deleted product `(Δ_{n-1})^{×m}_Δ` (`homSet_top_completeGraph`,
  `homeomorphDP`; Remark 4.4 of arXiv:math/0310056), with the exchange of two vertices as a
  transposition of factors (`homeomorphDP_neg_one_smul`). The symmetric group acts freely on the
  deleted product by permuting factors (`DeletedProduct.permSMul`, `DeletedProduct.isFreeAction`;
  Section 3.2.1 of arXiv:1605.07321). The deleted product bound and the index give
  `conn Hom(Kₘ, Kₙ) = n − m − 1` (`HomK.connGE_complete`, `HomK.not_connGE_complete`,
  `HomK.conn_complete`; Proposition 4.5 of arXiv:math/0310056) and `conn (Δ_N)^{×r}_Δ = N − r`
  for `2 ≤ r ≤ N + 1` (`DeletedProduct.conn_eq`, `DeletedProduct.conn_X_eq`). `Hom(K₂, K_{d+2})`
  and `(Δ_{d+1})^{×2}_Δ` are homeomorphic to `S^d`, with the exchange as the antipodal map
  (`HomK.sphereHomeomorph`, `HomK.sphereHomeomorph_neg_one_smul`, `DeletedProduct.sphereHomeomorph`,
  `DeletedProduct.sphereHomeomorph_swap`; Proposition 4.3 of arXiv:math/0310056, Kozlov,
  *Combinatorial Algebraic Topology*, Proposition 19.8). `DeletedProduct.sphereHomeomorph` is the
  deleted-product analogue of `Z2.deletedJoinHomeomorph` (`Index/CrosspolytopeHomeomorph.lean`,
  the same normalization of `z₀ − z₁`). `Audit/HomComplexConn.lean` guards these results.
* `Index/BoxComplexB.lean` (namespace `TopComb.Lovasz`): the box complex `B(G)` (`boxComplex G`), on
  two copies (`Shores`) of the non-isolated vertices (`Vert G`): the sets `A₁ ⊎ A₂` with `G[A₁, A₂]`
  complete and a common neighbor of each shore. Unlike `B₀(G)` (`BoxComplex.graph`), both shores
  need a common neighbor. The exchange of the copies is a simplicial `ℤˣ`-action. A graph
  homomorphism induces an equivariant map (`boxEquivariantMap`), so `ind B(G) ≤ ind B(H)`
  (`ind_boxComplex_le_of_hom`, `isEmpty_hom_of_ind_lt`); `ind B(Kₘ) ≤ m − 2` for `m ≥ 1`
  (`indexLE_boxComplex_top`, `succ_ind_boxComplex_top_add_one_le`): the coordinates
  `x(v, 1) − x(v, 2)` minus the last one form a nonvanishing odd map to `ℝ^{m−1}`; and
  `χ(G) ≥ ind B(G) + 2` for graphs with a vertex, with `ind ∅ = −1`
  (`succ_ind_boxComplex_add_one_le_chromaticNumber`), for any vertex type.
* `Index/SchrijverBoxComplex.lean`: the box complexes of the Schrijver graph `SG(n, k)`
  (`SimpleGraph.schrijverGraph`) for `k ≥ 1`, `n = d + 2k`, through the stable form of Gale's lemma
  (`exists_cyclicallyStable_in_open_hemisphere`; Matoušek, *Using the Borsuk–Ulam Theorem*, Lemma
  3.5.1 and the proof of Theorem 3.5.3, p. 66). General constructions: nonnegative weights `w v`
  on `Sᵉ` with `w u x ≠ 0 ≠ w v (-x)` only for adjacent `u`, `v` give odd maps `Sᵉ → B₀(G)`
  (`BoxComplex.coindexGE_of_weights`, if some weight is nonzero at `x` or `-x`) and
  `Sᵉ → |B(G)|` (`Lovasz.coindexGE_boxComplex_of_weights`, if some weight is nonzero at every
  `x`); a graph homomorphism pushes `B₀` forward (`BoxComplex.coindexGE_of_hom`); the action on
  `|B(G)|` is free (`Lovasz.boxComplex_neg_one_smul_ne`, `Lovasz.isFreeAction_boxComplex`);
  `d + 2` colours give `ind B(G) ≤ d` (`Lovasz.indexLE_boxComplex_of_colorable`) and
  `S^d → |B(G)|` gives `χ(G) ≥ d + 2` (`Lovasz.le_chromaticNumber_of_coindexGE`). For `SG(n, k)`
  the stable set `A` gets the weight `∏_{i ∈ A} max(⟪x, wᵢ⟫, 0)` at the alternating moment
  points `wᵢ` (`SchrijverBox.galeValue`), or at the lifted points `(wᵢ, 1)` for `B₀`
  (`SchrijverBox.liftedGaleValue`, `SchrijverBox.exists_stable_liftedGaleValue_pos`): odd maps
  `S^{d+1} → B₀(SG(n, k))` (`BoxComplex.coindexGE_schrijverGraph`) and `S^d → |B(SG(n, k))|`
  (`Lovasz.coindexGE_boxComplex_schrijverGraph`; Schultz's map, arXiv:1003.5688, Proposition and
  Definition 3.3, with `B(G)` in place of `Hom(K₂, G)`), sharp by the colourings
  (`BoxComplex.indexLE_schrijverGraph`, `Lovasz.indexLE_boxComplex_schrijverGraph`), so
  `ind = coind = ht = n - 2k` for `B(SG(n, k))` (`Lovasz.ind_boxComplex_schrijverGraph`,
  `coind_…`, `ht_…`). Through `SG(n, k) → KG(n, k)`: the map of Gale's lemma with the lifted
  points gives `S^{d+1} → B₀(KG(n, k))` (`BoxComplex.coindexGE_kneserGraph_gale`), and Bárány's
  map `S^d → |B(KG(n, k))|` (Schultz, Remark 3.4) gives `ind = coind = ht = n - 2k` for
  `B(KG(n, k))` (`Lovasz.ind_boxComplex_kneserGraph`, `coind_…`, `ht_…`); the theorems of
  Schrijver and Lovász through the box complex (`Lovasz.le_chromaticNumber_schrijverGraph`,
  `Lovasz.le_chromaticNumber_kneserGraph`; see "Known duplicates").
  `Audit/SchrijverBoxComplex.lean` guards these results.
* `Index/LovaszComplex.lean` (namespace `TopComb.Lovasz`): common neighbors `cn` on the
  non-isolated vertices, closed sets (`IsCNClosed`, `Closed G`), the Lovász complex `L(G)`
  (`lovaszComplex G`, the order complex of the closed sets) with `CN` as a free simplicial
  `ℤˣ`-action (`isFreeAction_lovaszComplex`), and the neighborhood complex on the non-isolated
  vertices (`nbhdComplex G`, a TauCeti complex). `|L(G)|` is a strong deformation retract of
  `|N(G)|` (`exists_deformationRetraction`; inclusion through `|sd N(G)| ≅ |N(G)|`, retraction from
  `A ↦ CN²(A)`, straight-line homotopy `Nerve.lineHomotopy` fixing `|L(G)|`); the equivariant map
  `|L(G)| → |B(G)|` (`lovaszBoxMap`) from the antitone map `A₀ ⊂ ⋯ ⊂ A_k ↦ A₀ ⊎ CN(A_k)` of face
  posets, and `ind L(G) ≤ ind B(G)` (`ind_lovaszComplex_le`). `nbhdComplex G` relabeled into `V` is
  `neighborhoodPre G` (`map_nbhdComplex`), so `|nbhdComplex G| ≃ₜ Nerve.Poly (neighborhoodPre G)`
  (`nbhdComplexHomeomorph`), and the deformation retraction holds for
  `Nerve.Poly (neighborhoodPre G)` (`exists_deformationRetraction_neighborhoodPre`, through
  `exists_deformationRetraction_of_homeomorph`).
* `GroupTheory/PrimeCyclicFree.lean`: an action of a group of prime order is free as soon as one
  element `g ≠ 1` has no fixed point (`isFreeAction_iff_of_prime_card`); for `ℤ_p`, free if and
  only if the generator has no fixed point (`isFreeAction_zmod_iff`).
* `Index/GIndexExtension.lean` (namespace `TopComb.GIndex`): the group form of the carrier
  extension of `Index/CarrierExtension.lean`. If a group `G` acts simplicially on a finite complex
  `K` without fixed faces, a monotone `G`-invariant family of carriers with the connectivity of
  `CarrierExtension.exists_equivariant` gives a `G`-map `|K| → Y` into the carriers
  (`exists_equivariant_carrier`; one face of each orbit is extended, the others are transported
  by the unique group element). With the constant carrier: a free finite simplicial `G`-complex of
  dimension at most `n` maps equivariantly to every `(n - 1)`-connected `G`-space
  (`nonempty_equivariantMap_of_isConnBelow`).
* `Index/GIndexBounds.lean` (namespace `TopComb.GIndex`): simplicial `E_n G` spaces
  (`IsSimplicialEnG`: finite, free, of dimension `n`, `(n - 1)`-connected; `isSimplicialEnG_E` for
  `G^{*(n+1)}`), `ind_G ≤ n` for free complexes of dimension at most `n`
  (`gIndex_le_of_dimension_le`), `ind_G ≥ n` for `(n - 1)`-connected spaces including `n = 0`
  (`natCast_le_gIndex_of_isConnBelow`), `ind_G E = n` for every simplicial `E_n G` space
  (`IsSimplicialEnG.gIndex_eq`), maps between `E_n G` spaces
  (`IsSimplicialEnG.nonempty_equivariantMap`) and none from `E_{n+1} G` to `E_n G`
  (`IsSimplicialEnG.isEmpty_equivariantMap_succ`).
* `CellAction/` (namespace `TopComb.CellAction`): free cell `G`-complexes, the cell-complex
  clauses of Chapters 5 and 6. A Hausdorff space with a finite CW structure on `univ` and an action
  of a group by homeomorphisms mapping each skeleton into itself (`IsCellularAction`), weaker than
  `Covering/FreeCells.lean` (`EquivariantMorse.FreeCells`: free on cell labels with translated
  characteristic maps).
  `PermuteCells.lean`: every element carries each open `n`-cell onto an open `n`-cell
  (`exists_smul_openCell_eq`; the open `n`-cells are the connected, relatively open pieces of
  `skeleton n ∖ skeleton (n - 1)`). `CellStabilizer.lean`: a free action of a finite group carries
  no open cell onto itself (`eq_one_of_smul_openCell_eq`): an element of prime order `p` fixing an
  open cell would give, through the characteristic map, a free action of `ℤ/p` on the open ball
  and a `ℤ/p`-map to `W_p^{⊕n}` without zeros, against `exists_eq_zero_of_cyclic_map`.
  `EquivariantExtension.lean`: TauCeti's construction over orbit representatives of cells
  (`TauCeti.cellRep`, `TauCeti.cellElt`) for `G`-maps: with free cell orbits, a `G`-map to every
  space over which the boundary spheres of the cells extend (`nonempty_equivariantMap_of_extend`),
  in particular to every `(n - 1)`-connected space when there are no cells above `n`
  (`nonempty_equivariantMap_of_isConnBelow`). `GIndex.lean`: for free cellular actions of finite
  groups, `G`-maps to `(n - 1)`-connected spaces (`nonempty_equivariantMap_of_cellular`),
  `ind_G ≤ n` (`gIndex_le_of_cellular`), Dold's theorem (`isEmpty_equivariantMap_of_cellular`),
  cell `E_n G` spaces (`IsCellEnG`, `IsCellEnG.gIndex_eq`, `IsCellEnG.nonempty_equivariantMap`,
  `IsCellEnG.isEmpty_equivariantMap_of_isConnBelow`) and `ind ≤ n` for free cell `ℤ₂`-complexes
  (`ind_le_of_cellular`).
* `Prime/DeletedProductIndex.lean` (namespace `TopComb.CyclicIndex`): the deleted product
  `(ℝ^d)^p_Δ` (`DeletedProduct p d`) with the cyclic shift of `ℤ/p`, its radial map to the join of
  `d` simplex boundaries on `ℤ/p` (`radialMap`, as in `Prime/Radial.lean` without the projection to
  `W`), `ind_{ℤ/p} (ℝ^d)^p_Δ ≤ d(p - 1) - 1` for prime `p` (`gIndex_deletedProduct_le`,
  `gIndex_deletedProduct_lt`), and the `p`-fold coincidence theorem (`exists_forall_smul_eq`).
* `Index/PFoldDeletedJoin.lean` (namespace `TopComb.PFoldDeletedJoin`): the `ι`-fold `2`-wise
  deleted join `deletedJoinTwo ι K` of a TauCeti complex, with any action on the copies simplicial;
  the equivariant isomorphism `(K * L)^{*ι}_{Δ(2)} ≅ K^{*ι}_{Δ(2)} * L^{*ι}_{Δ(2)}`
  (`deletedJoinTwo_join`), the identity `(σ^n)^{*G}_{Δ(2)} = G^{*(n+1)}` (`deletedJoinTwo_top_eq_E`)
  and `ind_G (σ^n)^{*G}_{Δ(2)} = n` (`gIndex_deletedJoinTwo_top`).
* `Index/GIndexJoin.lean` (namespaces `TopComb.GIndex`, `TopComb.Sarkaria`): for a finite group
  `G`, the equivariant simplicial isomorphism `G^{*(m+1)} * G^{*(n+1)} → G^{*(m+n+2)}`
  (`joinSimplicialMap`) and the join map `E_m G × E_n G × [0, 1] → E_{m+n+1} G` (`joinParam`); a
  quotient presentation `X × Y × [0, 1] → J` of a join turns `G`-maps `X → E_m G`, `Y → E_n G` into
  a `G`-map `J → E_{m+n+1} G` (`nonempty_equivariantMap_of_joinQuotient`). Hence
  `ind_G (X ∗ Y) ≤ ind_G X + ind_G Y + 1` for the quotient join with the diagonal action, in
  `WithBot ℕ∞` (`gIndex_quotientJoin_le`), the shifted bound for simplicial joins of finite
  complexes (`succ_gIndex_join_le`), and Sarkaria's inequality for the `G`-index
  `ind_G L₀ + 1 ≤ (ind_G ‖L‖ + 1) + (ind_G Δ(L₀ ∖ L) + 1)` (`Sarkaria.succ_gIndex_le_add`).
* `Index/PFoldSpaceJoin.lean` (namespace `TopComb.PFoldJoin`): the `ι`-fold join `X^{*ι}` of a
  space (`Join ι X`, the quotient of `X^ι × Δ^ι` identifying the points of copies of weight `0`;
  points `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p`), with a group acting on `ι` acting by permuting the copies, and the
  deleted join `X^{*ι}_Δ` (`DeletedJoin ι X`, without the points `(1/p) y ⊕ ⋯ ⊕ (1/p) y`); the
  `ℤ/p`-map `(ℝ^d)^{*p}_Δ → (ℝ^{d+1})^p_Δ`, `t₁ x₁ ⊕ ⋯ ↦ (tᵢ, tᵢ xᵢ)ᵢ` (`toDeletedProduct`), and
  `ind_{ℤ/p} (ℝ^d)^{*p}_Δ ≤ (d + 1)(p - 1) - 1` (`gIndex_deletedJoin_le`).
* `Index/PFoldPoints.lean` (namespace `TopComb.PFoldPoints`): the test entries
  `(tᵢ, tᵢ f(tᵢ⁻¹ zᵢ))` of a point of a `p`-fold join (`testCoord`, continuous when `f` is
  continuous on a compact set containing the normalized points: `continuous_testCoord`); from
  `ind_{ℤ/p} X ≥ (d + 1)(p - 1)` and equivariant join coordinates on `X`, a point where all copies
  have positive weight and the same image (`exists_testCoord_eq`, through Theorem 6.3.3 for
  `ℝ^{d+1}`); Theorem 6.7.1 for `deletedJoinTwo (ℤ/p) K` of a finite complex
  (`exists_disjoint_eq_of_le_gIndex`); for a complex `K` on `Fin (N + 1)` (`Cx N`) the invariant
  subcomplex `K^{*G}_{Δ(2)} ⊆ (σ^N)^{*G}_{Δ(2)}` (`deletedJoinSubP`) and Theorem 6.7.1 for its
  polyhedron (`exists_disjoint_eq_of_le_gIndex_polyhedron`).
* `Index/KneserHypergraphIndex.lean` (namespace `TopComb.KneserHypergraph`): the `r`-wise deleted
  join `(σ^{k-1})^{*G}_{Δ(r)}` on labels `(color, copy)` (`targetCx`), of dimension at most
  `k(r - 1) - 1` and free when the nontrivial elements of `G` have order at least `r`
  (`isFreeAction_targetCx`, `gIndex_targetCx_le`); the labelling `h(A) = {c(M) : M ∈ F, M ⊆ A}` by
  a proper coloring of `KG^r(F)` as a `G`-map from `Δ((σ^N)^{*G}_{Δ(2)} ∖ K^{*G}_{Δ(2)})`
  (`colorMap`, `colorEquivariantMap`); Lemma 6.7.2 in the form
  `ind_G Δ(⋯) + 1 ≤ (r - 1) k` (`succ_gIndex_complement_le`; `le_orderOf_zmod` for `ℤ/q`); and
  Theorem 6.7.3 for every `r ∈ {2, …, p}` (`exists_disjoint_eq_of_familyColorable`, from
  Sarkaria's inequality for the `G`-index, Corollary 6.4.4, Lemma 6.7.2 and Theorem 6.7.1).
* `Tverberg/ManyPartitions.lean` (namespace `TopComb.ManyTverberg`): Theorem 6.5.1 (many Tverberg
  partitions). For a prime `p`, maximal faces `s : Fin (N + 1) → ℤ/p` of `(σ^N)^{*p}_{Δ(2)}` and
  good ones (`IsGood`: the images of the parts `s⁻¹(i)` meet); for odd `p`, `N = 2M`, the invariant
  cycles `cycleCx` with two offsets (connected: `isConnBelow_cycleCx`), the complexes
  `L_c = C₀ * ⋯ * C_{M-1} * D` (`joinCx`, an `iJoin`, `(2M - 1)`-connected:
  `isConnBelow_joinCx`) with the equivariant simplicial map into `(σ^{2M})^{*p}_{Δ(2)}` (`rowMap`);
  a good maximal face in each `L_c` from the index (`exists_good_inL`) and its `p` translates
  (`le_card_good_inL`); double counting over the `C(p, 2)^M` choices (`card_pairs_mem`,
  `le_card_good`); at most `p!` ordered faces per unordered `p`-tuple (`card_good_le`); and
  `(1/(p-1)!) (p/2)^{(d+1)(p-1)/2} ≤ #{unordered Tverberg p-tuples}`
  (`many_tverberg_partitions`, with `p = 2` from the topological Radon theorem).
* `Nerve/MycielskiSuspension.lean` (namespace `TopComb.Mycielski`): the generalized Mycielski graph
  `M_r(G)` of Gyárfás, Jensen and Stiebitz (`TopComb.mycielskiGraph r G`, on
  `Option (V × Fin r)` with `none` the vertex `z`), and Theorem 5.9.6 of the book: for `r ≥ 2` and
  a graph with a vertex, `|N(M_r(G))| ≃ |N(G) * S⁰|`
  (`Mycielski.nonempty_homotopyEquiv_suspension`), for any vertex type. The closed star of `z` is
  a cone, its link is `N(G)` on the second level (`Mycielski.link_none_eq`), and the deletion of
  `z` is strongly collapsible (`Mycielski.isStronglyCollapsible_offApex`): its levels form the path
  `2, 4, …, 5, 3, 1`, and folding it level by level onto the full simplex `V × {1}` gives a chain
  of contiguous simplicial maps from the identity to a constant map. The lemma on two contractible
  subcomplexes (`Nerve.nonempty_homotopyEquiv_suspension_inf`) concludes. A strongly collapsible
  precomplex has a contractible polyhedron (`Nerve.contractibleSpace_poly_of_isStronglyCollapsible`,
  through the vendored PaperLib's `ContiguityRealization.lean`), and relabeling commutes with the
  simplicial suspension (`Nerve.map_suspension`).
* `Simplicial/BierComplex.lean` (namespace `TopComb.Bier`): the Alexander dual
  `alexanderDual K` (complements of the nonfaces) and the Bier complex `bierComplex K` of a set
  system `K` of subsets of a finite type `α`, the deleted join of `K` and its dual on `α ⊕ α`
  (faces `F ⊎ ([n] \ H)` with `F ∈ K`, `H ∉ K`, `F ⊆ H`; `mem_bierComplex_iff`); both are
  hereditary when `K` is; the facets are the `F ⊎ ([n] \ H)` with `|H \ F| = 1`
  (`maximal_bierComplex_iff`), every face lies in one (`exists_maximal_bierComplex_superset`)
  and each has `|α| − 1` vertices (`card_of_maximal_bierComplex`), with no hypothesis on `K`.
* `Simplicial/BierBistellar.lean` (namespaces `TopComb.Bistellar`, `TopComb.Bier`): Theorem 5.6.2
  of the book, the Bier spheres are spheres. A bistellar flip preserves combinatorial spheres
  (`Bistellar.isCombinatorialSphere_of_flip`: if the faces of `P` not containing `σ` are those of
  `Q` not containing `τ`, and `s ∪ σ ∈ P` matches `s ∪ τ ∈ Q`, then starring `P` at `σ` and `Q` at
  `τ` give the same complex, and PaperLib's
  `IsCombinatorialSphere.of_map_some_stellarSubdivision_eq` applies; PaperLib's
  `ofFacetFinset_isCombinatorialSphere_iff_of_flip` is the same criterion for complexes given by a
  list of facets, and this is the face-level form for arbitrary precomplexes). The Bier complex as a
  precomplex (`Bier.bierPre`); `Bier({∅})` is the boundary of a simplex
  (`Bier.bierPre_singleton_empty`); adding a minimal nonface `F` to `K` is the flip
  `∂F * Fᶜ ↔ F * ∂Fᶜ` (`Bier.isCombinatorialSphere_bierPre_insert`); so for a nonempty complex
  `K ≠ 2^α` with `|α| ≥ 2`, `Bier(K)` is a combinatorial `(|α| − 2)`-sphere
  (`Bier.isCombinatorialSphere_bierPre`, by induction on the number of faces, removing a maximal
  face) and its realization `TopComb.Realization (bierComplex K)` is homeomorphic to
  `S^{|α|−2}` (`Bier.nonempty_homeomorph_realization_bierComplex`, through
  `isPLSphere_realizedCoords_of_isCombinatorialSphere`, the cube boundary and the radial
  homeomorphism of unit spheres). For `|α| = 1` the realization is empty
  (`Bier.realization_bierComplex_eq_empty`), and `Bier(K)` has at most `2|α|` vertices
  (`Bier.ncard_vertices_bierComplex_le`). The coordinate model of the Bier sphere used by the
  catalogue of topological bounds is not yet connected to this homeomorphism.

The audits are `Audit/MatousekChapters1to4.lean` (Chapters 1–4), `Audit/BierComplex.lean`,
`Audit/DeletedProductJoin.lean`, `Audit/SarkariaInequality.lean`, `Audit/SarkariaIndex.lean`,
`Audit/LovaszComplex.lean`, `Audit/AffineColoredTverberg.lean`, `Audit/GroupIndex.lean`,
`Audit/CellAction.lean` (free cell `G`-complexes), `Audit/GIndexJoin.lean` (the `G`-index of joins
and Sarkaria's inequality for the `G`-index) and `Audit/PFoldIndex.lean` (the `p`-fold deleted join
of `ℝ^d`, Theorems 6.5.1 and 6.7.1, Lemma 6.7.2 and Theorem 6.7.3),
`Audit/MycielskiSuspension.lean` (Theorem 5.9.6, generalized Mycielski graphs) and
`Audit/BierBistellar.lean` (Theorem 5.6.2, Bier spheres are spheres).

### Obstruction theory

* `Obstruction/`: tom Dieck's obstruction theory (II.3.10) for `𝔖_r`-maps on `Π(K)`:
  `isEqCoboundary_phi_of_exists_srMap`, with `Obstruction.brouwerDegree_eq_interNum`.
* `DiffCochain/`: difference cochains (tom Dieck II.3.14): `exists_difference_cochain`.
* `Obstruction/SubgroupDefs.lean`, `SubgroupGeneric.lean`, `SubgroupDegree.lean` and
  `SubgroupHomotopy.lean`: equivariance restricted to a permutation subgroup, generic
  equivariant approximation and the obstruction coboundary
  `Obstruction.isEqCoboundarySubgroup_phi_of_map`.
* `ColoredTverberg/SubgroupOrbit.lean`, `CyclicArithmetic.lean`, `CyclicCycle.lean`,
  `CyclicNonCoboundary.lean` and `CyclicCore.lean`: cyclic BMZ obstruction. The boundary
  evaluation is divisible by `r²`, while the reference count has exactly one factor `r`.
  `not_exists_cyclicMap_bmz` excludes the cyclic equivariant sphere map for prime `r`.
  These modules are checked in `Audit/CyclicObstruction.lean`.
* The first 15 modules of `TopObstruction/` give the top-dimensional obstruction theory for maps
  from a free simplicial `G`-complex with faces of at most `dim V + 1` vertices to `V ∖ 0`,
  following the proof of Özaydin's existence theorem in Theorem 3.3 of arXiv:1605.05141 (A.
  Skopenkov; the proof in §3.2 with R. Karasev). Cochains are integer functions on ordered faces.
  `Defs.lean` (conventions: homogeneous determinants `hdet`, `rdet`, the simplex chart, the
  obstruction cochain `obs` as a Brouwer degree, the ray cochain); `Cochain.lean` (equivariant
  cochains and the transfer, `exists_isEqv_cobdry_eq_on`); `Homogeneous.lean`, `Facet.lean` (the
  facet identity `facet_identity`); `Chart.lean` (`obs_linMap`: the obstruction cochain of a
  simplexwise linear map); `Hopf.lean` (`exists_extension_of_brouwerDegree_eq_zero`: Hopf extension
  over a convex body); `Extension.lean` (`exists_equivariant_extension`: extension over the top
  faces when the obstruction cochain vanishes); `Generic.lean` (`exists_generic`: generic
  equivariant vertex values); `Primary.lean` (`isEqv_rayCochain`, `cobdry_rayCochain`: the
  obstruction cochain of a generic map is the coboundary of a ray cochain); `Alternating.lean`
  (alternating cochains, `exists_isEqv_isAlt_cobdry_eq_on`); `Bubble.lean` (bubbles: maps changed
  near points of the faces with `dim V` vertices, their zeros and equivariance); `BubbleDegree.lean`
  (`sign_hdet_bubble`: the local degree of a bubble; `obs_map_eq`: the change of the obstruction
  cochain); `Cancel.lean` (`exists_map_obs_eq_zero`: bubbles cancel an obstruction cochain that is
  the coboundary of an equivariant alternating cochain); `Ozaydin.lean`
  (`exists_equivariant_ne_zero_of_sylow_fixed`: Özaydin's existence theorem, in the form of Theorem
  3.3 of arXiv:1605.05141, for free complexes whose faces meet each orbit at most once). Checked in
  `Audit/TopObstruction.lean`. `Cohomological.lean` (`isAlt_obsTerm`; for a free regular complex
  the invariant alternating cochains are the simplicial cochains of the orbit complex, so an
  invariant alternating top cochain is an invariant coboundary when `H^{dim V}(K/G; ℤ) = 0`,
  `exists_cobdry_eq_of_subsingleton`; `exists_equivariant_ne_zero_of_subsingleton`: an equivariant
  map `|K| → V ∖ 0` when moreover `G` acts on `V` with positive determinants, the case
  `dim X ≤ dim W` of Theorem 6.3 of arXiv:1502.02975), checked in
  `Audit/TopObstructionCohomological.lean`.
* `TopObstruction/Higher.lean` proves `exists_equivariant_ne_zero_of_subsingleton_ge`
  for Theorem 6.3 of arXiv:1502.02975. For a representation of dimension `w ≥ 3`, vanishing of
  integral cohomology of the orbit complex in degrees `≥ w` suffices in every dimension,
  assuming positive determinants when the complex has dimension at least `w`.
  `Smith/AllCoefficients.lean` splits the chain boundaries in that range. This gives vanishing
  for arbitrary abelian coefficients, including the homotopy groups of the target sphere.
  `TopObstruction/BoundaryClass.lean` uses Hurewicz on simplex boundaries and skeleta to obtain
  the alternating relation on the classes of the facets. `Difference.lean` deduces the change
  of the obstruction under a modification of the map. `RestrictStep.lean` finds an invariant
  primitive on ordered faces, and `HigherStep.lean` uses it to extend over one more skeleton.
  The checks include `Audit/TopObstructionHigherStep.lean` and `Audit/TopObstructionHigher.lean`.

The files `Audit/*.lean` list these and the other main results, each with a check of its axioms: one
file per area (`Prescribable`, `Equivariant`, `Convex` (also for the stretched moment curve, the
multipartite Kirchberger theorem and the moment curve of arXiv:1607.01003), `PL`, `Obstruction`,
`CyclicObstruction` for the subgroup and cyclic obstructions, `TopObstruction`,
`TopObstructionCohomological`, and `Index`,
`Cohomology`, `SphericalCodes` for the part from arXiv:2609.10402, and `MW`, `LML`,
`Unknot`, `PLMfd`, `Homotopy`, `Tverberg` for Skopenkov's theorem and the PL topology it uses,
`WeightedVariance` for the part from arXiv:2512.14934, `FairDivision` for the
part from arXiv:1702.07325, `MotionPlanning`, `HobbyRice` for the part from
arXiv:1906.04417, `TverbergConstraints` for the part from arXiv:1401.0690,
`JoinTestMap` for the join test map of arXiv:2005.05251, `Crosspolytope` for the
crosspolytope boundary and Fan-type covering theorems (arXiv:2010.11996, arXiv:2509.07247),
`MomentRadon`, `LabelingComplex`, `TopologicalHall`, `KneserBoxComplex` for the labeling
complex, Fan's theorem, the topological Hall theorem and the box complex of a Kneser graph of
arXiv:2509.07247,
`AntipodalCoincidence` for the antipodal coincidence theorem and the rainbow points of
Corollary 3.3 of arXiv:2509.07247,
`BorsukDegree` for Borsuk's odd-degree theorem and the faces of a complex embedded in a sphere
(arXiv:2509.07247, arXiv:2309.14539),
`Products` for the Borsuk–Ulam theorem for products of spheres, its ideal form, the parity
lemma of arXiv:math/0310377 and the Stiefel manifold theorems of arXiv:1902.00935, `Adams` for
the theorems of Hopf and Adams on odd families of invertible matrices, `AdamsProjective`,
`KTheoryCore`, `KTheoryRelative`, `Clutching`, `TwistedClutching`, `Thom`,
`KTheoryComplexProjective`, `KTheoryRealProjective` for complex topological K-theory (namespace
`KTheory`),
`ColoredTverberg` for the part from arXiv:0910.4987, `Necklace`, `Loops` for the part from
arXiv:1806.02484, `OddMaps`, `Circle`, `CircularColoring`,
`Thickening`, `ThickeningMeasure` and `Cohomological` for the part from arXiv:2106.14677,
`BukhCox` for the Bukh–Cox code constructions of arXiv:1803.02949,
`ThickeningsBorsukUlam`, `ThickeningsLinearHomotopy` and `CircleThickening` for the part from
arXiv:1907.06276,
`ThickeningComplex` and `SphereSmall` for the part from arXiv:1706.04876, `GromovHausdorffGluing`
for the gluing along a correspondence (arXiv:1706.04876),
`HammingCube` for the part from arXiv:2604.01510,
`PhaseRetrieval`, `MassPartition` for the part from arXiv:2609.26723,
`Presentations` for the part from arXiv:2109.11952,
`Dihedral`, `MomentCurve` for the two-hyperplane results of arXiv:1509.02959 and arXiv:1502.02975,
`DihedralUnshielded` for the dihedral zero theorem without a sign condition (arXiv:2210.15423),
`DihedralNonfreePart` for the homotopy of joins of `D₄`-maps on the non-free part
(arXiv:2210.15423, Proposition 6.2(a)),
`Reay`, `ThrackleIncidence` for the part from arXiv:1608.04279,
`Gaussian` for the Gaussian quadrant formula, `Kneser` for the parts from arXiv:1607.01003,
arXiv:1710.09434 and arXiv:1712.03456, `ZeroSum` for M. Hall's theorem on zero-sum sequences,
`PorUniversality` for Pór's Theorem 1.7 (arXiv:1805.07197) for points in general position,
`GromovHausdorff`, `NerveFunctorial`, `Riemannian`, `JungModel`, `FlatTorus` for the
part from arXiv:2309.16648, `NerveLevelNSharp` for the part from arXiv:2206.08812, `Gale` for Gale
duality, `Chessboard` for the shellability of multiple
chessboard complexes (arXiv:1702.05466) and of rank-selected Boolean lattices,
`Polytope` for polytope skeleta, skeleta of simplices,
affine images, Dobbins' theorem and the polytopes of arXiv:1607.01003, `PolytopeSperner`,
`PolytopeBoundary`,
`PolytopeSphere` for the polytopal Sperner lemma and triangulations and boundary complexes of
simplicial polytopes, `PolytopeKomiya` for the colorful polytopal KKMS theorem of
arXiv:1710.07722, `Furedi` for Füredi's rank bound, `Pseudomanifold` for
pseudomanifolds, carried subdivisions and rainbow facets, `Masses` for equipartitions of masses by
`k` hyperplanes, `Connectivity` for gluing, the connectivity of joins and of chessboard complexes,
`SpaceJoin` for the connectivity of joins of topological spaces,
`Dimension` for covering dimension and free actions on paracompact spaces,
`Embedding` for the part from arXiv:2010.11996, `RadialContraction` for the part from
arXiv:2607.18447, `Unfolding` for the part from arXiv:2508.19362, `Coupled` for the part from
arXiv:2107.09816,
`Nerve` for gluing, stable equivalences, the fiber and nerve lemmas, order complexes and the
neighbourhood complex with Lovász's bound, and the complexes of
arXiv:1410.4336, `TrigPoly` for homogeneous trigonometric polynomials and the
Gilbert–Smyth theorem (arXiv:1410.4336), `TrigCyclic` for even block sets, the trigonometric
cyclic polytope, boundary complexes as polyhedra and the sphere factorization criterion
(arXiv:1410.4336), `OrientedChains` for oriented simplices, signed chain maps and reduced
simplicial homology (arXiv:1410.4336), `SubcomplexHomology` for the homology of the inclusion of
a subcomplex (arXiv:1410.4336), `Spheres` for the codistortion formula and the coverings of spheres of
arXiv:2301.00246, `Invariants` for the uniform ℤ/2-invariants and their relations, `GroupGenus` for
Schwarz genus of group actions,
`MatousekChapters1to4`, `BierComplex`, `DeletedProductJoin`, `SarkariaInequality`, `SarkariaIndex`,
`LovaszComplex`, `AffineColoredTverberg`, `GroupIndex`, `CellAction`, `GIndexJoin`, `PFoldIndex`,
`MycielskiSuspension` and `BierBistellar` for the
results of J. Matoušek, *Using the Borsuk–Ulam Theorem*, `TransformationGroups`, `TransformationGroupsMaximalTori`,
`TwistedProducts`, `SmithGComplex`, `SmithTransfer`, `SmithCoefficientSequence`,
`SmithPairSequence`, `SmithSequence`, `SmithFloyd`, `SmithSpheres`, `SmithAcyclic`,
`SmithQuotientVanishing`, `SmithTopVanishing` and `SmithSingular` for the results of G. E. Bredon,
*Introduction to
Compact Transformation Groups*, `TransformationGroupsTomDieck` for those of T. tom Dieck,
*Transformation Groups*, and `Garland`,
`RandomGraph`, `RandomGraphSpectral`, `BiluLinial`, `NerveConnectivity`, `NerveSignedPartition`, `JoinChains`,
`FlagVanishing` and `RationalHurewicz` for the part from arXiv:2210.11316, `BjornerNerve` for
Björner's connectivity nerve lemma, `Hausmann` for contractibility from compact subsets and
Hausmann's theorem (arXiv:1602.04131), `Discontinuity` for the part from arXiv:2511.07636,
`AKSDeletedProduct` for the Avvakumov–Karasev–Skopenkov theorem for deleted products and the
staircase coordinates, `EquivariantTriangulation` for equivariant fine triangulations of compact
polyhedra and antipodal mesh bounds), each importing only the modules it checks.

## Skopenkov's theorem

`MW/` (namespace `TopComb.MW`) formalizes the removal of `r`-fold intersections in the
`r`-metastable range by Mabillard–Wagner and Skopenkov, and proves `MWPosInput r d` (Skopenkov 2017,
Theorem 4.1, case `w > 0`) for all `r`, `d`, a result that arXiv:2612.02152 cites from the
literature:
`GenPos/` (general position and push-offs), `R2/` (the case `r = 2`), `PLB/`, `LinearFrame/`,
`L4/` (cone-building and cut-down), `LML/` (the relative local model LML(k)), `Global/` (the
globalization) and `Main/` (the endpoints). The PL unknotting used by LML (Hudson's
fixed-boundary product unknotting, ball pairs with a face) is in `Unknot/LML*.lean`, in the
namespace `TopComb.MW.LML` of the rest of LML.

* **Skopenkov's theorem**: `TopComb.mwPosInput : ∀ r d, MWPosInput r d` (`MW/Main/LMLFinal.lean`),
  from the relative local model `TopComb.MW.lmlInput : ∀ k, LMLInput k`
  (`MW/Main/LMLAll.lean`; the statement `LMLInput` is in `MW/LML/Statement.lean`).
* `TopComb.MW.mwPosInput_two` (`MWPosInput 2 d` for every `d`, by a separate proof that does not
  use LML).
* `TopComb.MW.mwPosInput_all_of_lml` (`MWPosInput r d` for all `r`, `d` from `∀ k, LMLInput k`,
  `MW/Main/Final.lean`), the reduction to LML.
* `HW/` (namespace `TopComb.HW`): Step A of Weber's PL embedding theorem for
  arXiv:2511.07636. `HW/LocalEmb.lean`: the `r = 2` local disjunction and local
  realization theorems in the embedded pairing `TopComb.MW.FamilyClass.emb` (both disks PL
  embedded; `localDisjunctionEmb`, `localRealizationEmb`, for disks of dimension `≤ k` with
  `3k + 3 ≤ 2d`), from the PWZ embedding step in that range, `TopComb.HW.PWZStdWRStmt`
  (`HW/PWZ.lean`; `PWZStdStmt` in `HW/PWZStmt.lean` is the statement without the range), an
  explicit hypothesis.
  Audit: `Audit/HWM2.lean`.
  The nondegenerate globalization: `TopComb.HW.nondegAE` (`HW/Global.lean`) proves
  `NondegAEStmt n d` (`HW/Statement.lean`: nondegenerate almost embeddings for
  `3 ≤ n`, `3n + 3 ≤ 2d`), from `PWZStdWRStmt` (an explicit hypothesis). It uses
  `ReapproxNDStmt` (`HW/ReapproxND.lean`: PL re-approximation keeping injectivity on every face),
  proved as `reapproxND` (`HW/ReapproxProof.lean`; triangulation `HW/ReapproxTri.lean`, linear
  estimates `HW/ReapproxLin.lean`, local signs `HW/ReapproxGP.lean`, general position through the
  triangulation `HW/ReapproxComp.lean`). Pieces: relative PL unknotting in the cube (`HW/GlobalRelUnknot.lean`), the Ball
  Lemma with PL charts (`HW/GlobalBall.lean`), the ambient move of the faces through the moved
  disks (`HW/GlobalMove.lean`), the embedded local step and the completion with a prescribed final
  map (`HW/GlobalLocal.lean`), and the nondegenerate cell step `HInv.stepND`
  (`HW/GlobalStep.lean`). Audit: `Audit/HWM3.lean`.

The bridge to 2612.02152's own statements (`MWInput` through its split, and its codimension-3
theorems) is in that paper's package, `papers/2612.02152/AdmissiblePrescribable/MWPos/`; the
later strengthenings of the counterexample to the topological Tverberg conjecture (AMSW, AKS) are
in `papers/1502.00947`. The audits are
`Audit/{MW,LML,Unknot,PLMfd,Homotopy,Tverberg}.lean`.

### Weber's theorem: the embedding step in a ball minus a disk

`HW/Trace.lean`, `HW/PWZStmt.lean`, `HW/PWZPrep.lean`, `HW/PWZ.lean` (namespace `TopComb.HW`),
the embedding step for the PL Haefliger–Weber theorem (arXiv:2511.07636, Theorem 3.1):

* `TopComb.HW.PWZStdStmt` (`HW/PWZStmt.lean`): the statement of the embedding step. In
  `[-1,1]^p × [-1,1]^c`, a proper map of `[-1,1]^q` into the complement of the disk
  `[-1,1]^p × 0`, a PL embedding on the boundary, is homotopic rel `∂` in the complement to a
  proper PL embedding, for `q + 3 ≤ p + c` and `p + 2q + 3 ≤ 2(p + c)`;
* `TopComb.HW.pwzStdWR : PWZStdWRStmt`: that statement with the additional hypothesis
  `3q + 3 ≤ 2(p + c)` (Penrose–Whitehead–Zeeman, Zeeman's form with cones from generic apexes);
  `TopComb.HW.pwz_core` is the form in `ℝ^d` minus a linear subspace;
* `TopComb.HW.traceGP : TraceGPStmt`: a cone over a compact polyhedron from a generic apex is
  cone-injective, collapsible, of dimension one more, and meets given sets of complementary
  dimension only in its base.

Audit: `Audit/HWM1.lean`.

### Weber's theorem, Step B by a single ball: the filling map

`HW/SBFillInterp.lean`, `HW/SBFillData.lean`, `HW/SBFill.lean`, `HW/SBFillChart.lean` (namespace
`TopComb.HW`), for the single-ball proof of Step B:

* `TopComb.HW.joinFillStmt : JoinFillStmt` (`exists_joinFill`): a PL map
  `b : ∂[-1,1]^p → ∂[-1,1]^d` whose contact set `A₀ = b⁻¹(W)` with the straight disk
  `W = wDisk d q` collapses to a point extends to a proper PL map `F` of the cube with `F = b` on
  the boundary sphere and `F⁻¹(W) = A₀` (the far part `J` is contracted in the ball complementary
  to a regular neighbourhood of `A₀`, `exists_fillCore`; then the affine join with `b` on `A₀`);
* `TopComb.HW.exists_wDiskChart`: the cube chart of a proper ball pair `(D, D_Q)` of codimension
  `≥ 3`, carrying `D_Q` onto `wDisk d q` (Zeeman's straightening);
* tools: `exists_interp`, `interp_apply` (vertex interpolation on a finite complex), `radExt`,
  `isPLOn_radExt` (radial extension from the sup-norm sphere), `clampAt`, and `exists_joinData`
  (the join decomposition of a triangulated polyhedron along a subcomplex).

Audit: `Audit/HWSB6.lean`.

### Weber's theorem, Step B by a single ball: the injective filling

`HW/SBInjFill.lean`, `HW/SBInjFillGP.lean`, `HW/SBInjFillMain.lean` (namespace `TopComb.HW`),
for the single-ball proof of Step B:

* `TopComb.HW.injFillStmt_of : SignedCutBallStmt → SignedPullbackStmt → SimplicialTriStmt →
  InjFillStmt`: a proper PL map of `[-1,1]^p` into `[-1,1]^d`, injective on the boundary sphere
  and meeting the straight disk `W = wDisk d q` only there, is replaced rel the boundary by a
  proper PL embedding meeting `W` in the same points (`p + 3 ≤ d`, `q + 3 ≤ d`, `3p + 3 ≤ 2d`,
  `2p + q + 3 ≤ 2d`). Lemma 1 for balls and the two facts (pullback of a signed function
  along a map simplicial and injective on simplices; the simplicial triangulations) are explicit
  hypotheses;
* `TopComb.HW.exists_injFill_gp`: relative general position fixing the boundary sphere, keeping
  the contact with `W` (normal-component argument), with the singular set in a compact
  polyhedron of dimension `≤ 2p - d`; `exists_injFill_cones`: the two cones;
  `exists_emb_of_signedCut`: the replacement by a cone on the signed-cut balls;
* `TopComb.HW.fillEmbStmt_of_signedCut : … → FillEmbStmt` (with `joinFillStmt`): Lemma 4 in
  the cube model;
* tools: `exists_derived_full_subdiv`, `dimLE_convexHull_inter_preimage`, `dimLE_wDisk`,
  `isPLCone_coneSet_of_isConeInjective`.

Audit: `Audit/HWSB8.lean`.

`HW/FKTGeneric.lean` (Step B: subdivision and vertex genericity):

* `TopComb.HW.exists_subdiv_affOn`: a PL map on `|K|` is affine on the simplices of a
  subdivision (`IsSubdiv`, `AffOn`);
* `TopComb.HW.exists_vertexGeneric_approx`, `TopComb.HW.exists_generic_nondegAE`: vertex-generic
  perturbation (`VertexGeneric`), keeping nondegeneracy and the almost embedding property for
  `2n ≤ d`;
* `TopComb.HW.eq_of_vertexGeneric`, `TopComb.HW.eq_of_vertexGeneric_of_disjoint`: injectivity on
  two simplices with at most `d + 1` vertices, at most one coincidence for `d + 2`;
* `TopComb.HW.exists_plEmb_of_two_mul_add_one_le`: Step B for `2n + 1 ≤ d`.

`HW/FKTScaffold.lean`, `HW/FKTTrace.lean`, `HW/FKTConeNbhd.lean`, `HW/FKTW12.lean` (Step B by
Weber's §6: the scaffold, the traces, the conical neighbourhood and the ball `N`):

* `TopComb.HW.exists_plEmb_of_prop7`: the conclusion of `FKTStmt` from Weber's Prop. 7
  (`WeberProp7Stmt`, a hypothesis), by adding simplices in order of increasing dimension
  (`exists_plEmb_of_weberAdd`, `weberAdd_of_prop7`); `injOn_union_of_clean` (embedding test),
  `mem_openFace_of_double` (double pairs of the first bad pair lie in the open faces);
* `TopComb.HW.exists_trace_in_convex`: a collapsible cone over a compact polyhedron in a convex
  cell, meeting the boundary only in the polyhedron (Weber's Lemmas 3–4 in a convex cell);
* `TopComb.HW.exists_cone_nbhd_vertex`, `TopComb.HW.exists_cone_nbhd_of_weber`
  (`HW/FKTConeNbhd.lean`): the part of `|L| ∪ σ` mapped into a small cube around `f(v)`, `v` a
  vertex of `σ`, is a cone from `v` (W1 for a common vertex);
* `TopComb.HW.exists_tube_nbhd`, `TopComb.HW.exists_tube_nbhd_of_weber` (`HW/FKTW12.lean`): W1 at
  a simplex `γ` of a triangulation on which `f` is affine. Weber's neighbourhood
  `N = {TubeFrame.gauge λ δ ≤ 1}` of `f(γ)` (free sum of the shrunken image simplex and a small
  cube, `TubeFrame`, `exists_tubeFrame`), with `∂N` the join of `f(∂γ_λ)` and a cube sphere
  (`TubeFrame.gauge_eq_one_iff`, `TubeFrame.bijOn_link`, `gauge_eq_one_iff_mem_homothety`); for
  small `δ` the part of `|L| ∪ σ` mapped into `N` is the cone from the barycentre of `γ`
  (`exists_cone_of_gauge`), and so is Weber's slice (`slice_cone`);
* `TopComb.HW.join_form`, `TopComb.HW.join_form_of_mem`, `TopComb.HW.bijOn_linkMap`
  (`HW/FKTW12.lean`, W2): the star of `γ` meets `∂N` in the join of `f(∂γ_λ)` and the radial
  lift of the link of `γ` (Weber's join form, here without Lickorish's cone unknotting).

Audit: `Audit/HWM4b.lean`.

`HW/FKTW8GP.lean`, `HW/FKTW8Rel.lean`, `HW/FKTW8RelMoved.lean`, `HW/FKTW8Perturb.lean`,
`HW/FKTW8PerturbMain.lean` (Step B by the single-ball proof:
general position):

* `TopComb.HW.GenPos`, `TopComb.HW.genPos_of_vertexGeneric`: general position of `f` on a pair of
  faces, for vertex-generic maps affine on a subdivision;
* `TopComb.HW.RelGeneric`, `TopComb.HW.relGeneric_cases`,
  `TopComb.HW.finrank_inf_le_of_relGeneric`: values generic relative to fixed values on a vertex
  set, and the dimension count of the coincidences of two simplices;
* `TopComb.HW.dense_relGeneric`, `TopComb.HW.eventually_injPair`,
  `TopComb.HW.exists_relGeneric_perturb_union`, `TopComb.HW.exists_relGeneric_perturb`: the
  relatively generic perturbation, keeping injectivity on unions of closed simplices and disjoint
  images of faces.

`HW/SBGenPosSit.lean` (Step B by the single-ball proof: the situation of one step):

* `TopComb.HW.GenPosAll`: general position on all pairs of faces; `TopComb.HW.Prop7Sit`: the
  hypotheses of `WeberProp7Stmt` for one step, with general position;
  `TopComb.HW.Prop7Sit.weberProp7Stmt_of`: the step for every such situation and a perturbation
  into general position give `WeberProp7Stmt`.

`HW/SBGenPos.lean`, `HW/SBGenPosDouble.lean` (general position):

* `TopComb.HW.injTest : InjTestStmt`: on a complex on whose simplices `f` is affine, injectivity
  on a union of closed simplices iff disjoint images of vertex-disjoint simplices;
* `TopComb.HW.relCoincDim : RelCoincDimStmt`: with the values on `V₀` fixed and `f` injective on
  the simplices spanned by `V₀`, relatively generic other values, the values of the unequal
  coincidences of `α`, `β` have dimension `≤ #α + #β - 2 - d`;
* `TopComb.HW.gpPerturb : GPPerturbStmt`: a perturbation into general position keeping Weber's
  invariant and finitely many embedded unions of faces; `clean_iff_injOn_union`;
* `TopComb.HW.exists_doubleSet`: in the situation `Prop7Sit`, the double set `Σ` of the bad pair
  is a compact polyhedron of dimension `≤ k = #σ + #τ - 2 - d`, `k ≥ 0`, lying off `f(σ ∩ τ)` in
  the open sheets, and its end `Σ ∩ f(σ ∩ τ)` has dimension `≤ k - 1`
  (`dimLE_of_convex_inter_face`; `Convex.exists_subset_of_subset_biUnion`: a convex set covered
  by finitely many affine subspaces lies in one).

`HW/SBProtect.lean` (the protected faces):

* `TopComb.HW.protFaces`, `TopComb.HW.protSet`: the faces disjoint from `σ`, the earlier faces of
  `S`, and the faces of a coface of `σ` not containing `σ`, and the union `X` of their images;
* `TopComb.HW.disjoint_protSet_openFace`, `disjoint_protSet_double`: `X` misses `f(σ̊)` and the
  double points; `not_subset_of_mem_protFaces`: no protected face contains `τ`;
* `TopComb.HW.dimLE_openFace_inter_protSet`: estimate (2), `dim (f(τ̊) ∩ X) ≤ dim τ + n - d`;
  `isCompactPolyhedron_protSet`.

Audit: `Audit/HWSB4.lean`.

`HW/FKTProp5.lean` (Step B by Weber's §6, piece W6: Weber's Prop. 5):

* `TopComb.HW.normal_suspCompl`: in the model `Sᵏ − Sⁱ ⊆ S(U × W)` (sup norm, `Sⁱ` in `U × 0`),
  the normal part of the `r`-fold suspension `suspCompl r f` of `f : S(V) → Sᵏ − Sⁱ` is the
  product suspension of the normal part of `f` (Prop. 5); `homotopic_iff_normal` (the normal part
  is a homotopy equivalence `Sᵏ − Sⁱ ≃ W − 0`);
* `TopComb.HW.homotopic_suspCompl`, `homotopic_of_homotopic_suspCompl`,
  `exists_homotopic_suspCompl`: with Freudenthal, the suspension is a bijection on homotopy
  classes of maps into the complements in the stable range;
* `TopComb.HW.weberProp5_rel`: the relative form in the cube model used in Lemma 6.

`HW/FKTProp4Model.lean`, `HW/FKTProp4.lean` (piece W5: Weber's Prop. 4, the reflection trick):

* `TopComb.HW.weberProp4`: for PL spheres `Sᵃ, Sᵇ` in a PL sphere `Sᵈ` (`a ≥ 1`,
  `d − 3 ≥ max (a, b)`) and a PL ball `Bᵈ ⊆ Sᵈ` meeting them in proper balls, with `Sᵃ ∩ Sᵇ` in
  the interior of `Bᵈ`: a PL self-homeomorphism of `Bᵈ` fixing `∂Bᵈ` disjoins `Bᵈ ∩ Sᵃ` from
  `Sᵇ`, and the new sphere `S*ᵃ` bounds, in every ball `J` with `∂J = Sᵈ`, a proper ball disjoint
  from any given proper ball bounded by `Sᵇ`;
* the model (`crossSphere (d+1)`, hemispheres, the mirror `x₀ ↦ −x₀`):
  `exists_relMove_model`, `exists_disjoint_balls_model` (the swept ball `exists_sweep`, by a
  fibrewise PL stretch), `exists_le_mul_of_isPLOn` (PL functions with the same zero set on a
  convex cell are comparable), `exists_relBoundary_homeo` (Alexander trick rel boundary).

`HW/FKTLemma4.lean` (part of piece W4: Weber's Lemma 4 in a convex cell with a face):

* `TopComb.HW.exists_trace_with_face`: in a convex cell `D` with a convex face `F`, a compact
  polyhedron `X` of dimension `≤ k` meeting the complement of the interior of `D` only in `F` lies
  in the cone `C` from a generic apex in `F`, which collapses onto the apex, has dimension
  `≤ k + 1`, meets the complement of the interior only in `F` (in the cone over that part of `X`),
  and meets given polyhedra of dimension `≤ mⱼ` only in `X` (`2k + 2`, `k + mⱼ + 2 ≤ dim F`);
  `DimLE.preimage_affine`.

Audit: `Audit/HWW45.lean`.

`HW/FKTCollar.lean` (piece W4, step 1: the collar of `∂N` for Weber's Lemma 5):

* `TopComb.HW.IsGaugeAt.isCompactPolyhedron_level`: the level sets of a PL gauge are compact
  polyhedra; `TubeFrame.isPiecewiseAffineOn_gauge`: Weber's gauge is PL;
  `isCompactPolyhedron_image_of_isSubOf`: images of unions of simplices are compact polyhedra.
* `TopComb.HW.eventually_radial_shell`: for small `δ`, the part of `f(X)` in the shell
  `{(1+θ)⁻¹ ≤ G ≤ (1-θ)⁻¹}` around `∂N` is the projective image of `(f(X) ∩ ∂N) × [-1,1]`.
* `TopComb.HW.eventually_weberCollar`: for small `δ`, `∂N` has a two-sided product collar with
  outer side `{G ≥ 1}` and top `{G = (1-θ)⁻¹}` in which the images of finitely many unions of
  simplices are products, agreeing as a map of sets with the projective collar over given
  subpolyhedra of `∂N`.

Audit: `Audit/HWW45.lean`.

`HW/FKTChart.lean` (piece W4, step 2: Weber's Lemma 4 in the outer part `B₂ᵖ` of a simplex):

* `TopComb.HW.exists_trace_star`: the generic cone in a region star-shaped from an affinely
  parametrized open family of apexes.
* `TopComb.HW.exists_trace_far`: a compact polyhedron `X` of dimension `≤ k` in
  `conv s ∩ {G ≥ 1}` (`G` PL, homogeneous about a centre of a face `γ`, `> 1` on the facets
  opposite `γ`; `2k + 2 ≤ #(s ∖ γ)`) lies in a collapsible compact polyhedron of dimension `≤ k + 1`
  in that set, meeting `{G = 1}` and the facets of `conv s` only in `X`. Proof: an explicit PL
  chart onto (far facets) `× [0,1]` (projective collar and a fibrewise PL lift).
* `TopComb.HW.exists_farChart`: that chart, with the rays through a given subpolyhedron of the
  far facets; `TopComb.HW.exists_trace_of_chart`: the generic cone through a PL chart of a model
  star-shaped from an open family of apexes.

Audit: `Audit/HWW45.lean`.

`HW/FKTFace.lean` (piece W4: Weber's Lemma 4 in the outer part `B₂ᵖ = σ ∩ {G ∘ f ≥ 1}` of a face
`σ` of `K`):

* `TopComb.HW.homExt`, `TopComb.HW.one_le_homExt_iff`, `TopComb.HW.homExt_lineMap`: the
  homogeneous extension `x ↦ G (f (b + ε (x - b))) / ε` of `G ∘ f` from the centre `b`; for small
  `ε` it is homogeneous along the segments from `b` and has the level sets of `G ∘ f`.
* `TopComb.HW.exists_trace_face`: for `f` PL and injective on `face σ`, radial from `b` on
  `f⁻¹ N`, a compact polyhedron `X ⊆ f(σ) ∩ {G ≥ 1}` of dimension `≤ k`
  (`2k + 2 ≤ #{i ∈ σ | b i = 0}`) lies in a collapsible compact polyhedron of dimension `≤ k + 1`
  in `f(σ) ∩ {G ≥ 1}`, meeting `{G = 1}` and the images of the facets of `σ` only in `X`.
  `TopComb.HW.exists_trace_far` (`HW/FKTChart.lean`) now takes any centre `b` of `γ`
  (`TopComb.HW.IsCentre`).
* `TopComb.HW.weberSlice`, `TopComb.HW.image_weberSlice_inter_subset`: Weber's slice of a face
  `τ` of `K`, the rays in `τ` from `b` through the link part `τ ∩ f⁻¹ S`; it meets `∂N` inside
  the link sphere `S`.

Audit: `Audit/HWW45.lean`.

`HW/FKTSlice.lean` (piece W4: Weber's `C₁`, Lemma 4 in the outer part `τ₂` of Weber's slice):

* `TopComb.HW.projMap`, `TopComb.HW.exists_pwProj_interp`: projective maps `x ↦ (ℓ x)⁻¹ • A x`
  carry simplices onto the convex hulls of the vertex images, so the vertex interpolation of an
  injective piecewise projective map is an injective PL map with the same images of chosen
  subpolyhedra.
* `TopComb.HW.oppProj`, `TopComb.HW.radFar`: the projection from the carrier face of `b` onto the
  opposite face, and the radial projection from `b` onto the far facets.
* `TopComb.HW.exists_trace_slice`, `TopComb.HW.exists_trace_slice_face`: for a link part `Λ`
  mapped bijectively onto the opposite face by `oppProj`, a compact polyhedron `X` of dimension
  `≤ k` in the outer part of the slice through `Λ` (`2k + 2 ≤ #{i ∈ τ | b i = 0}`) lies in a
  collapsible compact polyhedron of dimension `≤ k + 1` in that part, meeting `∂N` and the
  (images of the) facets of `τ` only in `X`. Proof: the chart of `HW/FKTChart.lean` composed with
  the PL inverse of the interpolated `oppProj`, onto the convex cell `face (τ ∖ γ) × [0,1]`.

Audit: `Audit/HWW45.lean`.

`HW/FKTSliceWeber.lean` (piece W4: Weber's `C₁` in the situation of Lemma 5):

* `TopComb.HW.face_subset_affineSpan`, `TopComb.HW.exists_add_smul_mem_convexHull`,
  `TopComb.HW.bary_ne_zero_iff`: a simplex `γ ⊆ face ρ` with `#γ = #ρ` spans the plane of `ρ`
  and is a neighbourhood of its barycentre there, so the carrier of the barycentre is `ρ`.
* `TopComb.HW.exists_wedge`, `TopComb.HW.sum_sdiff_pos_of_link`,
  `TopComb.HW.injOn_oppProj_link`, `TopComb.HW.subset_image_oppProj_link`: the link part
  `face τ ∩ f⁻¹ S` of Weber's neighbourhood misses `face ρ` and is mapped bijectively onto the
  opposite face `face (τ ∖ ρ)` by `oppProj`; `TubeFrame.isCompactPolyhedron_link`.
* `TopComb.HW.exists_trace_slice_weber`: Weber's `C₁` for `f` affine on a subdivision of `K` with
  Weber's invariant, `γ` top-dimensional in a face `ρ ⊆ τ` of `K`, and all small `δ`, without
  hypotheses on the link part.

Audit: `Audit/HWW45.lean`.

`HW/FKTCubeSphere.lean` (piece W4: Weber's Lemma 3 in the link sphere, the trace `C₃`):

* `TopComb.HW.cubeRad`, `TopComb.HW.exists_pl_cubeRad`: the radial projection onto a cube sphere
  `sphere c R` (sup norm) is projective on the cones over the facets; on a compact polyhedron
  where it is injective it has an injective PL interpolation with the same images.
* `TopComb.HW.exists_trace_cubeSphere` (Lemma 3 with general position): a compact polyhedron
  `Y ⊆ sphere c R` of dimension `≤ k`, `2k + 3 ≤ M`, lies in a collapsible compact polyhedron
  `C ⊆ sphere c R` of dimension `≤ k + 1` with `C ∩ Zⱼ ⊆ Y` for sets `Zⱼ` of dimension `≤ mⱼ`,
  `k + mⱼ + 3 ≤ M` (the radial projection of the cone from a generic apex).
* `TopComb.HW.TubeFrame.sec`, `TopComb.HW.TubeFrame.exists_trace_link`: the affine section of
  the transversal coordinates, and Weber's `C₃` with (vi) in the link sphere `Φ.link δ`.

Audit: `Audit/HWW45.lean`.

`HW/FKTExterior.lean` (piece W4: Weber's Lemma 4 in `ℝ^m − N̊`, the trace `C₄`):

* `TopComb.HW.sweepMap`, `TopComb.HW.sweepMap_eq_projMap`: the sweep
  `(x, u) ↦ c + D⁻¹ (x - c)`, `D = max u (‖x - c‖ / R + u / 2)`, from `x` (`u = 1`) out along the
  ray from `c` to the cube sphere `sphere c R` (`u = 0`); projective on polyhedral pieces.
* `TopComb.HW.exists_trace_exterior` (Lemma 4 outside a convex body, with general position): for
  a bounded convex `N` with interior points and a compact polyhedron `X` of dimension `≤ k`,
  `2k + 3 ≤ d`, missing the interior of `N`, a collapsible compact polyhedron `C ⊇ X` of dimension
  `≤ k + 1` meeting `N` and given bounded sets `Zⱼ` (dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ d`) only in
  `X`. Proof: the sweep of `X` from a generic interior point (it collapses onto its far end, by
  the PL interpolation of the sweep and the collapse of `X × [0, 1]`), and Lemma 3 in the cube
  sphere for the far end.

Audit: `Audit/HWW45.lean`.

`HW/FKTWeberGP.lean` (piece W4: the general position (vi)–(vii) of Weber's Lemma 5 in Weber's
situation):

* `TopComb.HW.TubeFrame.dimLE_inter_link`, `TopComb.HW.dimLE_image_face_link`: a plane through
  the vertices of the frame meets the link sphere in dimension `≤ dim - #γ`; the link part of a
  face `T` of `K` has dimension `≤ #T - #γ - 1` (Weber's `dim V ≤ q - r - 1`).
* `TopComb.HW.TubeFrame.convex_gauge_le`, `TopComb.HW.IsGaugeAt.inter_interior_eq_empty`:
  Weber's `N` is a bounded convex body, and `{G ≥ 1}` misses its interior.
* `TopComb.HW.exists_trace_link_weber`, `TopComb.HW.weber_vi`: Weber's `C₃` with (vi)
  (`C₃ ∩ f(σ) = C₂ ∩ S`, `C₃ ∩ f(τ) = C₁ ∩ S`, `C₃` meets the link parts of given faces only in
  `Y`); `TopComb.HW.exists_trace_exterior_weber`, `TopComb.HW.weber_vii`: Weber's `C₄` with (vii)
  (`C₄ ∩ N ⊆ X`, `C₄ ∩ f(τ₂) = C₁`, `C₄ ∩ f(B₂ᵖ) = C₂`, `C₄` meets the images of given faces
  only in `X`); `TopComb.HW.weber_gp_arith`: the dimension conditions from `3n + 3 ≤ 2d`.

Audit: `Audit/HWW45.lean`.

`HW/FKTProduct.lean` (piece W4: the traces `C₁`, `C₂` of Weber's Lemma 5 as products along the
collar of `∂N`):

* `TopComb.HW.cylCap`, `TopComb.HW.cylCap_props`: in a two-sided collar of `L`, a cylinder
  `κ (A × [0,1])` over `A ⊆ L` with a cap `C' ⊆ {g ≥ 1}` meeting the top in `κ (A × 1)` collapses
  when `C'` does, is a product along the collar lines and meets `L` in `A`.
* `TopComb.HW.SliceRadial.slice_rescale_subset`, `TopComb.HW.SliceRadial.subset_slice_rescale`:
  beyond the top `{G = (1-θ)⁻¹}` of the collar, the outer part of Weber's slice is the outer
  slice for the rescaled gauge `Φ.gauge (λ (1-θ)⁻¹) (δ (1-θ)⁻¹)`.
* `TopComb.HW.exists_trace_face_product`, `TopComb.HW.exists_trace_slice_product`: Weber's `C₂`
  (in `f(B₂ᵖ)`) and `C₁` (in `f(τ₂)`) as a collar cylinder over a given base `A ⊆ ∂N` plus the
  trace (Lemma 4) of the part beyond the collar: collapsible, of dimension `≤ k + 1`, products
  along the collar with base `A`, meeting `∂N` in `A` and the facets only in
  `X ∪ κ (A × [0,1])`.

Audit: `Audit/HWW45.lean`.

`HW/FKTNbhdFn.lean` (piece W4: the neighbourhood function along the collar of `∂N`):

* `TopComb.RelRegNbhd.IsTwoSidedCollar.half`: the half `κ (y, t / 2)` of a two-sided collar is
  again a two-sided collar.
* `TopComb.HW.isNbhdFn_collarFn`: for a zero set `C` that is a product along the collar lines on
  `[0,1]`, a PL neighbourhood function constant along the lines of the half collar (pulled back
  from the level `1/2`, with a ramp to a constant below the collar), with zero set `C` on the
  outer side.
* `TopComb.HW.isPLInteriorPoint_of_mem_interior`, `TopComb.HW.isPLManifold_closedBall`: interior
  points of a region of `ℝ^m` are PL interior points; a cube is a PL `m`-manifold (the region `Q`,
  reaching below the collar).
* `TopComb.HW.eventually_relSublevel_ball_of_product`: the relative sublevel ball
  `{g ≥ 0, ψ ≤ ε}` for a collapsible zero set that is a product along the collar is a PL ball
  with boundary the level set together with its trace on `L`.

Audit: `Audit/HWW45.lean`.

`HW/FKTWeberDisj.lean` (piece W4: the disjointness of (vi)–(vii) of Weber's Lemma 5 as stated):

* `TopComb.HW.image_inter_inter_subset`, `TopComb.HW.prop7_face_hyps`: in the situation of
  Prop. 7, a face `T` of `L` that meets `σ` cleanly and does not contain `τ` (the faces of `Q`,
  and those not adjacent to `σ`) has `f(T) ∩ f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)`.
* `TopComb.HW.image_face_inter_link_eq_empty`, `TopComb.HW.disjoint_image_outerSlice`: the
  common face misses the link sphere and the outer slice `f(τ₂)`.
* `TopComb.HW.disjoint_link_of_inter`, `TopComb.HW.disjoint_union_of_inter`: `Y` and
  `X = C₁ ∪ C₂ ∪ C₃` miss `f(T)`.
* `TopComb.HW.weber_vi_disjoint`, `TopComb.HW.weber_vii_disjoint`: Weber's `C₃ ∩ f₁(V) = ∅` and
  `C₄ ∩ f₁(Q) = ∅` (and `C₄` misses the images of the faces not adjacent to `σ^p`).

Audit: `Audit/HWW45.lean`.

`HW/FKTLemma6.lean` (piece W7: the parts of Weber's Lemma 6 that do not use the ball `J`):

* `TopComb.HW.WeberLemma5Concl`: the conclusion a)–f) of Weber's Lemma 5 as a statement (the
  interface for Lemma 6, used only as a hypothesis); d) read as "`J` meets `f(T)` only in
  `f(σ ∩ T)`".
* `TopComb.HW.starMove`, `TopComb.HW.winv_starMove`, `TopComb.HW.injOn_starMove`,
  `TopComb.HW.clean_starMove`: the move `Ψ ∘ f` on the closed star of `σ` keeps Weber's
  invariant, the injectivity on `|L|` and the clean pairs, under explicit support conditions on
  `Ψ`; `TopComb.HW.support_inter_subset`: Weber's support `J ∪ (J' * c)` satisfies them.
* `TopComb.HW.inter_coneSet`, `TopComb.HW.TubeFrame.inter_joinSet_base`: cones over a level set
  of a gauge, and joins `∂Δ_λ * A` in `∂N`, meet in the cone (join) over the intersection.
* `TopComb.HW.TubeFrame.weber_lemma6_one`, `TopComb.HW.weber_lemma6_two`,
  `TopComb.HW.weber_lemma6_two_of_concl`: 1) and 2) of Lemma 6 from the cone and join structure
  and from the disjoint ball of Prop. 4.

Audit: `Audit/HWW45.lean`.

`HW/FKTL6Emb.lean`, `HW/FKTL6Join.lean`, `HW/FKTL6JoinBd.lean`, `HW/FKTL6Move.lean`,
`HW/FKTL6Cone.lean`, `HW/FKTL6Span.lean`, `HW/FKTL6DM.lean`, `HW/FKTL6DMSucc.lean`,
`HW/FKTL6Base.lean`, `HW/FKTLemma6Main.lean` (piece W7, the input of Lemma 6 proved, not cited,
and Lemma 6 assembled):

* `TopComb.HW.exists_relEmb_of_isProperBallPair`: the PWZ step in a proper ball pair `(B, D)` of
  codimension `≥ 3`: a proper map `[-1,1]^j → B ∖ D`, a PL embedding on the boundary, is
  homotopic rel `∂` in `B ∖ D` to a proper PL embedding (`j + 3 ≤ dim B`,
  `dim D + 2j + 3 ≤ 2 dim B`, `3j + 3 ≤ 2 dim B`; Zeeman's unknotting and `pwzStdWR`);
  `IsStdBallPair.exists_cubeChart`.
* `TopComb.HW.joinSet_eq_image`, `TopComb.HW.joinIntEquiv` (`HW/FKTL6Join.lean`): the internal
  join `A * B` (as in `∂N = f(∂γ_λ) * S`) is the image of the external join of `PLMfd/Join.lean`
  under `(u, v, t) ↦ u + v`, and PL homeomorphic to it when the join coordinates are unique;
  `IsPLSphere.joinInt_ball`, `IsPLBallE.joinInt`: such joins of PL spheres and balls are PL balls.
* `TopComb.HW.plBoundary_joinSet_sphere`, `TopComb.HW.IsProperBallPair.joinSet_sphere`
  (`HW/FKTL6JoinBd.lean`): for a PL sphere `S` and a PL ball `T` with unique join coordinates,
  `∂(S * T) = S * ∂T`, and `(S * T, S * A)` is a proper ball pair if `(T, A)` is (standard in
  codimension `≥ 3`, `…_std`); through the join chart `exists_joinChart`
  (`crossBall (n + c) = crossBall n * crossSphere c`); `TubeFrame.isJoinInj_base`: `∂Δ_λ * A` has
  unique join coordinates for `A` in the link sphere.
* `TopComb.HW.exists_relMove` (`HW/FKTL6Move.lean`): the move rel `∂` from two ball pairs: for
  a PL ball `J`, a ball `Bd ⊆ ∂J`, proper pairs `(Bd, Q)`, `(Bd, Q')` with `∂Q = ∂Q'` and
  `(J, P₀)`, `(J, P₁)` with `∂P₀ ∩ Bd = Q`, `∂P₁ = (∂P₀ ∖ Bd) ∪ Q'` (codimension `≥ 3`), a PL
  self-homeomorphism of `J`, the identity on `∂J ∖ Bd`, carries `Bd, Q, P₀` onto `Bd, Q', P₁`.
* `TopComb.HW.exists_coneMove` (`HW/FKTL6Cone.lean`): the conical extension of such a move from
  `J` to `W = J ∪ coneSet c J'` (`J'` mapped onto itself), the identity outside `W`: injective,
  PL on `W`, with an inverse of the same form; `isPLOn_union_of_eq_id`: it is PL beyond `W` where
  it fixes `W ∩ closure (Y ∖ W)`; `exists_weberMove`: both steps in Weber's situation
  (`J ⊆ {G ≥ 1}`, `J' = J ∩ {G = 1} ⊆ ∂J`, `Bd ⊆ J'`, `G` a gauge about `c`).
* `TopComb.HW.exists_properBall_of_relMap`, `TopComb.HW.exists_properBall_of_homotopy`
  (`HW/FKTL6Span.lean`): the PWZ step in a proper ball pair `(B, D)` of codimension `≥ 3` gives a
  proper ball of `B` missing `D` bounded by `g(∂[-1,1]^j)`; a PL sphere `γ(∂[-1,1]^p)` in
  `∂J ∖ D` homotopic in `∂J ∖ D` to the boundary of a disk `κ : [-1,1]^p → J ∖ D` bounds a proper
  ball of `J` missing `D` (radial collar in the cube chart of `(J, D)`);
  `exists_newBall_of_linkHomotopy`: with the ball `Dₐ` of Prop. 4 and a homotopy rel `∂Q` in
  `Bd ∖ ∂Dᵇ` from `H|Q` to a PL embedding onto `Q'`, `(∂P₀ ∖ Bd) ∪ Q'` bounds a proper ball of
  `J` missing `Dᵇ`.
* `TopComb.HW.exists_disjoiningMove_zero` (`HW/FKTL6DM.lean`): the disjoining move of Weber's
  Lemma 6 when the common face is a vertex (`r = 0`, `Bd = B`): Prop. 4, the PWZ step in
  `(Bd, Bd ∩ ∂Dᵇ)` and the step above give `Q'` with `∂Q' = ∂Q` missing `∂Dᵇ`, and `P₁` missing
  `Dᵇ` with `∂P₁ = (∂P₀ ∖ Bd) ∪ Q'`.
* `TopComb.HW.exists_disjoiningMove_succ` (`HW/FKTL6DMSucc.lean`, with `HW/FKTL6Desc.lean`,
  `HW/FKTL6Model.lean`, `HW/FKTL6Link.lean`, `HW/FKTL6Desusp.lean`, `HW/FKTL6LinkMove.lean`): the
  disjoining move for `r ≥ 1` (`Bd = Δ * B`, `Q = Δ * A`): `exists_linkMove`, the link step, makes
  `H|Q` homotopic rel `∂Q` in `Bd ∖ A_q` to a PL embedding onto `Δ * A'` (the collapse
  `joinModel` of the cube of `ℝᵘ × (ℝʳ × ℝᶜ)` onto `Δ * B`, `exists_linkTheta`, Freudenthal
  injectivity, `weberProp5_rel`, a radial correction and the PWZ step in `(B, A_q)`; the homotopy
  descends from the product cube by `continuousOn_of_comp_image`).
* `TopComb.HW.weber_lemma6` (`HW/FKTLemma6Main.lean`, with `HW/FKTL6Base.lean`): Weber's Lemma 6
  from a)–f) of Lemma 5 for given `J, J', B` (`WeberLemma5Props`), the structure of `f` near `N`
  (`WeberTubeForm`, the form of W1, W2) and three further properties of `J` (`WeberLemma5Extra`:
  the double points on `∂J` lie in `∂N`; the images of the faces of the star of `σ` not
  containing `σ`, and the frontier of `W = J ∪ (J' * c)` in the image of the star, meet `J` only
  in `∂J` off the interior of `Δ * B`): a move `Ψ` with `IsStarMove` (`exists_lemma6Move`: (DM)
  for `r = 0` and `r ≥ 1`, then `exists_weberMove`; `TubeFrame.isPLSphere_base`: `∂Δ_λ` is a PL
  sphere) whose `starMove` keeps Weber's invariant and the clean pairs `(σ, Tⱼ)` and has 1)
  (`f₂'(B₁ᵖ) ∩ f₂'(B₁^q) ⊆ Δ_λ`) and 2) (`f₂'(B₂ᵖ) ∩ f₂'(τ₂) = ∅`).
* `TopComb.HW.exists_weberTubeForm`, `TopComb.HW.weber_lemma6_of_subdiv`
  (`HW/FKTTubeForm.lean`): `WeberTubeForm` from W1, W2 for `f` affine on a subdivision with
  Weber's invariant and `γ` in `σ ∩ τ`, for all small `δ` (cones for the faces that meet `σ`
  cleanly or contain `σ ∩ τ`), and Weber's Lemma 6 without that hypothesis.
* `TopComb.HW.exists_trace_exterior_product` (`HW/FKTExteriorProduct.lean`): Weber's `C₄` as a
  collar cylinder over `C₃` with a cap beyond the collar (the exterior trace for the rescaled
  gauge; `exists_trace_exterior_bdd`, `HW/FKTExterior.lean`, bounds the trace, so that the cap
  lies in a cube `Q` chosen before the collar), a product along the collar of `∂N`.
* `TopComb.HW.exists_weberE`, `TopComb.HW.TubeFrame.exists_weberB` (`HW/FKTLemma5Balls.lean`):
  the two balls of Weber's `J` (collar-ball form): `E`, the
  relative sublevel ball of `C₄` (a PL `m`-ball with explicit boundary, a product along the half
  collar, inside any neighbourhood of `C₄`), and `B`, a sublevel ball of `C₃` in the link sphere
  (`TubeFrame.isPLSphere_link`) meeting given submanifolds in proper balls when `C₃` meets them
  collapsibly (`eventually_sublevel_properPair`, `IsPLSphere.isPLInteriorPoint`).
* `TopComb.HW.exists_linkBall_weber` (`HW/FKTLinkBall.lean`): the link part `f(Λ_σ)` of a face
  is a PL `(#(σ ∖ ρ) - 1)`-ball whose boundary lies in the images of the facets `σ ∖ {i}`,
  `i ∈ σ ∖ ρ` (chart `oppProj` onto `face (σ ∖ ρ)`; `isPLBallE_face`, `notMem_plBoundary_face`),
  and Lemma 3 in it: Weber's traces `C_σ`, `C_τ` of the link double set (Weber's "admissibly
  collapsible" read as `C₂ ∩ ∂N = C_σ`, `C₁ ∩ ∂N = C_τ`); `TopComb.HW.exists_linkBall_point`: a point of `f(Λ_σ)`
  off the images of the facets (the traces for `k = 0`).
* `TopComb.HW.exists_weberTraces` (`HW/FKTLemma5Traces.lean`): Weber's `C_σ`, `C_τ`, `C₁`, `C₂`,
  `C₃` with this reading: `C₂ ⊆ f(B₂ᵖ)`, `C₁ ⊆ f(τ₂)` products along the
  collar over `C_σ`, `C_τ` (the double set is a product over `Y` in the shell,
  `SliceRadial.mem_projR`), `C₃ ⊆ S` with `C₃ ∩ f(Λ_σ) = C_σ`, `C₃ ∩ f(Λ_τ) = C_τ` and (vi);
  `IsTwoSidedCollar.mem_cyl_of_product` gives the base hypothesis of `exists_weberE` ((vii)).
* `TopComb.HW.TubeFrame.isPLSphere_level`, `TopComb.HW.TubeFrame.eventually_bottom_ball`
  (`HW/FKTLemma5Bottom.lean`): `∂N = ∂Δ_λ * S` is a PL `(m - 1)`-sphere, and the bottom
  `E ∩ ∂N` of Weber's ball `E` is a PL `(m - 1)`-ball around `C₃` for small `ε`.
* `TopComb.HW.isPLBallE_union_collar` (`HW/FKTLemma5J.lean`): the collar ball taken for Weber's
  `J`: for a PL ball `E` on the outer side of a two-sided collar, a product along
  the half collar, and a PL ball `D ⊆ L` containing `E ∩ L`, `J = E ∪ κ (D × [0, η])` is a PL
  ball with `J ∩ L = D ⊆ ∂J` (the collar shift and `IsPLBallE.union_of_face`).
* `TopComb.HW.isProperBallPair_union_collar`, `TopComb.HW.eventually_weberE_properPair`,
  `TopComb.HW.weberSlice_ball` (`HW/FKTLemma5Pairs.lean`, `HW/FKTLemma5Sub.lean`,
  `HW/FKTSliceBall.lean`, `HW/FKTSliceImage.lean`): b), c) of Lemma 5 for collared submanifolds `V`: the ball `E` meets
  `V` in a proper ball, and so does `J` (the slab pair, Lemma 19 along the face `κ ((E ∩ L) × η)`);
  collars restrict to `V`; `f(face σ)` and Weber's slice (the cone from `b` over its far end) are
  PL balls with known interior points.
* `TopComb.HW.exists_sliceV_weber`, `TopComb.HW.faceV_collar` (`HW/FKTSliceV.lean`): in Weber's
  situation, for small `δ`, the image `V` of Weber's slice of `τ` is a PL ball meeting `∂N` in
  `f(Λ_τ)` and `{G ≥ 1}` in `f(τ₂)`, and the collar of `∂N` restricts to collars of `∂N ∩ V` in
  `V` and in `f(face σ)` (the manifolds of b), c) of Lemma 5).
* `TopComb.HW.TubeFrame.joinSet_base_ball`, `TopComb.HW.eventually_weberLemma5Props`
  (`HW/FKTLemma5Props.lean`): `Δ * B` is a PL ball with boundary `Δ * ∂B`; a), d), e), f) of
  Lemma 5 for the collar ball `J = E ∪ κ ((Δ * B) × [0, η])` and `J' = Δ * B` (with `E` inside
  the complement of the closure of `∂N ∖ Δ * B`, so `E ∩ ∂N ⊆ Δ * B`), and `WeberLemma5Props`
  once b), c) hold; the properties `double` and `star` of `WeberLemma5Extra` for this `J`
  (`notMem_plBoundary_of_subset`, `mem_plBoundary_union_collar_side`: the side
  `κ (Δ × [0, η])` of the collar lies in `∂J`, `TubeFrame.base_subset_closure_compl`).
* `TopComb.HW.isPLBallE_union_coneSet`, `TopComb.HW.weberLemma5Extra_frontier`
  (`HW/FKTLemma5Frontier.lean`): `W = J ∪ (J' * c)` is a PL ball whose boundary lies off the
  interior of `J'` and the cone over it, for every `J` with a) of Lemma 5; hence the property
  `frontier` of `WeberLemma5Extra` when `J' = Δ * B`.
* `TopComb.HW.eventually_unionCollar_properPair` (`HW/FKTLemma5BC.lean`): b), c) of Lemma 5 for
  the collar ball: `(J, J ∩ V)` is a proper ball pair for every collared PL manifold `V` with
  collapsible traces of `C₄` and interior zero points, given the pair `(Δ * B, (Δ * B) ∩ V)`;
  these pairs for the image of Weber's slice (`(Δ * B) ∩ V = B ∩ f(Λ_τ)`) and for `f(face σ)`
  (`Δ * (B ∩ f(Λ_σ))`); `TopComb.HW.eventually_weberLemma5_collar`: a)–f) of Lemma 5
  (`WeberLemma5Props`) and `WeberLemma5Extra` for the collar ball, for all small `ε` and all
  `0 < η < 1/2`, from the data of `C₄`, `B`, the collar and the two manifolds `V`.
* `TopComb.HW.eventually_weberLemma5_prop7`, `TopComb.HW.weber_lemma6_prop7`
  (`HW/FKTLemma5Prop7.lean`): Lemma 5 (`WeberLemma5Props`, `WeberLemma5Extra`) in the situation
  of Prop. 7 for all small `δ`, from general position (i) (the dimension bounds of the double
  sets `X`, `Y`; `X` is shown to be a compact polyhedron), with `σ` maximal and, for each face
  `T` disjoint from `σ`, `f(T) ∩ f(τ)` in the images of the facets of `τ` up to a set of
  dimension `≤ dim T + dim τ - d` (missed by the trace `C₁`; `exists_tgp_of_mem` for `T ∈ S`);
  the double points of `(σ, τ)` miss the images of the facets (`notMem_facet_of_double`);
  `Δ * A` a PL ball for a ball `A` of any dimension in the link sphere
  (`TubeFrame.joinSet_base_ball_of_link`); Lemma 6 with Lemma 5 discharged, in Weber's range
  `3n + 3 ≤ 2d` for `0 ≤ k ≤ p + q - r - d`. The traces of Lemma 4 in charts and in Weber's
  slice (`exists_trace_of_chart_gp`, `exists_trace_slice`, `exists_trace_slice_product`,
  `exists_weberTraces`) miss given sets of small dimension except in the double set.

Audit: `Audit/HWW45.lean`.

`PLTop/RelRegNbhd.lean` (namespace `TopComb.RelRegNbhd`; neutral, for piece W4: the ball `J` of
Weber's Lemma 5 is a regular neighbourhood meeting the boundary `∂N`):

* `TopComb.RelRegNbhd.IsTwoSidedCollar Q L κ ρ g`: a two-sided product collar of `L` in `Q`
  (`κ : L × [-1,1] → Q`, PL height `g` with `g ∘ κ = t`, PL inverse `ρ` on the slab).
* `TopComb.RelRegNbhd.eventually_relSublevel_ball` (RS 3.27 relative to a collared hypersurface):
  if `ψ ≥ 0` is PL on a compact PL `m`-manifold `Q`, constant along the collar lines, with
  collapsible zero set `C` on the outer side `{g ≥ 0}` and zero points in the interior of `Q`, then
  for small `ε > 0` the outer sublevel set `J = {0 ≤ g, ψ ≤ ε}` is a PL `m`-ball with boundary
  `{0 ≤ g, ψ = ε} ∪ {y ∈ L | ψ y ≤ ε}`. Proof: extend `C` along the collar into the inner side,
  apply `collapsibleSublevelBallStmt`, and squeeze the collar lines back by a PL homeomorphism.
* `TopComb.RelRegNbhd.eventually_relSublevel_properPair`: the same in a submanifold `V` gives a
  proper ball pair.

Audit: `Audit/RelRegNbhd.lean`.

`PLTop/ProjCollar.lean` (namespace `TopComb.ProjCollar`; neutral, for W1/W4: the collar of `∂N` in
which the radial cones of `HW/FKTW12.lean` are products):

* `TopComb.ProjCollar.projR c θ (y, t) = c + (1 - θ t)⁻¹ • (y - c)` is projective;
  `projR_sum`: it carries convex combinations to convex combinations (reweighted);
  `image_convexHull`, `injOn_convexHull`: an affine map agreeing with `projR` on the vertices of a
  simplex has the same image of the simplex and is injective on it.
* `TopComb.ProjCollar.exists_projCollar`: the vertex interpolation of `projR` on a triangulation
  of `X` (with given subpolyhedra `Yᵢ` as subcomplexes) is an injective PL map `κ` with
  `κ '' X = projR '' X`, `κ '' Yᵢ = projR '' Yᵢ` and `κ (y, 0) = y`.
* `TopComb.ProjCollar.exists_gaugeCollar`: for a PL gauge `G` about `c` with compact polyhedral
  unit sphere `L`, a two-sided product collar (`RelRegNbhd.IsTwoSidedCollar`) of `L` on the shell
  `{(1+θ)⁻¹ ≤ G ≤ (1-θ)⁻¹}`, in which cones from `c` over subpolyhedra of `L` are products, with
  outer side `{g ≥ 0} = {G ≥ 1}` and top `{g = 1} = {G = (1-θ)⁻¹}`.

Audit: `Audit/ProjCollar.lean`.

`HW/SBContact.lean`, `HW/SBContactStar.lean` (single-ball proof of Step B:
Lemma 2, the collapsible contact set):

* `TopComb.HW.CollapsibleContactStmt`: a compact polyhedron `L₀ ⊆ face ρ` of dimension `≤ k - 1`
  lies in a collapsible compact polyhedron `A ⊆ face ρ` of dimension `≤ k`.
* `TopComb.HW.collapsibleContact : CollapsibleContactStmt`. `collapsibleContact_of_cases` treats
  `L₀ = ∅` (a point), `dim ρ ≤ k` (the face, `exists_collapses_face`) and `2k ≤ dim ρ` (a
  cone-injective cone from a generic apex in the open face); `exists_contact_of_lt` treats
  `k < dim ρ` with the star from a generic apex (`starCollapse`).

`PLTop/StarCollapse.lean` (namespace `TopComb`; neutral, for Lemma 2):

* `TopComb.starCollapse : StarCollapseStmt`: if `a` lies off the affine span of every simplex of a
  finite complex `T` in `ℝ^M`, then `{a} ∪ coneSet a |T|` collapses onto `a`; the cone need not be
  injective. Proof by direction simplices on the boundary of a cube about `a`, the farthest sheet
  over each (`exists_dominating`), and the cells `conv (a, lift δ)` removed in order of decreasing
  dimension (`StarCollapse.collapses_insert_coneSet_zero`).

Audit: `Audit/HWSB5.lean`.

`HW/SBBallPrelim.lean`, `HW/SBBallCone.lean`, `HW/SBBall.lean` (single-ball proof of Step B:
Lemma 3, one ball):

* `TopComb.HW.exists_oneBall`: in the situation `Prop7Sit` of one step, with `P = f(σ)`,
  `Q = f(τ)`, `R = f(σ ∩ τ)` and the protected set `X`, a collapsible compact polyhedron `A ⊆ R`
  and a PL `d`-ball `D` with `(P ∩ Q) \ R ⊆ int D`, `D ∩ R = A`, `D ∩ X ⊆ A`, `D ∩ P` and `D ∩ Q`
  proper balls in `D`, and `∂(D ∩ P) ∩ ∂(D ∩ Q) = A`. Lemma 1 (`SignedCutBallStmt`) and
  `TriangFullFamilyStmt` (full triangulations of a finite family of subpolyhedra)
  are hypotheses.
* The cones: `exists_sheetCone` (the cone in a sheet from a generic point of the open face,
  missing a set of small dimension off its base) and `exists_ambientCone` (from `traceGP`).
* The pieces: `exists_contact_image` (Lemma 2 carried to `R`), `properBall_section` (the section
  of a signed ball by a sheet, Lemma 1 in the sheet), `plBoundary_image_face`,
  `dimLE_inter_preimage`, `coneSet_diff_subset_openFace`, `isPLCone_coneSet`,
  `TopComb.IsPLCone.image`, `triangulates_subcomplexIn`, and the cube `closedBall 0 r` as a PL
  ball (`isPLBallE_closedBall_of_pos`, `plBoundary_closedBall_of_pos`).

Audit: `Audit/HWSB7.lean`.

`HW/SBMoveBall.lean` (single-ball proof of Step B:
Lemma 4 for the balls of Lemma 3):

* `TopComb.HW.exists_ballFill : FillEmbStmt → …`: Lemma 4 in ball-pair form. For proper ball
  pairs `(D, D_P)`, `(D, D_Q)` in the range of Lemma 4 whose boundary spheres meet in a
  collapsible set `A`, a proper PL embedding of `D_P` in `D`, the identity on `∂D_P`, meets `D_Q`
  exactly in `A` (Lemma 4 in the cube model through the cube chart of `(D, D_Q)`);
* `TopComb.HW.triangFullFamilyStmt`: the hypothesis `TriangFullFamilyStmt` of `exists_oneBall`,
  from `TopComb.triangFullFamily`;
* tools: `exists_cubeChart` (a PL ball as the image of `[-1,1]^p`), `plBoundary_inter_eq`.

`HW/SBMove.lean` (the move):

* `TopComb.HW.ballMoveStmt_of : FillEmbStmt → BallMoveStmt`: for the ball pairs of
  `exists_ballFill`, an injective PL map `H` of `ℝ^d`, the identity off `D \ ∂D`, mapping `D`
  into `D`, with `H(D_P) ∩ D_Q = A` (relative unknotting rel the whole boundary,
  `exists_cubeMove`, in the cube chart of `D`);
* `TopComb.HW.isPiecewiseAffineOn_of_eq_id`: a map piecewise affine on `Y ∩ D` and the identity
  at the points of `Y` outside `int D` is piecewise affine on the compact polyhedron `Y`.

`HW/SBStep.lean` (the induction step):

* `TopComb.HW.prop7_core : BallMoveStmt → Prop7Sit n d K S σ τ rank f → …`: the first bad pair
  `(σ, τ)` is cleaned by `starMove K σ H f` (`H ∘ f` on the faces containing `σ`, `f` elsewhere,
  with `H` the move of the ball of `exists_oneBall`), keeping Weber's invariant, the injectivity
  on `|L|` and the earlier clean pairs.

`HW/SBMain.lean` (the assembly), with the two statements
`SignedPullbackStmt` and `SimplicialTriStmt`, as the only hypotheses:

* `TopComb.HW.weberProp7Stmt_of_pullback`: `WeberProp7Stmt n d` for `3 ≤ n`, `3n + 3 ≤ 2d`
  (`Prop7Sit.weberProp7Stmt_of` with `prop7_core` and the perturbation `exists_genPos_clean`);
* `TopComb.HW.fktStmt_of_pullback`: Step B, `FKTStmt n d`, in the same range
  (`fktStmt_of_prop7`, from `exists_plEmb_of_prop7`);
* `TopComb.HW.weberStmt_of_pullback`: `WeberStmt` (`weber_of` with `nondegAEStmt_of_le`).

`HW/SBFinal.lean`: the two statements are proved (`TopComb.signedPullback`,
`TopComb.simplicialTri`, `Unknot/SignedCutPullback.lean`), so the theorems hold outright:

* `TopComb.HW.weberProp7Stmt`: `WeberProp7Stmt n d` for `3 ≤ n`, `3n + 3 ≤ 2d`;
* `TopComb.HW.fktStmt`: Step B, `FKTStmt n d`, in the same range;
* `TopComb.HW.weberStmt`: the PL Haefliger–Weber theorem, `WeberStmt`.

Audit: `Audit/HWSB9.lean`.

## Vendored code

`Vendor/PaperLib/` holds 199 modules copied unmodified from
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) under the Apache
License 2.0 (`Vendor/PaperLib/LICENSE`; provenance in `Vendor/PaperLib/NOTICE`): the simplicial Dold
theorem, indexed-join connectivity, Bárány's colorful Carathéodory theorem, Kozlov's theorem on
shellable complexes and the connectivity of sphere bouquets (commit `e40841e3`), and Brouwer degree,
sphere degree and the Hopf classification theorem (commit `b2c4f738`), and collapses through derived
subdivisions, `AlgebraicTopology/SimplicialComplex/SubdivisionCollapse.lean` (commit `367d5ee4`),
and the Hurwitz–Radon sum-of-squares formula and the hairy ball theorem
(`LinearAlgebra/QuadraticForm/HurwitzRadon.lean`, `AlgebraicTopology/Sphere/RadonHurwitz.lean`,
`AlgebraicTopology/Sphere/HairyBall.lean`, commit `7308d778`, for `papers/2109.05985`), and
metric correspondences and the Kalton–Ostrovskii formulas
(`Topology/MetricSpace/Correspondence.lean`, commit `7308d778`, for `papers/2301.00246`), and the
face theory of polytopes: Minkowski–Weyl,
faces, minimal faces, affine dimension and the partition of a polytope into the relative
interiors of its faces (`Analysis/PolyhedralBanach/{Polytope,FacePoly}.lean` and
`Geometry/Convex/{Zonotope,RegularPolytope,Polar,SupportFunction}.lean`, commit `7308d778`),
and Quillen's monotone homotopy lemma for order complexes
(`AlgebraicTopology/SimplicialComplex/OrderComplexHomotopy.lean`, commit `7308d778`, for the fiber
lemma of `TopComb/Nerve/`),
and Schrijver's theorem with the octahedral Tucker lemma it uses
(`Combinatorics/SimpleGraph/Schrijver/{Defs,Chromatic}.lean` and their closure, commit
`7308d778`),
and pseudomanifolds, the door-counting parity form of Sperner's lemma and the Freudenthal–Kuhn
triangulation (`AlgebraicTopology/SimplicialComplex/{Pseudomanifold,Sperner}.lean`,
`KuhnTriangulation/{Grid,Pseudomanifold,Boundary}.lean`,
`SimplexTriangulation/{Basic,General}.lean`, commit `7308d778`, for `TopComb/FairDivision/`),
and ambient Čech and Vietoris–Rips complexes, the Adams–Bush–Frick interleavings, contiguity in
singular homology and the natural homological nerve theorem for good open covers
(`AlgebraicTopology/SimplicialComplex/{MetricComplex,NerveTheorem}.lean`, commit `7308d778`, for
`papers/2309.16648`),
and combinatorial edge paths, the edge-path group and its isomorphism with the fundamental group
of the realization (`AlgebraicTopology/SimplicialComplex/EdgePathGroup/{Basic,Realization}.lean`),
and design matrices and the linear Sylvester–Gallai rank bound of Dvir, Saraf and Wigderson
(`Combinatorics/Configuration/{DesignMatrixRank,SylvesterGallai,SylvesterGallaiRank}.lean`), both
at commit `7308d778`, for `papers/2109.11952`,
and combinatorial spheres and balls: the shelling of the boundary of a polytope (Bruggesser–Mani)
and its face order complex, stellar equivalence with biased derived subdivisions, links of
combinatorial spheres, Newman's theorem on the complement of a ball in a sphere, and cones and
joins of spheres and balls
(`AlgebraicTopology/SimplicialComplex/{CombinatorialSphere,ShellableSphere,BiasedDerived}.lean`,
`{PolytopeBarycentric,PolytopeFaceGeometry}.lean`,
`FewVertexSphere/{NewmanBall,StellarGluing,ManifoldSimplex,StellarComm,SphereComplement}.lean` and
their closure, commit `7308d778`, for `TopComb/Polytope/BoundarySphere.lean` and
`TopComb/Combinatorics/Pseudomanifold/Subdivision.lean`),
and random graphs with independent edges and their concentration, multiplicative Chernoff bounds
and the Füredi–Komlós/Talagrand operator-norm bound
(`Probability/Combinatorics/BinomialRandomGraph/{Inhomogeneous,InhomogeneousConcentration,
Connectivity}.lean`,
`Probability/Concentration/{MultiplicativeChernoff,InhomogeneousSpectral}.lean`,
`Combinatorics/SimpleGraph/LabeledConnected.lean` and their closure, commit `7308d778`, for
`TopComb/Probability/RandomGraph/` and `papers/2210.11316`),
and Hatcher's homotopy colimit of a cover and his homotopy nerve theorem
(`AlgebraicTopology/SimplicialComplex/{NerveHomotopyColimit,HomotopyNerve}.lean` and their
closure, commit `7308d778`, for `TopComb/Nerve/` and `papers/2309.16648`),
and the Jordan curve theorem for O-arcs in the plane and the sphere
(`Combinatorics/GraphMinor/RobertsonSeymour/Surface/{Defs,TopologyStatements,PlaneLog,
PlaneSeparation,JordanPlane,Jordan}.lean` and their closure, commit `7308d778`, for
`papers/2004.01049` and `TopComb/Planar/SimplePolygon.lean`),
and hypergraph matchings, fractional matchings with their linear-programming duality, and Füredi's
fractional Ryser bound for partite hypergraphs
(`Combinatorics/Hypergraph/{Defs,Component,BergePath,Metric,Transversal,PartiteMatching,
FractionalMatching,FractionalRyser}.lean`, `Optimization/IntegerProgramming/{Basic,Farkas}.lean`,
commit `7308d778`, for `papers/1710.07722`),
and Borsuk's odd-degree theorem for the Brouwer degree (`Analysis/BrouwerDegree/Borsuk.lean`,
commit `7308d778`, for `TopComb/Index/BorsukDegree.lean`),
and compact Lie groups: faithful orthogonal representations and Chevalley's theorem that a closed
subgroup of `O(N)` is the exact stabilizer of a vector in a polynomial representation
(`Geometry/RealAlgebraic/CompactLieModel.lean` and its closure, commit `7308d778`, for Sections 0.5
and II.5 of Bredon's book in `books/compact-transformation-groups`),
and covering dimension with the dimension of products with an interval
(`Topology/Dimension/{CoveringDimension,LocalDimension}.lean` and their closure, commit
`7308d778`, for Section II.9 of Bredon's book), and the Nöbeling–Pontryagin embedding theorem
(`Topology/Dimension/{GeneralPosition,MetricCompactification,NobelingPontryagin}.lean`, commit
`7308d778`, for Section II.10 of Bredon's book), and the Koszul–Palais slice
theorem for smooth actions of compact Lie groups on Riemannian manifolds
(`Geometry/Manifold/CompactLieSlice/{Basic,OrthogonalSlice,SliceTheorem}.lean`, commit
`7308d778`), which no library module uses yet: only `Audit/CompactLieVendor.lean` imports it.
They form the Lean library `PaperLib` of this package, with the upstream options.

The module `Optimization/IntegerProgramming/Farkas.lean` imports Farkas' lemma from
[cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier), which in turn
imports `Cslib.Init` from [leanprover/cslib](https://github.com/leanprover/cslib). Their import
closures (three and four small modules, both Apache License 2.0, at the revisions pinned by
`google-deepmind/formal-papers`) are copied unmodified to `Vendor/CslibFrontier/` and
`Vendor/Cslib/`, with provenance in the `NOTICE` and `LICENSE` files there; they form the Lean
libraries `CslibFrontier` and `Cslib` of this package.

`Vendor/TopCombDG/FinitePL.lean` contains the finite polyhedral geometry needed
for affine-involution triangulations, extracted from
[qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry) at revision
`260d78bde1734eea2c25ed8b015c254d680f481f` (v1.0.0, Apache License 2.0). Its module root and
namespace prefix are renamed from `DifferentialGeometry` to `TopCombDG`, and its import list is
reduced. The arrangement and equivariance arguments in
`PLMfd/EquivariantTriangulation.lean` have the same source. The
[`LICENSE`](Vendor/TopCombDG/LICENSE),
[`NOTICE`](Vendor/TopCombDG/NOTICE) and
[`PROVENANCE.json`](Vendor/TopCombDG/PROVENANCE.json) record the upstream attribution,
source ranges and SHA-256 digests. The extracted code forms the Lean library
`TopCombDG` of this package.

Everything else here is released under the Apache License 2.0 ([`LICENSE`](LICENSE)).

## Conventions

* Namespace `TopComb`. Declarations that extend another namespace keep it (for example
  `TauCeti.IsPiecewiseAffineOn.min`).
* No `sorry` and no `axiom` declarations. Literature results enter as `Prop`-valued definitions
  named `…Statement` (older ones `…Input`, `SurgeryCone`, `WhitneyCone`, …), used as explicit
  hypotheses and never as axioms. Each of them is proved in the library (for example `MWPosInput` by `mwPosInput`, and
  `BMZStatement r d` for prime `r` by `exists_colored_tverberg_partition`).
* Lean's module system: every file starts with `module`, imports with `public import`, and
  declarations are in an `@[expose] public section`. Options: `autoImplicit = false`,
  `warningAsError = true` (`lakefile.toml`).
* A library module never imports a paper package.
* No package module and no audit file imports the root module `TopComb`; import the specific
  modules you use. The root exists only to build the whole library (`lake build TopComb`):
  importing all of it, with Mathlib and TauCeti, exceeds the memory-map limit of a default Linux
  system (`vm.max_map_count` 65530) when the importing file is not a `module`.
* Doc comments cite where a result was first needed: "[paper, …]" is arXiv:2612.02152, and
  "Blueprint §…" is `papers/2612.02152/docs/blueprint.md`.

### Legacy names

Some names follow the numbering of arXiv:2612.02152:

* `corollary_5_2` (`PL/Moves.lean`): from an equivariant coboundary to a map without `r`-fold
  coincidences, given `FingerMove`;
* `lemma_9_6_cyclic` (`Prime/Ozaydin.lean`): Dold's theorem for `ℤ/p`;
* the module names `PLGen/C4.lean`, `PLGen/C4Aux.lean` and `PLGen/C5.lean`, after the labels C4′
  and C5 of the paper's PL inputs.

## Using the library from a paper package

A paper package lives in `papers/<arXiv id>/` and requires the library by path; all packages
share the package directory `.lake/packages` at the repository root:

```toml
name = "..."
packagesDir = "../../.lake/packages"

[[require]]
name = "topcomb"
path = "../../lib"
```

Start its `lake-manifest.json` from the one of `papers/2612.02152` (a path entry for `topcomb`
and the inherited, pinned Mathlib and TauCeti entries). Do not run `lake update`: it would move
the pins. In Lean, import the modules you use (`TopComb.PLTop.Codim`; not the root `TopComb`, see
"Conventions") and `open TopComb`.

## Adding to the library

* General results (no objects specific to one paper) go here, in the directory of their topic,
  in namespace `TopComb`; results that serve one paper stay in that paper's package.
* Add the module to `TopComb.lean`. Add a `#print axioms` guard for a main result to the file of
  its area in `Audit/` (or a new file there), importing the module that proves it.
* State a literature result that is not proved yet as a `Prop` (`…Statement`) and use it as a
  hypothesis.
* Run `scripts/verify.sh` before committing.

## Building and checking

```bash
../scripts/fetch-cache.sh   # prebuilt Mathlib and TauCeti oleans (once)
lake build                  # the library
scripts/verify.sh           # build, axiom audit, kernel replay of every module
```

Without the caches, Lake compiles the needed part of TauCeti (about 700 modules) from source,
which takes hours.

## The part from arXiv:2609.10402

These modules come from the formalization of arXiv:2609.10402 (Frick, Hosseini, Myzelev,
Narnapatti, Vasileuski, *A Topological Figiel–Lindenstrauss–Milman Theorem and its
Applications*, `papers/2609.10402`, namespace `TopologicalFLM`). That paper's numbered theorems
and corollaries, its vertex bounds, the FLM inequality and everything built on it stay in its
package, which requires this library. Doc comments cite the paper as "[2609.10402, Lemma 20]", and
each module's header names the files of that formalization it comes from.

The statements of this part were checked against the paper by AI agents, not line by line by a
human; each module's header names its source.

### Contents

Paths are relative to `TopComb/`.

* `Index/`: the Z/2-index. `Basic.lean` (`IndexLE τ d`, `index τ`), `Sphere.lean` (Borsuk–Ulam:
  `indexLE_antipode`, `sphere_obstruction`, `index_sphere`; `CoindexGE`, `CoindexGE.le_index`,
  `CoindexGE.exists_eq`, from `BorsukUlam.lean`; the radial projection `CubeBoundary.radial` from
  the cube boundary to the sphere), `Antipodal.lean` (`Examples.RP`, the antipodal double cover
  and the index bound through it, `Examples.sphere_via_quotient`; `Examples.Sphere` is in
  `BorsukUlam.lean`),
  `DoubleCover.lean` (`IsDoubleCover`; the index is at most the dimension of a CW model of the
  base, `IsDoubleCover.indexLE_of_cwModel`), `OrbitCover.lean` (orbit spaces of free involutions),
  `Connectivity.lean` (`ConnectedCover.ConnectedBelow`, `ConnectedCover.coindex`; Borsuk–Ulam
  for `d`-connected spaces with an involution, `ConnectedCover.exists_eq_of_connectedBelow`,
  from §4 of arXiv:2210.11316), `Signed.lean`
  (signed labels), `FlagComplex.lean` (flag complexes of graphs with a free involution,
  `FlagComplex.Data`, `FlagComplex.complex`), `BoxComplex.lean` (box complexes of graphs:
  `χ(G) ≥ ind + 1 ≥ coind + 1 ≥ ω(G)`, `BoxComplex.coloring_index`, `BoxComplex.clique_coindex`),
  `BoxCone.lean` (the cone `coneGraph G`; `B₀(CG)` is a suspension of `B₀(G)`,
  `BoxComplex.coindexGE_cone`; the neighbourhood complex `N(G)` and Lovász's bound
  `χ(G) ≥ conn N(G) + 3`, through `B₀(G)`, are in `Nerve/NeighborhoodComplex.lean`, under
  "Gluing, stable equivalences and nerve complexes of circular arcs"),
  `CircularColoring.lean` (circular colorings and the circular
  chromatic number of arXiv:2106.14677, §5), `BoxComplexRadon.lean` (a topological Radon theorem
  for box complexes, `BoxComplex.exists_complete_convexHull_meet`, from arXiv:2509.07247, whose
  Lemma 2.4 and Corollary 4.6(ii) apply it),
  `SimonyiTardos.lean` (`χ_c(G) ≥ 2k` from an odd map `S^{2k−1} → B₀(G)`,
  `le_circularChromaticNumber_of_coindexGE`).
* `Rips/`: Vietoris–Rips complexes of spheres. `Basic.lean` (`Rips.Model`, `Rips.vr`),
  `Angular.lean`, the Adams–Bush–Frick bounds `Rips.packing_coindex` (`Coindex.lean`) and
  `Rips.index_le_covering` (`CoverIndex.lean`), and evenly spaced samples of the circle
  (`CircleSample.lean`: `Rips.circlePoint`, `Rips.circlePoint_surjective`, `Rips.circleSample`,
  `Rips.vr_circleSample_eq_map`). `CircleIndex.lean`: `Rips.indexLE_vr_circle`, an odd map
  `VR(S¹; r) → S^{2l+1}` for `r < 2π(l+1)/(2l+3)` (through Lemma 2.1 of arXiv:2106.14677).
  `SphereConn.lean`: `Rips.isConnBelow_vr_sphere`, the connectivity lower bound of Theorem 1.1 of
  arXiv:2407.15818 (Adams–Bush–Virk) for the closed complex `VR(Sⁿ; π - δ)`, through Meshulam's
  theorem and `isConnBelow_of_isCompact_subset` (`Connectivity/CompactSubsets.lean`:
  connectivity from compact subsets); `Rips.exists_pos_not_cover`, no `m` closed balls of a
  small enough radius cover `Sⁿ` (for their Corollary 1.3).
  `Hausmann.lean`: **Hausmann's theorem** (J.-C. Hausmann, *On the Vietoris–Rips complexes and a
  cohomology theory for metric spaces*, Ann. of Math. Stud. 138 (1995), (2.3), for crushings to a
  point; used in Lemma 5.1 of arXiv:1602.04131): the Vietoris–Rips complex of a pseudometric
  space with a crushing `Rips.IsCrushing H o` is contractible at every positive scale
  (`Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing`). `IsCrushing` runs from the
  constant map at `o` (time `0`) to the identity, as in arXiv:1602.04131; Hausmann's crushings run
  the other way and also fix `o`, which `IsCrushing` does not require. The proof: a finite time
  partition on finitely many vertices gives contiguous vertex maps, and
  `contractibleSpace_of_isCompact_subset_nullhomotopic` (`Connectivity/CompactSubsets.lean`, a
  nonempty space of CW type in which every compact subset lies in a subset with null-homotopic
  inclusion is contractible, by Whitehead's theorem) finishes it; every weak realization has CW
  type (`cwType_realization`) and is contractible when its finite vertex restrictions are
  null-homotopic in it (`contractibleSpace_realization_of_nullhomotopic`). `Audit/Hausmann.lean`
  checks these results.
  `Critical/`: the critical scale `Rips.cnk n k` (Definition 1.1 of arXiv:2301.00246, the
  infimum of the scales with an odd map `S^k → VR(S^n; r)`), the modulus of discontinuity
  `Rips.modDisc`, and the circle and regular simplex values `Rips.cnk_circle` (Theorem 5.1),
  `Rips.cnk_simplex` (Theorem 5.2), with Theorems 1.3 and 7.9 and Remark 5.6 of arXiv:2301.00246;
  moved from `papers/2301.00246`, which restates them. The separation step of Theorem 5.1 is
  `Circle.circle_clique_separation` (`Circle/Separation.lean`); `CircleSignedSupport.lean`,
  `CircleTransitions.lean`, `CircleCutProduct.lean` and `Rips.circle_clique_separation` keep its
  former names as deprecated aliases.
* `CW/Cells.lean` (cells, vertices, facets of a CW complex), `CW/Hemispheres.lean` (the
  hemisphere CW structure on `Sⁿ`), `Simplicial/Stars.lean` (open vertex stars).
* `CW/ConeCell.lean`, `CW/ConeComplex.lean`: regular CW complexes from cones. The closure of
  `c ∩ {ν = 1}`, for a nonempty relatively open polyhedral cone `c ∌ 0` and a radial `ν`
  (continuous, positively homogeneous, positive off `0`), is a closed ball with interior
  `c ∩ {ν = 1}`, by an explicit chart on the cube (`ConeCell.Chart`, `ConeCell.exists_chart`);
  a finite partition of `E` into such cones, with `{0}` a member and closures unions of members
  (`ConeComplex.IsConePartition`), gives a finite regular `CWComplex` on `{ν = 1}`
  (`ConeComplex.cw`, `isEmbedding_characteristic`, `openCells_eq`). The model of Proposition 3.7
  and Theorem 3.11 of arXiv:1509.02959. `Audit/ConeComplex.lean` checks these results.
* `CW/ConeChains.lean`, `CW/ConeObstruction.lean`: oriented cellular chains of such a complex,
  relative to a set `A` of members (`ConeChains.Chains`, a free `ℤ`-module on the cells not in
  `A`; an orientation of a cell is an orientation of the span of its cone). The boundary sends a
  cell to its facets with the induced orientations `o = p ∧ o'` (`bdry_cellChain`); a group acting
  linearly and permuting the members acts on chains (`chainAct_cellChain`, with the sign of the
  determinant on a preserved span, `chainAct_cellChain_of_det`); cochains with twisted
  coefficients (`IsTwisted`) and their coboundaries (`cobdry`); generic points of a cell
  (`exists_mem_forall_notMem`) and determinants on hyperplanes (`det_restrict_eq_mul`). The
  obstruction cochain of a map `f : E → V` (`obsCochain`): on an oriented cell, the Brouwer degree
  of `x ↦ (ν x − 1, f (x / ν x))` on the cone (`obsVal`), the sum of the local indices at the zeros
  (`obsValF_eq_sum_localIndex`), with twisted coefficients for equivariant maps
  (`isTwisted_obsCochain`). Example 3.12 and Section 2.6 of arXiv:1509.02959.
  `Audit/ConeChains.lean` checks these results.
* `Cohomology/`: singular cohomology. `Singular.lean` (`Postnikov.H`, `Postnikov.pull`),
  `Generated.lean` (cup products, classes generated in low degrees), `Powers.lean` (powers of
  classes; `SO n`, `Unitary n`, `SU n`); `ModTwo/` (mod-2 classes `Height.H`, cup powers
  `Height.power` and their vanishing on covers, binomial cup powers); `DoubleCover/` (the
  characteristic class `Height.DoubleCover.w₁` of a principal double cover, its naturality, products
  and powers, and the bound of cup-heights by the index); `Projective/` (the mod-2 cohomology of
  `ℝPᵈ` and detection of `w₁`); `Steenrod/` (Steenrod's higher diagonals, cup-`i` products,
  Steenrod squares `Geometry.CupOne.sq` with `sq_natural`, `sq_self`, `sq_eq_zero_of_lt`,
  `sq_eq_cupIWith`; cup-1 squares and transgression); `DeRham/` (de Rham's theorem for smooth
  singular cochains, `Geometry.DeRham.quasiIso_deRhamIntegration`, and
  `Geometry.deRhamToSingular_wedge`: integration takes wedge products to cup products).
* `Homotopy/`: `Truncated.lean` (`Truncated.IsType`; [2609.10402, Lemma 20]
  `Truncated.precomposition`), `TruncatedAux.lean`, `PostnikovSection.lean` (Postnikov sections
  for all basepoints, `Postnikov.sectionCW`).

`Audit/Index.lean` and `Audit/Cohomology.lean` have a guard for each of these main results.

### Vendored code from 2609.10402

`Vendor/PaperLib/Combinatorics/Configuration/BorsukUlam.lean` (Borsuk–Ulam via Ky Fan's and
Tucker's lemmas, used by `Index/Sphere.lean`) and
`Vendor/PaperLib/Geometry/Manifold/Transversality/MorseGenericity.lean` (generic Morse functions,
used by the paper's Morse step) are unmodified copies from google-deepmind/formal-papers at
`e40841e3` (see `Vendor/PaperLib/NOTICE`). Eight modules adapt TauCeti proofs
(`Homotopy/TruncatedAux.lean`, `Homotopy/PostnikovSection.lean`, `CW/Hemispheres.lean`,
`Index/Connectivity.lean`, `Homotopy/ComplexStiefel.lean`, `Homotopy/UnitaryStability.lean`,
`Homotopy/GrassmannHomotopy.lean`, `Cohomology/Integral/Polarization.lean`); their headers say
which, with TauCeti's attribution.

### Conventions of this part

* Exceptions to the module-system conventions above: some modules
  use `public section` without `@[expose]` (definition bodies are not exported), some imports are
  private (`import` without `public`), and some modules `import all` another library module (for
  example `Cohomology/Steenrod/Squares.lean` imports all of `Cohomology/Steenrod/CupOne.lean`).
  The package of 2609.10402 also `import all`s a few library modules.
* Declarations use the sub-namespaces of the 2609.10402 formalization, except the box and flag
  complexes (see below).

### Namespaces from 2609.10402

The sub-namespaces follow the 2609.10402 formalization: `Height` (mod-2 cohomology, `Height.H`,
`Height.power`, `Height.DoubleCover`), `Geometry` (including `Geometry.CupOne` for cup-`i`
products and Steenrod squares and `Geometry.DeRham`),
`Postnikov` for plain singular cohomology (`Postnikov.H`, `Postnikov.pull`, `Postnikov.cup`),
`Examples` (`Sⁿ`, `ℝPⁿ`), `ConnectedCover`, `Hemispheres`, `Signed`, `Stars`, `OrbitCover`,
`Steenrod`, `Truncated`, `Rips`. The box and flag complexes are in `BoxComplex` and
`FlagComplex` (`TopComb.Box` is unrelated, and Mathlib's `Flag` and `Flag.map` would be ambiguous
under `open TopComb`); the paper's own declarations are under `TopologicalFLM.Box` and
`TopologicalFLM.Flag`.

### Known duplicates

Some notions have more than one definition, and a few lemmas have more than one proof. Each entry
says why both stay (the others have been merged):

* `CircleThickening.radialProj` (`MetricThickening/Circle/Inclusion.lean`, the projection
  `x ↦ x / g(x)` to the boundary of the orbitope `B_{2k}` for its gauge `g`, a function on all of
  `ℝ^{2k}`) and `Polytope.radialFrontier` (`Polytope/BoundaryPoly.lean`, the same projection for
  any bounded convex neighbourhood of `0`, as a continuous map on `E ∖ {0}`): the first came with
  the proofs of arXiv:1907.06276; not yet merged.
* `Configuration.Conf n d` (`Connectivity/Configuration.lean`) is `Geometry.Conf d n`
  (`Cohomology/Configurations.lean`) with the arguments in the opposite order: the connectivity
  results of the catalogue (`Conf_n(ℝ^d)`) are stated for the first, which does not need the
  cohomology imports of the second; not yet merged.
* `simplex K` (`Index/FlagComplex.lean`, the probability simplex in `K → ℝ`) and `Simplex N`
  (`Basic/Defs.lean`) are two definitions of the same simplex; `Simplex N`
  is the `Δ_N` of the deleted products, used by most of the library. Mathlib's `stdSimplex ℝ K`
  has the same definition but is deprecated in favour of the type `StdSimplex`, a different model.
* `ConnectedCover.ConnectedBelow` (`Index/Connectivity.lean`: maps from spheres are
  nullhomotopic), Mathlib's `IsNConnected` and PaperLib's `IsConnBelow` (homotopy groups): the
  last two are bridged by `isConnBelow_succ_iff_isNConnected`; the first is a different
  definition, with no bridge.
* `Examples.Sphere n` (`BorsukUlam.lean`, the unit sphere of `ℝ^{n+1}`) and `SW r d`
  (`Basic/Defs.lean`, the unit sphere of the sum-zero subspace `W_r^{⊕d}` of `(ℝ^d)^r`, in the
  paper's coordinates): different models.
* `rootsBelow`, `rootsBelow_mono`, `rootsBelow_le` and `rootsBelow_lt`
  (`MassPartition/MomentCurve/AvisRamos.lean`) have copies with the same names in
  `TransversalEquipartitions/AvisRamos.lean` of `papers/2210.15423`, for hyperplanes given as
  pairs `(u, a)` there and as points of `ℝ^{d+1}` here: different encodings.
* `MassPartition/HalfSpace.lean` writes an oriented hyperplane as a point `u` of
  `Examples.Sphere d` with normal `sphereNormal u` and offset `sphereOffset u`, and a measure
  vanishing on affine hyperplanes as `NullHyperplanes`; `MassPartition/TestMap.lean` and
  `MassPartition/Masses.lean` use `hypNormal`, `hypValue` on points of `ℝ^{d+1}` and `IsMass`.
  Bridged by `sphereNormal_eq_hypNormal`, `upperHalf_sphere_eq` and `isMass_iff_nullHyperplanes`
  (`MassPartition/Masses.lean`).
* `TopComb.Pseudomanifold.IsConnectedComplex` (`Combinatorics/Pseudomanifold/Basic.lean`, with
  singletons and edges) and PaperLib's `PreAbstractSimplicialComplex.IsConnected`
  (`Contiguity.lean`, with `vertices` and `Adj`) are two definitions of
  connectedness; the first
  keeps the pseudomanifold modules free of the contiguity module.
* `TopComb.Pseudomanifold.chainSubdivision` (`Combinatorics/Pseudomanifold/Barycentric.lean`,
  vertices the faces as `Finset`s) and TauCeti's `barycentricSubdivision` (vertices of type
  `SetLike.Face K`, used in `Polytope/BoundarySphere.lean`): the barycentric subdivision. The
  first is a complex on `Finset ι`, as the carried subdivisions of arXiv:1701.04955 need, the
  second is the one with TauCeti's stellar equivalence.
* `Polytope/Triangulation.lean` (`Triangulation.eq_of_same_side`,
  `Triangulation.encard_incidentFacets_le_two`, `Triangulation.isWeakPseudomanifold`, for any
  convex space) generalizes the lemmas of `FairDivision/Pseudomanifold.lean` (`eq_of_same_side`,
  `encard_incidentFacets_le_two`, for triangulations of the standard simplex) and Bapat's
  `eq_of_three_apexes` (`FairDivision/Bapat.lean`); not yet merged (the `FairDivision` files were
  being renamed at the same time).
* `TopComb.Pseudomanifold.IsKKMCover` (`Combinatorics/Pseudomanifold/KKM.lean`, covers of a
  realization of a pseudomanifold) and `TopComb.FairDivision.IsKKMCover` (`FairDivision/KKM.lean`,
  covers of the standard simplex) share a short name for different notions; their mesh bounds for
  iterated subdivisions, `TopComb.Pseudomanifold.exists_isFineSubdivision` (barycentric) and
  `TopComb.FairDivision.exists_fine_triangulation` (from the centroids), are separate proofs.
* `boundaryCx p` (`Polytope/BoundaryCx.lean`, faces are sets of indices of the points `p`) and
  `boundaryComplex P` (`Polytope/BoundaryComplex.lean`, faces are sets of vertices of `P`): the
  boundary complex of a polytope.
* `NerveConn.mem_biSup_finset` and `NerveConn.mem_biInf_finset` (`Connectivity/NerveConn.lean`,
  index types in any universe) and `mem_biSup_iff` and `mem_biInf_iff`
  (`Connectivity/GlueCover.lean`, index types in `Type`; `mem_biInf_iff` assumes a nonempty index
  set): faces of finite unions and intersections of precomplexes; the modules do not import each
  other. `isConnBelow_poly_biSup` (`GlueCover.lean`, a cover whose nerve is a full simplex, in
  any `|K|`) and `isConnBelow_poly_biSup_of_antiRel` (`NerveConn.lean`, a nerve containing every
  admissible set of size `≤ c + 1` for an antipodal pairing, `K = ⊤`) generalize in different
  directions.
* `Rips.circleSymMoment` (`Rips/CircleIndex.lean`, `SM_{2l+2}` on `S 1` with values in
  `ℝ^{(2l+1)+1}`) and `MetricThickening.smOnGeoCircle` (`MetricThickening/SphereCircle.lean`,
  `SM_{2k}` on the geodesic circle) both wrap `Circle.smOnCircle` (`Circle/TrigMoment.lean`), for
  the Vietoris–Rips complex and the metric thickening; moving the first into `TrigMoment.lean`
  and proving its convex-hull lemma through the preimage set, as `oddSphereMap_circle` does, is
  planned with the next cleanup of the widely imported modules.
* `SetChain` (`Simplicial/Homology/SetChains.lean`, chains on finite sets of a linearly ordered
  vertex type, with the empty face in degree `0`) and TauCeti's ordered chains
  (`orderedSimplicialChainComplex`): simplicial chains, bridged by
  `SetChain.isZero_homology_iff_hZero` (`Simplicial/Homology/Bridge.lean`).
* `TopComb.Rips.exists_finset_diam_le_of_cnk_le` (`Rips/ConvexZero.lean`, odd maps on
  `GeoSphere d` to a Euclidean space) is in substance `TopComb.OddMaps.caraNum_le_cnk`
  (`OddMaps/CaratheodoryRips.lean`) with `TopComb.OddMaps.exists_at_caraNum`
  (`OddMaps/Caratheodory.lean`, odd maps on `S d` to `Fin n → ℝ`): different models of the sphere.
* `TopComb.Rips.cnk_sphere_odd_le' k 0` (`Rips/OrthogonalCircles.lean`, from orthogonal circle
  samples), `TopComb.Rips.cnk_circle_odd_le k` (`Rips/Critical/CircleUpper.lean`, a direct proof)
  and `TopComb.Rips.cnk_circle_odd_le_circleSample` (`Rips/Critical/CirclePacking.lean`, from
  finite samples): the same bound, three deliberate proofs.
* The lemmas on closed faces and spaces of complexes `Cx N` (`isClosed_face`, `isCompact_face`,
  `Cx.face_subset_space`, `Cx.space_eq_biUnion`, `Cx.isCompact_space`) are proved separately in
  `Prescribable/Complex.lean`, `PLTop/Margin.lean`, `PLTop/Star.lean`, `PLApprox/Map.lean`,
  `DiffCochain/Margin.lean`, `Obstruction/Homotopy.lean` and `Polytope/BoundaryCx.lean`; their
  common home `Prescribable/Defs.lean` is imported by most of the library, so the merge waits for
  the import cleanup (K3).
* `Spaces/Constraint.lean` (`Constraint.psi`, thresholds `κ + 1`, `κ + 2`, zero set given by
  `Fits`) and `Spaces/ConstraintGeneral.lean` (`ConstraintGeneral.psi`, thresholds `a`, `a + 1`
  with `a ≥ 0`, zero set given by `ConstraintGeneral.SupportBounds`): the same superlevel
  construction; two passages of 12 and 15 lines repeat. `Constraint.psi` at `κ` is the general
  map at `a = κ + 1` once `Fits` is generalized; not yet merged.
* Kneser's conjecture: `SimpleGraph.chromaticNumber_kneserGraph_fin` (vendored PaperLib,
  `Combinatorics/SimpleGraph/Schrijver/Chromatic.lean`, the exact value through Schrijver's
  theorem) and `NeighborhoodComplex.chromaticNumber_kneser_ge` (`Nerve/NeighborhoodComplex.lean`,
  the lower bound by Lovász's route through the neighbourhood complex): a second proof, kept
  because it is Lovász's original argument and a six-line corollary of the two main results.
  `Lovasz.le_chromaticNumber_kneserGraph` (`Index/SchrijverBoxComplex.lean`) is a third proof,
  through `χ(G) ≥ coind B(G) + 2` and Bárány's map to `B(KG(n, k))`; kept, since it is short and
  shows that route.
* Schrijver's theorem: `SimpleGraph.not_colorable_schrijverGraph` and
  `SimpleGraph.chromaticNumber_schrijverGraph` (vendored PaperLib, through the octahedral Tucker
  lemma) and `Lovasz.le_chromaticNumber_schrijverGraph` (`Index/SchrijverBoxComplex.lean`, the
  lower bound through `χ(G) ≥ coind B(G) + 2` and Gale's lemma): a second proof, kept for the same
  reason.
* Odd maps `Sᵉ → B₀(KG)`: `BoxComplex.coindexGE_kneserGraph_gale` (`Index/SchrijverBoxComplex.lean`,
  `KG(n, k)` through the Schrijver graph) agrees with Dol'nikov's `BoxComplex.coindexGE_kneserGraph`
  (`Index/KneserBoxComplex.lean`, for families, with `cd = n − 2k + 2`) and with the catalogue's
  `le_coind_kneser` (through the neighbourhood complex). The weight construction of
  `BoxComplex.coindexGE_of_weights` is the inline proof of `BoxComplex.coindexGE_kneserGraph`
  made general; not yet merged (routing Dol'nikov's map through it would change
  `Index/KneserBoxComplex.lean` and force a replay of its importers).
* The neighbourhood complex `N(G)`: `neighborhoodPre` (`Nerve/NeighborhoodComplex.lean`) is the
  library definition. `papers/1410.4336` defines `NerveArcs.neighborhoodPre`
  (`CircularGraph.lean`), the same precomplex with `G.Adj v u` in place of `G.Adj u v`, and
  `papers/2509.07247` defines `FanCovering.neighborhoodComplex G hG` (`LabelingComplex.lean`) for
  graphs without isolated vertices; both came with their papers, and new uses should take the
  library definition.
* Short lemmas proved twice in modules that do not import each other, kept: `join_inf`,
  `join_sup` (`Connectivity/JoinLow.lean`) and `Nerve.join_inf_right`, `Nerve.join_sup_right`
  (`Nerve/Stable.lean`); `exists_mulVec_bound` (`PLTop/Whitney/ProofAux.lean`,
  `PLTop/Surgery/GBase.lean`); `MassPartition.sign_inv'` and `Obstruction.sign_inv_eq`;
  `Polytope.convex_Simplex` and `Polytope.convex_simplex`; `minV_mem` (`PLTop/Finger.lean`,
  `Obstruction/ChartDeg.lean`, `PLApprox/GP.lean`); `StretchedTuples.sum_card_filter` and
  `sum_card_fiber`.
* `TopComb.vietorisRipsLtComplex X hr` (`MetricThickening/Complex.lean`, built on the
  `PreAbstractSimplicialComplex` `vietorisRipsLt X r`, which is defined for every real `r`) has the
  faces of the vendored `vietorisRipsComplex X r hr` (`Vendor/PaperLib/.../MetricComplex.lean`);
  not bridged, since `Complex.lean` does not import the vendored homology modules.
* Most of `Vendor/TopCombDG/FinitePL.lean` (extracted from DifferentialGeometry) is a parallel
  theory to notions already here: `TopCombDG.Topology.PiecewiseLinear.IsPolyhedron` and
  `IsCompactPolyhedron` (bridged by `DGBridge.polyhedron_iff`); its `IsSubdivision` and TauCeti's
  (`DGBridge.subdivision_iff`); `restrict` and `subcomplexIn` (`DGBridge.restrict_eq`); its
  `derived` and `barycentricSubdivision` and `PLMfd/Derived.lean`, `RegNbhd/Derived.lean` and
  TauCeti's `exists_subdivision_centroid_mem`; its hyperplane cells and TauCeti's `Arrangement`
  with `exists_triangulation_cells` (`PLMfd/Polyhedron.lean`); `dist_centroid_le_of_mem` and
  `FairDivision.dist_centroid_le` (`FairDivision/FineTriangulation.lean`). Both copies stay: the
  equivariant cell-complex argument of `PLMfd/EquivariantTriangulation.lean` needs the vendored
  versions, which are kept as contiguous upstream ranges, and the bridges connect them.
* The deleted product of a simplex has four descriptions: `TopComb.X r N N` (`Basic/Defs.lean`),
  `DeletedProduct.DP V C` (`Connectivity/DeletedProduct.lean`),
  `HomComplex.homSet ⊤ (completeGraph V)` and `HomComplex.HomK m (completeGraph (Fin n))`
  (`Index/HomComplex.lean`) and, for `r = 2`, `Z2.DeletedProduct K` with `K` the full simplex
  (`Index/DeletedProductTest.lean`). The first three are bridged by `DeletedProduct.X_eq_DP` and
  `HomComplex.homSet_top_completeGraph`, `HomComplex.homeomorphDP`
  (`Index/HomComplexConn.lean`); the fourth has no bridge. The action of `𝔖_r` appears both as
  `tupAct` (`Basic/Defs.lean`, not an instance) and as the instance on `DP`
  (`DeletedProduct.permSMul`), with the same formula.
* `Volovikov.volovikovIndex_le_of_characters` (`Index/FadellHusseini/VolovikovIndex.lean`)
  repeats the body of `Volovikov.exists_common_zero` (`Volovikov/CharacterFamily.lean`: cover,
  classes, vanishing, nonvanishing; 23 lines), and
  `borelBaseProj_isNConnected_of_isConnBelow` and `injective_borelBaseProj_of_isConnBelow` of the
  same file generalize `Volovikov.borelBaseProj_isNConnected` and
  `Volovikov.injective_borelBaseProj_singularCohomologyMap` (`Volovikov/Borel.lean`) from degree
  `d + 1` to all degrees `≤ n`. `FadellHusseini.toUnits` (`Index/FadellHusseini/Spheres.lean`)
  is PaperLib's `zmod2MulEquivIntUnits` as a homomorphism. Not yet merged: the shared step would
  change `Volovikov/CharacterFamily.lean` and `Volovikov/Borel.lean`, which have many dependents.
* `StrongGeneralPosition d P` (`Convex/StrongGeneralPosition.lean`, Definition 10 of
  arXiv:2205.04776: finite sets, dimensions `max(−1, d − ∑ (d − dim aff P_i))`) and
  `StrongGenPos p` (`Prescribable/Inputs.lean`, Perles–Sigron: indexed families, codimensions
  `min(∑ codim, d + 1)`): strong general position, equivalent for injective `p` (with
  `acodim = d − affDim`); not bridged, since neither module imports the other. The lift
  `(x, 1) ∈ ℝ^{d+1}` is `homLift` (`Fin.snoc x 1`) in the first module; Pór's modules use `lift`
  and `liftV` with the `1` in front (`Por/Defs.lean`, `Por/DominantConverse.lean`), and
  `linearIndependent_homLift` is the `Fin.snoc` form of
  `Simplicial.affineIndependent_iff_linearIndependent_prod_one` (`Simplicial/Geometric.lean`);
  different modules, not yet merged.

### Further modules from arXiv:2609.10402

Further general modules from 2609.10402 (129 modules). Paths are relative to `TopComb/`.

* `Cohomology/Integral/`: integral cup products as operators, cup monomials, change of
  coefficients, polarization, the regular-fiber top-homology isomorphism;
  `Cohomology/EulerPeriodicity.lean` (Euler classes and periodicity).
* `Cohomology/Projective/`: the cohomology rings of `ℂPⁿ` and `ℍPⁿ` and their generators,
  tautological lines, hyperplane powers mod 2, products and Segre coordinates, projectivized
  linear maps.
* `Cohomology/Grassmann/`, `Cohomology/Flags/`, `Homotopy/{ComplexStiefel, GrassmannFrames,
  GrassmannHomotopy, GrassmannStability}.lean`: complex Stiefel manifolds, homotopy and
  cohomology of complex and real Grassmannians (presentations, Plücker powers, orientation
  covers), full flag manifolds (`Flags/FullFlags.lean`: a nonzero top product of degree-two
  classes).
  The height of the orientation class `w₁(γ_k)` of `Gr_k(ℝⁿ)` is computed for every
  `1 ≤ k ≤ n` in `Grassmann/Stong.lean` (`grassmann_orientation_ht_eq`,
  `grassmann_orientation_mono_ne_zero_iff`). It is zero in full rank and `n − 1`
  for lines and hyperplanes. Otherwise put `r = min(k, n − k)` and `2^s < n ≤ 2^(s+1)`.
  The height is `2^(s+1) − 2` when `r = 2` or when `r = 3` and `n = 2^s + 1`,
  and `2^(s+1) − 1` otherwise. The lower bound uses the mod-two Vandermonde
  on a product of projective spaces (`InteriorLower.lean`, `ModTwoHeight.lean`).
  The upper bounds use projective bundle injectivity and orthogonal flags
  (`BundleInjective.lean`, `InteriorUpper.lean`, `ThreeUpper.lean`).
  `WronskianBound.lean` also gives an odd map to the sphere of dimension `k(n − k)`.
  The explicit sphere maps in `OrientedPlucker.lean`, `TwoInFour.lean` and
  `TwoInEight.lean` remain available. See the catalogue entry `grassmannian.ht`
  and the audits `Audit/GrassmannHeight.lean` and `Audit/GrassmannInterior.lean`.
* `Cohomology/LieGroups/`, `Homotopy/UnitaryStability.lean`: cohomology of `U(n)`, `SU(n)`,
  `SO(n)` and `Spin(n)` (Bott classes, line rotations, cup-1 squares, the Spin class).
* `Cohomology/{Configurations, ConfigurationQuotients, SphereProducts}.lean`,
  `Cohomology/Dimension/` (cohomological dimension, aspherical spaces, local systems),
  `Cohomology/DeRham/Symplectic.lean`, `Cohomology/Steenrod/CupOneIterates.lean`.
* `Covering/`: pullbacks and classification of principal covers, free actions on spheres, Dold's
  theorem for finite groups (`Covering/FiniteDold.lean`; for free cellular actions in general,
  `CellAction.isEmpty_equivariantMap_of_cellular`), free G-CW models and cells;
  `CW/FiniteModel.lean` (finite CW models, `Sampling.FiniteModel`).
* `Morse/`: density and stability of Morse functions, superlevel sets and their CW structures,
  index bounds from Morse functions (`Morse/IndexOfSublevel.lean`, `Morse/InvariantIndex.lean`;
  the step of [2609.10402, Lemma 10]).
* `SphericalCodes/`: zonal harmonics, the Delsarte linear programming bound
  (`Zonal.sphere_lp`), the Kabatiansky–Levenshtein bound (`Rips.kabatiansky_levenshtein`,
  `Rips.eventually_card_le_of_code`), the Welch bound, caps and coverings of the sphere.
* `Simplicial/VertexComponents.lean`.

`Audit/SphericalCodes.lean` guards `Zonal.sphere_lp`, `Rips.kabatiansky_levenshtein` and
`Rips.eventually_card_le_of_code`. Notes:

* The module-system exceptions above apply here too; `Geometry.DegreeThreeOperation.Detected` is
  `@[expose]`, and a few lemmas are public because the paper package uses them
  (`Postnikov.gap_surj`, `Geometry.FlagCup.generated`, `Geometry.exists_su_three`,
  `ConnectedCover.classify_map`, `ConnectedCover.lift_factor`, `Geometry.configuration_cover`,
  `Geometry.area_le`).
* `Cohomology/EulerPeriodicity.lean` uses `ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap`
  instead of importing `TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence`, whose
  `ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularCohomologyMap` clashes with the vendored
  `PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead`.

## Finite weighted variance (arXiv:2512.14934)

`TopComb/Convex/WeightedVariance.lean` provides finite weighted inner-product
identities: expansion about a center, variance, the parallel-axis identity,
and the pairwise squared-distance identity. It also proves the diameter
bound with the diagonal correction `1 - ∑ wᵢ²` and the Cauchy–Schwarz bound
on squared weights. All declarations are in namespace `TopComb.Convex`.

The application to sharp convex-hull proximity and approximate fixed points
is in [`papers/2512.14934`](../papers/2512.14934/README.md).
`Audit/WeightedVariance.lean` guards the transitive axioms of these reusable
lemmas. The module depends only on Mathlib.

## Lifted motion planning (arXiv:1906.04417)

`TopComb/MotionPlanning/` proves the abstract lifted motion-planning theorem of
Frick–Superdock (Theorem 3.5) and its full-planner corollary (Corollary 3.6).
`LiftedSystem.exists_equivariant_sphere_map` constructs equivariant sphere maps,
including the order bounds on positive lifts. The unbundled
`exists_equivariant_sphere_map` has the paper's explicit hypotheses. The corollary
requires an initial point, excluding the empty-space case.

`Basic.lean` proves the shrinking-window continuity argument. `Geometry.lean`,
`GeometryExtra.lean`, and `Extension.lean` implement the sphere-to-ball extension;
`Theorem.lean` proves the induction. `Cap.lean` and `FirstCoordinate.lean` support
the quantitative refinement in Section 5. `BorsukUlam.lean` supplies Euclidean
sphere and finite-dimensional target forms of the Borsuk–Ulam theorem, as applications of the
library's single-sphere interface `TopComb/BorsukUlam.lean`.

The spheres are the library's `Examples.Sphere n` (`TopComb/BorsukUlam.lean`); otherwise these
modules depend only on Mathlib and the vendored PaperLib proof of Borsuk–Ulam, and they use no
literature inputs. `Audit/MotionPlanning.lean`
guards the transitive axioms of the public results. The application is
[`papers/1906.04417`](../papers/1906.04417/README.md).

## The Hobby–Rice theorem (from arXiv:1906.04417)

`TopComb/HobbyRice/` (namespace `TopComb`, technical helpers in `TopComb.HobbyRice`) proves the
Hobby–Rice theorem, cited as Theorem 1.1 in arXiv:1906.04417: for `n` real functions integrable
on `[0,1]` there is a `±1`-valued function with at most `n` sign changes that is orthogonal to
all of them. The proof is Pinkus's construction from Borsuk–Ulam
(`MotionPlanning.exists_zero_of_continuous_odd_sphere`).

* `Cuts.lean`: the signed-partition form `exists_signed_integral_partition`, `n + 1` signed
  intervals whose signed integrals sum to zero. A point of `Sⁿ` gives intervals of lengths
  `xᵢ²` with the signs of `xᵢ`; repeated cuts and `n = 0` are allowed.
* `SignChanges.lean`: `AtMostSignChanges h n`, at most `n` changes of value along every
  increasing finite sequence of points of `[0,1]`; a monotone counter bounded by `n` certifies
  it (`atMostSignChanges_of_counter`).
* `SignPrefix.lean`, `StepIntegral.lean`: signs recovered from the parity of preceding changes;
  integration against a step function on the open cells of a monotone partition.
* `Theorem.lean`: `hobby_rice_counter` (a monotone counter `g : ℝ → ℕ` bounded by `n` with
  `∫ fⱼ (-1)^g = 0`, with integrability), `hobby_rice` (the same on `[0,1]`) and
  `hobby_rice_sign` (a measurable `h` with values `±1`, `AtMostSignChanges h n`, every `fⱼ h`
  integrable with integral zero).

`Audit/HobbyRice.lean` guards these four results. The paper package restates the sign-function
form as `NonlinearLL.theorem_1_1`.

## The optimal colored Tverberg theorem (arXiv:0910.4987)

`TopComb/ColoredTverberg/` (namespace `TopComb`) proves the optimal colored Tverberg theorem of
Blagojević–Matschke–Ziegler (*Optimal bounds for the colored Tverberg problem*, J. Eur. Math. Soc.
17 (2015), 739–754, arXiv:0910.4987); its own [README](TopComb/ColoredTverberg/README.md)
describes the proof and the modules.

| Result | Lean name | File |
|---|---|---|
| BMZ, Theorem 2.1: for `r` prime, `N ≥ (r−1)(d+1)` and color classes of size `≤ r−1`, a rainbow Tverberg `r`-partition; continuity only on the rainbow complex, any `d`, any color type | `TopComb.optimal_colored_tverberg` | `Main.lean` |
| The whole-simplex form (Theorem 9.1 of arXiv:1401.0690) | `TopComb.optimal_colored_tverberg_simplex` | `Main.lean` |
| The interface `BMZStatement r d`, for every prime `r` | `TopComb.exists_colored_tverberg_partition` | `Main.lean` |
| BMZ, Theorem 2.2: the standard coloring, `d ≥ 1` | `TopComb.bmz_core` | `Core.lean` |
| BMZ, Corollary 2.3 (prime successor) | `TopComb.colored_tverberg_of_succ_prime` | `Corollaries.lean` |
| BMZ, Corollary 2.4(i): the factor-two bound for every `r ≥ 2` | `TopComb.colored_tverberg_two_mul` | `Bertrand.lean` |

`Audit/ColoredTverberg.lean` guards these and the obstruction-theoretic steps
(`not_isEqCoboundary_bmz`, `not_exists_srMap_bmz`). The application is Section 9 of
[`papers/1401.0690`](../papers/1401.0690/README.md).

## Colorful Tverberg partitions of the stretched moment curve

`TopComb/Por/Stretched*.lean`, `Por/LevelGreedy.lean`, `Por/LevelPair.lean` and
`Convex/Kirchberger.lean` (namespace `TopComb`) prove that the Tverberg partitions of the
sequence `stretchedSeq d i = (τᵢ, τᵢ², …, τᵢ^d) ∈ ℝ^d`, `τᵢ = 2^((d+2)^i)`, are exactly the
colorful ones, for every number `r` of parts and every length. This is the existence statement
that arXiv:1710.09434 (Lemma 3.2), arXiv:1712.03456 (proof of Theorem 5.1) and arXiv:2205.04776
(§2, Lemma 13) cite from Bukh, Loh and Nivasch (arXiv:1611.01078); the proof here is Pór's sign
argument (arXiv:1805.07197, §§4–8) for this explicit sequence. Colorful partitions are those of
`Prescribable/Inputs.lean` (`Colorful`), and occurrence is `Occurs`. The application is
[`papers/2205.04776`](../papers/2205.04776/README.md).

| Result | Lean name | File |
|---|---|---|
| Colorful partitions occur, for every `r` | `TopComb.occurs_stretchedPts_of_colorful` | `Por/StretchedColorful.lean` |
| Only colorful partitions occur | `TopComb.colorful_of_occurs_stretchedPts` | `Por/StretchedConverse.lean` |
| Fewer than `(r−1)(d+1)+1` points never form a Tverberg partition | `TopComb.not_occurs_stretchedPts_of_lt` | `Por/StretchedConverse.lean` |
| Lemma 3.2 of arXiv:1710.09434, for this sequence | `TopComb.occurs_stretchedPts_iff` | `Por/StretchedConverse.lean` |
| The same in terms of weights on the lifted points | `TopComb.StretchedTverberg.colorful_of_relation` | `Por/StretchedConverse.lean` |
| General position: any `k ≤ d+1` of the points are affinely independent | `TopComb.affineIndependent_stretchedPts` | `Por/StretchedSeq.lean` |
| Multipartite Kirchberger (Proposition 9 of arXiv:2205.04776) | `TopComb.exists_isTverbergTuple_card_le` | `Convex/Kirchberger.lean` |
| Tverberg tuples have at least `(r−1)(d+1)+1` points | `TopComb.card_le_of_isTverbergTuple_stretchedPts` | `Por/StretchedTuples.lean` |
| Tverberg tuples contain colorful tuples | `TopComb.isTverbergTuple_stretchedPts_iff` | `Por/StretchedTuples.lean` |
| The minimal Tverberg tuples are the colorful tuples | `TopComb.isColorfulTuple_iff_minimal` | `Por/StretchedTuples.lean` |

For `(r−1)(d+1)+1` points with classes of at most `d+1` points, a Tverberg relation solves the
square linear system of `Por/Tverberg.lean`, so by Cramer's rule its weights are proportional to
determinants. On the stretched curve every nonzero Leibniz term of such a determinant is a power
`2^N`, and the levels of the corresponding level assignment are the base-`(d+2)` digits of `N`;
so the term of largest weight decides the sign (`StretchedTverberg.sign_cramer`). The largest
weight belongs to the greedy level assignment (`LevelGreedy.weight_le_glv`). If the coloring is
not colorful, two consecutive elements of one class have the same greedy pattern
(`LevelGreedy.exists_pair`), so their greedy assignments differ by a transposition and two
weights have opposite signs (`StretchedTverberg.exists_cramer_mul_neg`). Carathéodory's theorem
and points of the curve with weight `0` reduce arbitrary point sets to this case.
`Audit/Convex.lean` guards these results.

## Pór's universality of Tverberg partitions (arXiv:1805.07197, Theorem 1.7)

`TopComb/Por/StablePattern.lean`, `Por/StablePair.lean`, `Por/Dominance.lean`,
`Por/DominantTerm.lean`, `Por/DominantConverse.lean`, `Por/GenericLinear.lean` and
`Por/TverbergUniversal.lean` prove Pór's Theorem 1.7 for points in general position, for all
numbers `r` of parts at once: every long enough sequence of points of `ℝ^d`, any at most `d + 1` of
which are affinely independent, has a subsequence of length `m` whose minimal Tverberg tuples are
exactly the colorful tuples (`TopComb.exists_subseq_isColorfulTuple_iff`). This is Theorem 12 of
arXiv:2205.04776, which uses it for the direction "⇐" of its Theorem 4. No strong general position
is needed: Pór's dominance of the ratios of consecutive coordinates fixes the signs of the Cramer
coordinates. The stretched moment curve (previous section) is the case where the top coordinate
dominates. The vocabulary of dominance (`fr`, `Dom`, `SuperDom`, `CruxRank`, Pór's order `Beats`)
is in the namespace `TopComb.Por`. The application is
[`papers/2205.04776`](../papers/2205.04776/README.md).

| Result | Lean name | File |
|---|---|---|
| A stable pattern of missing colors is unique | `TopComb.LevelGreedy.stable_unique` | `Por/StablePattern.lean` |
| The pair rule for an arbitrary order of the transitions (Pór's Theorem 9.2) | `TopComb.LevelGreedy.exists_stablePair`, `exists_stablePair_range` | `Por/StablePair.lean` |
| Long `q`-ordered sequences have long dominant subsequences (Pór's Lemma 4.1) | `TopComb.Por.exists_dom_subseq` | `Por/Dominance.lean` |
| The interval crux of a super-dominant sequence (Pór's Lemmas 4.2, 4.3, Corollary 4.4) | `TopComb.Por.SuperDom.exists_cruxRank` | `Por/Dominance.lean` |
| The dominant term and the sign of a Cramer coordinate (Pór's Lemma 6.2, Theorem 6.1) | `TopComb.SuperDomTverberg.exists_dominant`, `pos_dominant` | `Por/DominantTerm.lean` |
| Two Cramer coordinates of opposite signs for a coloring that is not colorful | `TopComb.SuperDomTverberg.exists_cramer_mul_neg_of_cruxRank` | `Por/DominantTerm.lean` |
| Only colorful partitions are Tverberg partitions of a super-dominant sequence | `TopComb.pos_colorful_of_relation_superDom` | `Por/DominantConverse.lean` |
| The minimal Tverberg tuples of a super-dominant sequence are the colorful tuples | `TopComb.SuperDomTverberg.isColorfulTuple_iff_minimal_superDom` | `Por/DominantConverse.lean` |
| A generic affine map puts the lifted points in general position | `TopComb.GenericLinear.exists_affine_GP` | `Por/GenericLinear.lean` |
| Pór's Theorem 1.7 for points in general position, all `r` at once | `TopComb.exists_subseq_isColorfulTuple_iff` | `Por/TverbergUniversal.lean` |

The combinatorial core is `StablePattern` and `StablePair`. A pattern of missing colors is
*stable* for a rank `w` of the transitions if exchanging two missing colors never moves an
element of a class above the `w`-maximal transition below an element of the other class placed
below it. Cutting at the `w`-maximum shows that the stable pattern is unique; the pair rule finds,
for a coloring that is not colorful, two consecutive elements of one class whose stable patterns
agree. `Dominance` gives, for a super-dominant sequence (every `(d + 1)`-th point of a dominant
one), a rank `w` realizing Pór's order `⊢` with the interval crux. `DominantTerm` shows that the
largest Leibniz term of a Cramer coordinate is the placement of the stable pattern and beats
every other term by the factor `q`; with the pair rule, two coordinates of a coloring that is not
colorful have opposite signs. `DominantConverse` turns this into the statements on Tverberg
tuples (with Carathéodory's theorem and padding by points of weight `0`), and
`TverbergUniversal` assembles universality (`universal`), Ramsey (`exists_dom_subseq`) and a
generic affine map. `Audit/PorUniversality.lean` guards these results.

## Continuous necklaces and inscribed quadrilaterals (arXiv:1806.02484)

`TopComb/Necklace/` proves continuous necklace splitting with `(r−1)m` cuts for
all positive `r`, including `m=0` and repeated cuts. `Splitting.lean` defines cut
sequences and labeled class increments; `Increments.lean` and `Alternating.lean`
prove signed and alternating increment partitions from Borsuk–Ulam.
`JoinModel.lean` gives the continuous deleted-join test map, and `PrimePower.lean`
uses the Özaydin–Volovikov obstruction. `Clamp.lean`, `Refinement.lean` and
`Gluing.lean` prove the composite step through clamped cumulative class functions
and a common refinement. `Alon.lean` proves `Necklace.splits` for all positive
integers by induction on a prime factor.

`ColoredSplitting.lean`, `ColoredReduction.lean` and `Colored.lean` prove colored
necklace splitting (Theorem 4.1 of arXiv:1806.02484) for every prime `r`,
`Necklace.coloredSplits`: no class receives two intervals of the same color class,
for color classes of size at most `r − 1`. `coloredSplits_of_std` is the reduction of
Lemma 4.4 (padding the color classes, compressing the functions to `[0, 1/2]` and
adding ramps). For the special case, `bridge` restricts a point of the deleted product
of the BMZ rainbow complex to the vertices off one color block and normalizes it, an
equivariant map to the rainbow deleted join `rainbowJoin` of the necklace coloring.
With `not_exists_srMap_bmz` (`ColoredTverberg/Core.lean`) this gives
`exists_zero_of_isSrMap_rainbowJoin`, the symmetric-group form of Lemma 4.3. Partial
labels are completed class-injectively by `exists_classInjective_extension`.
The printed cyclic form of Lemma 4.3 rests on the subgroup and cyclic obstruction modules under
"Obstruction theory":

* `Necklace/ColoredCyclic.lean`: the cyclic obstruction on the rainbow deleted join,
  `Necklace.exists_zero_of_cyclicMap_bmzJoin`, for Lemma 4.3 of arXiv:1806.02484, also checked in
  `Audit/CyclicObstruction.lean`.

`TopComb/Loops/` defines simple loops, parallelograms with four distinct vertices,
and nondegenerate rectangles. `Basic.lean` proves the distinctness lemma,
including endpoint and diagonal coincidences, the converse British flag identity,
non-collinearity, and the ramp and density lemmas. `ArcLength.lean` uses finite
variation and proves continuity of cumulative arc length; `Splitting.lean` obtains
classes with zero total displacement and equal total length, also with the color
constraint of Corollary 4.5. `ParallelogramLimit.lean`
expresses every distinct-vertex parallelogram as a limit of non-collinear parallelograms
in real normed vector spaces of finite dimension at least two.

`Audit/Necklace.lean` and `Audit/Loops.lean` check the principal results and guard
their axioms. The [paper package](../papers/1806.02484/README.md) contains the dense
inscribed parallelogram and rectangle theorems, the prescribed-vertex statement,
the rectifiable-loop theorems, and Hobby–Rice for finite signed measures whose total
variation has no atoms.

## Projective codes and zeros of odd maps (arXiv:2106.14677)

`TopComb/OddMaps/` (namespace `TopComb.OddMaps`) holds the general part of the formalization of
Adams–Bush–Frick, *The topology of projective codes and the distribution of zeros of odd maps*.
`ProjCode.lean` defines the optimal projective code `projCode d m = p_m(ℝP^d)` in the angular metric
of `ℝP^d`, proves that it is attained by lifts to the sphere (`exists_lifted_code`), and relates it
to the packing numbers of `Rips/`. `Balanced.lean` proves the balancing lemma behind Theorem 1
(`exists_balanced_of_code`): an odd map into a space of dimension at most `n` has a positive
probability average zero on a set of at most `n + 1` points of diameter at most `π − p_{n+1}(ℝP^d)`;
it uses only linear dependence. `Caratheodory.lean` defines the `ℤ/2`-Carathéodory number
`caraNum d n = c_n(S^d)`, proves that the infimum is attained for each continuous odd map
(`exists_at_caraNum`) and that `c_n(S^d) ≤ π − p_{n+1}(ℝP^d)` (`caraNum_le_of_code`), and that it is
nondecreasing in `n` (`caraNum_le_caraNum_succ`). `AntipodalCover.lean` gives the distance argument
of Theorem 15, `Icosahedron.lean` the six icosahedral lines of Example 4.5, and `RipsUpper.lean` the
affine extension over Vietoris–Rips complexes of the sphere and the index bound of Theorem 4 for
them.

`OddMaps/CaratheodoryRips.lean` compares the Carathéodory number with the Vietoris–Rips critical
scale: `caraNum_le_cnk` states `c_n(S^d) ≤ c_{d,n}`. The comparison passes the coindex bound to
the metric thickening, where integration of an odd map gives a zero convex combination.
`caraNum_circle_odd_le` gives `c_{2k+1}(S¹) ≤ 2πk/(2k+1)`, the upper bound in the circle case of
Remark 4.2; the paper package combines it with the moment-curve lower bound.

`Circle/TrigMoment.lean` (namespace `TopComb.Circle`) defines the symmetric trigonometric moment
curve `symTrigMoment k = SM_{2k}` and proves Lemma 2.1 of the paper (Theorem 5 of arXiv:1907.06276):
angles at pairwise distance less than `2πk/(2k+1)` on the circle have moment points whose convex
hull misses the origin (`zero_notMem_convexHull_symTrigMoment`). A product of `r` linear forms in
`(cos t, sin t)` is a trigonometric polynomial of frequencies at most `r` and of the parity of `r`
(`prod_mem_span_trigGen`); the separating products come from `Circle/Separation.lean`, the
separation step of Theorem 5.1 of arXiv:2301.00246 (`circle_clique_separation`: a finite subset of
the circle with pairwise angles less than `2πl/(2l+1)` is separated from its antipode by an odd
product of at most `2l − 1` linear forms), which counts the sign changes on a half-turn with
`Circle/Transitions.lean`. `smOnCircle` is the same curve as a continuous odd map on
the unit circle.

`OddMaps/LatticeCodes.lean` and `OddMaps/Hexacosichoron.lean` give the explicit codes of Remark 4.2
of the paper: integer vectors of equal squared length `r`, no two equal or opposite, span lines at
pairwise angle at least `arccos (1 − 1/r)` (`arccos_le_projCode_of_intVectors`), which applies to
the vertices of the cube (`arccos_le_projCode_cube`) and, by pigeonhole over the integer points of a
box, to `n^{e−1} + 1` lines in `ℝ^{e+1}` (`arccos_le_projCode_lattice`); the sixty lines through the
vertices of the 600-cell have pairwise angle at least `π/5`
(`Hexacosichoron.pi_div_five_le_projCode`). `m` equally spaced lines in the plane give
`p_m(ℝP¹) ≥ π/m` (`projCode_circle`). `OddMaps/ProjCodeDimension.lean` gives monotonicity in
projective dimension, the lower bound `π/m`, positivity in positive dimension, and the
dimension-zero value. `OddMaps/BlockSimplex.lean` places a centered regular simplex in each of `k`
orthogonal coordinate blocks of dimension at least `b`, which gives
`p_{d+1+k}(ℝP^d) ≥ arccos (1/b)` for `k b ≤ d + 1` (`arccos_inv_le_projCode`), the code behind
Corollary 3.2 of the paper.

`Index/CircularColoring.lean` defines `r`-circular colorings (`IsCircularColoring`, maps to
`ℝ/πℤ` with adjacent vertices at distance at least `π/r`) and the circular chromatic number
`circularChromaticNumber` of Section 5 of the paper. In an `r`-circular coloring of the cone
`coneGraph G` (`Index/BoxCone.lean`) the apex is adjacent to every other vertex, which colors `G`
with `⌊r⌋ − 1` colors (`colorable_of_isCircularColoring_cone`); hence `χ_c(CG) = χ(G) + 1`
(`circularChromaticNumber_cone_eq`) and an odd map `S^d → B₀(CG)` gives `χ_c(CG) ≥ d + 1`
(`le_circularChromaticNumber_cone`, Theorem 8 of the paper). `BoxComplex.coindexGE_cone` is Lemma
5.4: `coind B₀(CG) ≥ coind B₀(G) + 1`.

`Index/SimonyiTardos.lean` proves the theorem of Simonyi and Tardos, Theorem 7 of the paper: an odd
map `S^{2k−1} → B₀(G)` gives `χ_c(G) ≥ 2k` for a finite graph `G`
(`le_circularChromaticNumber_of_coindexGE`). The proof puts the vertices on the moment curve in
`ℝ^{2k−2}` at the parameters of their colors in `[0, π)`. The topological Radon theorem for box
complexes (`Index/BoxComplexRadon.lean`, `BoxComplex.exists_complete_convexHull_meet`, the
argument of Corollary 4.6(ii) of arXiv:2509.07247) gives two vertex sets, complete to each other,
with meeting convex hulls; `MomentCurve.exists_alternating` extracts `k` colors from each that
alternate around the circle, and the `2k` gaps between them are each at least `π/r`
(`SimonyiTardos.two_mul_card_mul_le_pi`).

`Audit/OddMaps.lean`, `Audit/Circle.lean` and `Audit/CircularColoring.lean` check these results and
guard their axioms (`Audit/Spheres.lean` checks the 600-cell). The [paper
package](../papers/2106.14677/README.md) contains the paper's results.

## Bukh–Cox code constructions (arXiv:1803.02949)

`OddMaps/BukhCox/` (namespace `TopComb.OddMaps.BukhCox`) contains the real code constructions
of B. Bukh and C. Cox, *Nearly orthogonal vectors and small antipodal spherical codes*,
[arXiv:1803.02949](https://arxiv.org/abs/1803.02949).

* `OddMaps/BukhCox/Code.lean`: `HasCode d m μ` means that `m` unit vectors in `ℝ^d` have pairwise
  absolute inner products at most `μ`. `HasCode.pad` adjoins orthogonal unit vectors, preserving
  `m - d`, which proves the monotonicity of `θ_ℝ(d, k)` in `d` used in Section 3;
  `HasCode.arccos_le_projCode` gives projective separation at least `arccos μ`.
* `OddMaps/BukhCox/Gram.lean`: the positive semidefinite matrix construction of Lemma 16. A
  spectral bound `lam` with a kernel of dimension at least `k` for `lam • 1 - C` gives `nb` unit
  vectors in `ℝ^(nb-k)` with coherence at most `1 / (b * lam - 1)` (`hasCode_of_psd_gap`). The
  theorem assumes unit diagonal, entries of absolute value at most one, and a positive
  denominator.
* `OddMaps/BukhCox/MUB.lean`: Definition 19 and Lemma 20 for a family of real mutually
  unbiased orthonormal bases. Their union is a tight frame. Its Gram matrix `S` gives `C = √k S +
  (1 - √k)I` and `lam = √k * (ℓ - 1) + 1`, with `dim ker (lam I - C) ≥ k`.
* `OddMaps/BukhCox/Asymptotic.lean`: the monotonicity in `d` used in Section 3 and Theorem 21
  removes the residue condition in Lemma 16. The coherence multiplied by `d` tends to `n / lam`;
  the projective-code bound is expressed with an error function tending to zero, in every
  positive dimension.
* `OddMaps/BukhCox/CharacterSum.lean`: sign sums `∑_x (−1)^{P(x)}` over a finite `ZMod 2`-space.
  A linear form has sum zero, and a function whose polarization `P(x+z) − P(x) − P(z)` is a
  bilinear form with trivial radical has squared sum `|V|`. Every alternating bilinear form is
  the polarization of a quadratic function (`exists_quadratic_refinement`).
* `OddMaps/BukhCox/RealMUB.lean`: the construction of Cameron and Seidel. Given a nondegenerate
  pairing on `V` and quadratic functions whose polarizations have pairwise differences with
  trivial radical, the vectors `|V|^{-1/2}((−1)^{Q(x) + ⟨a, x⟩})_x` for fixed `Q` form an
  orthonormal basis of `ℝ^V`, and these bases together with the standard basis are mutually
  unbiased (`exists_mutuallyUnbiased_of_quadratic`).
* `OddMaps/BukhCox/Kerdock.lean`: for `n` odd, the alternating forms
  `B_γ((x, a), (y, b)) = Tr(γ²xy) + Tr(γx)Tr(γy) + a Tr(γy) + b Tr(γx)` on `GF(2^n) × ZMod 2`,
  `γ ∈ GF(2^n)`, have pairwise sums with trivial radical (a Kerdock set). With `n = 2m − 1`
  this gives `2^{2m−1} + 1` mutually unbiased bases of `ℝ^{4^m}`
  (`Kerdock.exists_mutuallyUnbiased`), the family used in Theorem 21.
* `OddMaps/BukhCox/Bound.lean`: the bound `p_{d−1+k}(ℝP^{d−1}) ≥ arccos((1 + ε(d)) 2√(k+1)/d)`
  with `ε(d) → 0` for `k ≥ 1` (`exists_projective_bound`), Theorem 6 of arXiv:2106.14677. It
  uses the Kerdock family for the least `m ≥ 1` with `k ≤ 4^m + 1`, and `projCode_antitone`
  (fewer points are at least as well separated).

`OddMaps/BlockSimplex.lean` (described in the previous section) also provides
`exists_code_orthogonal_append`: two codes in orthogonal coordinate blocks combine into one code
with the same coherence bound, which `HasCode.pad` uses (checked in `Audit/OddMaps.lean`).

`Audit/BukhCox.lean` checks the public results and guards their axioms.
`scripts/verify-bukh-cox.sh` builds the modules, runs this audit and replays them through
`leanchecker`; `--skip-replay` runs only the build and audit.
The statements of Theorem 6 and of the second sentence of Corollary 3.2 of arXiv:2106.14677 are
in the package of arXiv:2106.14677.

## Metric thickenings and finite transport

`TopComb/MetricThickening/` defines finitely supported probability laws and their first
Wasserstein metric for arbitrary metric spaces. `FiniteProbability.lean` separates the law from
any weak simplicial topology; `Transport.lean`, `Gluing.lean`, `GluingCost.lean`, `Cost.lean` and
`Wasserstein.lean` construct finite couplings and their primal transport infimum, prove the
triangle inequality and separation, and give the metric instance. `Basic.lean` and `Metric.lean`
restrict this metric to laws whose support diameter is at most the scale. A negative scale gives
an empty space. Dirac masses embed isometrically, as does pushforward along an isometric embedding
(`Isometry.lean`).

`CommonSupport.lean` bounds distance by the diameter times the sum of coordinate differences.
`Control.lean` and `Continuity.lean` prove continuity of the extension of every bounded continuous
real function. `Mass.lean` and `Support.lean` give the mass-support estimate and closed support
avoidance tests. `RealizationBasic.lean` and `Realization.lean` give the continuous equivariant
bijection from the weak sphere Vietoris–Rips realization to its metric thickening; no continuity
of the inverse is asserted. `Positive.lean` and `SphereCover.lean` give the positive-test and
projective-cover sphere maps of Theorems 4 and 3 of arXiv:2106.14677. The positive-test argument
bounds a basis simultaneously using `OddMaps/NormalizedFamily.lean`, preserving the signs of all
linear combinations and requiring no boundedness hypothesis on the original functions. A bounded
continuous odd vector map whose values on every small finite set miss the origin in their convex
hull extends to an odd sphere map on the thickening (`oddSphereMap_of_zero_notMem_convexHull`,
the argument of Lemma 2.2 of arXiv:2106.14677). `SphereCircle.lean` gives the antipodal
involution `MetricThickening.sphereInv` of the sphere thickenings, Lemma 2.2 itself
(`MetricThickening.oddSphereMap_circle`: an odd map `S¹_δ → S^{2k−1}` for `δ < 2πk/(2k+1)`) and
`MetricThickening.coindexGE_circle` (an odd map `S^{2k+1} → S¹_δ` for `2πk/(2k+1) < δ < π`),
used by `papers/2106.14677`.
`Barycenter.lean` (from arXiv:2511.07636) integrates bounded continuous vector maps
(`linearExtVec`, `continuous_linearExtVec`) and gives the normalized barycenter of laws on an
angular sphere below the regular-simplex angle (`normalizedBarycenter`); see "Moduli of
discontinuity and equivariant sphere maps" below.

`FiniteMeasure.lean`, `WassersteinMeasure.lean` and `Measure.lean` identify finite laws with atomic
probability measures and prove equality with TauCeti's first Wasserstein distance. Every measure
coupling is recovered from its masses on a finite carrier; only measurable singletons are needed,
with no Borel compatibility or separability assumption. These measure modules form a separate
import branch from the odd-map constructions.

`Index/OddSphereMap.lean` includes maps to the empty sphere in dimension zero.
`Index/Cohomological.lean` expresses the canonical `Z2.ht` and `Z2.coind` (see "The uniform
ℤ/2-invariants" below) for an involution, proves `coindex ≤ cohomIndex`, and identifies the
cohomological index bound with vanishing of the next power of the first Stiefel–Whitney class of
its orbit double cover. An odd map to the unit sphere of `ℝⁿ` bounds the cohomological index
below `n` (`OddSphereMap.cohomIndex_lt`). Both invariants use `WithBot ℕ∞`, with `⊥` representing
`−1` for an empty space.

The audits are `Audit/Thickening.lean`, `Audit/ThickeningMeasure.lean`,
`Audit/Cohomological.lean` and `Audit/OddMaps.lean`. The
[paper package](../papers/2106.14677/README.md)
contains Theorems 2–4, their mapping and cohomological index bounds, the metric-thickening proof of
Theorem 1, Lemma 2.2, Remarks 3.1 and 6.2, Corollary 3.2, and Theorem 10 with its
non-antipodality clause.

## Phase retrieval and mass partitions by two hyperplanes (arXiv:2609.26723)

The general part of the formalization of Frick, *Counterexamples to the Ramos conjecture for two
hyperplanes*; the paper's results are in its [paper package](../papers/2609.26723/README.md).

`TopComb/PhaseRetrieval/` (namespace `TopComb.PhaseRetrieval`) treats real quadratic phase
retrieval. `Basic.lean` defines phase retrieval `DoesPR` and nonsingularity `Nonsingular` of a
family of symmetric matrices, proves their equivalence and the spanning criterion
(`doesPR_iff_nonsingular`, `nonsingular_iff_span`; Edidin, Wang–Xu), and the replacement of
positive semidefinite measurements by positive definite ones without increasing their number
(`DoesPR.exists_posDef`). `Numbers.lean` defines `PRPSD m r` (`m` positive semidefinite
measurements on `ℝ^r` doing phase retrieval), the minimum `pPlus r = p₊(r)` and the maximum
`rho m = ρ(m)`, and proves that both are attained. `General.lean` proves the existence form of the
bound of Balan, Casazza and Edidin: the `2r − 1` rank-one forms `wᵢwᵢᵀ` of points
`wᵢ = (1, i, …, i^{r−1})` of the moment curve are nonsingular, so `p₊(r) ≤ 2r − 1`
(`nonsingular_momentVector`, `pPlus_le_two_mul_sub_one`).

`Generic.lean`, `GenericConverse.lean` and `GenericTopology.lean` give the genericity assertion
of Balan–Casazza–Edidin (Theorem 2.2 and Corollaries 2.6 and 2.7(1)). `FullSpark w` means that
every `r` rows of a family `w : Fin m → Fin r → ℝ` have nonzero determinant. These families
form an open dense set (`isOpen_dense_fullSpark`) and give phase retrieval when `m ≥ 2r − 1`
(`FullSpark.doesPR`, `exists_open_dense_doesPR_rankOne`). At `m = 2r − 1`, phase retrieval is
equivalent to `FullSpark` (`doesPR_rankOne_iff_fullSpark`), so the phase-retrieving locus itself
is open and dense (`isOpen_dense_doesPR_rankOne`). The topology is the Euclidean topology on
the measuring vectors; the determinant argument uses `Por/GenericLinear.lean`.

`TopComb/MassPartition/` (namespace `TopComb.MassPartition`, with the scoped notation `E d` for
`ℝ^d`) defines equipartitions of a probability measure by two affine hyperplanes
(`IsEquipartition`: the four open sign regions have measure `1/4`) and the universal properties
`EquipartProp` and `GaussEquipartProp`. It proves the equipartition criterion for the standard
Gaussian (`StandardGaussian.lean`, from Sheppard's quadrant formula in `Gaussian/Quadrant.lean`)
and for nondegenerate Gaussians, `u^T Σ v = 0` with both hyperplanes through the center
(`isEquipartition_multivariateGaussian_iff`, `GaussCriterion.lean`); the compression of
covariance forms to the common normal space of the centers (`Compression.lean`); monotonicity of
`GaussEquipartProp` and `EquipartProp` in the dimension (`Projection.lean`); and absolute
continuity and smooth, everywhere positive densities of nondegenerate Gaussians (`Density.lean`).

`TestMap.lean` builds the test map of Mani-Levitska, Vrećica and Živaljević (arXiv:math/0310377)
for absolutely continuous probability measures: oriented hyperplanes, including the two at
infinity, are points of `S^d`, and the orthant masses minus `2^{-k}` form a continuous map
`(S^d)^k → U_k^{⊕j}`, equivariant for the antipodes and the translation action
(`continuous_measureReal_orthant`, `sum_measureReal_orthant`, `orthant_update_neg`). With the
Fadell–Husseini criterion `Products.exists_zero_regular_of_admissibleOdd` this gives common
equipartitions by `k` hyperplanes whenever `Dickson.AdmissibleOdd k j d`
(`exists_orthant_equipartition_of_admissibleOdd`), the bound `Δ(2^t + r, k) ≤ 2^{t+k-1} + r`
(`exists_orthant_equipartition_mlvz`) and, for two hyperplanes, `Δ(m, 2) ≤ m + 2^{⌊log₂ m⌋}`
(`equipartProp_mlvz`).

`Ellipsoid.lean` proves that the uniform measure `uniformEllipsoid c Σ` on the ellipsoid
`c + Σ^{1/2} B^d` has the same two-hyperplane equipartitions as `N(c, Σ)`
(`isEquipartition_uniformEllipsoid_iff_gaussian`, `isEquipartition_uniformEllipsoid_iff`), and
that its bisecting hyperplanes are those through `c` (`uniformEllipsoid_halfspace_eq_half_iff`).
In polar coordinates two probability measures with radial densities agree on cones
(`lintegral_cone_radial`, `measure_cone_eq_of_radial`), so the uniform measure on the ball and the
standard Gaussian agree on the regions of two hyperplanes through the origin. The uniform measure
on the ellipsoid has center `c` (`integral_id_uniformEllipsoid`) and covariance `Σ/(d+2)`
(`covarianceBilin_uniformEllipsoid`, as Mathlib's `covarianceBilin`); for the ball, the covariance
form is invariant under linear isometries (`uniformBall_map_linearIsometryEquiv`), hence a multiple
of the inner product, fixed by `∫ ‖x‖² = d/(d+2)` (`integral_norm_sq_uniformBall`,
`covarianceBilin_uniformBall`).

`Audit/PhaseRetrieval.lean` and `Audit/MassPartition.lean` check these results and guard their
axioms. Proposition 3.1, Lemma 3.2, Theorem 3.3, Lemma 4.1 and Corollary 1.2 of the paper are
proved in the paper package.

## Hyperplanes along the moment curve

`TopComb/MassPartition/MomentCurve/` (namespace `TopComb.MassPartition`) studies hyperplanes
along the moment curve `γ(t) = (t, t², …, t^d)`, the source of the lower bounds and reference maps
for mass partitions of P. V. M. Blagojević, F. Frick, A. Haase and G. M. Ziegler
(arXiv:1502.02975, arXiv:1509.02959).

* `Curve.lean`: the moment curve `momentCurve d t`, the point `MomentCurve.point d t` of
  `Convex/MomentCurve.lean` as a vector of `EuclideanSpace ℝ (Fin d)`; the value of the hyperplane
  `⟪u, y⟫ = a` along `γ` is the polynomial `curvePoly u a` of degree at most `d` (`eval_curvePoly`,
  `natDegree_curvePoly_le`), and for the oriented hyperplanes `p ∈ S^d` of `TestMap.lean` it is
  `hypPoly p` (`hypValue_momentCurve`). The parameters of the points of `γ` on one of `k`
  hyperplanes form the finite set `curveRoots`, of size at most `k d` (`card_curveRoots_le`), and
  between two points of `γ` in different orthants lies one of them (`exists_root_between`).
* `Measures.lean`: the reference `D₄`-map of arXiv:1509.02959, Section 4. A point of
  `S^{c+e} ⊂ ℝ^{c+1} × ℝ^e` has a polynomial part `u` with polynomial `refPoly = ∑ u_j X^j` and
  a part `v`; for intervals `I_l = (a_l, b_l)`, `refF x l β` is `|u₀| |u₁|` times the normalized
  measure of the points of `I_l` where `(-1)^{βᵢ} p_{xᵢ} > 0`, minus `1/4`, and `refG x i = vᵢ`.
  It is a `D₄`-map (`isD4Map_ref`, in the sense of `Dihedral.IsD4Map`), satisfies the sign shield
  (`isShielded_ref`) and has no zeros on the diagonal (`ref_not_mem_zeroSet_of_diag`).
* `Zeros.lean`: if every region of the ordered intervals `I_l` has measure `|I_l|/4` and the
  degrees of `P`, `Q` sum to at most `3m`, then in each interval the roots of `P Q` are the three
  quarter points, the midpoint a root of one polynomial and the outer quarter points roots of the
  other (`zero_structure`, from the `2`-bit Gray codes: `interval_structure`); conversely such
  roots equipart the interval (`measureReal_refRegion_of_threeRoots`).
* `Classify.lean`: for `2c = 3m` the zeros of the reference map are the unit multiples of the
  polynomials `rootPoly (cutSet S)`, `rootPoly (cutSet Sᶜ)` with `|S| = m/2`, where `cutSet S`
  consists of the midpoints of the intervals in `S` and the outer quarter points of the others
  (`zero_normalForm`, `exists_zero_of_card`). Those in `region₀` correspond to the sets of
  `lowerSets` (`ncard_zeroSet_inter_region₀`); if the values `cutVal` of complementary sets differ,
  no zero lies on the walls of `region₀` (`ref_not_mem_zeroSet_wall`) and their number is
  `C(m, m/2)/2`, odd for `m` a power of two (`two_mul_card_lowerSets`, `odd_card_lowerSets`).
* `Walls.lean`: scaling the intervals by `κ > 0` scales the coefficients of `rootPoly`, and equal
  values `cutVal` of complementary cut sets make `κ` a root of the nonzero polynomial `wallPoly`
  (nonzero since the coefficients of `∏ (X − r)`, `r > 0`, alternate in sign); some scale avoids
  all of them (`exists_scale_cutVal_ne`).
* `Windows.lean`: near the reference zero of a set `S`, a polynomial with the signs of the
  reference at the test points `a_l + (2k+1)|I_l|/8` has one simple root in each window between
  them (`Intervals.exists_roots_of_inChart`, `RootFamily`), and the regions of `I_l` are the gaps
  between the roots (`RootFamily.measureReal_refRegion`).
* `Chart.lean`: near each zero, `coordMap` of the reference map has the explicit continuous
  inverse `chartInv` (inverse Walsh transform, gaps, roots, polynomials), so it is an open partial
  homeomorphism there (`exists_chart`) and a local homeomorphism on the zeros
  (`isLocalHomeomorphOn_ref`), without an inverse function theorem.
* `Reference.lean`: for `2c = 3m > 0` and every `e`, scaled unit intervals give a shielded
  `D₄`-map without zeros on the diagonal and on the walls of `region₀`, with `C(m, m/2)/2` zeros
  in `region₀`, all regular (`exists_ref_region₀`); the count is odd for `m = 2^{s+1}`,
  `c = 3 · 2^s` (`exists_ref_region₀_odd`).
* `SliceZeros.lean`: on the slice `x₀ = p(0) = 0` (the cell `θ₁`, `ℓ = 1`), for `2c = 3m + 1`
  and intervals in `[0, ∞)`, a zero has `p = X p₁` with `p₁`, `q` multiples of
  `rootPoly (cutSet S)`, `rootPoly (cutSet Sᶜ)`, `2|S| = m + 1` (`zero_normalForm₁`); all these
  roots are positive, so no zero lies on the walls `x₁ = 0`, `y₀ = 0`
  (`ref_not_mem_zeroSet_wall₁`).
* `RootJacobian.lean`: the derivative of the coefficients of `∏ (X − ρ_p)` in the roots
  (`hasFDerivAt_coeff_prodRoots`), injective for distinct roots; the slice coordinates `slc d r`
  of `∏ᵢ (X − rᵢ)` (coefficients `1, …, d` of the unit vector with sign `(−1)^d`) have an
  invertible derivative on the chamber of increasing positive roots, with determinant of constant
  sign there (`sign_det_fderiv_slc_eq`).
* `RootLinear.lean`: `chartRoots` is affine in the Walsh coordinates with block-diagonal linear
  part `rootLin` (`chartRoots_eq`); the reference sign patterns are Gray codes
  (`refPat_eq_grayPat`), so `sign det rootLin = (−1)^{|S|}` (`sign_det_rootLin`).
* `Shuffle.lean`: the sign of the permutation listing a set and its complement increasingly
  (`sign_shufflePerm`), of a permutation of coordinates (`det_funCongrLeft`), and of the shuffle of
  the reference roots, `(−1)^(m + |S|(m − |S|)) (−1)^{inv S}` (`ownSign_eq`).
* `SliceChart.lean`: the slice `θ₁` of `Index/Dihedral/Slice.lean` as points of `Pt (c+1+e)`
  (`slicePt`, with `x₀ = (0, √(1 − |u|²), u)`, `x₁ = (√(1 − |w|²), w)`, `slicePt_coords`); every
  zero of the reference map in the slice lies in the chart of its set `S` with `2|S| = m + 1`
  (`slicePt_mem_chartSrc`); the chart inverse in slice coordinates (`sliceInv`, a left inverse of
  `coordMap` by `sliceInv_coordMap`); for each such `S` the zero `sliceZero S` in the slice
  (`sliceZero_spec`).
* `SliceJacobian.lean`: `sliceInv` is a linear isomorphism (`assembleEquiv`) after the map
  `sliceMap` (roots → slice coordinates of `X ∏ (X − ρ)` and `∏ (X − ρ')`, plus the free
  coordinates), whose derivative at the Walsh coordinates `0` is `sliceDeriv`
  (`hasFDerivAt_sliceMap`); its determinant factors through `rootLin`, the shuffle of the roots
  and the derivatives of `slc` (`det_sliceDerivSl`), with sign
  `sliceSign · (−1)^(m + |S|(m − |S|)) (−1)^{|S|} (−1)^{inv S}` (`sign_det_sliceDerivSl`).
* `SliceReference.lean`: the reference map in the coordinates of the slice (`sliceRef`, from the
  reference test maps `refF₁`, `refG₁` on `Pt (c+e+1)`); at each zero it is differentiable with
  invertible derivative of the sign above (`hasFDerivAt_sliceRef`), so its Brouwer degree is
  `κ · signedCount m ((m+1)/2)` with one sign `κ = ±1` for all zeros (`brouwerDegree_sliceRef_eq`).
  For `m = 2^s + 1`, `s ≥ 2`, this is exactly `±C(2^{s−1}, 2^{s−2})`
  (`brouwerDegree_sliceRef_two_pow_add_one`), which is `≡ 2 mod 4` (`sliceRef_residue`).
  Hence the reference pair is a reference map on `θ₁` in the sense of `IsReference₁`
  (`isReference₁_ref`, `exists_isReference₁`).
  In arXiv:1509.02959, §4.3.3, case (3), and arXiv:1502.02975, Lemma 5.6, the local degrees at
  these zeros are taken to be equal, which gives the count `±C(2^s+1, 2^{s−1})`. The formal
  proof computes each local sign: it is `(−1)^{inv S}` up to a common sign. The count is then
  `±C(2^{s−1}, 2^{s−2})` (`brouwerDegree_sliceRef_two_pow_add_one`). Both counts are `≡ 2 mod 4`,
  and the degrees `≡ 4 mod 8`, which is all that Theorem 1.5(iii), resp. Theorem 5.1, uses.
  Additional details are needed for a full Lean formalization of that step.
* `Standard.lean`: the standard configuration of `j` masses along the moment curve in `ℝᵈ`
  (`stdMass`: the `l`-th mass is the image under `γ` of the Lebesgue measure on `[2l + 2, 2l + 3]`)
  and its test map, which is the reference map `refF` after a change of coordinates
  (`testMap_stdMass`); on pairs of an affine hyperplane with the origin on its positive side and a
  linear hyperplane with `q₀ > 0` these are the slice coordinates (`libPair_stdPair_eq_slicePt`).
  The test map has no zeros on the boundary or at `q₀ = 0` when `2d = 3j + 1` (`stdVal_ne_zero`);
  reversing the linear hyperplane relabels the orthants (`stdVal_neg`).
* `StandardDegree.lean`: the degree of the normalized restriction `φ̃ : (S^{d−1})² → S(U₂^{⊕j})`
  of the test map of the standard configuration to pairs of linear hyperplanes
  (`restrictedTestMap`), for `2d = 3j + 1`, `d − 1 ≥ 2`: it is
  `κ (1 − (−1)^{d−1}) [j, (j+1)/2]_{q=−1}` for a sign `κ = ±1` (`degree_restrictedTestMap`). The
  proof passes to the local degree on the interior of `B^d × S^{d−1}` (`degree_ballSphere_eq`),
  splits it over the hemispheres `q₀ ≷ 0` (`localDegree_stdMapModel`) and computes each piece as
  `±` the Brouwer degree of `sliceRef` in a chart (`localDegree_chart_eq`, `localDegree_hemi_pos`,
  `localDegree_hemi_neg`). This is Lemma 5.6 of arXiv:1502.02975, up to the value of the signed
  count (see `SliceReference.lean` above).
* `SignedCount.lean`: the sum of `(-1)^{inv S}` over the sets `S ⊆ {0, …, m−1}` of size `k`,
  where `inv S` counts the pairs `i < j` with `i ∈ S`, `j ∉ S`, is the Gaussian binomial
  coefficient `[m, k]_q` at `q = −1` (`signedCount_eq`, by the `q`-Pascal recursion); for
  `m = 2^s + 1`, `k = 2^{s−1} + 1`, `s ≥ 2`, it is `C(2^{s−1}, 2^{s−2})`
  (`signedCount_two_pow_add_one_eq`), `≡ 2 mod 4` (`signedCount_two_pow_add_one`).
* `AvisRamos.lean`: the lower bound of D. Avis and E. A. Ramos for measures (Theorem 3.1 of
  arXiv:1502.02975): if any `m` absolutely continuous probability measures on `ℝ^d` have a common
  equipartition by `k` hyperplanes (`EquipartPropK m k d`), then `(2^k − 1) m ≤ k d`
  (`avis_ramos_measure`). The measures concentrate near arcs of `γ` (`arcMeasure`); a limit of
  equipartitions puts a point of every arc into every orthant. For two hyperplanes
  `EquipartPropK m 2 d` is `EquipartProp m d` (`equipartPropK_two_iff`), so `3m ≤ 2d`
  (`three_mul_le_of_equipartProp`).
* `SignRegions.lean`: for polynomials `P₁, …, P_k` and an interval `(s, t)`, the sign regions
  `signRegion P s t β` (the points with `(-1)^{βᵢ} Pᵢ > 0`) and the dyadic points
  `dyadicPt s t k c = s + c (t − s)/2^k`. If all `2^k` regions are nonempty, the `Pᵢ` have at least
  `2^k − 1` roots in `(s, t)` (`two_pow_le_card_rootsBetween`); with at most `2^k − 1` roots and
  all regions of measure `(t − s)/2^k`, the roots are the interior dyadic points and the sign
  patterns at the gap midpoints are distinct (`rootsBetween_eq_dyadic`); conversely such roots
  equipart the interval (`measureReal_signRegion_of_dyadic`).
* `PolyCurve.lean`: polynomial curves `γ = (b₁, …, b_d)` with `1, b₁, …, b_d` a basis of the
  polynomials of degree at most `d` (`PolyCurve d`, with the moment curve `PolyCurve.moment`).
  The value of the oriented hyperplane `p` along `γ` is the polynomial `γ.valPoly p`, and
  `p ↦ γ.valPoly p` is a linear isomorphism onto the polynomials of degree at most `d`
  (`valPoly_injective`, `exists_valPoly_eq`). The interval masses `γ.intervalMass s t`
  (normalized Lebesgue measure on `[s, t]` pushed along `γ`) are masses
  (`isMass_intervalMass`), and an orthant has mass `2^{-k}` iff the sign region of the
  polynomials has length `(t − s)/2^k` (`intervalMass_orthant_eq_iff`).
* `GrayZeros.lean`: the zero structure of `k` polynomials of degree at most `d` equiparting `j`
  ordered intervals, one of them vanishing on a set `Q` left of the intervals, with
  `k d = (2^k − 1) j + |Q|` (`GrayZeros`, Lemma 4.2 of arXiv:1509.02959,
  `GrayZeros.of_measureReal_signRegion`): all roots simple, the interior dyadic points of the
  intervals each a root of exactly one polynomial, and the points of `Q`. The sign matrix
  `signMatrix P a b` (sign patterns at the gap midpoints) is then an `|Q|`-equiparting matrix
  (`GrayZeros.isEquipartingMatrix_signMatrix`), the roots are read off from it
  (`GrayZeros.roots_eq`), and conversely the polynomials `matrixPoly` of an equiparting matrix
  have the zero structure and the given sign matrix (`grayZeros_matrixPoly`) and equipart the
  intervals (`GrayZeros.measureReal_signRegion`, Lemma 4.1).
* `GrayCount.lean`: Theorem 1.3 of arXiv:1509.02959. `W_k` acts on `k`-tuples of oriented
  hyperplanes (`instMulActionWkSphereTuple`); the equipartitions of `j` intervals on a polynomial
  curve with one hyperplane through `ℓ` prescribed points left of them (`intervalEquiparts`)
  correspond `W_k`-equivariantly to the `ℓ`-equiparting matrices by the sign matrix
  (`isEquipartingMatrix_curveSignMatrix`, `exists_mem_intervalEquiparts`,
  `curveSignMatrix_injOn`, `intervalEquipartsEquiv`), so the number of their orbits is
  `numEquiparting j k d ℓ` (`card_orbits_intervalEquiparts`).
* `ReferenceKBasic.lean`: the binomial moment curve `binomialCurve d`
  (`t ↦ (t, C(t, 2), …, C(t, d))`, Section 3.4 of arXiv:1509.02959), the change `binSph` from the
  paper's coordinates `(c₀, …, c_d)` of a hyperplane to the library's encoding `(u, a)`, the
  polynomial `binVal c = ∑ c_m C(X, m)` of a hyperplane (its value at `n ∈ ℕ` is triangular in
  `c`, `eval_binVal_natCast_of_lt`), the reference map `refMapK a b` (the test map of `j` interval
  masses read in the paper's coordinates; a strictly shielded `W_k`-map, `isWkMapOn_refMapK`,
  `isStrictShieldedK_refMapK`) and Lemma 3.13 (`mem_thetaK_iff`, the parametrization of the set
  `θ_{k,ℓ}`).
* `ReferenceKCount.lean`: the zeros of the reference map in the slice `sliceK ℓ` have the zero
  structure of Lemma 4.2 (`grayZeros_of_refMapK_eq_zero`); for generic intervals
  (`RefGenericK`: the values `|x_{r,0}|` of a zero are distinct) there are no zeros on the
  boundary of the cell (`refMapK_ne_zero_of_wall`), every `W_{k+1}`-orbit of zeros meets
  `θ_{k,ℓ}` exactly once (`eq_of_mem_thetaK_of_wkAct_mem`, `exists_wkAct_mem_thetaK`), and there
  are `numEquiparting j (k + 1) d ℓ` zeros in `θ_{k,ℓ}` (`ncard_zeros_thetaK`).
* `ReferenceKLocal.lean`: near a zero in the slice the polynomials keep one root in the window
  around each dyadic root (`GrayZeros.exists_rootMap`), the sign regions are the gaps between
  these roots (`measureReal_signRegion_of_gaps`, `GrayZeros.measureReal_signRegion_cutPts`), so
  the reference map is injective on the slice near its zeros (`refMapK_locInj`).
* `ReferenceKGeneric.lean`: scaling ordered intervals right of `ℓ` by a suitable `κ ≥ 1` makes
  them generic (`exists_refGenericK`): `|x_{r,0}|⁻¹` is the norm of the binomial coordinates of
  `∏ (1 − X/z)` over the roots, whose square is a polynomial in `κ⁻¹` that separates distinct
  root sets (`normPoly_ne`).
* `ReferenceK.lean`: for an odd `numEquiparting j (k + 1) d ℓ`, the reference map is a reference
  map on `θ_{k,ℓ}` in the sense of `IsReferenceK` (`isReferenceK_refMapK`,
  `exists_isReferenceK`).

`MassPartition/TwoHyperplanes.lean` applies the `D₄` theorems of `Index/Dihedral/` to the orthant
test map of `TestMap.lean` (`equipartProp_of_exists_zero`): any `2^s` absolutely continuous
probability measures on `ℝ^{3·2^{s−1}}` have a common equipartition by two hyperplanes
(`equipartProp_two_pow`, Theorem 1.5(ii) of arXiv:1509.02959), and so do any `2^s + 1` on
`ℝ^{3·2^{s−1}+2}` for `s ≥ 2` (`equipartProp_two_pow_add_one`, Theorem 1.5(iii), with the
reference map of `SliceReference.lean` on the cell `θ₁`). `delta2 m` is the least such dimension
`Δ(m, 2)` (`equipartProp_iff_delta2_le`), with `Δ(2^s, 2) = 3·2^{s−1}` (`delta2_two_pow`),
`Δ(2^s + 1, 2) = 3·2^{s−1} + 2` (`delta2_two_pow_add_one`) and `Δ(2^s − 1, 2) = 3·2^{s−1} − 1`
(`delta2_two_pow_sub_one`, upper bound from `equipartProp_mlvz`); the lower bounds are
`three_mul_le_delta2`. `Δ(m, 2)` here is over absolutely continuous probability measures; the
papers' masses vanish on hyperplanes.

`Audit/MomentCurve.lean` checks these results and guards their axioms. `Audit/GrayCount.lean`
does the same for `SignRegions.lean`, `PolyCurve.lean`, `GrayZeros.lean` and `GrayCount.lean`.
`Audit/ReferenceK.lean` does the same for `ReferenceK*.lean`, `OddEquiparting.lean` and
`Index/Hyperoctahedral/TargetSigns.lean`.

## The dihedral engine for two hyperplanes

`TopComb/Index/Dihedral/` (namespace `TopComb.Dihedral`) proves that shielded `D₄`-maps
`(S^{c+e})² → U₂^{⊕m} ⊕ (ℝ^e)²` have zeros, the topological core of the two-hyperplane results of
P. V. M. Blagojević, F. Frick, A. Haase and G. M. Ziegler (arXiv:1509.02959, arXiv:1502.02975) and
of arXiv:2210.15423 (`exists_zero`). The proof is a degree argument on a cell of the join (the
top cell `θ₀` for `m = 2^s`, parity; the cell `θ₁` for `m = 2^s + 1`, modulo four), with an
explicit equivariant homotopy in place of a classification of maps on the non-free part, and
smooth avoidance by a Hausdorff-dimension argument in place of general position.
`TopComb/Obstruction/DegreeCalculus.lean` (namespace `TopComb`) holds the rules for the Brouwer
degree `TauCeti.brouwerDegree` that it uses.

For `Admissible m c` with `c ≤ 2m − 2`, every `D₄`-map has a zero, without the sign condition
(`exists_zero_unshielded`). This includes both families `m = 2^s` and `m = 2^s + 1` for `s ≥ 2`
and every `e`. The diagonal and antidiagonal have conjugate fixed target subspaces of dimension
`2m + e`; the inequality `c + e + 1 < 2m + e` gives a homotopy avoiding zero there. An explicit
extension to the join preserves the first target coordinate and avoids zero on the axes.
`exists_zero_unshielded` is the `D₄` zero theorem of the proofs of Theorems 5.1 and 6.1 of
arXiv:2210.15423 for every `D₄`-map, in that range. `exists_joinHomotopy_unshielded` is
Proposition 6.2(b) there (with Remark 6.3 for `e = 0`) for `n + 1 < 2m + e`. It keeps the first
target coordinate, so on the middle level of the join it is a homotopy of the product maps
(`exists_joinHomotopy_unshielded_fst`): Proposition 5.3 and Remark 5.4 for maps defined on the
whole product (stated in `papers/2210.15423`). The form for maps defined only on the non-free
part, and the case `m = 2` without a sign shield, are not formalized here.

* `DegreeCalculus.lean`: additivity of the local degree over two open embeddings and its
  multiplicativity under a map injective over a point (`HomologicalOrientation.localDegree_eq_add`,
  `OrientationCalculus.localDegree_comp_of_fiber`, for three manifolds, and its case of a self-map
  `HomologicalOrientation.localDegree_comp_of_fiber`); additivity of the degree over two open sets
  (`brouwerDegree_eq_add`),
  invariance under homeomorphisms and linear equivalences (`brouwerDegree_comp_homeomorph`,
  `brouwerDegree_continuousLinearEquiv`, `brouwerDegree_linear_comp`), equal degrees up to sign on
  pieces exchanged by a linear or affine symmetry (`brouwerDegree_image_of_equivariant`,
  `brouwerDegree_image_of_equivariant_affine`), and the parity of the
  degree at finitely many zeros that are local homeomorphisms (`odd_brouwerDegree_iff`).
* `Basic.lean`: the setting. `IsD4Map F G` is continuity, coordinate sums zero and
  `D₄`-equivariance in the encoding of `TopComb.Products.exists_zero_regular`; `IsShielded F` is
  the sign shield `0 ≤ walsh11 (F x l)` on the diagonal; `Admissible m c`, `region₀`, `region₁`
  and the Walsh coordinates `coordMap`.
* `Join.lean`: the joined map `joinMap F G (x, y) = (|x|² − |y|², |x||y| · (F, G)(x̂, ŷ))` on the
  join, continuous (`continuous_joinMap`), with zeros the pairs `|x| = |y|` over common zeros
  (`joinMap_eq_zero_iff`).
* `Action.lean`: the `D₄`-action on the target in Walsh coordinates and the equivariance of the
  joined map (`joinMap_update_neg`, `joinMap_comp_swap`).
* `SmoothApprox.lean` and `TransversePerturb.lean` give smooth equivariant approximation by
  averaging and smooth perturbation families on compact subsets of the free locus. The parameters
  can be chosen arbitrarily small and transverse on a regular level set. These support
  Propositions 6.6 and 6.7 of arXiv:2210.15423.
* `Chart.lean`, `Cell0.lean`: the angle chart `chart₀` of `θ₀` between its walls `x₀ = y₀` and
  `x₀ = 0`, and the parity on the cell (`even_degree_cell₀`): for a homotopy without zeros on the
  closed cell at time `1`, on the corner for all times, on the walls at time `0` and on two
  separators of the walls, the degree at time `0` is even. In the relative form
  (`even_sub_degree_cell₀`) the homotopy has no zeros on the walls at times `0` and `1`, and the
  degrees at times `0` and `1` have the same parity; both rest on the even degrees of the two
  slabs (`even_slabs_cell₀`).
* `Collar.lean`: the collar identity behind it (`collar_identity`): the degree on the cell plus the
  degrees of the two slabs over the walls is `0`, and slabs exchanged by a symmetry cancel modulo
  `2` (`even_of_slab_pair`). The relative collar identity (`collar_identity_rel`, hypotheses
  `CollarHypRel`): if the homotopy at time `1` has no zeros on the two walls, the sum is the degree
  on the cell at time `1`.
* `Avoid.lean`: for a finite-dimensional action of `D₄` (`D4Act`), an equivariant homotopy is
  moved by less than any `η > 0` to a continuous equivariant one without zeros on `[0, 1] × S`,
  for `S` compact and free, provided the images of `[0, 1] × S` under differentiable maps have
  dense complement (`D4Act.exists_avoid`): smooth equivariant approximation, then bump
  perturbations on free balls by vectors off these images. The perturbation steps use only the
  properties of the symmetrization collected in `TopComb.SymAvoid` (`D4Act.toSymAvoid`,
  `SymAvoid.avoid_step`, `SymAvoid.avoid_finset`, `SymAvoid.exists_avoid`).
* `Strata.lean`: the images of `[0, 1] ×` (a subspace `V` cut with the join) under differentiable
  maps have Hausdorff dimension at most `dim V` (`dimH_image_Icc_prod_le`).
* `Homotopy.lean`: the equivariant homotopy from the joined map of one shielded `D₄`-map to that of
  another through the standard map `stdF` (`homotopy`, `homotopy_equivariant`), without zeros on
  the non-free part of the join (`homotopy_ne_zero_of_not_free`).
* `HomotopyData.lean`: the endpoint, equivariance and nonvanishing conditions `IsJoinHomotopy`
  used in both degree arguments; the shielded path between two shielded maps without zeros on the
  diagonal satisfies them (`isJoinHomotopy_shielded`).
* `FixedTarget.lean`: the swap-fixed representation `DiagCrd m e` of dimension `2m + e`, its
  inclusion and projection in Walsh coordinates, the simultaneous antipodal involution, and
  the diagonal restriction `diagJoinMap` of the joined map.
* `NonfreeHomotopy.lean`: for a linear involution on a real vector space `V` with
  `n + 1 < dim V`, two continuous equivariant ambient maps `ℝ^{n+1} → V`, nonzero on the unit
  sphere, are equivariantly homotopic through maps nonzero on that sphere
  (`TopComb.AntipodalHomotopy.exists_nonzero_homotopy`). The ambient homotopy can fix the origin
  when both endpoints do (`exists_nonzero_homotopy_zero`).
* `UnshieldedHomotopy.lean`: a join homotopy between two `D₄`-maps nonzero on the diagonal,
  whenever `n + 1 < 2m + e` (`exists_joinHomotopy_unshielded`), whose first coordinate is
  `‖z₀‖² − ‖z₁‖²` (`exists_joinHomotopy_unshielded_fst`). Its correction to the linear homotopy
  uses `(x + y)/√2` and `(x − y)/√2`.
* `NonfreePart.lean`: `D₄`-maps on the non-free part `{x₁ = ±x₀}` of `(Sⁿ)²` (`IsD4MapOn`, the
  conditions of `IsD4Map` on `nonFreePart n` only) and the non-free part `joinNonFreePart n` of
  the join. Such a map extends to a `D₄`-map on the whole product by
  `|u|² · F(û, û) + |w|² · F(ŵ, −ŵ)`, `u = (x₀ + x₁)/2`, `w = (x₀ − x₁)/2` (`nonFreeExt`,
  `isD4Map_nonFreeExt`, `nonFreeExt_of_mem`, `coordMap_nonFreeExt`; the points `nonFreeDiag`,
  `nonFreeAnti` and the vectors `nonFreeSum`, `nonFreeDif`), whose joined map agrees with that of
  `F` on the non-free part of the join (`joinMap_nonFreeExt`). For `n + 1 < 2m + e` the joins of
  two such maps, nonzero on the diagonal, are equivariantly homotopic through maps nonzero on the
  non-free part of the join (`exists_joinHomotopy_nonFreePart`; Proposition 6.2(a) of
  arXiv:2210.15423 in that range). The package `papers/2210.15423` also uses the extension for Proposition 5.3 and
  Remark 5.4 for maps on the non-free part.
* `Count0.lean`: an odd number of zeros in `region₀` at which `coordMap` is a local homeomorphism
  gives an odd degree of the joined map on the cell (`odd_degree_joinMap_cell₀`). The chart maps
  the cell domain onto `θ₀` (`exists_chart₀_eq`).
* `Theta0.lean`: for `2n = 3m + 2e`, a reference map with these zeros and none on the diagonal or
  on the walls of `region₀` (`IsReference₀`) forces a zero of every shielded `D₄`-map
  (`exists_zero_of_isReference₀`), or of any `D₄`-map joined to the reference by an
  `IsJoinHomotopy` (`exists_zero_of_isReference₀_of_homotopy`). Both follow from the relative
  form: if the joined map of a `D₄`-map is joined to such a reference by an `IsJoinHomotopy` and
  has no zeros on the two walls `walls₀` of `θ₀`, it has odd degree on `θ₀`
  (`odd_degree_cell₀_of_isJoinHomotopy`). The perturbation off the corner and the separators of
  the walls is `exists_avoid_strata₀`; Rouché's comparison is applied at both ends.
* `JoinCount.lean`: the union `joinSkeleton n = {x₀ y₀ (x₀² − y₀²) = 0}` of the cells of dimension
  at most `2n` of the `D₄`-CW structure on the join of arXiv:1509.02959 (Theorem 3.11 there), the
  zeros `joinZeros F G` of the joined map on the join, and the top cell `cell₀ n`. With no zeros on
  `joinSkeleton n`, the number of zeros is eight times the number in `θ₀` (`ncard_joinZeros_eq`:
  the antipodal maps and the swap halve the zero set three times, `ncard_eq_two_mul_ncard_inter`);
  at zeros where the joined map is a local homeomorphism on the join, an odd degree on `θ₀` gives
  an odd number of zeros in `θ₀` (`odd_ncard_cell₀`).
* `OddOrbits.lean`: **an odd number of free orbits of zeros** (Proposition 6.5 of
  arXiv:2210.15423 and the sentence after its Proposition 6.6): for `m = 2^s`, `c = 3·2^{s−1}`,
  every `e`, and a `D₄`-map on `(S^{c+e})²` whose joined map has no zeros on `joinSkeleton`,
  finitely many zeros, and is a local homeomorphism on the join at each of them, the number of
  zeros on the join is an odd multiple of `8`; for `s ≥ 2` (`exists_odd_ncard_joinZeros`, with
  `exists_joinHomotopy_unshielded`), and for `s ≥ 1` when `F` is shielded
  (`exists_odd_ncard_joinZeros_of_isShielded`). The form with a given reference and homotopy is
  `exists_odd_ncard_joinZeros_of_isJoinHomotopy`.
* `Chart1.lean`, `Cell1.lean`: the chart `chart₁` of the cell `θ₁ = {x₀ = 0, x₁ > 0, y₀ > 0}` by
  spherical coordinates of `(x₁, y₀, y₁)`, with the walls `y₀ = 0` and `x₁ = 0` at `α = 0`,
  `α = π/2`, and modulo four on the cell (`four_dvd_degree_cell₁`): the slab over `x₁ = 0` has
  degree `0`, and the slab over `y₀ = 0` splits into four pieces of equal degree, exchanged by the
  antipodal map of `y` and the swap.
* `Slice.lean`: the graph chart `slice₁` of `region₁` on the product `sliceDom₁ n` of two unit
  balls in `Sl n = ℝ^n × ℝ^{n+1}`, the identification `crdSl` of the Walsh coordinates with `Sl n`
  for `2(n + 1) = 3m + 2e + 1`, and the reference hypotheses `IsReference₁` on the cell `θ₁`
  (regular zeros in the graph chart, degree `≡ 2 mod 4`).
* `Signs.lean`: the determinants of the antipodal maps (`det_tgtNeg`) and of the swap
  (`det_tgtSwap`) on the target, and their invariance under conjugation (`det_conj_clm`).
* `Transfer.lean`: the diffeomorphism `cellToSlice` of the cell `θ₁` onto `(−1, 1) × sliceDom₁ n`,
  `(x, y) ↦ (|x|² − |y|², x̂, ŷ)`, with inverse `sliceToCell` and Jacobian of constant sign
  (`sign_jacCell`), and the orientation transfer (`brouwerDegree_cell₁_eq`): the degree of the
  joined map on `θ₁` is a fixed sign times the degree in the graph chart, through the regular-value
  formula on both sides.
* `Theta1.lean`: for `2(n + 1) = 3m + 2e + 1` and `n + e` odd (`c` even), a reference map with
  `IsReference₁` forces a zero of every shielded `D₄`-map (`exists_zero_of_isReference₁`): the
  degree on `θ₁` is `≡ 0 mod 4` after avoidance and `≡ 2 mod 4` by the transfer. The form
  `exists_zero_of_isReference₁_of_homotopy` uses any `IsJoinHomotopy` to the reference map.
* `ExistsZero.lean`: **the `D₄` theorem** `exists_zero`: for `Admissible m c` and every `e`,
  every shielded `D₄`-map `(S^{c+e})² → U₂^{⊕m} ⊕ (ℝ^e)²` has a zero. For `m = 2^s`,
  `c = 3·2^{s−1}`, `s ≥ 1` it follows from `exists_zero_of_isReference₀` with the reference map
  `TopComb.MassPartition.exists_ref_region₀_odd` (`exists_zero_two_pow`); for `m = 2^s + 1`,
  `c = 3·2^{s−1} + 2`, `s ≥ 2` from `exists_zero_of_isReference₁` with the reference map
  `TopComb.MassPartition.exists_isReference₁` (`exists_zero_two_pow_add_one`).
* `Unshielded.lean`: every `D₄`-map has a zero for `Admissible m c` with `c ≤ 2m − 2`
  (`exists_zero_unshielded`), with the two families stated as
  `exists_zero_two_pow_unshielded` and `exists_zero_two_pow_add_one_unshielded` for `s ≥ 2`.
  The reference-map forms are `exists_zero_of_isReference₀_unshielded` and
  `exists_zero_of_isReference₁_unshielded`.

The consumers are `MassPartition/TwoHyperplanes.lean` (measures) and
`Tverberg/MultiRadonDihedral.lean` (two Radon pairs avoiding a family,
`exists_two_radonPairs_dihedral`). `Audit/Dihedral.lean` checks these results and the test-map
lemmas of `Tverberg/MultiRadon.lean` and `Tverberg/MultiRadonDihedral.lean`, and guards their
axioms; the Radon results themselves are guarded in `Audit/Tverberg.lean`.
`Audit/DihedralUnshielded.lean` checks the homotopies, fixed target, and zero results without a
sign shield. `scripts/verify-dihedral-unshielded.sh` builds their modules, runs this audit, and
replays the seven modules through `leanchecker`; `--skip-replay` runs only the build and audit.
`Audit/DihedralUnshielded.verification.log` records a run of the script with the kernel replay.
`Audit/DihedralNonfreePart.lean` checks the extension from the non-free part and the homotopy of
joins of maps on the non-free part.

## Equipartitions of masses by `k` hyperplanes

`MassPartition/Masses.lean` (namespace `TopComb.MassPartition`) states the Grünbaum–Hadwiger–Ramos
problem for `k` hyperplanes and masses (finite measures for which every affine hyperplane is null,
`IsMass`): `IsEquipartitionK` (all `2^k` open orthants `affineOrthant u a β` have the same
measure), `MassEquipartPropK j k d` and `massDelta j k = Δ(j, k)`, the least dimension in which
any `j` masses have a common equipartition. For `j ≥ 1` the property for masses is the property
`EquipartPropK` for absolutely continuous probability measures
(`massEquipartPropK_iff_equipartPropK`): a mass is the limit of its convolutions with small
uniform balls (`smoothMeasure`), and a limit of their equipartitions is an equipartition of the
mass (`exists_orthant_eq_of_equipartPropK`). Hence the bound of Mani-Levitska, Vrećica and
Živaljević (`massEquipartPropK_mlvz`), the existence and threshold property of `Δ(j, k)`
(`massEquipartPropK_massDelta`, `massEquipartPropK_iff_massDelta_le`, with
`MassEquipartPropK.mono`; `massDelta_zero` for `j = 0`), the lower bound of Avis and Ramos
`⌈j(2^k − 1)/k⌉ ≤ Δ(j, k)` (`ramosBound_le_massDelta`), `Δ(j, 1) = j` (`massDelta_one`),
`Δ(j, 2) = delta2 j` (`massDelta_two_eq_delta2`) and the values `Δ(2^t − 1, 2)`, `Δ(2^t, 2)`,
`Δ(2^t + 1, 2)` (`massDelta_two_pow_sub_one`, `massDelta_two_pow`, `massDelta_two_pow_add_one`).
These are used by `papers/1701.04955` (Theorem 2.2). `Audit/Masses.lean` checks these results and
guards their axioms.

## Reductions and the configuration space / test map scheme for `k` hyperplanes

`MassPartition/Reductions.lean` and `MassPartition/Scheme.lean` (namespace
`TopComb.MassPartition`) add to `Masses.lean` the reductions and the scheme of Section 2 of
arXiv:1502.02975 (P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Topology of the
Grünbaum–Hadwiger–Ramos hyperplane mass partition problem*).

* `Reductions.lean`: the orthants of `k` hyperplanes carry the whole mass
  (`IsMass.sum_measure_affineOrthant`, `sum_measure_orthant_of_null`); an equipartition of a
  nonzero mass on `ℝ^d` by `k` hyperplanes needs `k ≤ d` (`IsEquipartitionK.le`: the `2^k` open
  orthants are nonempty, while a nontrivial relation between the normals makes a combination of
  the `k` affine functions constant), and `k ≤ Δ(j, k)` for `j ≥ 1` (`le_massDelta`, from
  `le_ramosBound`); the reduction `Δ(j, k + 1) ≤ Δ(2j, k)` for `k ≥ 1` of Hadwiger and Ramos
  (`MassEquipartPropK.of_two_mul`, `massDelta_succ_le_two_mul`: bisect the masses by the ham
  sandwich theorem and equipartition the `2j` restrictions to the two half-spaces).
* `Scheme.lean`: the hyperoctahedral group `Wk k = (ℤ/2)^k ⋊ 𝔖_k` (a `SemidirectProduct` along
  `permAut`), its actions `wkAct` on `k`-tuples (`(β ⋊ σ) · x = ((-1)^{βᵢ} x_{σ⁻¹ i})ᵢ`) and
  `tgtAct` on `WkTarget j k = (ℝ^{(ℤ/2)^k})^j` (permuting the orthant labels), `W_k`-maps
  `IsWkMapOn S F` on a set `S ⊆ (S^d)^k` with values in `U_k^{⊕j}` (equivariance on the
  generators suffices, `IsWkMapOn.of_generators`), the equivalence of "every `W_k`-map has a zero"
  with "there is no `W_k`-map into the unit sphere" for any subspace of the target
  (`forall_exists_zero_iff_not_exists_sphere`), equivariant extension on `(S^d)^k`
  (`exists_equivariant_extension_wk`, from `Basic/AverageGroup.lean`), the test map `testMap μ` of
  `j` masses (a `W_k`-map, `isWkMapOn_testMap`; its zeros are common equipartitions and conversely,
  `exists_isEquipartitionK_of_testMap_eq_zero`, `exists_testMap_eq_zero_of_isEquipartitionK`), the
  free part `freeConfig d k = Z_{d,k}` (`x_r ≠ ±x_s`; invariant and open, and it contains the zeros
  of the test map of masses that are not all zero, `mem_freeConfig_of_testMap_eq_zero`), and the
  criterion `massEquipartPropK_of_forall_exists_zero`: if every `W_k`-map on `S` has a zero in `S`,
  then `Δ(j, k) ≤ d` (`d ≥ 1`).

These are used by `papers/1502.02975` and `papers/1509.02959`. `Audit/MassPartitionScheme.lean`
checks these results and guards their axioms.

`MassPartition/CubeTriangulation.lean` (namespace `TopComb.MassPartition`) triangulates
`Y_{d,k} = (S^d)^k` equivariantly with `Y_{d,k}^{>1}` a subcomplex (arXiv:1502.02975, Section 6).
The poset `Vee = {0 < +, 0 < −}` has the segment `[−1, 1]` as order complex; by the product
theorem for order complexes the order complex of `Q d = Vee^{d+1}` is the cube `[−1, 1]^{d+1}`
(`blk`: the point `y` goes to `(y_j(+) − y_j(−))_j`, with `y_j` the marginals), and its chains
avoiding the least element `qbot` triangulate the boundary of the cube (`qbot_notMem_supp_iff`).
`V^{d+1} ∖ 0` is the face poset of the boundary of the cross-polytope. The complex `tri d k` (chains
of `Cell d k = (Vee^{d+1})^k` with no block equal to `qbot`) is the order complex of the product of
`k` copies of it, and

* `triHomeo d k : Realization (tri d k) ≃ₜ (Fin k → Sphere d)` (`k ≥ 1`), blockwise the radial
  projection of the cube coordinates (`xi`; injective by `eq_of_sph_eq` and the product theorem,
  surjective by `xi_surj`, compact source);
* `triHomeo_pAct`, `xi_pAct`: it is `W_k`-equivariant, for `W_k` acting on `Cell d k` by `wkAct`
  (`instMulActionWkCell`; signs negate a block, permutations permute the blocks) and on vectors by
  `AKS.pAct`; `pAct_mem_tri`: the action preserves `|T|`;
* `mem_freeConfig_triHomeo_iff`, `xi_eq_or_iff`: `Z_{d,k}` is the complement of `|lcx d k|`, the
  subcomplex of chains along which two blocks agree, or are opposite, at every element (an element
  of `W_k` fixing the image fixes the point, and a chain invariant under an order automorphism is
  fixed elementwise).

`MassPartition/FreeComplex.lean` takes the faces of `T` outside `L` (`freeS d k`, invariant under
`W_k`, `smul_mem_freeS`) and maps `Z_{d,k} = |T| ∖ |L|` to the order complex `N = Δ(T ∖ L)`
(`Nerve/ComplementDual.chainCx`), the full subcomplex of the barycentric subdivision on the faces
outside `L`: `freeMap d k x = dual (freeS d k) (triHomeo⁻¹ x)` with the weights
`|σ| · max(0, min_σ p − max_{U ∖ σ} p)` of the barycentric subdivision restricted to the faces
outside `L` (`Nerve/ComplementDual.lean`: `dual_mem_realization`, `continuousOn_dual`,
`dual_pAct`). It is continuous and `W_k`-equivariant on `Z_{d,k}` (`freeMap_mem`,
`continuousOn_freeMap`, `freeMap_wkAct`).

`MassPartition/Spine.lean` (namespace `TopComb.MassPartition`) gives `N` a codimension-one
equivariant spine: `exists_spine` (`d ≥ 1`, `k ≥ 2`) retracts `N` `W_k`-equivariantly onto an
invariant subcomplex whose faces have at most `dk` vertices, by the flag collapse of
`Nerve/Collapse.lean` (`Collapse.exists_retraction_flags`). `W_k` acts freely on the faces outside
`L` (`eq_one_of_smul_eq`). A top face of `N` is a full flag of a maximal chain `c` of `T` starting
outside `D` (`Spine.DD`, the vertices with two blocks equal or opposite); it has a free facet when
its second entry lies in `D`. The measure `Spine.hsp` decreases along thin facets: exchange of
consecutive entries brings an element of `D` forward; if `c` avoids `D`, flips of `c` at the last
entry (`c` minus a non-least element lies in exactly two maximal chains, located by the rank
`Spine.rk`, the number of nonzero coordinates) change the sign of the top element at a coordinate
where its blocks `s₀`, `s₁` differ, until they agree.

`MassPartition/FreeMaps.lean` (namespace `TopComb.MassPartition`): `exists_wkMap_of_le` gives a
continuous `W_k`-map `Z_{d,k} → S(U_k^{⊕j})` for `d ≥ 1`, `k ≥ 2`, `j ≥ 1` and
`dk ≤ (2^k − 1) j`: the spine, as a simplicial complex on its vertices (`Collapse.toCx`), has a
regular action (the edge condition, `edgeCondition_toCx`: an element of `W_k` moving a face of `T`
inside a chain fixes it), and its faces have at most `dk ≤ dim U` vertices, so
`TopObstruction.exists_equivariant_ne_zero_of_subsingleton` applies with `H^{dim U}` of the orbit
complex zero for dimension reasons. Used by `papers/1502.02975` (Theorem 6.1 for
`dk ≤ (2^k − 1) j`).

`Audit/MassPartitionCubeTriangulation.lean` checks these results and guards their axioms.

`MassPartition/FreeHomology.lean` (namespace `TopComb.MassPartition`): `Y_{d,k}^{>1}` (the
complement of `freeConfig d k`) is path-connected for `d ≥ 1`, `k ≥ 3`
(`isPathConnected_compl_freeConfig`), and so are its `ε`-thickenings for `ε ≤ 1`
(`isPathConnected_thickening`; normalized straight segments `segPath` do not increase distances);
hence every compact subset of `Z_{d,k}` lies in a compact `K' ⊆ Z_{d,k}` with path-connected
complement, and `H_{dk−1}(Z_{d,k}; F) = 0` for `d ≥ 2`, `k ≥ 3` and every abelian group `F`
(`subsingleton_homology_freeOpens`, by `Cohomology/OpenCodimOne.lean`) and over every ring
(`subsingleton_homology_freeOpens_ring`).

`MassPartition/WkDeterminant.lean` (namespace `TopComb.MassPartition`): `det (wkTest j k g) = 1`
for `k ≥ 3` (`det_wkTest`): the determinant of the coordinate permutation is the sign of the
label permutation (`det_tgtLin`), the quotient by `U_k^{⊕j}` is fixed, and translations and
coordinate transpositions of `(ℤ/2)^k` are involutions with `0` and `2^{k−1}` fixed points, hence
even for `k ≥ 3` (`sign_addRight`, `sign_precomp`, `sign_labelPerm`).

`MassPartition/SpineHomology.lean` (namespace `TopComb.MassPartition`): the realization of the
spine `X` of `exists_spine` is a retract of `Z_{d,k}` (`spineIncl`, the subdivision map
`ComplementDual.eval` followed by `triHomeo`; `spineRetr`, `freeMap` followed by the spine
retraction; `spineRetr_spineIncl`), so its top homology vanishes for `d ≥ 2`, `k ≥ 3`
(`subsingleton_spine_homology`, through `Smith.relHomologyBotEquivSingular`), and
`exists_wkMap_of_le_succ` gives a continuous `W_k`-map `Z_{d,k} → S(U_k^{⊕j})` for `d ≥ 2`,
`k ≥ 3`, `j ≥ 1` and `dk ≤ (2^k − 1) j + 1`: for `dk = dim U + 1` the obstruction in
`H^{dim U}(X/W_k; ℤ)` vanishes by the mod `p` form of Lemma 6.4
(`Smith.quotient_subsingleton_homology_ge`, `Smith.subsingleton_cohomology_int_of_modP`). Used by
`papers/1502.02975` (Theorem 6.1 for `dk ≤ (2^k − 1) j + 1`, Corollary 6.2).
`Audit/MassPartitionSpineHomology.lean` checks these results and guards their axioms.

`MassPartition/FreeMapsHigher.lean` gives a continuous equivariant map into the test sphere for
`3 ≤ k ≤ d + 1` and `(d − 1)k + 1 < (2^k − 1)j` (`exists_wkMap_of_cohdim_lt`, Theorem 6.1 of
arXiv:1502.02975). The homology of `Z_{d,k}` vanishes in degrees above `(d − 1)k + 1` by
duality and the connectivity of neighbourhoods of the signed diagonals
(`Cohomology/OpenComplement.lean`, `MassPartition/DiagonalNeighborhood.lean`,
`MassPartition/FreeVanishing.lean`). The cohomological dimension claim uses finite CW type and
universal coefficients for the upper bound (`MassPartition/FreeCohomology.lean`). For the
lower bound `MassPartition/FreeNonvanishing.lean` exhibits the manifold of unit tangent tuples
(`MassPartition/TangentTuples.lean`) as a retract. The checks include `Audit/FreeMapsHigher.lean`,
`Audit/FreeCohomology.lean` and `Audit/FreeNonvanishing.lean`.

`MassPartition/Bisector.lean` treats bisecting hyperplanes of a mass in a given direction: the
hyperplane `⟪y, u⟫ = a` bisects `μ` if its two closed half-spaces have the same mass
(`IsBisector`, `halfDiff μ u a = 0`). For a mass and `u ≠ 0` a bisector exists
(`IsMass.exists_isBisector`, by the intermediate value theorem) and `bisector μ u` chooses one
(`IsMass.isBisector_bisector`). If every direction has a unique bisector (`HasUniqueBisectors`),
then `bisector μ (-u) = -bisector μ u` (`HasUniqueBisectors.bisector_neg`) and `bisector μ` is
continuous on `u ≠ 0` (`HasUniqueBisectors.continuousOn_bisector`, from the joint continuity of
`halfDiff` and its monotonicity in the offset). A mass plus a positive multiple of the standard
Gaussian has unique bisectors (`hasUniqueBisectors_add_smul_stdGaussian`), so that, by a limit of
equipartitions in `(S^d)^k`, it suffices to equipartition masses whose first mass has unique
bisectors (`massEquipartPropK_of_hasUniqueBisectors`). It is used by `papers/1502.02975`
(Propositions 7.1 and 7.3, the test map of Ramos); `Audit/Bisector.lean` checks these results and
guards their axioms.

## The join scheme and the hyperoctahedral engine for `k` hyperplanes

`TopComb/Index/Hyperoctahedral/` (namespace `TopComb.Hyperoctahedral`) holds the join
configuration space / test map scheme of Sections 2.4 and 2.5 of P. V. M. Blagojević, F. Frick,
A. Haase, G. M. Ziegler, *Hyperplane mass partitions via relative equivariant obstruction theory*
(arXiv:1509.02959), on top of `MassPartition/Scheme.lean`.

* `Join.lean`: the join `X_{d,k}` as the unit sphere `joinSphere d k` of `Amb d k = (ℝ^{d+1})^k`
  (`λᵢ = |zᵢ|²`), the join map `joinMapK F z = (λᵢ − 1/k)ᵢ ⊕ (∏ λᵢ) · F(ẑ)` (continuous,
  equivariant, with values in `W_k ⊕ U_k^{⊕j}` on the join, `continuous_joinMapK`,
  `joinMapK_wkAct`, `joinMapK_mem_joinTgtSub`; its zeros, `joinMapK_eq_zero_iff`), the Walsh
  coordinate `±μ_l(ℝ^d)` of a pair on the non-free part of the test map (`walsh_testMap_of_eq`,
  `walsh_testMap_of_eq_neg`), the straight-line homotopies without zeros on the non-free parts
  (`testMap_lineMap_ne_zero`, `joinMapK_lineMap_ne_zero`, Proposition 2.2), the criterion for the
  join (`massEquipartPropK_of_forall_exists_zero_join`, Proposition 2.1(ii)) and the relative
  criteria `massEquipartPropK_of_not_exists_homotopy`,
  `massEquipartPropK_of_not_exists_homotopy_join` (Theorem 2.3(i), (ii)), with maps into the
  unit sphere encoded as maps without zeros (`forall_exists_zero_iff_not_exists_sphere_join`).
* `Avoid.lean`: equivariant avoidance for a finite group acting linearly (`GrpAct`): a continuous
  equivariant homotopy is uniformly approximated by equivariant homotopies without zeros on
  `[0, 1] × S` for a compact free set `S` whose images under differentiable maps have dense
  complement (`GrpAct.exists_avoid`). The symmetrization is `|G|` times the group average of
  `Basic/AverageGroup.lean` (`GrpAct.sym_apply`), and the argument is the one of
  `Index/Dihedral/Avoid.lean` (`GrpAct.toSymAvoid`, `SymAvoid.exists_avoid`).
* `Collar.lean`: finite additivity of the degree (`brouwerDegree_eq_sum`) and the collar identity
  for a cell `(0, c)^N × B` with `N` walls (`CollarHypN.collar_identityN`); with pairing data for
  every wall (`WallPair`) the cell has even degree (`CollarHypN.even_brouwerDegree_cellN`).
* `Homotopy.lean`: shielded and strictly shielded maps (`IsShieldedK`, `IsStrictShieldedK`; test
  maps of probability masses are strictly shielded), the straight-line homotopy of join maps
  `joinHom` on all of `(ℝ^{d+1})^k` without zeros on the non-free part
  (`joinHom_ne_zero_of_mem_joinNonFree`), the target `YK j k = ℝ^k × U_k^{⊕j}` of dimension
  `k + j (2^k − 1)` with its `W_k`-action (`wkGrpAct`, `finrank_YK`).
* `Cell.lean`: the gap coordinates `gapK`, the linear chart `chartL ℓ (g, w) = cellSec ℓ g + w`
  of the slice of the cell `θ_{k,ℓ}` (`gapK_chartL`, `chartL_injective`, `chartL_gap`,
  `jnK_chartL`), and for each of the `k + 1` walls a pairing element of `W_{k+1}` fixing the wall,
  preserving `K`, and negating a separating functional (`pairEl_cellSec`, `pairEl_mem_KSub`,
  `sepAmb_pairEl`).
* `Reference.lean`: the slice `sliceK ℓ`, the set `thetaK ℓ = θ_{k,ℓ}` of Lemma 3.13 (the
  `(k + 1)`-tuples of unit normals in the slice ordered by their first coordinates; it is not the
  image of the cell `θ` of Example 3.12 under `zᵢ ↦ zᵢ/|zᵢ|`), and the hypotheses
  `IsReferenceK ℓ φ` on a reference map (strictly shielded, no zeros on the boundary of the
  closed cell, an odd finite number of locally injective zeros in the cell).
* `Count.lean`: the cell `cellDomK ℓ = (0, 3)^{k+1} × {w ∈ K | jnK w < 9}` of the chart; the zeros
  of the joined map of `φ` there correspond bijectively to the zeros of `φ` in `θ_{k,ℓ}`, so the
  joined map of a reference map has odd degree on the cell (`odd_brouwerDegree_joinMapY`).
* `ExistsZero.lean`: the final parity theorem: if `(k + 1) d = (2^{k+1} − 1) j + ℓ`, `j ≥ 1`, and
  `φ` is a reference map on `θ_{k,ℓ}`, then every shielded `W_{k+1}`-map has a zero
  (`exists_zero_of_isReferenceK`). The homotopy of the joined maps is made to avoid the strata of
  codimension `2` (two walls, or a wall and the hyperplane of its pairing) by
  `GrpAct.exists_avoid`, and the collar identity with the wall pairings makes the degree even.
* `TargetSigns.lean`: the determinants of the generators of `W_k` on `W_k ⊕ U_k^{⊕j}`
  (`jtActSub`, Remark 4.3 of arXiv:1509.02959): `det ε_i = 1` for `k ≥ 2`
  (`det_jtActSub_flip`), `det τ_{i,t} = −1` for `k ≥ 3` (`det_jtActSub_swap`) and `(−1)^{j+1}`
  for `k = 2` (`det_jtActSub_swap_two`).

`MassPartition/OddEquiparting.lean` combines `exists_zero_of_isReferenceK` with the reference map
of `MassPartition/MomentCurve/ReferenceK.lean`: if `(k + 1) d = (2^{k+1} − 1) j + ℓ`, `ℓ < d`,
and `numEquiparting j (k + 1) d ℓ` is odd, then any `j` masses on `ℝ^d` have a common
equipartition by `k + 1` hyperplanes (`massEquipartPropK_of_odd`); hence Theorem 1.4 of
arXiv:1509.02959 for all `k ≥ 1` (`massDelta_eq_ramosBound_of_odd`), Theorem 1.6
(`massDelta_two_three`, `massDelta_four_three`) and Corollary 1.7
(`four_le_massDelta_one_four`, `massDelta_one_four_le`, `eight_le_massDelta_two_four`,
`massDelta_two_four_le`).

`Audit/Hyperoctahedral.lean` checks these results and guards their axioms.

## Gray codes and equiparting matrices (arXiv:1509.02959)

`Combinatorics/GrayCode*.lean` (namespace `TopComb.GrayCode`) formalize Definition 1.1 and the
Gray-code counts of Section 4 of arXiv:1509.02959 (P. V. M. Blagojević, F. Frick, A. Haase,
G. M. Ziegler, *Hyperplane mass partitions via relative equivariant obstruction theory*).

* `GrayCode.lean`: binary matrices are maps `Fin n → Fin k → ZMod 2` (column, row);
  `IsGrayCode g` (`g : Fin (2^k) → Fin k → ZMod 2` bijective, consecutive columns at Hamming
  distance one), `transitions s r` (bit changes along row `r`), `concatBlocks A` and
  `transitionCount A r` for `A : Fin j → Fin (2^k) → Fin k → ZMod 2`, `IsEquipartingMatrix d ℓ A`
  (Gray code blocks, the last column of each block the first column of the next,
  `IsEquipartingCount d ℓ (transitionCount A)`: one row count `d − ℓ`, the others `d`). The
  group `Wk k` of `MassPartition/Scheme.lean` acts on bit vectors by
  `((β ⋊ σ) • c)_r = β_r + c_{σ⁻¹ r}` (`instMulActionWkBits`), hence on matrices by permuting
  and inverting rows (`transitionCount_smul`); `equipartingMatrices j k d ℓ` is the invariant
  set of equiparting matrices and `numEquiparting j k d ℓ` the number of its orbits.
* `GrayCodeCount.lean`: translation by a bit vector (`transitions_add_left`,
  `IsGrayCode.add_left`), transition counts of chained blocks (`transitionCount_eq_sum`), the
  free action (`stabilizer_eq_bot_of_surjective`) and
  `numEquiparting_mul_factorial`: `k! · N(j, k, d)` is the number of `j`-tuples of Gray codes
  from `0` (`GrayCodeFromZero k`) whose transition counts sum to one entry `d − ℓ` and the others
  `d` (`j ≥ 1`); `card_grayCodes_quotient_mul_factorial` for single codes.
* `GrayCodeEnum.lean`: a depth-first enumeration `grayPaths k` of the Gray codes from `0` as
  paths of numbers (`mem_grayPaths_iff`, `grayCodeEquivPaths`, `sum_grayCodeFromZero`), with
  their transition counts on the lists (`transitions_codeOfPath`).
* `GrayCodeTable.lean`: lists of (key, coefficient) pairs, their sorted merge and convolution
  powers `powT` (`tableSum_powT`), the histogram `grayHistogram k B` of the encoded transition
  counts (`tableSum_grayHistogram`) and `numEquiparting_eq_of_tableSum`, which reads off
  `N(j, k, d)` from a kernel computation.
* `GrayCodeValues.lean`: Lemma 4.4 (`isGrayCode_two_iff`), Lemma 4.5
  (`numEquiparting_two_zero`, `numEquiparting_two_one`), Lemma 4.7 (`card_grayCodes_three_from`,
  `exists_perm_transitions_three`, `card_grayCodes_three_quotient`, `exists_smul_eq_iff_three`),
  Proposition 4.8 (`numEquiparting_two_three`) and Enumeration 4.9 (`numEquiparting_four_three`),
  by `decide +kernel`.
* `GrayCodeCanonical.lean`: `S_k` permutes the rows of the Gray codes from `0` freely and each
  orbit contains exactly one canonical code, whose rows first become `1` in the order
  `0, 1, …, k − 1` (`IsCanonical`, `permCode`, `canonProdPermEquiv`,
  `sum_grayCodeFromZero_eq_sum_canonical`); hence `N(j, k, d)` counts the tuples with canonical
  first code (`numEquiparting_eq_card_canonical`) and is an iterated sum against the histograms of
  the canonical codes and of all codes from `0` (`numEquiparting_succ_eq_tableSum`).
* `GrayCodeFour.lean`: a depth-first search for the canonical Hamiltonian paths of the cube from
  `0` (`canonLeaves k`, `mem_canonLeaves`, `canonPath_iff_isCanonical`,
  `sum_canonical_eq_sum_canonLeaves`), the histograms `canonHist k B` and `fullHist k B`
  (`tableSum_canonHist`, `tableSum_fullHist`), with list functions written with the recursors
  (`RecList`) for the kernel.

These are used by `papers/1509.02959`, which computes the other values of Table 1 with them.
`Audit/GrayCode.lean` checks these results and guards their axioms.

## The Gaussian quadrant formula

`TopComb/Gaussian/` (namespace `TopComb.Gaussian`) proves Sheppard's quadrant formula for the
standard Gaussian `stdGaussian E` of a finite-dimensional real inner product space `E` (W. F.
Sheppard, *Phil. Trans. R. Soc. Lond. A* 192 (1899), 101–167), from Mathlib and TauCeti.

* `Marginal.lean`: linear images of `stdGaussian E`, by characteristic functions. A continuous
  linear map `T` with `⟪T x, t⟫ = ⟪x, S t⟫` for a norm-preserving `S` maps it to the standard
  Gaussian of the target (`stdGaussian_map_of_inner_eq`); `stdGaussian ℝ = gaussianReal 0 1`
  (`stdGaussian_real`); for a unit vector `u` the marginal `⟪u, x⟫` is standard normal
  (`stdGaussian_map_inner`); affine hyperplanes are null sets (`stdGaussian_setOf_inner_eq`); an
  open half-space bounded by a hyperplane through the origin has probability `1/2`
  (`measureReal_stdGaussian_setOf_inner_pos`); and an orthonormal pair `u, w` maps it to
  `stdGaussian ℂ` by `x ↦ ⟪u, x⟫ + ⟪w, x⟫ i` (`stdGaussian_map_complex_of_orthonormal`).
* `Quadrant.lean`: the argument of a standard Gaussian on `ℂ` is uniform on `(-π, π)`
  (`stdGaussian_complex_arg_preimage`, by polar coordinates). Sheppard's formula: for unit vectors
  `u` and `v`, the quadrant `{0 < ⟪u, x⟫, 0 < ⟪v, x⟫}` has probability
  `1/4 + arcsin ⟪u, v⟫ / (2π)` (`measureReal_stdGaussian_quadrant`), equivalently
  `(π - arccos ⟪u, v⟫) / (2π)` (`measureReal_stdGaussian_quadrant_arccos`). The signs of
  `⟪u, x⟫` and `⟪v, x⟫` differ with probability `arccos ⟪u, v⟫ / π`
  (`measureReal_stdGaussian_inner_mul_inner_neg`; Goemans–Williamson, *J. ACM* 42 (1995)).

`MassPartition/StandardGaussian.lean` (arXiv:2609.26723) and the formalization of arXiv:2407.02589
use the quadrant formula. `Audit/Gaussian.lean` checks these results and guards their axioms.

## Gluing and the connectivity of joins

`TopComb/Connectivity/` (namespace `TopComb`) proves the gluing lemma for connectivity, the
connectivity of joins of finite simplicial complexes and of joins of arbitrary topological spaces,
from the vendored Hurewicz theorem, TauCeti's van Kampen theorem, reduced Mayer–Vietoris sequence,
simplicial–singular comparison and algebraic and singular Künneth sequences. Connectivity is
`TopologicalSpace.IsConnBelow m X` (`X` nonempty, `π_k(X, x)` trivial for `k < m`), so
`conn X ≥ n` reads `IsConnBelow (n + 1) X` for `n ≥ -1`; `IsNConnected` forms are included where
convenient.

| Result | Lean name | File |
|---|---|---|
| Hurewicz assembly: simply connected, `H_j = 0` for `2 ≤ j ≤ n + 1` | `isConnBelow_add_two_of_homology` | `Connectivity/Bridge.lean` |
| Gluing along an open cover `X = U ∪ V` | `isConnBelow_of_isOpen_cover` | `Connectivity/Glue.lean` |
| Gluing of polyhedra of precomplexes (arXiv:2005.05251, Lemma 2.2; Björner, Lemma 10.3) | `isConnBelow_poly_sup`, `isConnBelow_poly_chain`, `isConnBelow_realization_of_sup` | `Connectivity/GlueComplex.lean` |
| Gluing along a finite cover: if every intersection of `t` pieces is `(c - t)`-connected, the union is `(c - 1)`-connected (Björner, Theorem 10.6 (ii), nerve a simplex) | `isConnBelow_poly_biSup` | `Connectivity/GlueCover.lean` |
| Cones, relabeling of polyhedra | `contractibleSpace_poly_of_isCone`, `isConnBelow_poly_relabel` | `Connectivity/Polyhedron.lean` |
| `π₀` and `π₁` of joins | `isConnBelow_one_join`, `isConnBelow_two_poly_join`, `isConnBelow_two_join_of_left` | `Connectivity/JoinLow.lean` |
| `C̃(K ∗ L) ≅ C̃(K) ⊗ C̃(L)` | `augChainsJoinIso` | `Connectivity/JoinChains.lean` |
| `conn (K ∗ L) ≥ conn K + conn L + 2` (arXiv:2005.05251, Lemma 2.1, as an inequality) | `isConnBelow_join`, `isNConnected_join`, `isConnBelow_poly_join` | `Connectivity/Join.lean` |
| Topology of the join `X ∗ Y` of spaces: maps on representatives, the cover by `{t > 0}` and `{t < 1}`, their retractions and deformations | `QuotientJoin.descend`, `QuotientJoin.descendHom`, `QuotientJoin.nearX`, `QuotientJoin.nearY`, `QuotientJoin.toX`, `QuotientJoin.toY`, `QuotientJoin.toProd`, `QuotientJoin.homX`, `QuotientJoin.homY`, `QuotientJoin.homProd`, `QuotientJoin.swap`, `QuotientJoin.map`, `QuotientJoin.congr` | `Spaces/QuotientJoinTopology.lean` |
| Simple connectivity from an open cover `A ∪ B` with paths in `B` pushed into `A` (no connectivity of `B` or `A ∩ B`) | `simplyConnectedSpace_of_cover` | `Connectivity/SimplyConnectedCover.lean` |
| `H_m(X × Y)` is the sum of `H_m(X)` and `H_m(Y)` for `1 ≤ m ≤ a + b - 1` when `X` is `IsConnBelow a` and `Y` is `IsConnBelow b` (Künneth) | `singularHomology_map_prod_add` | `Connectivity/ProductHomology.lean` |
| `π₀` and `π₁` of joins of spaces; cones are contractible | `QuotientJoin.pathConnectedSpace`, `QuotientJoin.simplyConnectedSpace_of_left`, `QuotientJoin.simplyConnectedSpace_of_right`, `QuotientJoin.contractibleSpace_cone` | `Connectivity/SpaceJoinLow.lean`, `Connectivity/SpaceJoin.lean` |
| `conn (X ∗ Y) ≥ conn X + conn Y + 2` for all topological spaces (J. Matoušek, *Using the Borsuk–Ulam Theorem*, Proposition 4.4.3; Mayer–Vietoris, Künneth, Hurewicz) | `isConnBelow_quotientJoin`, `isNConnected_quotientJoin`, `QuotientJoin.isZero_singH_quotientJoin` | `Connectivity/SpaceJoin.lean` |
| Joins of families; `conn Σ^{∗(n+1)} ≥ (n + 1) conn Σ + 2n` (step of arXiv:2005.05251, Lemma 4.1) | `iJoin`, `iJoin_bot`, `isConnBelow_iJoin`, `isConnBelow_iJoin_const` | `Connectivity/IJoin.lean` |
| A connected `1`-skeleton gives a path-connected realization | `isConnBelow_one_of_connected_graph` | `Connectivity/Join.lean` |
| Nerve theorem for connectivity (Björner), for a family `X_i` with an antipodal pairing: if every admissible `J` with `|J| ≤ c + 1` has `(c - |J|)`-connected `⋂_J X_i`, then `⋃ X_i` is `(c - 1)`-connected (arXiv:2210.11316, Theorem 13, special case) | `isConnBelow_poly_biSup_of_antiRel` | `Connectivity/NerveConn.lean` |
| Removing a piece: if `X = U ∪ V` with `U`, `V` open, and `X` and `U ∩ V` are `IsConnBelow m`, so is `U`; for polyhedra, `|A ⊔ B|` and `|A ⊓ B|` give `|A|`, and deleting a vertex whose link is `IsConnBelow m` | `isConnBelow_of_isOpen_cover_left`, `isConnBelow_poly_of_sup_left`, `isConnBelow_poly_deletion` | `Connectivity/GlueReverse.lean` |
| Björner's connectivity nerve lemma (*Nerves, fibers and homotopy groups*, Theorem 6; Lemma 14 of arXiv:2604.01510): a finite cover of a finite complex by subcomplexes with `k`-connected nerve and `(k - s + 1)`-connected nonempty `s`-fold intersections; the complex is `k`-connected | `Nerve.connGE_realization_of_nerve`, `Nerve.isConnBelow_poly_of_nerve` | `Nerve/Connectivity.lean` |
| Connectivity fiber lemma for finite posets (after Björner, Theorem 1); joins of order complexes; the boundary of a simplex on `J` is `(|J| - 3)`-connected | `Nerve.isConnBelow_orderComplex_of_fibers`, `Nerve.isConnBelow_orderComplex_union_of_lt`, `Nerve.isConnBelow_simplexBoundary` | `Nerve/Connectivity.lean` |
| Equivariant collapse onto a codimension-one subcomplex: a finite group acting on a complex with faces of at most `n + 1` vertices, freely on the top faces; if every top face has a free facet or a thin common facet (in no third top face) with a top face of smaller measure, a continuous equivariant retraction onto an invariant subcomplex with faces of at most `n` vertices; the form for full flags in the order complex `Δ(S)` (exchange of consecutive entries, change of the last entry) | `Collapse.exists_retraction`, `Collapse.exists_retraction_flags` | `Nerve/Collapse.lean` |
| Product theorem for order complexes: for a finite poset `P` and a finite nonempty `κ`, a point of `|Δ(P^κ)|` is determined by its marginals, and every family of points of `|Δ(P)|` is the family of marginals of a point of `|Δ(P^κ)|` | `ProductChains.eq_of_marg_eq`, `ProductChains.exists_marg_eq`, `ProductChains.marg_mem` | `Nerve/ProductChains.lean` |
| Signed partitions of `Fin k` without zero block (the intersection poset of the subspaces `x_s = ± x_r` of `(S^d)^k`, the type `B` partition lattice without zero block): the order complex of those other than equality is `(k − 3)`-connected (nerve-lemma half of the claim `cohdim Z_{d,k} = (d − 1)k + 1` of arXiv:1502.02975, Section 6) | `Nerve.SignedPartition.isConnBelow_orderComplex` | `Nerve/SignedPartition.lean` |
| Meshulam's theorem: if every `m` vertices of a graph have a common neighbour, its clique complex is `(⌊m/2⌋ - 1)`-connected | `isConnBelow_cliqueCx_meshulam` | `Connectivity/CliqueConn.lean` |
| Kahle's Lemma 4.2, symmetric form (arXiv:2210.11316, Lemma 12): common neighbours of admissible sets of size `≤ 2k + 1` and path-connected common links of admissible sets of size `2k` give a `k`-connected clique complex | `isConnBelow_cliqueCx_of_commonNbhd` | `Connectivity/CliqueConn.lean` |
| Induced subcomplexes of the boundary of a cross-polytope on `W` are `(⌊|W|/2⌋ - 2)`-connected (arXiv:2210.11316, Claim 14) | `isConnBelow_cliqueCx_of_adj_iff` | `Connectivity/CliqueConn.lean` |
| A connected induced graph gives a path-connected clique complex | `isConnBelow_one_cliqueCx_of_connected` | `Connectivity/CliqueConn.lean` |
| In a clique complex on `A`, a vertex dominated by a neighbour in `A` is removed by collapses | `CliqueConn.cliqueCx_collapsesTo_diff` | `Connectivity/CliqueConn.lean` |

* `Bridge.lean`: reduced homology of an `IsConnBelow (k + 1)` space vanishes in degrees `≤ k`
  (`IsConnBelow.isZero_reducedHomology`), and the Hurewicz assembly.
* `Glue.lean`: if `U`, `V` are open, `IsConnBelow (m + 1)`, and `U ∩ V` is `IsConnBelow m`, then
  `U ∪ V` is `IsConnBelow (m + 1)`: van Kampen for `m = 1`, reduced Mayer–Vietoris and Hurewicz
  for `m ≥ 2`.
* `Polyhedron.lean`: the polyhedron `poly K P` of a precomplex `P` in `|K|` (the points whose
  support is a face of `P`); `PreCx.toCx P`, the precomplex as a complex on its vertex subtype,
  and `PreCx.polyHomeomorph`.
* `GlueCover.lean`: gluing along finitely many precomplexes, by induction on their number from
  the binary lemma: the union of the first pieces meets the last one in the union of the pairwise
  intersections.
* `GlueComplex.lean`: gluing of polyhedra through TauCeti's open simplicial neighbourhoods
  `openSimplicialNeighborhood`; their deformation preserves every larger polyhedron
  (`openSimplicialNeighborhoodDeformation_mem_poly`, `nbhdHomotopyEquiv`).
* `AugChains.lean`: the augmented ordered chain complex `augChains K`, graded by the number of
  vertices with the empty face in degree `0`; its homology in degrees `n + 2` is the singular
  homology of `|K|` in degree `n + 1` (`augChainsHomologyIso`), and it vanishes in degrees `≤ a`
  when `|K|` is `IsConnBelow a` (`isZero_augChains_homology`).
* `JoinChains.lean`: with the vertices of `K` first (`sumLexOrder`), the augmented chains of
  `K ∗ L` are the tensor product of those of `K` and `L`, with the Koszul sign.
* `TensorConn.lean`: `H_n(C ⊗ D) = 0` for `1 ≤ n ≤ a + b + 1` when `H_{≤ a}(C) = 0`,
  `H_{≤ b}(D) = 0` and `D` is free (`isZero_homology_tensorObj_succ`, from the Künneth sequence).
* `JoinLow.lean`: the join is path-connected when both factors are nonempty, and simply connected
  when one factor is path-connected and the other is finite and nonempty; the proof glues cones
  over the maximal faces of the finite factor.
* `NerveConn.lean`: unions `⨆ i ∈ S, X i` of precomplexes indexed by a finite set with a
  symmetric, irreflexive, functional relation `anti` (antipodal pairs, with `X i ⊓ X j = ⊥` for
  antipodal `i`, `j`); intersections are only needed over admissible sets (no antipodal pair).
  The proof is an induction on `|S|` with the gluing lemma `isConnBelow_poly_sup`; it is the case
  of Björner's nerve theorem in which the nerve contains every admissible set of size `≤ c + 1`,
  which covers the uses in arXiv:2210.11316 (`anti` empty gives the case of a nerve containing
  the full `c`-skeleton of a simplex). The pairing axioms `NerveConn.AntiRel`, admissible sets
  `NerveConn.Adm` and the face lemmas are in the namespace `TopComb.NerveConn`.
* `CliqueConn.lean`: clique complexes `CliqueConn.cliqueCx Γ A` of a graph on a vertex set `A`,
  common neighbourhoods `CliqueConn.commonNbhd Γ W S`; the union of the closed stars of the
  vertices is the whole clique complex, and an intersection of closed stars is a cone or the clique
  complex of a common neighbourhood (`CliqueConn.biInf_star_cases`). It imports TauCeti's
  `Collapse/DominatedVertex` for `CliqueConn.cliqueCx_collapsesTo_diff`.
* `ArrangementComplement.lean` (namespace `TopComb.Arrangement`): the complement of finitely
  many affine subspaces `a i + W i` of a finite-dimensional real inner product space `F` is
  `m`-connected when `m + 2 + dim W i ≤ dim F` for every `i` (`connGE_compl_arr`), by general
  position: a map of a sphere extends over the ball avoiding the subspaces
  (`nullhomotopic_of_arrangement`), since images of differentiable maps from lower-dimensional
  spaces have dense complement.
* `Configuration.lean` (namespace `TopComb.Configuration`): the ordered configuration space
  `Conf n d` of `n` distinct points in `ℝ^d` is `(d - 2)`-connected (`connGE_conf`) and, for
  `n ≥ 2` and `d ≥ 1`, not `(d - 1)`-connected, so `conn = d - 2` (`conn_conf`); the upper bound
  from the odd direction map of the first two points.
* `DeletedProduct.lean` (namespace `TopComb.DeletedProduct`): the deleted product `DP V C` of
  `|C|`-tuples of points of the simplex on `V` with pairwise disjoint supports is
  `(|V| - |C| - 1)`-connected when `|C| ≤ |V|` (`connGE_DP`); for `TopComb.X r N N`, the deleted
  product `(Δ_N)^{×r}_Δ` is `(N - r)`-connected (`connGE_X`; Theorem 3.4 of Blagojević–Ziegler,
  arXiv:1605.07321). The proof is an induction over the vertices with open covers and
  straight-line retractions (`Homotopy/LineRetract.lean`). `Index/HomComplexConn.lean` adds the
  sharpness of the bound, the free action of the symmetric group and the case `r = 2` (a sphere).
* `GlueConnGE.lean`: the gluing lemma for open covers in the `ConnGE` form
  (`connGE_of_isOpen_cover`: `conn U, conn V ≥ c` and `conn (U ∩ V) ≥ c - 1` give `conn X ≥ c`).
* `GlueReverse.lean`: the converse direction of the gluing lemma,
  `conn U ≥ min (conn X, conn (U ∩ V))` for an open cover `X = U ∪ V`, with no hypothesis on `V`:
  `π₀` by cutting a path into pieces inside `U` or `V`, `π₁` by van Kampen
  (`TauCeti.vanKampenDesc`: the identity of `π₁(U)` and the trivial map of `π₁(V)` descend to the
  trivial group `π₁(X)`), homology by exactness of the Mayer–Vietoris sequence at
  `H_j(U) ⊞ H_j(V)` and Hurewicz. For polyhedra through the open simplicial neighbourhoods of
  `GlueComplex.lean`, and for the deletion of a vertex (the deletion meets the closed star in the
  link).
* `Nerve/Connectivity.lean` (namespace `TopComb.Nerve`): Björner's connectivity nerve lemma,
  through a connectivity fiber lemma for finite posets proved along Barmak's non-Hausdorff mapping
  cylinder (`Nerve/MappingCylinder.lean`, `Nerve/FiberLemma.lean`). `Δ(Q) ↪ Δ(B(f))` is a homotopy
  equivalence; the points of `Q` are then removed from the bottom up (keeping an upper set), each
  with link the join `Δ(f⁻¹(Q_{≤y})) ∗ Δ(Q_{>y})`, which is highly connected, so
  `GlueReverse.lean` applies. For the nerve lemma, `f` is the map `σ ↦ {i | σ ∈ U i}` of
  `Nerve/NerveLemma.lean`, and `Q_{>τ}` is the face poset of the boundary of the simplex `τ`.
* `Nerve/SignedPartition.lean` (namespace `TopComb.Nerve`): signed partitions of `Fin k`
  (flip-invariant equivalence relations on `Fin k × Bool` relating no `(s, false)`, `(s, true)`);
  the poset of those other than equality is `(k − 3)`-connected, by induction on `k` with the
  connectivity fiber lemma for the restriction to `Fin (k − 1)`: fibers over `y ≠ ⊥` are
  contractible by the zigzag `π ≤ merge y π ≥ merge y ⊥`, the fiber over `⊥` is nonempty.
  Checked in `Audit/NerveSignedPartition.lean`.
* `MassPartition/DiagonalNerve.lean` (namespace `TopComb.MassPartition`): the cover of the
  subcomplex `L` of `Y_{d,k}^{>1}` in the triangulation `tri d k` by the full subcomplexes
  `eqCx i` of the equations `x_s = ± x_r` (`Eqn k`); a face of its nerve generates a signed
  partition (`gen`, the least one containing its equations; it exists since the equations hold
  at a vertex), every signed partition other than equality holds at a vertex (`yVertex`), and
  the nerve is `(k − 3)`-connected (`isConnBelow_diagNerve`, by the fiber lemma for `gen`, whose
  fibers have a largest element); the intersections are homeomorphic to products of spheres
  (`isConnBelow_inter`; `forall_holds_iff`: an equation holds along the support of `z` iff it
  holds at `triHomeo z`), and `L` is `(k − 3)`-connected for `2 ≤ k ≤ d + 2`
  (`isConnBelow_poly_lcx`, Björner's nerve lemma). Checked in `Audit/NerveSignedPartition.lean`.
* `Nerve/Collapse.lean` (namespace `TopComb.Collapse`): elementary collapses as maps of
  barycentric coordinates (`p ↦ p − m·1_σ + |σ| m e_a`, `m = max(0, min_σ p)`, continuous on all of
  `ℝ^U`), whole orbits at once (`opush`), and the collapse of all top faces, each time through a
  top face of least measure among those left; for order complexes, the measure on full flags.
  Used by `MassPartition/Spine.lean`; checked in `Audit/MassPartitionCubeTriangulation.lean`.
* `Nerve/ComplementEval.lean` (namespace `TopComb.ComplementDual`): the subdivision map
  `eval q = Σ_σ q_σ · b(σ)` from the order complex `|Δ(S)|` to the simplex; its support is the
  largest face of the chain of `q` (`supp_eval`, `eval_mem_realization`) and `dual S` inverts it
  (`dual_eval`: the faces of the chain are the upper level sets of `eval q`, with gaps
  `q_σ / |σ|`, and other faces have gap `≤ 0`). Used by `MassPartition/SpineHomology.lean`;
  checked in `Audit/MassPartitionSpineHomology.lean`.
* `Nerve/ProductChains.lean` (namespace `TopComb.ProductChains`): the order complex of a product
  `P^κ` of a finite poset; the marginals `marg z s` of a point of `|Δ(P^κ)|` are points of `|Δ(P)|`,
  determine it (the cumulative sums `∑_{c' ≤ c} z c'` are minima of cumulative sums of marginals,
  then well-founded induction), and every family of points of `|Δ(P)|` arises (subtract the largest
  multiple of the point mass at the tuple of least elements and recurse). Used by
  `MassPartition/CubeTriangulation.lean`; checked in `Audit/MassPartitionCubeTriangulation.lean`.

The join results assume finite vertex types (`[Finite α]`); the gluing results need no
finiteness. `Audit/Connectivity.lean` checks these results and guards their axioms.
`Audit/NerveConnectivity.lean` checks the nerve and clique complex results, and
`Audit/BjornerNerve.lean` the reverse gluing lemma and Björner's connectivity nerve lemma.

## The uniform ℤ/2-invariants

`TopComb/Index/{Invariants,Height,Conn,Relations,GroupRelations,Use}.lean` give one form for each
of the ℤ/2-index, the coindex, the Stiefel–Whitney height and the connectivity, the relations
between them, and the lemmas that turn bounds into statements about maps, zeros and covers. A
ℤ/2-space is a type with `[TopologicalSpace X] [MulAction ℤˣ X]`, usually with
`[ContinuousConstSMul ℤˣ X]` and, for a free action, `[IsCancelSMul ℤˣ X]`; this is the encoding of
TauCeti's spheres and of `G`-spaces for finite groups. Equivariant maps are PaperLib's
`EquivariantMap ℤˣ X Y`. Predicates are the primary form; each invariant also has a number, which
the predicates determine.

| Invariant | Upper bound | Lower bound | Number |
|---|---|---|---|
| ℤ/2-index | `Z2.IndexLE X d` | — | `Z2.ind X : WithBot ℕ∞` (`Z2.ind_le_iff`) |
| ℤ/2-coindex | — | `Z2.CoindexGE X d` | `Z2.coind X : WithBot ℕ∞` (`Z2.le_coind_iff`) |
| height `max {h : w₁^h ≠ 0}` | `Z2.HeightLE X d` | `Z2.HeightGE X d` | `Z2.ht X : WithBot ℕ∞` (`Z2.le_ht_iff`, `Z2.ht_le_iff`) |
| connectivity | — | `ConnGE X k`, `k : ℤ` | `conn X : WithTop ℤ` (`le_conn_iff`) |

`⊥` stands for `-1` (the empty space); `conn` follows Matoušek's conventions (`-2` for the empty
space, `-1` for a nonempty space that is not path-connected).

* `Invariants.lean`: `Z2.IndexLE X d` and `Z2.CoindexGE X d` are `IndexLE` and `CoindexGE` for the
  involution `x ↦ (-1 : ℤˣ) • x`. `Z2.ofInvolution` turns an involution into an action, with the
  bridges `Z2.indexLE_ofInvolution_iff`, `Z2.coindexGE_ofInvolution_iff` and
  `Z2.ofInvolution_eq_signs` (the action of `OrbitCover.signs`). `Z2.CoindexGE.le_coind` gives the
  numerical bound without continuity of the action, and `index_le_iff_indexLE` relates the
  real-valued `index τ` to `IndexLE τ d`.
* `Height.lean`: the heights are defined through the orbit map `Z2.orbitMap X : X → X/ℤ₂`, a
  principal cover for a free continuous action on a Hausdorff space
  (`Z2.isQuotientCoveringMap_orbitMap`); every principal `ℤˣ`-cover of `X` gives the same values
  (`Z2.heightGE_iff_of_cover`, `Z2.heightLE_iff_of_cover`), in particular `OrbitCover.principal`
  for a free involution (`Z2.heightGE_ofInvolution_iff`). `Z2.HeightGE.le_ht` gives the numerical
  bound without assumptions on the action.
* `Conn.lean`: `ConnGE X k` is `IsConnBelow m X` for all `m ≤ k + 1`; bridges to `IsConnBelow`,
  `IsNConnected` and `ConnectedCover.ConnectedBelow` (`connectedBelow_succ_iff_isNConnected`:
  `ConnectedBelow X (d + 1)` is `IsNConnected d X`); homotopy invariance.

| Relation | Lean name | File |
|---|---|---|
| Borsuk–Ulam: `coind X ≤ ind X`; `ind S^d = coind S^d = ht S^d = d` | `Z2.CoindexGE.le_of_indexLE`, `Z2.coind_le_ind`, `Z2.ind_sphere`, `Z2.coind_sphere`, `Z2.ht_sphere` | `Relations.lean` |
| `coind X ≤ ht X ≤ ind X` | `Z2.CoindexGE.heightGE`, `Z2.coind_le_ht`, `Z2.IndexLE.heightLE`, `Z2.ht_le_ind` | `Relations.lean`, `Height.lean` |
| `conn X ≥ d - 1` gives `coind X ≥ d` | `ConnGE.coindexGE`, `ConnGE.heightGE` | `Relations.lean` |
| Monotonicity along equivariant maps; homotopy invariance of `conn` | `Z2.ind_le_of_equivariantMap`, `Z2.coind_le_of_equivariantMap`, `Z2.ht_le_of_equivariantMap`, `conn_congr` | `Relations.lean`, `Conn.lean` |
| `ind X`, `ht X` at most the dimension of a CW model of `X/ℤ₂` | `Z2.indexLE_of_cwModel`, `Z2.heightLE_of_cwModel` | `Relations.lean` |
| Invariant subspaces (`SubMulAction ℤˣ X`) | `Z2.ind_subMulAction_le`, `Z2.coind_subMulAction_le`, `Z2.ht_subMulAction_le` | `Relations.lean` |
| Products: `ind (X × Y) ≤ min`, `coind (X × Y) ≥ min` | `Z2.ind_prod_le`, `Z2.min_coind_le_coind_prod` | `Relations.lean` |
| Finite simplicial joins: upper index and lower coindex bounds in dimension `m + n + 1` | `Z2.indexLE_join`, `Z2.coindexGE_join` | `JoinBounds.lean` |
| Finite simplicial joins: numerical index and coindex inequalities after `WithBot.succ` | `Z2.ind_join_succ_le`, `Z2.le_coind_join_succ` | `JoinBounds.lean` |
| Box complexes of joins of graphs: `B₀(G * H)` is the join `B₀(G) * B₀(H)` (Proposition 7.3 of arXiv:2307.00299); `ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1`, `coind B₀(G * H) ≥ coind B₀(G) + coind B₀(H) + 1` (nonempty vertex sets) | `BoxComplex.joinPoint`, `BoxComplex.isQuotientMap_joinPoint`, `BoxComplex.joinPoint_eq_iff`, `BoxComplex.indexLE_completeJoin`, `BoxComplex.coindexGE_completeJoin`, `BoxComplex.ind_completeJoin_le`, `BoxComplex.le_coind_completeJoin` | `BoxComplexJoin.lean` |
| Dold: a `G`-map from a `(d - 1)`-connected free `G`-space to a free finite `G`-CW complex of dimension `m` forces `d ≤ m` | `le_of_equivariantMap_freeCells`, `isEmpty_equivariantMap_of_connGE` | `GroupRelations.lean` |
| Volovikov: no `𝔖_r`-map from a `((r - 1) D - 1)`-connected space to `W_r^{⊕D} ∖ 0`, `r` a prime power; characters of `(ℤ/p)^k` | `not_connGE_of_map_Wne`, `Volovikov.exists_common_zero_of_connGE` | `GroupRelations.lean` |
| Shellable `(k + 1)`-dimensional complexes are `k`-connected | `connGE_of_isShellable` | `GroupRelations.lean` |
| The genus of Krasnosel'skii and Schwarz is the index plus one: `g X ≤ d + 1 ↔ ind X ≤ d`, `g X = d + 1 ↔ ind X = d` (normal `X`) | `Z2.GenusLE`, `Z2.genus`, `Z2.genusLE_succ_iff`, `Z2.genus_eq_succ_iff` | `Genus.lean` |
| `ind = coind = ht = d` for boundaries of centrally symmetric convex bodies in `ℝ^{d+1}`, skeleta of cross-polytopes, `(Δ_d)^{*2}_Δ`, `Conf₂(ℝ^{d+1})`, `S^m × S^n` (`d = min(m, n)`); `n - k ≤ coind V_k(ℝ^n) ≤ ind V_k(ℝ^n) ≤ n - 1`; `ind (Δ_{2n+2}^{(n)})^{*2}_Δ ≤ 2n + 1` | `Z2.ind_eq_of_indexLE_of_coindexGE`, `Z2.symmFrontier`, `Z2.crossSkeleton`, `Z2.SimplexDeletedJoin`, `Z2.ConfTwo`, `Z2.Stiefel`, `Z2.skeletonDeletedJoin` | `Spaces.lean` |
| `ind = coind = ht = 2n + 1` for the deleted join `(Δ_{2n+2}^{(n)})^{*2}_Δ` of the self-dual skeleton (a Bier sphere): an odd map from `S^{2n+1}` by the median-centered vector `(u, 0) - med(u, 0) 𝟙` | `Z2.BierSphere.median`, `Z2.BierSphere.median_neg`, `Z2.coindexGE_skeletonDeletedJoin`, `Z2.ind_skeletonDeletedJoin`, `Z2.coind_skeletonDeletedJoin`, `Z2.ht_skeletonDeletedJoin` | `BierSphere.lean` |

For the join bounds, `K` and `L` have finite vertex types and simplicial involutions; the join
has the diagonal involution, and the invariants refer to the geometric realizations. With
`s = WithBot.succ : WithBot ℕ∞ → ℕ∞` (`-1 ↦ 0`, `n ↦ n + 1`, `∞ ↦ ∞`), the numerical forms are
`s (ind (K * L)) ≤ s (ind K) + s (ind L)` and `s (coind K) + s (coind L) ≤ s (coind (K * L))`;
they include empty factors with the convention `K * ∅ = K`. Sources: Matoušek, *Using the
Borsuk–Ulam Theorem*, Proposition 5.3.2(iii), and Proposition 3.1(3) and footnote 5 of
[arXiv:2012.15372](https://arxiv.org/abs/2012.15372).

| Use | Lean name | File |
|---|---|---|
| `coind X > ind Y` (or `ht X > ht Y`): no equivariant map `X → Y` | `Z2.isEmpty_equivariantMap_of_lt`, `Z2.isEmpty_equivariantMap_of_ind_lt_coind`, `Z2.isEmpty_equivariantMap_of_heightGE` | `Use.lean` |
| `coind X ≥ d` or `ht X ≥ d`: every odd map `X → ℝ^d` has a zero (for `coind`, from `TopComb/BorsukUlam.lean`) | `Z2.CoindexGE.exists_zero`, `Z2.HeightGE.exists_zero` | `Use.lean` |
| `coind X ≥ d` or `ht X ≥ d`: every map `X → ℝ^d` has `f x = f (-x)` | `Z2.CoindexGE.exists_eq_smul`, `Z2.HeightGE.exists_eq_smul` | `Use.lean` |
| Involution form: `CoindexGE τ d` gives `f x = f (τ x)` for every map `f : X → ℝ^d`; so does `d`-connectivity of `X` for maps to `ℝ^{d+1}` | `CoindexGE.exists_eq`, `ConnectedCover.exists_eq_of_connectedBelow` | `Sphere.lean`, `Connectivity.lean` |
| Lyusternik–Shnirelman–Borsuk: one of `d + 1` closed sets covering `X` contains an orbit | `Z2.CoindexGE.exists_mem_smul_mem`, `Z2.HeightGE.exists_mem_smul_mem` | `Use.lean` |
| `r` a prime power, `conn X ≥ (r - 1) D - 1`: every `𝔖_r`-map `X → W_r^{⊕D}` has a zero | `exists_zero_of_connGE_of_map_W` | `Use.lean` |
| `χ(G) ≥ coind B₀(G) + 1`, `χ(G) ≥ ht B₀(G) + 1` | `BoxComplex.coindexGE_succ_le_chromaticNumber`, `BoxComplex.heightGE_succ_le_chromaticNumber` | `Use.lean` |
| The involution of a flag complex (Vietoris–Rips complexes) is a continuous involution, for `Z2.ofInvolution` | `FlagComplex.action_involutive`, `FlagComplex.continuous_action` | `Use.lean` |
| `ind K^{*2}_Δ ≥ d + 1`: `K` has no embedding and no almost-embedding in `ℝ^d` (the deleted join test) | `Z2.not_isEmbedding_of_not_indexLE`, `Z2.aemb_eq_empty_of_not_indexLE`, `Z2.indexLE_complexDeletedJoin_of_mem_aemb` | `EmbeddingTest.lean` |

The heights need `X : Type`, as the mod-2 cohomology of the library does. `Audit/Invariants.lean`
checks these results and guards their axioms; `Audit/Index.lean` does so for the involution
forms.

For a finite group `G`, `Index/GIndex.lean` (namespace `TopComb.GIndex`) gives the `G`-index of
Dold and Matoušek: `EG G n` is the realization of the join of `n + 1` copies of the discrete set
`G`, with `G` acting freely on the labels, and `gIndex G X : WithBot ℕ∞` is the least `n` with a
`G`-map `X → EG G n` (`⊥` for the empty space, `⊤` if there is none). Dold's theorem in this form:
a nonempty `k`-connected `G`-space has `gIndex > k` for a nontrivial `G`
(`natCast_lt_gIndex_of_isConnBelow`, `natCast_succ_le_gIndex_of_isConnBelow`,
`natCast_lt_gIndex_of_connGE`), and `gIndex G (EG G n) = n` (`gIndex_E`). It complements the
cell form `le_of_equivariantMap_freeCells` and `isEmpty_equivariantMap_of_connGE`
(`GroupRelations.lean`). `Index/CyclicSphere.lean` (namespace `TopComb.CyclicSphere`): the unit
sphere of `ℂ^{m+1}` with a free diagonal action of `ℤ/p`, `p ≥ 2`, through units
`a j ∈ (ℤ/p)ˣ` (`diagSphere p a`), has `ℤ/p`-index `2m + 1` (`gIndex_sphereW`; the scalar
action `S (m + 1)`, the case `a j = 1`: `gIndex_sphere`), with an explicit equivariant map to
`EG (ℤ/p) (2m + 1)`. Both are
checked in `Audit/Index.lean`.

## Schwarz genus for group actions

An open slice `TopComb.GroupGenus.IsOpenSlice G V` is an open set `V` such that `x ∈ V` and
`g • x ∈ V` imply `g = 1`. `GroupGenus.GenusLE G X n` means that the translates of `n` open
slices cover `X`, and the number `GroupGenus.genus G X : ℕ∞` is the least such `n`, with `∞` when
no finite cover exists. This is the slice form of Definition 2.1 of P. V. M. Blagojević and
R. N. Karasev, *The Schwarz genus of the Stiefel manifold and counting geometric
configurations*, [arXiv:1211.5003](https://arxiv.org/abs/1211.5003); the definition as printed
(invariant open sets with equivariant maps to `G`) is `genusLE_iff_exists_invariant_cover`. The
invariant is due to A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc. Transl. (2) 55
(1966). For a finite group acting continuously on a normal space, it is the `G`-index of
`Index/GIndex.lean` plus one: `g_G(X) = ind_G(X) + 1`.

| Result | Lean name in `TopComb.GroupGenus` | Module in `TopComb.Index` |
| --- | --- | --- |
| `g_G(X) ≤ n` iff there is a cover by `n` open slices | `genus_le_iff` | `GroupGenus` |
| `g_G(X) = 0` iff `X` is empty; a nonfree action (`IsFreeAction`) has infinite genus | `genus_eq_zero_iff`, `GenusLE.isFreeAction`, `genus_eq_top_of_not_free` | `GroupGenus` |
| Monotonicity under continuous equivariant maps and invariance under equivariant homeomorphisms | `GenusLE.of_map`, `genus_le_of_map`, `genus_eq_of_homeomorph_of_smul`, `genus_eq_of_equivariantHomeomorph` | `GroupGenus`, `GroupGenusOne` |
| `g_G(X) ≤ 1` iff there is an equivariant map to the discrete group; for nonempty `X`, this is `g_G(X) = 1` | `genus_le_one_iff_exists_equivariantMap`, `genus_eq_one_iff_exists_equivariantMap` | `GroupGenusOne` |
| Definition 2.1 as printed: `g_G(X) ≤ n` iff `n` open invariant sets cover `X`, each with an equivariant map to `G` | `genusLE_iff_exists_invariant_cover` | `GroupGenusOne` |
| For a free action of a finite group on a Hausdorff space, every point lies in an open slice | `exists_isOpenSlice_mem` | `GroupGenusCompact` |
| For a finite group acting continuously on a compact Hausdorff space, `g_G(X) < ∞` iff the action is free | `exists_genusLE_of_free`, `genus_lt_top_iff_free` | `GroupGenusCompact` |
| For a finite group acting continuously on a normal space, `g_G(X) ≤ n` iff there is an equivariant map to `G^{*n}` | `genusLE_iff_exists_indexedJoin_map`, `genus_le_iff_exists_indexedJoin_map` | `GroupGenusJoin` |
| `g_G(X) ≤ n + 1` iff there is a `G`-map `X → EG G n`; `g_G(X) = WithBot.succ (ind_G X)` (finite `G`, normal `X`) | `genusLE_succ_iff_nonempty_equivariantMap`, `genus_le_succ_iff_gIndex_le`, `genus_eq_withBotSucc_gIndex`, `genus_eq_succ_iff_gIndex_eq` | `GroupGenusGIndex` |
| For `G = ℤˣ`, the predicate and number agree with the involution genus (the first gives `Z2.GenusLE.mono`, `Z2.genusLE_zero_iff` and `Z2.genus_le_iff`) | `genusLE_z2_iff`, `genus_z2` | `Genus`, `GroupGenusZ2` |
| For a normal involution space, `g_G(X) = d + 1` iff `ind X = d` | `genus_z2_le_succ_iff`, `genus_z2_eq_succ_iff` | `GroupGenusZ2` |

The definitions, monotonicity and genus-one characterization apply to arbitrary groups.
The genus-one characterization and its invariant-cover form assume a continuous action and the
discrete topology on `G`. Finite-group actions are represented by
`[MulAction G X] [ContinuousConstSMul G X]`; no topology on `G` is needed for the local slices,
the compactness or the finite-join theorems. Both the empty space and the trivial group are
included.

The join target is `(TauCeti.indexedJoin (fun _ : Fin n => G)).Realization`. A vertex is a
pair `(i, h)` with `i : Fin n` and `h : G`. Equivariance is the coordinate identity
`f(g • x)(i, h) = f(x)(i, g⁻¹ * h)`, expressing left multiplication of the group labels.
This uses the topology of the simplicial realization. In the cover-to-join direction a finite
partition of unity is averaged over `G`; the disjointness of translates keeps at most one
nonzero coordinate in each row. The paper states the characterization for paracompact spaces;
here `X` is normal, which includes every paracompact Hausdorff space, and normality supplies the
finite partition of unity. The reverse direction, from a join map to an open-slice cover, holds
for arbitrary groups and topological spaces. The case `n = 0` is included. For `n + 1` factors
the target is the space `EG G n` of the `G`-index, and the coordinate identity is equivariance
for its action (`map_smul_iff_coord`); `WithBot.succ` sends the index `⊥` of the empty space to
`0`, `n` to `n + 1` and `⊤` to `⊤`.

`Audit/GroupGenus.lean` checks the public results and guards their transitive axioms.
`scripts/verify-group-genus.sh` builds these six modules, runs the audit and replays them
through Lean's kernel; `--skip-replay` runs the build and audit only.

**Covering dimension.** `TopComb/Dimension/` (namespaces `TopComb`, `TopComb.GroupGenus`,
`TopComb.GIndex`, `TopComb.Z2`) defines the Čech–Lebesgue covering dimension and bounds the genus
of a free action of a finite group on a paracompact Hausdorff space by it, following J. Matoušek,
*Using the Borsuk–Ulam Theorem*, p. 96, footnote 2, and p. 151, footnote 3. The proof works with
invariant sets in place of sets of the orbit space: it shrinks a locally finite cover by
saturations of open slices along a locally finite cover by saturations of closed slices, each
step using the covering dimension on one closed slice, and colours the resulting cover of order
`≤ n + 1` with an invariant partition of unity. `Dimension/PaperLib.lean` shows that `CoveringDimLE`
agrees with the covering dimension `HasCoveringDimLE` of the vendored PaperLib, used for Bredon's
Section II.9 (`TransformationGroups/Classification.lean`); PaperLib's notion, with its larger API,
is the one for new library work, and `books/using-borsuk-ulam` keeps the form of Matoušek's
footnote. `Audit/Dimension.lean` guards the results.

| Result | Lean name | File |
|---|---|---|
| Covering dimension `dim X ≤ n`: every finite open cover has a finite open refinement of order `≤ n + 1`; discrete spaces have `dim = 0` | `CoveringDimLE`, `CoveringDimLE.exists_refinement`, `CoveringDimLE.mono`, `coveringDimLE_zero_of_discreteTopology` | `Dimension/Covering.lean` |
| Shrinking on a closed set meeting finitely many members of an open cover | `CoveringDimLE.exists_shrinking_on` | `Dimension/Covering.lean` |
| Shrinking an open cover along a locally finite cover, step by step (transfinite recursion) | `exists_shrinking_of_locallyFinite_steps` | `Dimension/Iteration.lean` |
| Saturations; the invariant shrinking step on a closed slice | `GroupGenus.sat`, `GroupGenus.locallyFinite_sat`, `GroupGenus.exists_invariant_step` | `Dimension/FreeAction.lean` |
| An invariant locally finite cover of order `≤ n + 1` inside saturations of slices gives `n + 1` slices | `GroupGenus.genusLE_of_invariant_cover` | `Dimension/FreeActionGenus.lean` |
| `g_G(Y) ≤ dim Y + 1` for a free action of a finite group on a paracompact Hausdorff space | `GroupGenus.genusLE_succ_of_coveringDimLE` | `Dimension/FreeActionGenus.lean` |
| `ind_G Y ≤ dim Y`, `ind Y ≤ dim Y`, and Dold's theorem for paracompact spaces | `GIndex.gIndex_le_of_coveringDimLE`, `Z2.ind_le_of_coveringDimLE`, `GIndex.isEmpty_equivariantMap_of_coveringDimLE` | `Dimension/Dold.lean` |
| `CoveringDimLE X n` agrees with the vendored PaperLib `HasCoveringDimLE X n` | `coveringDimLE_iff_hasCoveringDimLE` | `Dimension/PaperLib.lean` |

**Nerve maps and straight-line homotopies.** `Dimension/Refinement.lean` gives every open cover of
a paracompact Hausdorff space with `dim X ≤ n` a locally finite open shrinking of order `≤ n + 1`
with the same index type, shrinking along a locally finite closed cover with
`exists_shrinking_of_locallyFinite_steps`. `Nerve/PartitionNerve.lean` (namespace `TopComb.Nerve`)
defines the nerve of a partition of unity on a subset `A` as a TauCeti complex, whose faces are the
sets of indices nonzero at one point of `A` together with all singletons, and the barycentric map
`x ↦ ∑ ρ i x • e_i` into its realization, with its open stars, dimension bound and restriction to
subsets, and the simplicial vertex maps defined by open stars. `Simplicial/StraightLine.lean`
(namespace `TopComb.Simplicial`) gives continuity criteria for maps into realizations and the
straight-line homotopy between maps whose values share a closed simplex. `Dimension/NerveMap.lean`
combines them: a map from a closed subset of a space with `dim ≤ n` into a finite polyhedron
factors up to homotopy through a nerve of dimension `≤ n`, the first step of the proof of Lemma
II.9.1 of Bredon, *Introduction to Compact Transformation Groups*. `Audit/DimensionNerve.lean`
guards the results.

| Result | Lean name | File |
|---|---|---|
| Locally finite open shrinking of order `≤ n + 1` of any open cover of a paracompact Hausdorff space with `dim ≤ n` | `CoveringDimLE.exists_locallyFinite_shrinking`, `HasCoveringDimLE.exists_locallyFinite_shrinking` | `Dimension/Refinement.lean` |
| Continuity into a realization from coordinates and locally finite supports; finite complexes | `Simplicial.continuous_realization_of_eventually_support_subset`, `Simplicial.continuous_realization_of_finite_faces` | `Simplicial/StraightLine.lean` |
| Vertices whose open stars meet span a face | `Simplicial.mem_of_mem_openStarRealization`, `Simplicial.mem_of_subset_support` | `Simplicial/StraightLine.lean` |
| Straight-line homotopy between maps whose values share a closed simplex (relative to the agreement set) | `Simplicial.straightLineHomotopy`, `Simplicial.homotopicRel_of_finite_faces`, `Simplicial.homotopicRel_of_weaklyLocallyCompactSpace` | `Simplicial/StraightLine.lean` |
| Nerve of a partition of unity on a subset, its dimension bound from the order of a subordinate cover | `Nerve.partitionNerveOn`, `Nerve.partitionNerve`, `Nerve.dimension_partitionNerveOn_le`, `Nerve.dimension_partitionNerveOn_le_of_isSubordinate` | `Nerve/PartitionNerve.lean` |
| Barycentric map, its coordinates and open stars, restriction to subsets | `Nerve.partitionNerveMap`, `Nerve.partitionNerveMapOn`, `Nerve.preimage_openStarRealization_subset`, `Nerve.realizationMap_partitionNerveMapOn` | `Nerve/PartitionNerve.lean` |
| Vertex maps defined by open stars are simplicial and straight-line homotopic to the given map | `Nerve.vertexSimplicialMap`, `Nerve.vertexSimplicialMapHomotopy`, `Nerve.homotopic_vertexSimplicialMap` | `Nerve/PartitionNerve.lean` |
| Partitions of unity of order `≤ n + 1` and nerve maps of dimension `≤ n`; factorization of maps into finite complexes through a nerve up to homotopy | `exists_partitionOfUnity_card_finsupport_le`, `exists_partitionOfUnity_nerve_dimension_le`, `exists_partitionOfUnity_homotopic_vertexSimplicialMap` | `Dimension/NerveMap.lean` |

## J. Matoušek, *Using the Borsuk–Ulam Theorem*: results by number

The library results behind the numbered results of J. Matoušek, *Using the Borsuk–Ulam Theorem*
(Universitext, Springer, 2003; corrected 2nd printing 2008), by the book's numbering. The modules
are described under "Results of J. Matoušek, *Using the Borsuk–Ulam Theorem*" in the contents.
Results that the library had before are not repeated here (for example the Borsuk–Ulam theorem,
Dold's theorem, the topological Tverberg theorem and Lovász's bound,
`NeighborhoodComplex.natCast_le_chromaticNumber`).

| Book | Lean name (namespace `TopComb`) | File |
|---|---|---|
| 1.3.2 | `Simplicial.affineIndependent_iff_linearIndependent_prod_one`, `Simplicial.affineIndependent_fin_iff` | `Simplicial/Geometric.lean` |
| 1.3.6 | `Simplicial.exists_simplicialComplex_faces_simplex` | `Simplicial/Geometric.lean` |
| 1.5.3, 1.5.4 | `Simplicial.affineExtension`, `continuousOn_affineExtension`, `affineExtension_mem_space`, `injOn_affineExtension`, `exists_homeomorph_affineExtension` | `Simplicial/AffineExtension.lean` |
| 1.6.1, 1.6.2 | `Simplicial.IsGeometricRealization`, `exists_isGeometricRealization_euclidean`, `exists_isGeometricRealization_of_affineIndependent` | `Simplicial/Geometric.lean` |
| 1.6.4 | `Simplicial.affineIndependent_momentPt`; `MassPartition.card_le_of_mem_hyperplane`, `crosses_of_card_eq` | `Simplicial/Geometric.lean`, `MassPartition/MomentCurve/Crossing.lean` |
| 1.7.4 | `Simplicial.monotoneFaceSimplicialMap`, `monotoneFaceMap`, `monotoneFaceMap_faceBarycenter` | `Simplicial/MonotoneFaceMap.lean` |
| 2.1.1 (BU2b) | `BorsukUlam.not_exists_odd_on_boundary` | `BorsukUlamBall.lean` |
| 2.1.1 (LS-c, LS-o) | `BorsukUlam.exists_antipodal_mem_of_closed_cover`, `exists_antipodal_mem_of_open_cover` | `BorsukUlamLyusternikShnirelman.lean` |
| 2.3.1, 2.3.2 | `BallTriangulation`, `BallTriangulation.exists_complementary_edge`, `BallTriangulation.not_exists_crossLabeling` | `Simplicial/Tucker.lean` |
| 2.4.1 | `HemisphereTriangulation`, `SphereTriangulation`, `preimageCount`, `DegreeModTwo.even_or_odd`, `DegreeModTwo.even_of_extends`, `DegreeModTwo.odd_of_antipodal` | `Simplicial/HemisphereTriangulation.lean`, `Simplicial/DegreeModTwo.lean` |
| 3.1.2 | `Transversal.exists_bisecting_hyperplane` | `Convex/HyperplaneTransversal.lean` |
| 3.1.3 | `Transversal.exists_bisecting_hyperplane_of_generalPosition`, `InGeneralPosition`, `inGeneralPosition_of_card_hyperplane_le` | `Convex/GeneralPositionBisection.lean` |
| 3.2.1 | `Transversal.exists_rainbowPartition`, `exists_rainbowPartition_of_generalPosition`, `IsRainbowPartition` | `Convex/RainbowPartition.lean` |
| 3.2.2 | `Necklace.exists_isSplitting`, `exists_isSplitting_of_classIncr`, `IsSplitting`, `beadCount` | `Necklace/Beads.lean`, `Necklace/BeadRounding.lean` |
| 3.2.3, 6.6.1 | `Necklace.hobby_rice_measures`, `necklace_measures`, `hobby_rice_unitInterval`, `necklace_unitInterval` | `Necklace/Measures.lean` |
| 3.4.2 | `Transversal.exists_common_transversal_compact`, `exists_common_transversal_finite` | `Convex/TransversalCompact.lean` |
| 3.5.1 | `exists_gale_configuration`, `galePoint`, `galePoint_injective` | `Kneser/GaleHemisphere.lean` |
| 4.2.3, 4.2.4 | `QuotientJoin`, `IsSkewPair`, `IsSkewPair.eq_of_combination_eq`, `segmentJoin`, `exists_homeomorph_segmentJoin` | `Spaces/GeometricJoin.lean` |
| 4.4.2 | `isConnBelow_realization_iff_skeleton`, `isConnBelow_iff_of_isNConnected` | `Connectivity/Skeleton.lean` |
| 4.4.3 (CW complexes, triangulable spaces, all spaces) | `isConnBelow_quotientJoin`, `isNConnected_quotientJoin` | `Connectivity/SpaceJoin.lean` |
| 5.1.3, 6.4.1 | `exists_tverberg_partition_finset` | `Tverberg/AffineColored.lean` |
| 5.3.2(iii) | `Z2.ind_quotientJoin_succ_le`, `Z2.indexLE_quotientJoin` | `Index/QuotientJoinIndex.lean` |
| 5.3.2(v) | `Z2.ind_realization_le_of_isFreeAction`, `Z2.indexLE_realization_of_isFreeAction` | `Index/FreeComplexIndex.lean` |
| 5.3.2(v), cell complexes | `CellAction.ind_le_of_cellular` | `CellAction/GIndex.lean` |
| 5.4.1 | `Z2.DeletedProduct`, `Z2.exists_disjoint_supp_eq_of_le_ind`, `Z2.not_injective_of_le_ind` | `Index/DeletedProductTest.lean` |
| 5.5.2, 6.4.3 | `PFoldDeletedJoin.deletedJoinTwo`, `PFoldDeletedJoin.deletedJoinTwo_join` | `Index/PFoldDeletedJoin.lean` |
| 5.5.3 | `Z2.deletedJoinHomeomorph`, `Z2.deletedJoinHomeomorph_smul` | `Index/CrosspolytopeHomeomorph.lean` |
| 5.5.4 | `Z2.SelfJoin`, `Z2.EuclideanDeletedJoin`, `Z2.ind_euclideanDeletedJoin_le`, `Z2.euclideanDeletedJoinToSphere` | `Index/EuclideanDeletedJoin.lean` |
| 5.6.1, 5.6.4 | `Bier.alexanderDual`, `Bier.bierComplex`, `Bier.maximal_bierComplex_iff`, `Bier.exists_maximal_bierComplex_superset`, `Bier.card_of_maximal_bierComplex` | `Simplicial/BierComplex.lean` |
| 5.6.2 | `Bier.nonempty_homeomorph_realization_bierComplex`, `Bier.isCombinatorialSphere_bierPre`, `Bier.isCombinatorialSphere_bierPre_insert`, `Bistellar.isCombinatorialSphere_of_flip` | `Simplicial/BierBistellar.lean` |
| 5.7.1 | `Sarkaria.FacesIn`, `Sarkaria.splitMap`, `Sarkaria.splitMap_injective`, `Sarkaria.split_smul`, `Sarkaria.splitEquivariantMap` | `Index/SarkariaInequality.lean` |
| 5.7.2 | `Sarkaria.polyhedron`, `Sarkaria.succ_ind_le_add` | `Index/SarkariaInequality.lean` |
| 5.8.1 | `Sarkaria.deletedJoinCx`, `Sarkaria.deletedJoinSub`, `Sarkaria.colorMap`, `Sarkaria.succ_ind_complement_le_chromaticNumber` | `Kneser/SarkariaIndex.lean` |
| 5.8.2 | `Sarkaria.natCast_le_succ_ind_add_chromaticNumber`, `Sarkaria.aemb_eq_empty_of_add_chromaticNumber_le`, `Sarkaria.exists_disjoint_eq_of_add_chromaticNumber_le` | `Kneser/SarkariaIndex.lean` |
| 5.9.1–5.9.3 | `Lovasz.boxComplex`, `Lovasz.succ_ind_boxComplex_top_add_one_le`, `Lovasz.succ_ind_boxComplex_add_one_le_chromaticNumber`, `Lovasz.isEmpty_hom_of_ind_lt` | `Index/BoxComplexB.lean` |
| 5.9.5 | `Lovasz.lovaszComplex`, `Lovasz.exists_deformationRetraction_neighborhoodPre`, `Lovasz.lovaszBoxMap`, `Lovasz.ind_lovaszComplex_le` | `Index/LovaszComplex.lean` |
| 5.9.6 | `mycielskiGraph`, `Mycielski.nonempty_homotopyEquiv_suspension`, `Mycielski.isStronglyCollapsible_offApex`, `Mycielski.link_none_eq` | `Nerve/MycielskiSuspension.lean` |
| 6.1.3 | `isFreeAction_iff_of_prime_card`, `isFreeAction_zmod_iff` | `GroupTheory/PrimeCyclicFree.lean` |
| 6.2.2 | `GIndex.exists_equivariant_carrier`, `GIndex.nonempty_equivariantMap_of_isConnBelow` | `Index/GIndexExtension.lean` |
| 6.2.4(ii), (iv), (v), 6.2.5 | `GIndex.IsSimplicialEnG`, `GIndex.gIndex_le_of_dimension_le`, `GIndex.natCast_le_gIndex_of_isConnBelow`, `GIndex.IsSimplicialEnG.gIndex_eq`, `GIndex.IsSimplicialEnG.isEmpty_equivariantMap_succ` | `Index/GIndexBounds.lean` |
| 5.3.2(v), 6.2.4(v), 6.2.6, paracompact spaces | `Z2.ind_le_of_coveringDimLE`, `GIndex.gIndex_le_of_coveringDimLE`, `GIndex.isEmpty_equivariantMap_of_coveringDimLE`, `CoveringDimLE` | `Dimension/Dold.lean`, `Dimension/Covering.lean` |
| 6.2.2, 6.2.4(ii), (v), 6.2.5, 6.2.6, cell complexes | `CellAction.nonempty_equivariantMap_of_cellular`, `CellAction.gIndex_le_of_cellular`, `CellAction.isEmpty_equivariantMap_of_cellular`, `CellAction.IsCellEnG`, `CellAction.IsCellEnG.gIndex_eq`, `CellAction.IsCellEnG.nonempty_equivariantMap`, `CellAction.IsCellEnG.isEmpty_equivariantMap_of_isConnBelow` | `CellAction/GIndex.lean` |
| 6.2.4(iii) | `GIndex.gIndex_quotientJoin_le`, `GIndex.succ_gIndex_join_le`, `GIndex.nonempty_equivariantMap_of_joinQuotient` | `Index/GIndexJoin.lean` |
| 6.2.4(vi) | `Sarkaria.succ_gIndex_le_add` | `Index/GIndexJoin.lean` |
| 6.3.2 (first inequality), 6.3.3 | `CyclicIndex.DeletedProduct`, `CyclicIndex.gIndex_deletedProduct_le`, `CyclicIndex.exists_forall_smul_eq` | `Prime/DeletedProductIndex.lean` |
| 6.3.2 (second inequality) | `PFoldJoin.Join`, `PFoldJoin.DeletedJoin`, `PFoldJoin.toDeletedProduct`, `PFoldJoin.gIndex_deletedJoin_le` | `Index/PFoldSpaceJoin.lean` |
| 6.4.4 | `PFoldDeletedJoin.deletedJoinTwo_top_eq_E`, `PFoldDeletedJoin.gIndex_deletedJoinTwo_top` | `Index/PFoldDeletedJoin.lean` |
| 6.5.1 | `ManyTverberg.cycleCx`, `ManyTverberg.joinCx`, `ManyTverberg.rowMap`, `ManyTverberg.exists_good_inL`, `ManyTverberg.le_card_good`, `ManyTverberg.card_good_le`, `ManyTverberg.many_tverberg_partitions` | `Tverberg/ManyPartitions.lean` |
| 6.7.1 | `PFoldPoints.exists_testCoord_eq`, `PFoldPoints.exists_disjoint_eq_of_le_gIndex`, `PFoldPoints.deletedJoinSubP`, `PFoldPoints.exists_disjoint_eq_of_le_gIndex_polyhedron` | `Index/PFoldPoints.lean` |
| 6.7.2 | `KneserHypergraph.targetCx`, `KneserHypergraph.gIndex_targetCx_le`, `KneserHypergraph.colorEquivariantMap`, `KneserHypergraph.succ_gIndex_complement_le`, `KneserHypergraph.le_orderOf_zmod` | `Index/KneserHypergraphIndex.lean` |
| 6.7.3 (both parts) | `KneserHypergraph.exists_disjoint_eq_of_familyColorable` | `Index/KneserHypergraphIndex.lean` |
| 6.8.1 | `colored_tverberg_affine` (with `t = 2r − 2`), `exists_rainbow_completion` | `Tverberg/AffineColored.lean` |

## Transformation groups (T. tom Dieck, *Transformation Groups*), Chapter III

The library results behind Chapter III of T. tom Dieck, *Transformation Groups* (de Gruyter
Studies in Mathematics 8, 1987), stated in the book's form by the package
`books/transformation-groups`; the Lean names here carry no book numbers. Namespace `TopComb`.
The audits include `Audit/BorelCohomologyBasics.lean`, `Audit/BorelCohomologyPairsRings.lean`,
`Audit/PGroupTrivialFiltration.lean`, `Audit/BorelThomGysin.lean`, `Audit/BorelLocalization.lean`,
`Audit/MappingTorus.lean` and `Audit/BorelCyclicDegrees.lean`.

* `Cohomology/BorelBasics.lean`: for the Borel construction `X_G = EG ×_G X` of a discrete group
  (vendored PaperLib), the change-of-group maps `X_H → X_G` and their composition
  (`borelChangeMap`, `borelChangeMap_comp`), the induced maps on Borel cohomology
  (`borelCohomologyChange`, `borelCohomologyChange_comp`) and their compatibility with the
  `H*(BG)`-module structure (`borelCohomologyChange_borelCupAction`); `H*(B; k) ≅ H*_G(X; k)` for
  a free action with quotient covering map `X → B` and a field `k`
  (`bijective_borelCohomology_of_quotientCovering`); `j ∘ l_g ≃ j` for the fibre inclusion
  `j : X → X_G` (`borelFiberIncl_comp_smul_homotopic`), so `G` acts trivially on `H*(X)` when `j*`
  is surjective (`singularCohomologyMap_smulMap_eq_id_of_surjective`); right inverses of
  surjections onto projective modules (`exists_rightInverse_of_surjective_projective`).
* `Cohomology/CyclicClassifyingSpace.lean`: `H⁰(BG; M) ≅ M`
  (`classifyingSpaceSingularCohomologyZeroLinearEquiv`); for finite cyclic `G` of order `m`, the
  reduced cohomology `H̃*(BG; M)` vanishes iff multiplication by `m` is bijective on `M`
  (`subsingleton_classifyingSpace_singularCohomology_pos_iff`, with the odd and even halves);
  `Hⁱ(Bℤ/p; 𝔽_p) ≅ 𝔽_p` for all `i` (`nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod`,
  `finrank_classifyingSpace_singularCohomology_zmod`).
* `Cohomology/BorelPairs.lean`: the Borel construction `A_G` of a `G`-invariant subset `A ⊆ Y` is
  a subspace of `Y_G` (`isEmbedding_borelMap_subMulActionIncl`), the pair `(Y_G, A_G)`
  (`borelPair`) and the exact sequence `⋯ → Hⁿ_G(Y, A) → Hⁿ_G(Y) → Hⁿ_G(A) → Hⁿ⁺¹_G(Y, A) → ⋯`
  (`borelPair_exact_space`, `borelPair_exact_subspace`, `borelPair_exact_relative`).
* `Cohomology/BorelTrivialAction.lean`: for a finite group acting trivially on `X` and a field
  `k`, the Künneth map `⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)` is bijective
  (`bijective_borelTrivialKunneth`); for `G = ℤ/p`, `dim Hⁿ_G(X; 𝔽_p) = ∑_{i ≤ n} dim Hⁱ(X; 𝔽_p)`
  (`finrank_borelCohomology_trivial_zmod`).
* `Cohomology/CyclicCohomologyRing.lean`: the ring `H*(Bℤ/p; 𝔽_p)`: `t ⌣ −` is bijective for
  nonzero `t ∈ H²` (`CyclicCohomologyRing.bijective_cup_of_ne_zero_two`), `H²ⁱ` is spanned by
  `tⁱ` and `H²ⁱ⁺¹` by `tⁱ ⌣ s`, with `s ⌣ s = 0` for `p` odd (`exists_smul_tPow`,
  `exists_smul_tPow_cup`, `cup_self_eq_zero_of_odd`), and `Hⁿ(Bℤ/2; 𝔽₂)` is spanned by `sⁿ`
  (`exists_smul_sPow`).
* `Cohomology/QuaternionSphere.lean`: the generalized quaternion group `Q(4n)` embeds into the unit
  quaternions, `a 1 ↦ e^{2πi/2n}`, `xa 0 ↦ j` (`QuaternionSphere.toUnitary`,
  `toUnitary_injective`), so it acts freely on `S³` (`toUnitary_mul_eq_self`).
* `Cohomology/RotationCircle.lean`: `ℤ/m` acting freely on the unit circle by `m`-th roots of
  unity (`RotationCircle`); for a locally compact Hausdorff `ℤ/m`-space `X`, the orbit map of
  `X × S¹` is a quotient covering map and `H*_G(X × S¹; k) ≅ H*((X × S¹)/G; k)`
  (`RotationCircle.bijective_borelCohomology_prod`).
* `Cohomology/MappingTorus.lean` uses two open strips and Mayer–Vietoris to bound the
  cohomological dimension of a mapping torus by that of its fibre plus one
  (`MappingTorus.Presentation.isZero_succ`).
* `Cohomology/RotationQuotient.lean` (III(4.6)) presents `(X × S¹)/(ℤ/m)` as a mapping torus.
  If `Hⁱ(X)` vanishes for `i > n`, the quotient's cohomology vanishes for `i > n + 1`
  (`RotationCircle.vanishing_orbit`). For the full circle action the quotient is homeomorphic
  to `X` (`diagonalOrbitHomeomorph`).
* `Cohomology/LocalizationColimit.lean`: localization commutes with direct limits: for a directed
  system of modules `Gᵢ`, `lim S⁻¹Gᵢ → S⁻¹(lim Gᵢ)` is bijective
  (`bijective_localizedModuleDirectLimitMap`).
* `Cohomology/FieldDirectedUnion.lean`: over a field `k`, compatible classes on the members of a
  compact-absorbing filtered diagram of pairs, or of spaces, extend uniquely to the apex, in every
  degree and for every `k`-module of values
  (`existsUnique_singularCohomology_of_directedUnion_field`,
  `existsUnique_singularCohomology_of_directedUnion_field'`).
* `Cohomology/ThomArbitraryBase.lean`: if `a ↦ π^*a ⌣ u` is bijective over every finite union of
  members of an open cover of the base, it is bijective over the base, field coefficients
  (`bijective_pullbackCup_of_iUnion_field`); hence **the Thom isomorphism over an arbitrary base**
  for a real vector bundle of rank `≥ 2` and a Thom class with coefficients in a field
  (`IsThomClass.bijective_thomMap_of_field`).
* `Cohomology/BorelVectorBundle.lean`: `EG × X → X_G` is a quotient covering map
  (`isQuotientCoveringMap_borelMk`); for a linear action of `G` on a finite-dimensional complex
  vector space `V`, the associated vector bundle over `X_G` (`borelCore`) has total space
  homeomorphic to the Borel construction of `V × X` over `X_G` (`borelTotalHomeomorph`), so
  `((V × X)_G, (V₀ × X)_G)` is its Thom pair (`borelThomPairIso`); it has a Thom class
  (`exists_isThomClass_borelCore`, complex orientation) and the Thom isomorphism
  `Hᵖ_G(X; M) ≅ Hᵖ⁺²ⁿ_G(V × X, V₀ × X; M)` holds over a field (`exists_bijective_borelThom`).
* `Cohomology/BorelGysin.lean`: the zero section is a homotopy inverse of `(V × X)_G → X_G`
  (`borelZero_borelProj`, `borelProj_borelZero`); the Euler class `borelEuler`, the Gysin map
  `borelGysinMap`, and exactness of the Gysin sequence
  `Hᵖ_G(X) → Hᵖ⁺ʳ_G(X) → Hᵖ⁺ʳ_G(V₀ × X) → Hᵖ⁺¹_G(X)` at its three terms
  (`exact_borelEulerCup_borelGysinRestrict`, `exact_borelGysinRestrict_borelGysinMap`,
  `exact_borelGysinMap_borelEulerCup`).
* `Cohomology/LerayHirschCover.lean`: the Leray–Hirsch map `(a_{p,q,i}) ↦ ∑ π^*a_{p,q,i} ⌣ c p i`
  of a family of relative classes in different degrees (`pairLerayHirsch`); the Mayer–Vietoris
  step for it, by the five lemma on the two Mayer–Vietoris sequences
  (`bijective_pairLerayHirsch_union`, `bijective_lerayHirschRestrict_union`), the induction over
  finite unions (`bijective_lerayHirschRestrict_biUnion`), and over a field **the Leray–Hirsch
  theorem over an arbitrary base** from bijectivity over the open subsets of the members of an open
  cover (`bijective_pairLerayHirsch_of_isOpenCover_field`).
* `Cohomology/LerayHirschProduct.lean`: the absolute Leray–Hirsch map (`absLerayHirsch`), the
  product case from TauCeti's `lerayHirschProdOfClasses_bijective`
  (`bijective_absLerayHirsch_prod`), and the Leray–Hirsch theorem for a map that is a product over
  the members of an open cover, field coefficients (`bijective_absLerayHirsch_of_localProduct`).
* `Cohomology/BorelLerayHirsch.lean`: `X_G → BG` is a product over the sheets of `EG → BG`
  (`borelChartHomeomorph`, `borelChartBaseHomeomorph`); the Leray–Hirsch theorem for `X_G → BG`
  with field coefficients (`bijective_borelLerayHirsch`) and in the tensor form
  `⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) ≅ Hⁿ_G(X; k)` for a cohomology extension of the fibre
  (`bijective_borelLerayHirschTensor`).
* `Cohomology/BorelInduction.lean`: Cartan–Borel for a contractible free space
  (`isWeakHomotopyEquivalence_quotientProj`); `EG` with the action restricted to a subgroup `K` is a
  model of `EK` in cohomology with field coefficients (`bijective_borelSubgroupModelMap`, through
  `EG ×_K (EK × X)` and `balancedProductSwap`); the canonical homeomorphism
  `EG ×_K X ≅ EG ×_G (G ×_K X)` (`borelInductionHomeomorph`) and **induction**
  `H*_G(G ×_K X; k) ≅ H*_K(X; k)` (`bijective_borelInduction`), a module map over
  `H*(BG) → H*(BK)` (`borelInduction_borelCupAction`).
* `Cohomology/BorelLocalization.lean`: for two classes vanishing on the members of an open cover
  `{U, V}`, the cup product vanishes, in arbitrary degrees and coefficients
  (`singularCup_eq_zero_of_union`); a class `f^*c ⌣ z` over an open embedding `f` extends when `c`
  vanishes on an open set covering the rest (`exists_singularCohomologyMap_eq_singularCup`,
  Mayer–Vietoris); multiplicative sets of homogeneous classes of `H*(BG; k)` (`BorelClass`,
  `IsMultiplicative`, the powers of a class `BorelClass.Powers`), the family `𝔉(S)`
  (`borelFamily`), spaces of finite `S`-type for finite covers (`IsFiniteSType`), the `S`-torsion
  of their Borel cohomology (`exists_mem_vanishesOn`, `exists_mem_borelCupAction_eq_zero`),
  tautness in absolute form (`IsBorelTaut`) and **the localization theorem**
  `S⁻¹H*_G(X) ≅ S⁻¹H*_G(A)`, stated elementwise (`borelLocalization`, `IsBorelLocalIso`).
* [`BorelNumerable.lean`](TopComb/Cohomology/BorelNumerable.lean) proves finite `S`-type from bounded-order numerable covers
  using Ostrand's disjoint families. [`BorelOrbitSlice.lean`](TopComb/Cohomology/BorelOrbitSlice.lean) and [`BorelFinitistic.lean`](TopComb/Cohomology/BorelFinitistic.lean)
  give localization for finitistic paracompact Hausdorff spaces and finite group
  actions. For a closed taut subset it suffices to impose the orbit condition
  on its complement (`borelLocalization_of_finitistic`). The proof uses the
  neighbourhood form `borelLocalization_of_openCover` in `BorelLocalization.lean`.
* [`BorelCofibration.lean`](TopComb/Cohomology/BorelCofibration.lean) derives Borel tautness from homotopy extension. In
  [`GCW/BorelCellCover.lean`](TopComb/GCW/BorelCellCover.lean) and [`GCW/BorelCellLocalization.lean`](TopComb/GCW/BorelCellLocalization.lean) the open cell coordinates
  and retractions to skeleta prove III(3.8) for relative complexes of bounded
  dimension with discrete acting group and finitely many target orbits.
  [`BorelEulerObstruction.lean`](TopComb/Cohomology/BorelEulerObstruction.lean) proves the complex representation case of III(3.10).
* [`ElementaryCharacters.lean`](TopComb/Cohomology/ElementaryCharacters.lean) identifies the character denominators for a subgroup
  `H` of a finite elementary abelian group. [`ElementaryFixed.lean`](TopComb/Cohomology/ElementaryFixed.lean) proves subgroup
  localization and detects fixed points by injectivity on cohomology. The
  comparison theorem of [`PairLocalization.lean`](TopComb/Cohomology/PairLocalization.lean) and [`PairComparison.lean`](TopComb/Cohomology/PairComparison.lean) uses the
  relative cup product and the signed boundary formula. [`BorelExcision.lean`](TopComb/Cohomology/BorelExcision.lean) proves
  III(3.7), and [`ElementaryRelative.lean`](TopComb/Cohomology/ElementaryRelative.lean) and [`GCW/BorelFixedCells.lean`](TopComb/GCW/BorelFixedCells.lean) give III(4.36)
  for pairs, including bounded-dimensional equivariant CW complexes.
  See [`Audit/BorelCofibration.lean`](Audit/BorelCofibration.lean) and [`Audit/ElementaryLocalization.lean`](Audit/ElementaryLocalization.lean).
* [`CircleBorel.lean`](TopComb/Cohomology/CircleBorel.lean) and [`CircleBorelModel.lean`](TopComb/Cohomology/CircleBorelModel.lean) prove the parity bound in III(4.18)
  for the diagonal Milnor circle construction. The associated complex line
  gives the bound by induction in the Thom sequence. [`CircleBorelInvariants.lean`](TopComb/Cohomology/CircleBorelInvariants.lean)
  identifies the invariant and ordinary upper bounds. See [`Audit/CircleBorel.lean`](Audit/CircleBorel.lean).
* [`CircleRelativeLinear.lean`](TopComb/Cohomology/CircleRelativeLinear.lean)
  and [`CircleRelativeLadder.lean`](TopComb/Cohomology/CircleRelativeLadder.lean)
  bound kernels and cokernels in two long exact sequences. Applying this to
  the [Thom pairs](TopComb/Cohomology/CircleRelativeThom.lean) of a
  [principal circle bundle and its restriction](TopComb/Cohomology/CircleRelativePrincipal.lean)
  proves III(4.18) for [Borel pairs](TopComb/Cohomology/CircleRelativeBorel.lean),
  including the [invariant term](TopComb/Cohomology/CircleRelativeInvariants.lean).
  [`CircleRelativeSplitting.lean`](TopComb/Cohomology/CircleRelativeSplitting.lean)
  and [`CircleRelativeSplitThom.lean`](TopComb/Cohomology/CircleRelativeSplitThom.lean)
  transport compatible splittings to relative groups. This gives III(4.19) for
  [trivial circle actions](TopComb/Cohomology/CircleRelativeTrivial.lean) and
  [fixed pairs](TopComb/Cohomology/CircleRelativeFixed.lean).
  See [`Audit/CircleRelative.lean`](Audit/CircleRelative.lean).
* `Cohomology/BorelLocalizationCyclic.lean`: for `ℤ/p`, `𝔽_p` coefficients and `S` the powers
  of a nonzero `t ∈ H²(Bℤ/p; 𝔽_p)`, `𝔉(S)` is the trivial subgroup (`borelFamily_powers_zmod`),
  so the localization theorem applies to the fixed point set
  (`borelLocalization_fixedPoints_zmod`).
* `Cohomology/BorelCyclicDegrees.lean` (III(4.7)) uses cochains on the cyclic cover
  `EG × X → X_G` for `G = ℤ/p`. If `Hⁱ(X; 𝔽_p)` vanishes above degree `n`, multiplication by
  any nonzero `t ∈ H²(BG; 𝔽_p)` on `Hʳ_G(X; 𝔽_p)` is surjective for `r ≥ n` and bijective
  for `r > n` (`BorelCyclicDegrees.high_degree`).
* `Cohomology/BorelCyclicLocalization.lean` (III(4.8)–(4.9)) realizes localization in degree `r`
  as the direct limit under multiplication by `t`. The same bounds apply to localization
  (`high_degree_localization`) and, for Hausdorff `X` with `X^G` taut and its complement of
  finite `S`-type, to restriction to `X^G` (`high_degree_fixed`).
* `Cohomology/BorelSpecialization.lean` defines the multiplicative evaluation on total
  cohomology of `Bℤ/p` and its extension to the localization. For singular cohomology over
  `𝔽_p`, `BorelSpecializationBaseChange.lean` gives the balancing relations and the
  restriction isomorphism after specialization. `BorelSpecializationFixed.lean` identifies
  the result with total cohomology of the fixed set. `BorelCyclicDimension.lean` gives
  the dimension bound, equivalences for equality and Leray–Hirsch isomorphisms.
  See `Audit/BorelSpecialization.lean` for III(4.10)–(4.17) and (4.20).
* `Cohomology/BorelGradedLerayHirsch.lean`, `BorelGradedNaturality.lean`,
  `BorelGradedSpecialization.lean`, `BorelInvariantCollapse.lean`,
  `BorelInvariantDifferentials.lean`, `BorelInvariantDimension.lean`,
  `BorelInvariantPageCohomology.lean`, and `BorelInvariantPages.lean` give graded naturality of
  specialization, both inequalities through invariant cohomology and a collapse criterion via
  the pages of the periodic cyclic double complex in III(4.15)–(4.17) and (4.20). See
  `Audit/BorelInvariants.lean`.
* `Cohomology/BorelEulerReduced.lean`, `BorelEulerSphere.lean`, `BorelEulerClass.lean` and
  `BorelEulerCone.lean` construct Thom and Euler classes for prime-order cyclic actions on
  mod `p` cohomology spheres, both in reduced Borel cohomology and on the fibrewise cone pair.
  The formula `deg(f^G) e(Y) = deg(f) e(X)` relates the two degrees even for a fixed
  zero-sphere. `BorelEulerTransgression.lean`, `BorelEulerUniversal.lean`, `BorelEulerFree.lean`
  and `BorelEulerCompact.lean` treat the empty fixed sphere by transgression in the periodic
  cyclic resolution and prove nonvanishing of the degree for targets of finite `S`-type,
  including compact Hausdorff targets without fixed points. See `Audit/BorelEuler.lean`
  for III(4.24)–(4.29).
* `Cech/CyclicSquare.lean` gives the Euler characteristic congruence modulo `p²` for
  the order `p` subgroup of a cyclic group of order `p²` and the parity assertion of
  III(4.31). `Cech/SemifreePGroup.lean` proves that the fixed set of a semifree action
  of `ℤ/p × ℤ/p` on a finitistic mod `p` Čech cohomology sphere has the same cohomology
  dimension as the sphere (III(4.41)).
* [`Cohomology/QuaternionCenter.lean`](TopComb/Cohomology/QuaternionCenter.lean)
  reduces the dimension calculation for quaternion two-groups to a subgroup of order eight.
  [`QuaternionOperators.lean`](TopComb/Cohomology/QuaternionOperators.lean),
  [`QuaternionCocycles.lean`](TopComb/Cohomology/QuaternionCocycles.lean),
  [`QuaternionRelative.lean`](TopComb/Cohomology/QuaternionRelative.lean),
  [`QuaternionStaircase.lean`](TopComb/Cohomology/QuaternionStaircase.lean) and
  [`QuaternionCentral.lean`](TopComb/Cohomology/QuaternionCentral.lean) compare the
  four-periodic cochain operators with those of the central involution and lift relative
  cocycles to the Borel construction.
* [`QuaternionSphereAction.lean`](TopComb/Cohomology/QuaternionSphereAction.lean),
  [`QuaternionFinitistic.lean`](TopComb/Cohomology/QuaternionFinitistic.lean) and
  [`QuaternionLocalization.lean`](TopComb/Cohomology/QuaternionLocalization.lean)
  prove `4 ∣ n − r` for a finitistic mod-two cohomology sphere of dimension `n` with
  Borel-taut central fixed sphere of dimension `r`, and `4 ∣ n + 1` for an empty fixed set
  (`quaternion_gap`, `quaternion_empty`).
  [`QuaternionPairs.lean`](TopComb/Cohomology/QuaternionPairs.lean) extends localization
  at a degree-four class to closed invariant pairs with Borel-taut central fixed sets.
* [`QuaternionSpecialization.lean`](TopComb/Cohomology/QuaternionSpecialization.lean),
  [`QuaternionEvaluation.lean`](TopComb/Cohomology/QuaternionEvaluation.lean) and
  [`QuaternionGrading.lean`](TopComb/Cohomology/QuaternionGrading.lean) identify the
  specialization with cohomology of the central fixed space, graded modulo four, given
  degreewise finite-dimensional cohomology and a cohomology extension of the fibre
  (`gradedFixedEquiv`).
  [`QuaternionCoefficients.lean`](TopComb/Cohomology/QuaternionCoefficients.lean)
  constructs the evaluation from rank one in degree zero, four-periodicity and nilpotence
  outside degrees divisible by four. See [`Audit/QuaternionAction.lean`](Audit/QuaternionAction.lean)
  for III(4.32)–(4.34).
* [`Cohomology/BorelFormulaDimension.lean`](TopComb/Cohomology/BorelFormulaDimension.lean)
  defines the mod `p` Čech fixed sphere dimension, with value `−1` for the empty set.
  [`BorelFormulaFactors.lean`](TopComb/Cohomology/BorelFormulaFactors.lean),
  [`BorelFormulaHyperplanes.lean`](TopComb/Cohomology/BorelFormulaHyperplanes.lean) and
  [`BorelFormulaCharacters.lean`](TopComb/Cohomology/BorelFormulaCharacters.lean)
  identify the same localization denominators in products of linear forms and cup
  products of character classes for elementary abelian groups.
* [`BorelFormulaExterior.lean`](TopComb/Cohomology/BorelFormulaExterior.lean) and
  [`BorelFormulaLocal.lean`](TopComb/Cohomology/BorelFormulaLocal.lean) recover Euler
  multiplicities from localized quotients in the polynomial–exterior algebra
  (`Comparison.formula`). [`BorelFormulaGysin.lean`](TopComb/Cohomology/BorelFormulaGysin.lean)
  and [`BorelFormulaRestriction.lean`](TopComb/Cohomology/BorelFormulaRestriction.lean)
  deduce the degree sum by singular Borel localization for finitistic spaces with taut
  fixed sets, a graded polynomial projection and principal Euler ideals. Matching Euler
  degrees with dimension drops gives `n − r = ∑ H, (n(H) − r)` (`DimensionFormula.integer`).
* [`BorelFormulaTorus.lean`](TopComb/Cohomology/BorelFormulaTorus.lean) encodes the
  codimension-one fixed dimensions of a rational Čech sphere by a product of weight forms
  for torus actions with finitistic subtorus orbit spaces, finitely many isotropy groups
  and no stationary points. For compact spaces
  [`BorelFormulaSubtori.lean`](TopComb/Cohomology/BorelFormulaSubtori.lean) recovers
  every subtorus fixed dimension from the same multiplicities (`torus_formula_subtori`).
  See [`Audit/BorelFormula.lean`](Audit/BorelFormula.lean) for III(4.35)–(4.40).
* [`TorusDimensionOrbit.lean`](TopComb/Cech/TorusDimensionOrbit.lean) computes
  the rational Čech ranks of a circle orbit pair relative to a nonempty
  stationary sphere. [`TorusDimensionUnion.lean`](TopComb/Cech/TorusDimensionUnion.lean)
  and [`TorusDimensionPieces.lean`](TopComb/Cech/TorusDimensionPieces.lean)
  split the fixed part of that pair. In [`TorusDimensionFormula.lean`](TopComb/Cech/TorusDimensionFormula.lean)
  the fixed-set rank theorem gives Borel's formula for the nonempty stationary
  case of tom Dieck III(4.40).
* [`TorusDimensionWeights.lean`](TopComb/Cech/TorusDimensionWeights.lean),
  [`TorusDimensionSubtori.lean`](TopComb/Cech/TorusDimensionSubtori.lean) and
  [`TorusDimensionConnected.lean`](TopComb/Cech/TorusDimensionConnected.lean)
  give unique multiplicities computing the shifted dimensions for all
  connected subgroups, allowing empty fixed spaces. [`TorusDimensionInteger.lean`](TopComb/Cech/TorusDimensionInteger.lean)
  gives the integer formula with dimension `−1` on the empty set.
  [`TorusDimensionCompact.lean`](TopComb/Cech/TorusDimensionCompact.lean)
  treats compact Hausdorff spheres with finitely many isotropy groups
  for any compact connected abelian Lie group.
* [`TorusDimensionModel.lean`](TopComb/Cech/TorusDimensionModel.lean)
  constructs a continuous real representation realizing the shifted fixed
  dimensions on connected subgroups. [`TorusDimensionFactors.lean`](TopComb/Cech/TorusDimensionFactors.lean)
  transports this representation to an abstract torus and detects dimension
  rises in any irreducible factorization of the weight polynomial.
  See [`Audit/TorusDimension.lean`](Audit/TorusDimension.lean).
* [`SemifreeSphere.lean`](TopComb/TransformationGroups/SemifreeSphere.lean) constructs the product of a sphere and a star of intervals
  indexed by a finite group. [`SemifreeSphereDimension.lean`](TopComb/TransformationGroups/SemifreeSphereDimension.lean) and [`SemifreeSphereCohomology.lean`](TopComb/TransformationGroups/SemifreeSphereCohomology.lean)
  give compactness, the covering-dimension bound, and the degree-one example in
  III(4.42). See [`Audit/SemifreeSphere.lean`](Audit/SemifreeSphere.lean).
* `GroupTheory/CyclicAbelianPGroup.lean` classifies finite `p`-groups with cyclic abelian
  subgroups, constructing an isomorphism to `QuaternionGroup (2 ^ (k + 1))` in the
  noncyclic case (III(4.43)). `Cech/FreePGroup.lean` applies this to free actions on
  mod `p` cohomology spheres. `Audit/CyclicAbelianPGroup.lean` checks these statements
  together with III(4.31) and (4.41).
* [`Cohomology/SpherePeriodCup.lean`](TopComb/Cohomology/SpherePeriodCup.lean) and
  [`SpherePeriodComplex.lean`](TopComb/Cohomology/SpherePeriodComplex.lean) construct the
  Euler class of an oriented spherical complex of projective integral representations
  of a finite group `G`.
  Right cup product by this class is bijective in every Tate degree for all coefficients
  (`Oriented.euler_period`). [`SpherePeriodOrder.lean`](TopComb/Cohomology/SpherePeriodOrder.lean)
  gives its exact order `|G|` and periodicity in positive group cohomology.
* [`SpherePeriodForget.lean`](TopComb/Cohomology/SpherePeriodForget.lean) and
  [`SpherePeriodCellular.lean`](TopComb/Cohomology/SpherePeriodCellular.lean) identify
  cellular and singular homology as representations.
  [`SpherePeriodAction.lean`](TopComb/Cohomology/SpherePeriodAction.lean) gives period `n + 1`
  for a finite-dimensional free `G`-CW complex with the integral homology of an
  `n`-sphere, `n > 0`, and invariant orientation (`SpherePeriod.periodicity`).
  [`SpherePeriodLift.lean`](TopComb/Cohomology/SpherePeriodLift.lean) and
  [`SpherePeriodIntegral.lean`](TopComb/Cohomology/SpherePeriodIntegral.lean) reduce the
  integral cohomology sphere case to this one for finitely generated homology.
* [`SpherePeriodTrace.lean`](TopComb/Cohomology/SpherePeriodTrace.lean) and
  [`SpherePeriodOrientation.lean`](TopComb/Cohomology/SpherePeriodOrientation.lean)
  compute the degree `(−1)^(n+1)` of each nonidentity element for finite complexes.
  [`SpherePeriod.lean`](TopComb/Cohomology/SpherePeriod.lean) gives additive periodicity
  in positive degrees of `H*(BG; ℤ)` and the generator in degree `n + 1`
  (`baseEuler_generator`). See [`Audit/SpherePeriod.lean`](Audit/SpherePeriod.lean) for III(4.44).
* [`ElementaryDimension.lean`](TopComb/GroupTheory/ElementaryDimension.lean) proves the hyperplane formula of III(4.40) on all
  Borel–Smith tables for elementary abelian groups and computes it on the
  fixed subspaces of real representations (`linearSphere_formula`).
* `GroupTheory/AbelianDimensions.lean`, `AbelianSmith.lean`, `BorelSmith.lean`,
  `BorelSmithRank.lean`, `CyclicIndicator.lean`, `CyclicMobius.lean`,
  `DimensionRestriction.lean`, `ElementaryQuotient.lean`, `RealDimensions.lean`,
  `RealParity.lean`, and `RepresentationDimensions.lean` compute ranks of Borel–Smith functions
  and real dimension functions for finite groups. They prove cyclic detection, the Borel–Smith
  conditions for virtual representations, integral realization for abelian groups and
  realization after a common multiple for nilpotent groups in III §5. See
  `Audit/BorelSmith.lean`.
* `GroupTheory/AdamsOperations.lean`, `AdamsGalois.lean`, `AdamsBasis.lean` and
  `AdamsSimple.lean` construct Adams operations on the representation ring of a finite group
  over a field of characteristic zero. Operations of exponent prime to the group order
  permute irreducibles and preserve fixed dimensions. `AdamsNorm.lean`, `AdamsKernel.lean`
  and `AdamsOrbits.lean` identify the kernel of the dimension function with the subgroup
  generated by Adams differences and give an integral basis of the image indexed by
  irreducible orbits. `AdamsDetection.lean` tests virtual and actual realizability orbit by
  orbit. `AdamsComplexRank.lean` transfers the common multiple for nilpotent groups to complex
  representations. See `Audit/AdamsDimensions.lean` for III(5.8)–(5.10).
* `GroupTheory/NormalPlaneQuaternion.lean` proves that the abelian subgroups of
  generalized quaternion groups are cyclic. `NormalPlane.lean`, `NormalPlaneOdd.lean`,
  `NormalPlaneTwo.lean`, `NormalPlaneIndex.lean`, `NormalPlanePresentations.lean` and
  `NormalPlaneClassification.lean` classify the finite `p`-groups without a normal
  elementary abelian subgroup of rank two. `NormalPlaneCyclic.lean`, `NormalPlaneExceptional.lean`,
  `NormalPlaneBounds.lean` and `NormalPlaneDegree.lean` determine faithful irreducible degrees
  and fixed dimensions. See `Audit/NormalPlane.lean` for III(4.43), (5.11) and (5.17).
* `GroupTheory/CyclicExpansion.lean` proves existence, uniqueness and divisibility of the
  coefficients of an abelian Borel–Smith function in the basis of subgroup indicators.
  `EffectiveDimensions.lean` constructs the additive monoid of dimension tables of actual
  representations. `ComplexDimensions.lean` compares real and complex fixed dimensions.
* `GroupTheory/PlaneLines.lean`, `PlaneInduction.lean`, `PlaneCentralizer.lean`,
  `PlaneFixed.lean`, `PlaneDecomposition.lean` and `PlaneSeparation.lean` treat the induction
  and direct sum in III(5.12). For III(5.17) they also give a common cyclotomic substitution
  between faithful irreducible characters in the noncyclic cases of III(5.11).
* `GroupTheory/DimensionTest.lean`, `TestCondition.lean`, `DeflatedSimple.lean`,
  `DeflatedTest.lean`, `DeflatedSmith.lean`, `FixedTest.lean`, `PlaneTest.lean` and
  `EffectiveTest.lean` detect dimension tables by differences across sections of order `p`
  and lift the detecting pairs through quotients and normalizers. `CyclicTest.lean`,
  `CyclicTwoTest.lean`, `DihedralTestEigen.lean`, `DihedralTestGroup.lean`,
  `DihedralTestDegree.lean`, `DihedralTest.lean` and `ExceptionalTest.lean` supply
  the cases without a normal plane. `PGroupDimensions.lean` gives integral realization and
  characterizes actual real and complex dimensions for all finite `p`-groups.
* `GroupTheory/NilpotentSplit.lean`, `NilpotentSlices.lean`, `NilpotentTensor.lean`,
  `NilpotentTransport.lean`, `NilpotentExpansion.lean` and `NilpotentProduct.lean`
  separate an odd Sylow factor and realize the coefficients of its irreducible dimension
  tables on the complement. `NilpotentDimensions.lean` proves integral realization for
  every finite nilpotent group, including complex realization of even-valued tables.
  See `Audit/NilpotentDimensions.lean` for III(5.4), (5.12)–(5.14) and (5.17).
* `GroupTheory/NoncyclicPGroupQuotient.lean`: a non-cyclic finite `p`-group has a quotient
  isomorphic to `ℤ/p × ℤ/p` (`exists_quotient_mulEquiv_zmod_prod_of_not_isCyclic`), via two
  distinct subgroups of index `p` whose intersection has index `p²` (`index_inf_eq_sq_of_ne`).
* `GroupTheory/PGroupTrivialFiltration.lean`: a finite-dimensional representation of a finite
  `p`-group over a field of characteristic `p` has a filtration by invariant subspaces with trivial
  one-dimensional quotients (`exists_trivialFiltration_of_isPGroup`, `IsTrivialFiltration`).

## Compact transformation groups (G. E. Bredon, *Introduction to Compact Transformation Groups*)

The library results behind Chapter 0, Sections 1–6, Chapter I, Sections 1–4 and 9, and Chapter II,
Sections 1–10, of G. E. Bredon, *Introduction to Compact Transformation Groups* (Pure and Applied
Mathematics 46, Academic Press, 1972). The book package `books/compact-transformation-groups` states
them in the book's form, by its numbering; the Lean names here carry no book numbers. Namespace
`TopComb`; groups and spaces are Hausdorff where the proofs need it.

* `TransformationGroups/TopologicalGroup.lean`: small neighbourhoods with `V g V ⊆ U` and
  `Vⁿ ⊆ U` (`exists_nhds_one_mul_mul_subset`, `exists_nhds_one_pow_subset`); the continuous
  bijection `G ⧸ ker φ → H` of a surjective continuous homomorphism, an isomorphism of
  topological groups for compact `G` (`continuous_quotientKerEquivOfSurjective`,
  `quotientKerContinuousMulEquiv`); in a compact group the closure of `{gⁿ | n ≥ 0}` is the
  closure of the cyclic subgroup (`closure_range_pow_eq_topologicalClosure_zpowers`), so
  `g H g⁻¹ ⊆ H` implies `g ∈ N(H)` for closed `H` (`mem_normalizer_iff_forall_conj_mem`), and
  there are small conjugation-invariant neighbourhoods of `1`
  (`exists_nhds_one_conj_invariant_subset`); totally disconnected normal subgroups of connected
  groups are central (`le_center_of_isTotallyDisconnected`).
* `TransformationGroups/HaarIntegral.lean`: the Haar integral `haarIntegral G : C(G, ℝ) →ₗ[ℝ] ℝ`
  of a compact group, integration against TauCeti's `haarProb G` (`haarIntegral_eq_integral`),
  and its uniqueness among positive, normalized, left-invariant functionals
  (`eq_haarIntegral_of_isMulLeftInvariant`, `existsUnique_haarIntegral`; Riesz–Markov–Kakutani
  and the uniqueness of Haar measure); continuity and differentiation of parametric integrals
  over a compact space with a finite measure (`continuous_integral_of_compactSpace`,
  `hasDerivAt_integral_of_compactSpace`).
* `TransformationGroups/Representation.lean`: a continuous representation of a compact group on
  a finite-dimensional real normed space is equivalent to an orthogonal one on
  `EuclideanSpace ℝ (Fin n)` (`exists_orthogonal_congr_euclideanSpace`) and completely reducible:
  its `ℝ[G]`-module is the internal direct sum of simple submodules
  (`exists_isInternal_isSimpleModule_of_continuous`); both from TauCeti's
  `RepresentationTheory/Compact/`.
* `TransformationGroups/OrbitSpace.lean`: the kernel of an action (`actionKernel`, closed for
  Hausdorff spaces) and the induced effective continuous action of `G ⧸ ker`
  (`quotientActionKernelMulAction`, a definition, not an instance); the action map of a compact
  group is closed (`isClosedMap_smul_of_compactSpace`, through the shear homeomorphism and the
  closed projection), so saturations of closed sets are closed; for compact `G` the orbit
  projection is closed and proper, the orbit space is Hausdorff, and `X` is compact or locally
  compact exactly when the orbit space is (`isClosedMap_orbitRel_mk`, `isProperMap_orbitRel_mk`,
  `t2Space_orbitRel_quotient`, `compactSpace_iff_orbitRel_quotient`,
  `locallyCompactSpace_iff_orbitRel_quotient`); closed sets meeting every orbit once are the
  images of continuous sections (`exists_continuous_section_of_isClosed`,
  `isClosed_range_of_section`); unique equivariant extension from a closed set to its saturation
  and from a cross section (`existsUnique_equivariant_extension_of_isClosed`,
  `existsUnique_equivariant_extension_of_section`).
* `TransformationGroups/Extension.lean`: the Tietze–Gleason theorem
  (`exists_equivariant_extension_of_compactSpace`): equivariant extension of maps `A → ℝⁿ` from a
  closed invariant subset of a normal space, for a continuous `ρ : G →* GL(n, ℝ)` of a compact
  group, by Haar averaging of a Tietze extension. `Basic/AverageGroup.lean` is the finite-group
  case.
* `TransformationGroups/Homogeneous.lean`: for compact `G`, `G ⧸ G_x ≃ₜ G(x)`
  (`quotientStabilizerHomeomorphOrbit`); the equivariant maps `R_a : G ⧸ H → G ⧸ K`,
  `g H ↦ g a⁻¹ K` (`homogeneousMap`), which are all equivariant maps (`exists_eq_homogeneousMap`,
  `nonempty_equivariantMap_iff`, `homogeneousMap_eq_iff`); the group of self-equivalences of a
  `G`-space (`equivariantHomeomorphSubgroup`) and, for compact `G` and closed `H`, the
  isomorphism `N(H) ⧸ H ≃* Homeo_G(G ⧸ H)` (`normalizerQuotientMulEquiv`), a homeomorphism onto
  its image in `C(G ⧸ H, G ⧸ H)` with the compact-open topology
  (`isEmbedding_normalizerQuotientMulEquiv`); mutual equivariant maps between `G ⧸ H` and
  `G ⧸ K` are equivalences and `H`, `K` are conjugate
  (`equivariantHomeomorph_of_equivariantMap_of_equivariantMap`). Equivariant maps and
  equivalences are the vendored `EquivariantMap` and `EquivariantHomeomorph`.
* `TransformationGroups/MaximalTori.lean`, for Mathlib's model of a Lie group (`LieGroup I ∞ G`)
  and TauCeti's tori: a product of circles, and hence a compact connected commutative Lie group,
  has a neighbourhood of `1` without nontrivial subgroups
  (`exists_nhds_one_forall_eq_bot_pi_circle`, `exists_nhds_one_forall_eq_bot_of_lieGroup`, with
  transport along `≃ₜ*` in `exists_nhds_one_forall_eq_bot_of_continuousMulEquiv`); for a compact
  commutative group without small subgroups the continuous endomorphisms form a discrete subspace
  of `C(T, T)` with the compact-open topology (`discreteTopology_setOf_map_mul`); a conjugation
  carrying a subset of a maximal torus `T` into `T` is realized on it by an element of `N(T)`
  (`Lie.IsMaximalTorus.exists_mem_normalizer_forall_conj_eq`); in a compact connected Lie group a
  torus and an element commuting with it lie in a common maximal torus
  (`Lie.IsTorus.exists_isMaximalTorus_le_mem_of_commute`, through the Lie structure of the closed
  centralizer and the conjugacy of its maximal tori); in a compact connected Lie group the
  centralizer of a torus `T` is the union of the maximal tori containing `T`
  (`Lie.IsTorus.centralizer_eq_iUnion`), hence connected (`Lie.IsTorus.isConnected_centralizer`),
  and it is the identity component of the normalizer `N(T)`
  (`Lie.IsTorus.centralizer_eq_connectedComponentIn`); `N₀(T) ⊆ Z(T)`
  (`Lie.IsTorus.connectedComponentIn_normalizer_subset_centralizer`) from the continuity of
  conjugation `N(T) → C(T, T)` into the discrete set of endomorphisms.
* `TransformationGroups/TwistedProduct.lean`: twisted products `X ×_G Y` as TauCeti's
  `BalancedProduct` (right actions read as left actions through inverses): the class map is an
  open quotient map (`isOpenQuotientMap_balancedProduct_mk`), actions induced by commuting actions
  on one factor (`balancedProductSMulRight`, `balancedProductSMulLeft`) and the associativity
  homeomorphism `(X ×_H Y) ×_K Z ≅ X ×_H (Y ×_K Z)` (`balancedProductAssocHomeomorph`); the
  action map of a compact group on an invariant subset is closed (`isClosedMap_smul_restrict`),
  and a `SubMulAction` of a continuous action acts continuously (`subMulAction_continuousSMul`).
  The twisted product `G ×_H A` of a subgroup (`TwistedProduct H A`, classes
  `TwistedProduct.mk g a = [g, a]`, the action `g • [g', a] = [g g', a]`), with its open quotient
  map (`TwistedProduct.isOpenQuotientMap_mk'`), lifts (`TwistedProduct.lift`), induced maps
  (`TwistedProduct.map`, open for open maps: `TwistedProduct.isOpenMap_map`;
  `TwistedProduct.mapHomeomorph`), the closed embedding `a ↦ [e, a]` for closed `H`
  (`TwistedProduct.isClosedEmbedding_mk_one`), the isotropy groups `G_[e, a] = H_a`
  (`TwistedProduct.stabilizer_mk_one`), `G ×_K B ≅ G ×_H (H ×_K B)` for `K ≤ H`
  (`TwistedProduct.subgroupHomeomorph`), `A / H ≅ (G ×_H A) / G`
  (`TwistedProduct.orbitQuotientHomeomorph`), and, for compact `G`, the embedding
  `[g, s] ↦ g • s` of `G ×_H S` for `H`-invariant `S` closed in `G(S)` with
  `g S ∩ S ≠ ∅ → g ∈ H` (`TwistedProduct.isEmbedding_twistedSMul`), so that an equivariant map
  `X → G ⧸ H` presents `X` as `G ×_H f⁻¹(eH)` (`TwistedProduct.isHomeomorph_twistedSMul_fiber`).
* `TransformationGroups/TubesSlices.lean`: orbits of type `G/H` (`IsOrbitOfType`, isotropy groups
  conjugate to `H`), tubes (`IsTube`: equivariant open embeddings `G ×_H A → X` whose image
  contains the orbit) and slices (`IsSlice G x S`, Definition II.4.1 of the book), saturations as
  invariant sets (`saturation`); the characterizations of slices by tubes and by equivariant
  retractions `G(S) → G(x)` (`isSlice_of_isTube`, `IsSlice.exists_retraction`,
  `isSlice_of_retraction`) and by four point-set conditions (`isSlice_iff`), translates of slices
  (`IsSlice.smul`), composition of tubes (`IsTube.comp`), slices in slices (`IsSlice.trans`), and
  `S / G_x ≅ G(S) / G` as an open embedding into `X / G` (`orbitQuotientMap`,
  `IsSlice.isOpenEmbedding_orbitQuotientMap`). Isotropy groups of points of a `T₁` space are
  closed by TauCeti's `isClosed_stabilizer`.

* `CompactLie/KernelOperator.lean`: the integral operator `kernelOperator h`,
  `(K f)(x) = ∫ h(x y⁻¹) f(y) dy` on `C(G, E)` for the normalized Haar measure of a compact group;
  it commutes with right translations, with continuous linear maps and, for a class function `h`,
  with left translations (`kernelOperator_comp_mulRight`, `kernelOperator_comp_clm`,
  `kernelOperator_comp_mulLeft`).
* `CompactLie/KernelSpectrum.lean`: the facts (a)–(c) of Section 0.4 for a continuous symmetric
  kernel `k : G × G → ℝ` on a compact group and `V = C(G, E)`, `E` a finite-dimensional real inner
  product space. `kernelIntegral k : L²(G, E) →L C(G, E)`, `(K u)(x) = ∫ k(x, y) u(y) dy`, is
  compact by Arzelà–Ascoli (`isCompactOperator_kernelIntegral`); in `L²` it is compact and symmetric
  (`kernelOperatorL2`, `isSymmetric_kernelOperatorL2`); on `V` it is `kernelIntegralOperator k`,
  symmetric for `(f, g) = ∫ ⟪f x, g x⟫` (`integral_inner_kernelIntegralOperator_comm`). For compact
  symmetric operators on a real Hilbert space the eigenvalues accumulate only at 0
  (`finite_setOf_le_abs_hasEigenvalue`) and a countable orthonormal family of eigenvectors spans the
  nonzero eigenspaces (`exists_orthonormal_eigenvectors_of_isCompactOperator`, from Mathlib's
  spectral theorem). Consequences: (a) `finite_setOf_charValue`, (b)
  `finiteDimensional_eigenspace_kernelIntegralOperator`, (c)
  `exists_orthonormal_charFunction_hasSum`.
* `CompactLie/WeylMorse.lean`: for a maximal torus `T` of a compact Lie group `G`, an
  `Ad`-invariant inner product `B` on the Lie algebra and `X` in the Lie algebra of `T` such that
  whatever commutes with `exp X` centralizes `T` (`exists_forall_commute_lieExp`), the function
  `gT ↦ B(Ad g X, X)` on `G/T` (`weylHeight`) is smooth (`contMDiff_weylHeight`), its critical
  points are the cosets `gT` with `g ∈ N(T)` (`mk_mem_criticalPoints_weylHeight_iff`), all
  nondegenerate and of even index (`isManifoldNondegenerateCriticalPoint_weylHeight`,
  `even_manifoldMorseIndex_weylHeight`), so it is a Morse function (`isMorse_weylHeight`). The
  charts of `G/T` are read through `Z ↦ g exp(Z) T` (`cosetExp`, a submersion at `0`); the indices
  are even because injective skew-adjoint operators exist only in even dimension
  (`even_finrank_of_skew_of_injective`, `even_sigNeg_of_skew_comp`, `even_sigNeg_neg_lie_lie`).
* `CompactLie/WeylEuler.lean`: Proposition 0.6.3. The coset space `G ⧸ K` of a closed subgroup of
  a compact Lie group has finite CW type (`finiteCWType_quotient`); `χ(G/T) = ord(N(T)/T)`
  (`eulerChar_quotient_maximalTorus`, from the Morse function and TauCeti's `χ = Σ (-1)^index`);
  `G/T → G/N(T)` is a covering map with fibres of `ord(N(T)/T)` points
  (`isCoveringMap_quotientMapOfLE_normalizer`, `card_preimage_quotientMapOfLE_normalizer`), so
  `χ(G/N(T)) = 1` (`eulerChar_quotient_normalizer`).
* `CompactLie/RepresentativeCoeff.lean`: continuous homomorphisms `K →* GL(n, ℝ)` as continuous
  representations on `Fin n → ℝ` and back (`contRepresentationOfGL`, `glHomOfContRepresentation`,
  `exists_glHom_of_contRepresentation`); Haar averaging to intertwining maps
  (`exists_intertwining_average`); the coefficients `x ↦ L (π(x) a)` of finite-dimensional
  continuous representations (`IsRepCoeff`) approximate every continuous `G → ℝⁿ` uniformly
  (`exists_isRepCoeff_dist_lt`, from TauCeti's Peter–Weyl density).
* `CompactLie/Approximation.lean`: for a closed subgroup `H` and a neighbourhood `U` of `1`, a
  representation `G →* GL(n, ℝ)` and a vector `v` with `H ⊆ G_v ⊆ U H`
  (`exists_glHom_isotropy_subset`); a representation of `H` is contained in the restriction of a
  representation of `G` (`exists_glHom_restrict_equiv`, through surjective `H`-equivariant maps
  from representations of `G`, `exists_intertwining_surjective`).
* `CompactLie/Orthogonal.lean`: a continuous representation of a compact group on a
  finite-dimensional real normed space as a continuous homomorphism into
  `O(n) = Matrix.orthogonalGroup (Fin n) ℝ` (`exists_orthogonalHom_of_contRepresentation`); for a
  neighbourhood `U` of `1` a continuous homomorphism into some `O(n)` with kernel in `U`
  (`exists_orthogonalHom_ker_subset`, from TauCeti's Peter–Weyl separation), injective when `G` has
  no small subgroups (`exists_orthogonalHom_injective`). The compactness of `O(n)` is TauCeti's
  `TauCeti.Matrix.isCompact_unitaryGroup`, and the corestriction `G ≃ₜ* φ.range` of an injective
  continuous homomorphism of a compact group is TauCeti's
  `ContinuousMonoidHom.equivRangeOfIsEmbedding`.
* `CompactLie/LieBridge.lean`: Mathlib's `LieGroup I ∞ G` on a finite-dimensional model gives the
  vendored `TopologicalGroup.IsFiniteDimRealLieGroup` (`isFiniteDimRealLieGroup_of_lieGroup`);
  closed subgroups of `O(n)` are Lie groups (`isFiniteDimRealLieGroup_of_isClosed`, TauCeti's
  closed-subgroup theorem in `(End ℝⁿ)ˣ`); compact Lie groups, and compact groups without small
  subgroups, are exactly the closed subgroups of the `O(n)` up to `≃ₜ*`
  (`isFiniteDimRealLieGroup_iff_exists_orthogonal`, `hasNoSmallSubgroups_iff_exists_orthogonal`).
* `CompactLie/ClassicalGroups.lean`: the matrix exponential and the classical groups (Section 0.2).
  The tangent vector to `t ↦ e^(tA) v` at `0` vanishes exactly when `v` is fixed
  (`deriv_exp_smul_mulVec_eq_zero_iff`); `O(n, ℂ)` and `SO(n, ℂ)` defined by `Aᵀ A = 1`
  (`complexOrthogonalGroup`, `complexSpecialOrthogonalGroup`); the exponentials of real, skew
  symmetric, skew Hermitian and trace-zero matrices (`exp_map_conj_eq_self`,
  `exp_mem_complexOrthogonalGroup`, `exp_mem_unitaryGroup`, `det_exp_eq_one`) and one open
  neighborhood of `0` on which the converses hold (`exists_isOpen_exp_iff`, through the inverse
  function theorem `expPartialHomeomorph`); the real dimensions of the trace-zero, skew symmetric
  and skew Hermitian matrices (`finrank_ker_traceLinearMap`, `finrank_skewSymmetricSubmodule`,
  `finrank_skewHermitianSubmodule`, `finrank_skewHermitianTraceZeroSubmodule`); and for each of the
  ten classical groups `G` a real subspace `T` of the dimension of Corollary 0.2.4 on which `exp`
  is a chart of `G` at `1` (`IsExpChart`, `exists_isExpChart_generalLinear_complex`, …,
  `exists_isExpChart_specialOrthogonal_real`).
* `CompactLie/Stabilizer.lean`: a closed subgroup `H` of a compact Lie group is the isotropy group
  `{g | ρ g v = v}` of a vector for some continuous `ρ : G →* O(m)`
  (`exists_orthogonalHom_stabilizer_eq`, with the forms `…_of_hasNoSmallSubgroups` and
  `…_of_lieGroup`; from the vendored Chevalley theorem `exists_polynomial_action_stabilizer_eq`).
* `CompactLie/Abelian.lean`: a discrete subgroup `N` of a finite-dimensional real space `V` is
  generated by part of a basis (`exists_basis_closure_eq_of_discreteTopology`), so
  `V/N ≅ (ℝ/ℤ)ᵏ × ℝᵐ` (`exists_continuousAddEquiv_quotient_of_discreteTopology`); for a connected
  commutative Lie group TauCeti's exponential is a covering map and a local diffeomorphism from
  the simply connected Lie algebra of dimension `dim E` (`isCoveringMap_lieExp`,
  `isLocalDiffeomorph_lieExp`, `simplyConnectedSpace_leftInvariantDerivation`,
  `finrank_leftInvariantDerivation`), and `G ≅ Tᵏ × ℝⁿ⁻ᵏ`
  (`exists_continuousMulEquiv_pi_circle_prod`).
* `TransformationGroups/OrthogonalAction.lean`: the action `g • v = ρ(g) v` of a homomorphism
  `ρ : G →* O(n)` on `EuclideanSpace ℝ (Fin n)` (`orthogonalMulAction`, used through `letI`),
  with the operators `orthogonalOp ρ g`; it is isometric (`dist_orthogonalMulAction_smul`) and
  continuous for continuous `ρ` (`continuousSMul_orthogonalMulAction`).
* `TransformationGroups/LinearSlice.lean`: slices for orthogonal actions of a compact Lie group on
  `ℝⁿ`. The normal space at `v₀` (`orthogonalNormal`) is the orthogonal complement of the tangent
  space of the orbit (`orthogonalOrbitTangent`); a small ball `V_ε` about `v₀` in it
  (`orthogonalNormalBall`) carries a local cross section of `G → G/G_{v₀}` onto an open
  neighbourhood of `v₀` (`exists_localCrossSection_isOpenEmbedding`), is a slice at `v₀`
  (`exists_isSlice_orthogonalNormalBall`), `G ×_{G_{v₀}} V_ε` embeds openly onto `G(V_ε)`
  (`exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall`), and `G(V_ε)` retracts
  equivariantly onto the orbit (`exists_retraction_orthogonalNormalBall`).
* `TransformationGroups/TubeExistence.lean`: the Tietze–Gleason theorem for compact invariant
  subsets of completely regular spaces (`exists_equivariant_extension_of_isCompact`, through the
  Stone–Čech compactification and Haar averaging); slices `ψ⁻¹(r⁻¹(y))` from an equivariant map
  `ψ` and an equivariant retraction `r` onto an orbit (`isSlice_preimage_of_retraction`), with
  the assembly for an orthogonal representation with prescribed isotropy group
  (`exists_isSlice_of_orthogonal`); near a point with a slice, isotropy groups are subconjugate to
  `G_x` (`IsSlice.exists_isOpen_conj_le`, `IsSlice.exists_nhds_conj_le`).
* `TransformationGroups/NearbySubgroups.lean`: subgroups near `H` are subconjugate to `H`
  (`SubconjugateNear`, `subconjugateNear_stabilizer_of_isSlice`, `subconjugateNear_of_orthogonal`);
  `n⁻¹ K n ⊆ K` implies `n ∈ N(K)` for closed `K` in a group with a faithful continuous
  `ι : G →* O(N)` (`mem_normalizer_of_forall_conj_mem`, from the vendored algebraicity of closed
  subgroups of `O(N)`); finiteness of `(G/H)^K / N(K)` (`fixedPointsNormalizer`,
  `finite_orbitRel_fixedPointsNormalizer`).
* `TransformationGroups/OneOrbitType.lean`: for a `G`-space whose isotropy groups are all
  conjugate to `H`, with `G` compact: `X^H` (`fixedSubMulAction H X`) is invariant under `N(H)`,
  `K = N(H) ⧸ H` (`NormalizerQuotient H`) acts on it and, by right translation read through
  inverses, on `G ⧸ H` (`rightTranslate`); `G ×_{N(H)} X^H ≅ X` (`fixedTwistedHomeomorph`),
  `X^H / N(H) ≅ X / G` (`fixedOrbitQuotientHomeomorph`), `(G/H) ×_K X^H ≅ X`
  (`fixedBalancedHomeomorph`), and restriction of equivariant maps to `X^H` (`fixedRestrictEquiv`).
* `TransformationGroups/OrbitTypeBundle.lean`: for one orbit type and a slice at every point, the
  local products `(G/H) × A ≅ π⁻¹(A)` over open sets of `X/G`
  (`exists_localTrivialization_of_isSlice`), the transition maps into `N(H)/H`
  (`exists_transition`, `exists_transition_of_isOrbitOfType`), and the correspondence between
  equivariant maps `X → Y` and sections of `Y^H ×_K X^H → X^H / K`
  (`balancedFixedProj`, `fixedSectionEquiv`, `exists_equivariantMap_equiv_section`).
* `TransformationGroups/SectionNaturality.lean`: maps of fixed sets `Y^H → Y'^H` induced by
  equivariant maps (`fixedMap`), of balanced products `[e, a] ↦ [u(e), v(a)]` (`balancedProductMap`)
  and of orbit spaces (`orbitRelQuotientMap`); the characterization `f̄(K(x)) = [f(x), x]`
  determines the sections of Theorem II.5.13 (`section_eq_of_mk_eq`), and they are natural in `Y`
  (`section_comp_left`) and in `X` (`section_comp_right`).
* `TransformationGroups/StructureBundle.lean`: fiber bundles in the sense of Section II.1. A chart
  is a homeomorphism `F × U ≅ p⁻¹(U)` over an open `U` (`BundleChart`), and a bundle with fiber `F`
  and structure group `K`, acting on `F` on the right through a function `r`, is a set of charts
  with conditions (2)–(4) (`IsStructureBundle`; principal bundles `IsPrincipalBundle`). A left
  action commuting with the structure group lifts to the total space (`IsStructureBundle.chartSMul`,
  Theorem II.1.1); principal bundles with equivariant charts are free actions with orbit space `B`
  (`HasEquivariantCharts`, `HasEquivariantCharts.orbitHomeomorph`,
  `IsStructureBundle.principalMulAction`, Corollary II.1.2).
* `TransformationGroups/AssociatedBundle.lean`: associated bundles `F ×_K X → B`
  (`balancedProj`, `HasEquivariantCharts.isStructureBundle_balanced`, Theorem II.2.4), the pull-back
  square (`HasEquivariantCharts.pullbackHomeomorph`, Lemma II.2.5), and equivariant maps as cross
  sections (`HasEquivariantCharts.equivariantMapEquivSection`, Theorem II.2.6).
* `TransformationGroups/BundleMaps.lean`: maps over `B` between associated bundles as equivariant
  families `Δ → Map(A, A')` and as cross sections (`MapST`, `FiberProd`, `mapOverEquivFamily`,
  `mapOverEquivSection`, Theorem II.2.7), and the equivariant case (`equivariantMaps`,
  `equivariantMapOverEquivSection`, Corollary II.2.8).
* `TransformationGroups/FreeActionBundle.lean`: for compact Lie groups, free actions on completely
  regular spaces are principal bundles (`hasEquivariantCharts_of_lieGroup`, Gleason) with their
  associated bundles (`isStructureBundle_balanced_of_lieGroup`); one orbit type as a bundle with
  fiber `G/H` and structure group `N(H)/H` (`isStructureBundle_orbitMap_of_lieGroup`) and the
  converse (`IsStructureBundle.isOrbitOfType_cosetMulAction`,
  `IsStructureBundle.cosetOrbitHomeomorph`); the bundles `G → G/N` and `G ×_N A → G/N`
  (`exists_localSection_of_lieGroup`, `isPrincipalBundle_cosetCharts`,
  `isStructureBundle_twistedCharts`).
* `TransformationGroups/SliceTheorem.lean`: for a compact Lie group (`LieGroup I ∞ G`) acting on a
  completely regular Hausdorff space there is a slice at every point
  (`exists_isSlice_of_lieGroup`), hence a tube about every orbit (`exists_isTube_of_lieGroup`),
  from the representation with isotropy group `G_x`, the slice `V_ε` in it and the Tietze–Gleason
  extension; with the consequences in the table below.
* `TransformationGroups/ClosedSubgroupInduction.lean`: closed subgroups of a compact Lie group
  (PaperLib's `IsFiniteDimRealLieGroup`) are Lie groups
  (`isFiniteDimRealLieGroup_subgroup_of_isClosed`) and satisfy the descending chain condition
  (`wellFounded_isClosed_lt`), through a faithful orthogonal representation, Chevalley's theorem
  that closed subgroups of `O(N)` are real algebraic, and Noetherian vanishing ideals; induction
  over the closed subgroups of a group (`closedSubgroup_induction`) and over compact Lie groups
  (`compactLieGroup_induction`), the tools for the inductive proofs of Sections II.6 and II.7, in
  place of the book's induction on dimension and number of components; the slice theorem for
  `IsFiniteDimRealLieGroup` (`exists_isSlice_of_isFiniteDimRealLieGroup`,
  `exists_isTube_of_isFiniteDimRealLieGroup`), and isotropy groups as compact Lie groups.
* `TransformationGroups/SliceRestrict.lean`: shrinking a slice `S` at `x` by invariant open sets and
  into neighborhoods (`IsSlice.inter_isOpen`, `IsSlice.exists_subset_nhds`); the part `S ∩ π⁻¹(A)`
  over a set `A` of the orbit space (`sliceOver`), with `(S ∩ π⁻¹(A))/G_x ≅ A` and `G ×_{G_x} (S ∩
  π⁻¹(A)) ≅ π⁻¹(A)` (`IsSlice.sliceOverOrbitHomeomorph`, `IsSlice.twistedSliceOverHomeomorph`); and
  `G ×_H A ≅ (G ×_H T) × J` for an equivariant `A ≅ T × J` with `H` acting trivially on `J`
  (`TwistedProduct.prodHomeomorph`).
* `TransformationGroups/OrbitStructure.lean`: the orbit types `𝒪_G` of a group, conjugacy classes of
  subgroups (the vendored PaperLib `OrbitType`), the orbit structure `X/G → 𝒪_G` of a `G`-space
  (`orbitStructure`), maps preserving orbit structures (`PreservesOrbitStructure`) and the map of
  orbit spaces induced by an equivariant map (`orbitSpaceMap`). For compact `G`, an equivariant map
  preserves orbit structure exactly when it preserves isotropy groups, or equivalently is an
  embedding on each orbit; it is then open exactly when the induced map of orbit spaces is open, and
  an equivariant map with `G_{f(x)} ⊆ G_x` that induces a homeomorphism of orbit spaces is an
  equivalence. Extensions over the fixed point set are continuous (`continuous_of_fixedPoints`,
  Lemma II.7.2).
* `TransformationGroups/Pullback.lean`: the pull-back `h*X` of a `G`-space along a map `h : B → X/G`
  (`Pullback`, Section I.6(B)), its orbit space (`Pullback.orbitHomeomorph`), its orbit structure
  (`Pullback.orbitStructure_eq`) and its universal property (`Pullback.existsUnique_lift`,
  `Pullback.exists_equivariantHomeomorph_lift`).
* `TransformationGroups/PathLifting.lean`: for a compact Lie group acting on a completely regular
  Hausdorff space whose orbit space is homeomorphic to an interval of `ℝ`, the orbit map has a
  continuous section (`exists_section_of_homeomorph`; for `X/G ≅ I`,
  `exists_section_of_homeomorph_unitInterval`); the proof is by induction over closed subgroups,
  gluing local sections over the reals, with slices supplying the local sections. Paths in orbit
  spaces lift (`exists_lift_path`, `exists_lift_path_of_mk_eq`).
* `TransformationGroups/OrbitFundamentalGroup.lean`: the orbit map as a continuous map (`orbitMap`);
  surjectivity on fundamental groups when some orbit is connected
  (`fundamentalGroup_map_orbitMap_surjective`); local simple connectivity of orbit spaces
  (`IsLocallySimplyConnected`, `isLocallySimplyConnected_orbitRel_quotient`); and surjectivity on
  rational first singular homology (`singularHomologyMap_orbitMap_surjective_rat`), through the
  integral statement that a positive multiple of every class of `H₁(X/G; ℤ)` lifts
  (`exists_nsmul_mem_range_singularHomologyMap`).
* `TransformationGroups/IntervalProduct.lean`: product structures of a space `W` over `V × J`, for
  maps `q : W → Y` and `τ : W → ℝ`, encoded by a level move `m : ℝ → W → W` (`IsLevelMove`, with
  equivariance `LevelMoveCommutes`). They glue along subintervals
  (`exists_isLevelMove_of_forall_mem_Icc`) and over a locally finite partition of unity, by
  composing the local structures in order over the levels cut out by the partial sums
  (`exists_isLevelMove_of_partition`, `exists_isLevelMove_of_forall_nhds`); level moves correspond
  to homeomorphisms `W ≅ W₀ × [a, b]` (`IsLevelMove.homeomorph`).
* `TransformationGroups/ParacompactOrbit.lean`: perfect preimages of paracompact spaces are
  paracompact (`paracompactSpace_of_isProperMap`); hence a Hausdorff `G`-space, `G` compact, with
  paracompact orbit space is paracompact and completely regular
  (`paracompactSpace_of_orbitRel_quotient`, `completelyRegularSpace_of_orbitRel_quotient`). Spaces
  every open subspace of which is paracompact (`HereditarilyParacompact`).
* `TransformationGroups/CoveringHomotopy.lean`: Theorem II.7.1 for compact Lie groups
  (`IsFiniteDimRealLieGroup`), by induction over closed subgroups (`hasLevelMoves`,
  `exists_homeomorph_levelZero_prod`, `levelZeroOrbitHomeomorph`), with slices and twisted products
  with a trivial factor for the local structures, `IntervalProduct` for the gluing, and a separate
  step at the fixed points; the covering homotopy theorem of Palais (`exists_covering_homotopy`,
  with uniqueness `exists_homeomorph_of_covering_homotopy`) and pull-backs along homotopic maps
  (`exists_equivariantHomeomorph_pullback_of_homotopy`).
* `TransformationGroups/OpenCone.lean`: the open cone `C°B = (B × ℝ≥0)/(B × {0})` with the quotient
  topology (`OpenCone`, `OpenCone.mk`, `OpenCone.vertex`), the cone parameter (`OpenCone.radius`),
  labels along the rays (`OpenCone.label`), scalings (`OpenCone.scale`), radial homeomorphisms from
  continuous families of homeomorphisms of `[0, ∞)` (`OpenCone.RadialData`), neighborhoods of the
  vertex over a paracompact Hausdorff base (`OpenCone.exists_atMost_subset`), and gluing along
  locally finite closed covers (`LocallyFinite.exists_continuous_glue`).
* `TransformationGroups/ConicalOrbit.lean`: conical labelled spaces (`IsConical`, Definition II.8.1
  with labels in any type) and Theorem II.8.2 (`IsConical.exists_homeomorph_eventuallyEq`; for cones
  `OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding`), through a reparametrization into normal
  position and the swindle `C°B = K ∪ Q ∪ 2Q ∪ ⋯` (`OpenCone.IsNormalEmbedding.exists_homeomorph`).
* `TransformationGroups/ConicalNeighborhood.lean`: conical structures of `(X/A)/G` with vertex
  `{A}*`, read through `X/G` (`IsConicalCollapse`; equivalently homeomorphisms
  `(X/G)/(A/G) ≃ₜ C°B` taking `{A}*` to the vertex, `isConicalCollapse_iff_exists_homeomorph`),
  and Theorem II.8.3 for an equivariant open embedding `ι : Z → X` in place of `U ⊆ X`
  (`exists_equivariantHomeomorph_of_isConicalCollapse`): Theorem II.8.2 for the cones and a radial
  reparametrization make the two conical structures agree below level `1`; above it, Theorem
  II.7.1 on the bands `D × [n, n + 1]` (pull-backs over `D × I`,
  `exists_isLevelMove_Icc_of_isConicalCollapse`), glued over `[1, ∞)` (`exists_isLevelMove_Ici`),
  gives product structures of both spaces, along which `ι` is extended
  (`exists_equivariantHomeomorph_of_isLevelMove`).
* `TransformationGroups/LinearCone.lean`: the orbit space of a linear isometric action of a compact
  group on `F` is the open cone on `S/K` (`IsLinearIsometricAction.coneHomeomorph`,
  `IsLinearIsometricAction.isConicalCollapse_coneHomeomorph`); metrizable orbit spaces
  (`metrizableSpace_orbitRel_quotient`); Corollaries II.8.4
  (`exists_homeomorph_of_isConical_of_contRepresentation`) and II.8.5
  (`nonempty_equivariantHomeomorph_twistedProduct_of_isConical`), through an orthogonal form of
  the representation (`conjMulAction`), an invariant ball (`ballMap`) or the tube of the slice, and
  Theorem II.8.3.
* `TransformationGroups/Classification.lean`: `G`-spaces of a type `S` (`HasOrbitTypesIn`) and
  `n`-universal `G`-spaces (`IsNUniversal`, Definition II.9.6), with universality the extension
  property of Theorem II.9.5 for metrizable `G`-spaces `X` of a fixed universe with `dim X/G ≤ n`
  (vendored PaperLib covering dimension; it agrees with `CoveringDimLE` of the paragraph "Covering
  dimension", by `coveringDimLE_iff_hasCoveringDimLE`). Theorem II.9.7(i): such `X` are pull-backs
  of `Y` (`IsNUniversal.exists_equivariantHomeomorph_pullback`). Theorem II.9.7(ii): for
  metrizable `Y` and `dim W ≤ n − 1`, the pull-backs along `f₀, f₁ : W → Y/G` are equivalent if
  and only if `f₀` and `f₁` are homotopic through maps preserving the orbit structure
  (`IsNUniversal.exists_homotopy_of_equivariantHomeomorph`,
  `IsNUniversal.exists_equivariantHomeomorph_pullback_iff`). "Only if" applies universality to the
  pull-back of `Y` over `W × I`, whose orbit space has dimension `≤ n`
  (`hasCoveringDimLE_prod_unitInterval`); "if" is Theorem II.7.4.
* `Homotopy/RelativeExtension.lean`, `Homotopy/BorsukExtension.lean`: the two extension steps of
  Lemma II.9.1. For a simplicial complex `K` of dimension `≤ n` (any vertex type) and a precomplex
  `P`, every map from `{x ∈ |K| : support x ∈ P}` into an `(n − 1)`-connected space extends to
  `|K|` (`HomotopyExtension.exists_extension_of_isConnBelow`,
  `HomotopyExtension.exists_extension_realizationMap_of_isConnBelow`): with well-ordered vertices,
  `|K|` is a CW complex relative to `supportSubcomplex K P` with cells of dimension `≤ n`. Borsuk's
  homotopy extension theorem for compact polyhedra (`exists_homotopy_extension`,
  `exists_extension_of_homotopic`): for `L` on a finite vertex type, `X` and `X × I` normal and
  `A ⊆ X` closed, a homotopy of maps `A → |L|` whose end extends to `X` extends to a homotopy of
  maps `X → |L|`.
* `Dimension/PolyhedronExtension.lean`, `Dimension/SectionExtension.lean`: maps from closed subsets
  of a paracompact Hausdorff space with `dim ≤ n` into a space homeomorphic to an
  `(n − 1)`-connected compact polyhedron extend (`exists_extension_of_hasCoveringDimLE`,
  `exists_extension_of_hasCoveringDimLE_of_homeomorph`, Lemma II.9.1: a nerve map, the extension
  over the nerve and Borsuk's theorem); extension along a locally finite closed cover by Zorn's
  lemma (`exists_extension_of_locallyFinite`), and cross sections of locally trivial maps with such
  fibers over a closed set extend (`exists_section_extension_of_hasCoveringDimLE`, Lemma II.9.2).
* `TransformationGroups/OneTypeExtension.lean`: for compact `G` and paracompact `X`, `X/G` is
  paracompact (`paracompactSpace_orbitRel_quotient`); equivariant maps from a closed invariant
  subset of a `G`-space of one orbit type `G/H`, `G` compact Lie, into a space whose fixed set
  `Y^H` is an `(n − 1)`-connected compact polyhedron extend when `dim X/G ≤ n`
  (`exists_equivariant_extension_of_isOrbitOfType`); for a compact Hausdorff space `P` with a free
  action of `K = N(H)/H`, `P ≅ ((G/H) ×_K P)^H` (`associatedFixedHomeomorph`), every orbit of
  `(G/H) ×_K P` has type `G/H` (`isOrbitOfType_balancedProduct`), and equivariant maps into it
  extend (`exists_equivariantMap_extension_balancedProduct`, Theorem II.9.3).
* `TransformationGroups/ClosedCone.lean`, `TransformationGroups/OrbitTypeSets.lean`: the closed
  cone `CY = [0, 1] × Y / {0} × Y` (`ClosedCone`) with its cone coordinate, the base map on
  `CY − {0}`, the action of `G` and maps into `CY` from cone coordinates
  (`ClosedCone.continuous_mk_comp`); the sets `X_(H)`, `{type < G/H}` and `{type ≤ G/H}`
  (`pointsOfType`, `isClosed_pointsOfTypeLT`, `isClosed_pointsOfTypeLE`); orbit spaces of invariant
  subspaces embed in `X/G`, and `X/G` is metrizable for metrizable `X`
  (`metrizableSpace_orbitRel_quotient_of_metrizableSpace`).
* `TransformationGroups/UniversalSpace.lean`, `TransformationGroups/PalaisJoin.lean`,
  `TransformationGroups/UniversalBundle.lean`: the extension property of Theorem II.9.3 as a
  property of `Y` (`HasTypeExtensionProperty`), embeddings in orthogonal actions as neighborhood
  equivariant retracts (`IsOrthogonalNeighborhoodRetract`), and Lemma II.9.4 for such `Y`
  (`exists_closedCone_extension`); the join (`coneJoinSet`) and the Palais join (`palaisJoin`) in
  `CY₁ × ⋯ × CY_k`, which is `n`-universal (`isNUniversal_palaisJoin`, Theorem II.9.5); and the
  forms for `Y = (G/H) ×_K P` (`hasTypeExtensionProperty_balancedProduct`,
  `exists_closedCone_extension_balancedProduct`, `isNUniversal_palaisJoin_balancedProduct`).
* `Homotopy/EuclideanRetract.lean`, `Homotopy/EuclideanRetractExtension.lean`,
  `Dimension/RetractExtension.lean`: Euclidean neighborhood retracts
  (`IsEuclideanNeighborhoodRetract`), spaces embedded in some `ℝ^N` as a retract of an open
  neighborhood of the image. The property is invariant under homeomorphisms
  (`IsEuclideanNeighborhoodRetract.homeomorph_iff`), and compact polyhedra have it
  (`IsEuclideanNeighborhoodRetract.realization`). Borsuk's homotopy extension theorem holds for maps
  into such spaces
  (`HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract`),
  and Lemma II.9.1 holds for compact `(n − 1)`-connected ones
  (`exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`): the map is
  homotopic, by straight lines in `ℝ^N` followed by the retraction, to a map through the nerve of a
  partition of unity of order at most `n + 1`. Lemmas II.9.2–II.9.4 and Theorem II.9.5 follow in
  the same generality (the names ending in `_of_isEuclideanNeighborhoodRetract` in
  `SectionExtension.lean`, `OneTypeExtension.lean` and `UniversalBundle.lean`), with the
  polyhedral forms as the case of compact polyhedra.
* `TransformationGroups/HomogeneousRetract.lean`, `TransformationGroups/StiefelBundle.lean`: the
  spaces `P` and `Y = (G/H) ×_K P`, `K = N(H)/H`, constructed after Theorem II.9.3 (p. 106). A
  Hausdorff homogeneous space of a compact Lie group is an orthogonal neighborhood retract
  (`isOrthogonalNeighborhoodRetract_of_isPretransitive`): by Theorem 0.5.2 it is an orbit of an
  orthogonal representation, and Corollary II.5.3 retracts a neighborhood onto it. For a compact
  Lie group `G` and closed `H`, `N(H)/H` acts faithfully and orthogonally on the fixed space
  `(ℝᵐ)^H` of a representation in which `H` is an isotropy group
  (`exists_normalizerQuotient_orthogonalHom`). `StiefelSpace σ n`, the orthonormal `r`-frames in
  `ℝ^(r+n)` with `K` acting through `σ : K →* O(r)`, is compact, `(n − 1)`-connected (TauCeti's
  connectivity of Stiefel manifolds), free for injective `σ` and a Euclidean neighborhood retract;
  `G × O(r + n)` acts transitively on `Y`, so `Y` is an orthogonal neighborhood retract for `G`
  (`isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace`,
  `exists_stiefelSpace_of_lieGroup`).
* `TransformationGroups/OrbitEmbedding.lean`: for compact `G`, an injective equivariant map to a
  Hausdorff `G`-space whose induced map of orbit spaces is an embedding is an embedding
  (`isEmbedding_of_isEmbedding_orbitSpaceMap`, Exercise I.10), and the form used in Theorem
  II.10.1, where a component of the map factors through an embedding of `X/G`
  (`isEmbedding_of_comp_eq_comp_orbitRel_mk`).
* `Dimension/OrbitSpace.lean`: Dowker's local-to-global theorem
  (`hasCoveringDimLE_of_forall_exists_isOpen`) and the sum theorem for countably many locally
  closed sets in a perfectly normal space (`hasCoveringDimLE_of_countable_isLocallyClosed_cover`);
  orbit spaces of separable metrizable spaces under compact groups are separable metrizable
  (`metrizableSpace_separableSpace_orbitRel_quotient`); for a compact Lie group acting on a
  metrizable space with countably many orbit types, `dim X/G ≤ dim X`
  (`hasCoveringDimLE_orbitRel_quotient`, `coveringDim_orbitRel_quotient_le`, Exercise II.3; for
  one orbit type, slices give local homeomorphisms of `X/G` with subspaces of `X`), and `X/G`
  embeds in `ℝ^(2n+1)` when `X` is separable with `dim X ≤ n`
  (`exists_isEmbedding_orbitRel_quotient`, by the vendored Nöbeling–Pontryagin theorem).
* `TransformationGroups/OnePointAction.lean`: the action of `G` on the one-point compactification
  `OnePoint X` fixing `∞` (`onePointMulAction`), continuous for compact `G`
  (`onePoint_continuousSMul`); its orbit types are those of `X` and `G/G`
  (`range_orbitTypeOf_onePoint`); `OnePoint X` is second countable and metrizable for locally
  compact, Hausdorff, second countable `X` (`secondCountableTopology_onePoint`,
  `metrizableSpace_onePoint`), and `dim OnePoint X ≤ n` when `dim X ≤ n`
  (`hasCoveringDimLE_onePoint`).
* `TransformationGroups/Mostow.lean`: Mostow's embedding theorem (Section II.10). Continuous
  representations from orthogonal ones, and direct products and sums acting diagonally
  (`orthogonalContRep`, `piContRep`, `prodContRep`); orthogonalization of continuous
  representations of compact groups (`exists_orthogonalOp_of_contRepresentation`, Theorem 0.3.5);
  the cone `CY` embedded as the linear cone `t y ↦ (t e(y), t)` (`ClosedCone.toProd`); equivariant
  embeddings of `CY₁ × ⋯ × CY_k` and of the Palais join in orthogonal representations
  (`exists_isClosedEmbedding_pi_closedCone`, `exists_isEmbedding_palaisJoin`); the embedding of
  every `G`-space of type `S` with `dim X/G ≤ n` through an `n`-universal space
  (`exists_orthogonal_forall_isEmbedding_of_isNUniversal`); Theorem II.10.1
  (`exists_isEmbedding_orthogonal_of_lieGroup`), Corollary II.10.2
  (`exists_isClosedEmbedding_orthogonal_of_lieGroup`), and the remark that the representation
  depends only on `dim X/G` and the orbit types
  (`exists_orthogonal_forall_isEmbedding_of_lieGroup`).
* `TransformationGroups/CoveringAction.lean`: lifting actions to covering spaces (Section I.9), for
  a locally path connected, semilocally simply connected topological group `G` acting on a locally
  path connected space and a covering `p : X' → X` with path connected total space. Unique lifts of
  maps `S × A → X` with `S` simply connected (`existsUnique_lift_prod`); the lifted action of the
  universal covering group `G*` on `X'` (`coveringLift`), commuting with deck transformations
  (`coveringLift_deck`); for a group `K` acting on `X'` over `π : K →* G`, the kernel of `π` acts by
  deck transformations (`kerToDeck`, `injective_kerToDeck`), with finite fibres of `π` when a fibre
  of `p` is finite (`finite_preimage_singleton_of_finite_fiber`) and `F(K, X') = p⁻¹ F(G, X)` at a
  stationary point (`fixedPoints_eq_preimage`, `exists_continuousMulEquiv_of_mem_fixedPoints`); the
  covering group `G'` of Theorem I.9.1 (`CoveringGroup`, `isCoveringMap_coveringGroupProj`,
  `exists_continuousMulEquiv_coveringGroup`); Theorem I.9.2 (`exists_lift_fixing_iff`,
  `exists_mulAction_lift_fixing_iff`, `eq_of_lifts_fixing`).
* `TransformationGroups/CoveringLifts.lean`: Theorem I.9.3 for a regular covering. Maps preserving
  the image of `[S¹, X'] → [S¹, X]` (`PreservesCoveringLoops`) lift through `p`
  (`exists_lift_of_preservesLoops`); the group of all lifts `CoveringLiftGroup`, a topological group
  acting continuously and effectively on `X'`, whose projection to `G` is continuous and open, onto
  under the condition (`CoveringLiftGroup.surjective_proj`), a covering map
  (`CoveringLiftGroup.isCoveringMap_proj`) with kernel the deck transformations
  (`CoveringLiftGroup.bijective_kerToDeck_proj`); conversely, a covering action of a group onto `G`
  forces the condition (`preservesCoveringLoops_of_surjective`).
* `Manifold/OrientationCover.lean`: the orientation double cover of a Hausdorff topological
  manifold `M` modelled on a finite-dimensional real normed space `E` of dimension `d`, built from
  local homology. `OrientationCover M E d` has the points `(x, o)` with `o` a local orientation at
  `x`, a generator of `H_d(M, M ∖ {x}; ℤ)`; the projection is a covering map with fibres of two
  points (`isCoveringMap_proj`, `natCard_fiber`), the cover is a Hausdorff manifold modelled on `E`
  (`instT2Space`, `instChartedSpace`), and its canonical orientation `canonicalOrientation` is
  reversed by the sheet exchange `deck` (`comap_deck_canonicalOrientation`). For connected `M` the
  cover is connected exactly when `M` has no homological orientation
  (`connectedSpace_iff_isEmpty_homologicalOrientation`,
  `nonempty_homologicalOrientation_iff_not_connectedSpace`); homeomorphisms lift to the cover
  preserving the canonical orientation (`liftHomeomorph`,
  `comap_liftHomeomorph_canonicalOrientation`), and an open embedding of the cover into itself
  preserving the canonical orientation is determined by the map of `M` it covers
  (`eq_of_comap_canonicalOrientation_eq`).
* `TransformationGroups/OrientationLift.lean`: Corollary I.9.4. An action of a group by
  homeomorphisms of `M` lifts to the orientation double cover (`instMulAction`, `proj_smul`),
  continuously for a continuous action (`instContinuousSMul`), preserving the canonical orientation
  (`comap_smul_canonicalOrientation`), and a lift preserving the orientation is this one
  (`eq_smul_of_comap_eq`).

| Book | Lean | File |
| --- | --- | --- |
| 0.2.2 | `deriv_exp_smul_mulVec_eq_zero_iff` | `CompactLie/ClassicalGroups.lean` |
| 0.2.3 | `exp_mem_complexOrthogonalGroup`, `exp_mem_unitaryGroup`, `det_exp_eq_one`, `exists_isOpen_exp_iff` | `CompactLie/ClassicalGroups.lean` |
| 0.2.4 | `exists_isExpChart_generalLinear_complex`, …, `exists_isExpChart_specialOrthogonal_real` | `CompactLie/ClassicalGroups.lean` |
| 0.4.1 | `kernelOperator_comp_mulRight`, `kernelOperator_comp_clm`, `kernelOperator_comp_mulLeft` | `CompactLie/KernelOperator.lean` |
| 0.4 (a)–(c), `K` symmetric | `finite_setOf_charValue`, `finiteDimensional_eigenspace_kernelIntegralOperator`, `exists_orthonormal_charFunction_hasSum`, `integral_inner_kernelIntegralOperator_comm` | `CompactLie/KernelSpectrum.lean` |
| 0.4.2, 0.4.3 | `exists_glHom_restrict_equiv`, `exists_glHom_isotropy_subset` | `CompactLie/Approximation.lean` |
| 0.4.4 | `exists_orthogonalHom_ker_subset` | `CompactLie/Orthogonal.lean` |
| 0.4.5, 0.5.1 | `hasNoSmallSubgroups_iff_exists_orthogonal`, `isFiniteDimRealLieGroup_iff_exists_orthogonal` | `CompactLie/LieBridge.lean` |
| 0.5.2 | `exists_orthogonalHom_stabilizer_eq_of_lieGroup` | `CompactLie/Stabilizer.lean` |
| 0.5.3, 0.5.4 | `isCoveringMap_lieExp`, `exists_continuousMulEquiv_pi_circle_prod` | `CompactLie/Abelian.lean` |
| 0.6.3 | `isMorse_weylHeight`, `mk_mem_criticalPoints_weylHeight_iff`, `even_manifoldMorseIndex_weylHeight`, `finiteCWType_quotient`, `eulerChar_quotient_maximalTorus`, `isCoveringMap_quotientMapOfLE_normalizer`, `eulerChar_quotient_normalizer` | `CompactLie/WeylMorse.lean`, `CompactLie/WeylEuler.lean` |
| 0.6.8 | `Lie.IsTorus.centralizer_eq_iUnion`, `Lie.IsTorus.isConnected_centralizer`, `Lie.IsTorus.connectedComponentIn_normalizer_subset_centralizer`, `Lie.IsTorus.centralizer_eq_connectedComponentIn` | `TransformationGroups/MaximalTori.lean` |
| Exercise 8 of Chapter I | `exists_equivariant_extension_of_isCompact` | `TransformationGroups/TubeExistence.lean` |
| I.9.1 | `coveringLift`, `CoveringGroup`, `isCoveringMap_coveringGroupProj`, `exists_continuousMulEquiv_coveringGroup`, `injective_kerToDeck`, `finite_preimage_singleton_of_finite_fiber`, `exists_continuousMulEquiv_of_mem_fixedPoints`, `fixedPoints_eq_preimage` | `TransformationGroups/CoveringAction.lean` |
| I.9.2 | `exists_lift_fixing_iff`, `exists_mulAction_lift_fixing_iff`, `eq_of_lifts_fixing` | `TransformationGroups/CoveringAction.lean` |
| I.9.3 | `exists_lift_of_preservesLoops`, `CoveringLiftGroup`, `CoveringLiftGroup.isCoveringMap_proj`, `CoveringLiftGroup.bijective_kerToDeck_proj`, `preservesCoveringLoops_of_surjective` | `TransformationGroups/CoveringLifts.lean` |
| I.9.4 | `OrientationCover`, `OrientationCover.isCoveringMap_proj`, `OrientationCover.canonicalOrientation`, `OrientationCover.instMulAction`, `OrientationCover.comap_smul_canonicalOrientation`, `OrientationCover.eq_smul_of_comap_eq` | `Manifold/OrientationCover.lean`, `TransformationGroups/OrientationLift.lean` |
| II.1.1, II.1.2 | `IsStructureBundle.chartSMul`, `IsStructureBundle.chartSMul_unique`, `HasEquivariantCharts.isPrincipalBundle`, `HasEquivariantCharts.orbitHomeomorph`, `IsStructureBundle.principalMulAction` | `TransformationGroups/StructureBundle.lean` |
| Remark after II.1.2 (Gleason) | `hasEquivariantCharts_of_lieGroup` | `TransformationGroups/FreeActionBundle.lean` |
| II.2.4–II.2.6 | `HasEquivariantCharts.isStructureBundle_balanced`, `HasEquivariantCharts.pullbackHomeomorph`, `HasEquivariantCharts.equivariantMapEquivSection` | `TransformationGroups/AssociatedBundle.lean` |
| II.2.7, II.2.8 | `mapOverEquivFamily`, `mapOverEquivSection`, `equivariantMapOverEquivSection` | `TransformationGroups/BundleMaps.lean` |
| II.5.1–II.5.3 | `exists_localCrossSection_isOpenEmbedding`, `exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall`, `exists_retraction_orthogonalNormalBall` | `TransformationGroups/LinearSlice.lean` |
| II.5.4 | `exists_isSlice_of_lieGroup`, `exists_isTube_of_lieGroup` | `TransformationGroups/SliceTheorem.lean` |
| II.5.5 | `exists_isOpen_conj_le_of_lieGroup`, `exists_nhds_conj_le_of_lieGroup` | `TransformationGroups/SliceTheorem.lean` |
| II.5.6 | `subconjugateNear_of_lieGroup`, `subconjugateNear_of_isFiniteDimRealLieGroup` | `TransformationGroups/SliceTheorem.lean` |
| II.5.7 | `finite_orbitRel_fixedPointsNormalizer_of_lieGroup` | `TransformationGroups/SliceTheorem.lean` |
| II.5.8 (first part), II.5.13 | `exists_localTrivialization_of_lieGroup`, `exists_equivariantMap_equiv_section_of_lieGroup` | `TransformationGroups/SliceTheorem.lean` |
| II.5.13 (naturality) | `section_eq_of_mk_eq`, `section_comp_left`, `section_comp_right` | `TransformationGroups/SectionNaturality.lean` |
| II.5.8 (bundle form, converse), II.5.9 (second sentence) | `isStructureBundle_orbitMap_of_lieGroup`, `IsStructureBundle.isOrbitOfType_cosetMulAction`, `isPrincipalBundle_cosetCharts`, `isStructureBundle_twistedCharts` | `TransformationGroups/FreeActionBundle.lean` |
| II.5.9–II.5.12 | `fixedTwistedHomeomorph`, `fixedOrbitQuotientHomeomorph`, `fixedBalancedHomeomorph`, `fixedRestrictEquiv` | `TransformationGroups/OneOrbitType.lean` |
| Exercises 5, 10, 11 of Chapter I | `preservesOrbitStructure_iff_forall_isEmbedding`, `Pullback.orbitStructure_eq`, `isOpenMap_of_isOpenMap_orbitSpaceMap`, `exists_equivariantHomeomorph_of_orbitRel_mk_eq` | `TransformationGroups/OrbitStructure.lean`, `TransformationGroups/Pullback.lean` |
| II.6.1, II.6.2 | `exists_section_of_homeomorph_unitInterval`, `exists_section_of_homeomorph`, `exists_lift_path`, `exists_lift_path_of_mk_eq` | `TransformationGroups/PathLifting.lean` |
| II.6.3–II.6.5 | `fundamentalGroup_map_orbitMap_surjective`, `simplyConnectedSpace_orbitRel_quotient`, `isLocallySimplyConnected_orbitRel_quotient`, `singularHomologyMap_orbitMap_surjective_rat`, `exists_nsmul_mem_range_singularHomologyMap` | `TransformationGroups/OrbitFundamentalGroup.lean` |
| II.7.1 | `hasLevelMoves`, `exists_homeomorph_levelZero_prod`, `levelZeroOrbitHomeomorph` | `TransformationGroups/CoveringHomotopy.lean` |
| II.7.2 | `continuous_of_fixedPoints` | `TransformationGroups/OrbitStructure.lean` |
| II.7.3, II.7.4 | `exists_covering_homotopy`, `exists_homeomorph_of_covering_homotopy`, `exists_equivariantHomeomorph_pullback_of_homotopy` | `TransformationGroups/CoveringHomotopy.lean` |
| II.8.1, II.8.2 | `IsConical`, `IsConical.exists_homeomorph_eventuallyEq`, `OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding` | `TransformationGroups/ConicalOrbit.lean` |
| II.8.3 | `IsConicalCollapse`, `isConicalCollapse_iff_exists_homeomorph`, `exists_equivariantHomeomorph_of_isConicalCollapse` | `TransformationGroups/ConicalNeighborhood.lean` |
| II.8.4 | `exists_homeomorph_of_isConical_of_contRepresentation`, `exists_equivariantHomeomorph_of_isConical_of_chart` | `TransformationGroups/LinearCone.lean` |
| II.8.5 | `nonempty_equivariantHomeomorph_twistedProduct_of_isConical` | `TransformationGroups/LinearCone.lean` |
| II.9.1 | `exists_extension_of_hasCoveringDimLE`, `exists_extension_of_hasCoveringDimLE_of_homeomorph` | `Dimension/PolyhedronExtension.lean` |
| II.9.2 | `exists_section_extension_of_hasCoveringDimLE` | `Dimension/SectionExtension.lean` |
| II.9.3 | `exists_equivariant_extension_of_isOrbitOfType`, `exists_equivariantMap_extension_balancedProduct` | `TransformationGroups/OneTypeExtension.lean` |
| II.9.4 | `exists_closedCone_extension`, `exists_closedCone_extension_balancedProduct` | `TransformationGroups/UniversalSpace.lean`, `TransformationGroups/UniversalBundle.lean` |
| II.9.5 | `isNUniversal_palaisJoin`, `isNUniversal_palaisJoin_balancedProduct` | `TransformationGroups/PalaisJoin.lean`, `TransformationGroups/UniversalBundle.lean` |
| II.9.6, II.9.7 | `IsNUniversal`, `IsNUniversal.exists_equivariantHomeomorph_pullback`, `IsNUniversal.exists_equivariantHomeomorph_pullback_iff` | `TransformationGroups/Classification.lean` |
| II.9.1–II.9.5 for compact Euclidean neighborhood retracts | `exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`, `exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`, `exists_equivariantMap_extension_balancedProduct_of_isEuclideanNeighborhoodRetract`, `exists_closedCone_extension_balancedProduct_of_isEuclideanNeighborhoodRetract`, `isNUniversal_palaisJoin_balancedProduct_of_isEuclideanNeighborhoodRetract` | `Dimension/RetractExtension.lean`, `Dimension/SectionExtension.lean`, `TransformationGroups/OneTypeExtension.lean`, `TransformationGroups/UniversalBundle.lean` |
| `N(H)/H ⊆ O(r)`, `E = O(n)\O(r + n)` and `Y` (p. 106) | `exists_normalizerQuotient_orthogonalHom`, `StiefelSpace`, `isOrthogonalNeighborhoodRetract_balancedProduct_stiefelSpace`, `exists_stiefelSpace_of_lieGroup` | `TransformationGroups/StiefelBundle.lean` |
| Exercise 10 of Chapter I (embedding form) | `isEmbedding_of_isEmbedding_orbitSpaceMap`, `isEmbedding_of_comp_eq_comp_orbitRel_mk` | `TransformationGroups/OrbitEmbedding.lean` |
| Exercise 3 of Chapter II | `hasCoveringDimLE_orbitRel_quotient`, `coveringDim_orbitRel_quotient_le` | `Dimension/OrbitSpace.lean` |
| II.10.1 | `exists_isEmbedding_orbitRel_quotient`, `exists_isEmbedding_palaisJoin`, `exists_isEmbedding_orthogonal_of_lieGroup` | `Dimension/OrbitSpace.lean`, `TransformationGroups/Mostow.lean` |
| II.10.2 and the remark after it | `onePoint_continuousSMul`, `hasCoveringDimLE_onePoint`, `exists_isClosedEmbedding_orthogonal_of_lieGroup`, `exists_orthogonal_forall_isEmbedding_of_lieGroup` | `TransformationGroups/OnePointAction.lean`, `TransformationGroups/Mostow.lean` |

The audits are `Audit/TransformationGroups.lean` (Chapters 0 and I),
`Audit/TransformationGroupsMaximalTori.lean` (`MaximalTori.lean`), `Audit/TwistedProducts.lean`
(`TwistedProduct.lean`, `TubesSlices.lean`), `Audit/CompactLie.lean` (`Orthogonal.lean`,
`LieBridge.lean`, `Stabilizer.lean`), `Audit/CompactLieApproximation.lean`,
`Audit/CompactLieAbelian.lean`, `Audit/CompactLieVendor.lean` (the vendored compact Lie results),
`Audit/ClassicalGroups.lean`, `Audit/LinearSlice.lean`, `Audit/TubeExistence.lean`,
`Audit/OneOrbitType.lean`, `Audit/SliceTheorem.lean`, `Audit/ClosedSubgroupInduction.lean`
(`ClosedSubgroupInduction.lean`, `SliceRestrict.lean`), `Audit/OrbitStructure.lean`
(`OrbitStructure.lean`, `Pullback.lean`), `Audit/PathLifting.lean` (`PathLifting.lean`,
`OrbitFundamentalGroup.lean`), `Audit/CoveringHomotopy.lean` (`IntervalProduct.lean`,
`ParacompactOrbit.lean`, `CoveringHomotopy.lean`), `Audit/ConicalOrbit.lean` (`OpenCone.lean`,
`ConicalOrbit.lean`), `Audit/ConicalNeighborhood.lean`, `Audit/LinearCone.lean`,
`Audit/Classification.lean`, `Audit/StructureBundle.lean` (`StructureBundle.lean`,
`AssociatedBundle.lean`, `FreeActionBundle.lean`, `BundleMaps.lean`), `Audit/HomotopyExtension.lean`
(`RelativeExtension.lean`, `BorsukExtension.lean`), `Audit/PolyhedronExtension.lean`
(`PolyhedronExtension.lean`, `SectionExtension.lean`), `Audit/OneTypeExtension.lean`,
`Audit/UniversalSpace.lean` (`ClosedCone.lean`, `OrbitTypeSets.lean`, `UniversalSpace.lean`,
`PalaisJoin.lean`), `Audit/UniversalBundle.lean`, `Audit/EuclideanRetract.lean`
(`EuclideanRetractExtension.lean`, `RetractExtension.lean` and the forms for Euclidean neighborhood
retracts), `Audit/StiefelBundle.lean` (`HomogeneousRetract.lean`, `StiefelBundle.lean`),
`Audit/OrbitDimension.lean` (`OrbitEmbedding.lean`, `OrbitSpace.lean`, `OnePointAction.lean` and the
vendored embedding theorems), `Audit/Mostow.lean`, `Audit/CoveringAction.lean`,
`Audit/CoveringLifts.lean`, `Audit/Centralizer.lean` (`MaximalTori.lean`, `SectionNaturality.lean`),
`Audit/KernelSpectrum.lean`, `Audit/WeylEuler.lean` (`WeylMorse.lean`, `WeylEuler.lean`) and
`Audit/OrientationCover.lean` (`OrientationCover.lean`, `OrientationLift.lean`).

## Transformation groups (T. tom Dieck, *Transformation Groups*), Chapter I

The library results behind Chapter I, Sections 1–8, 10 and 11, of T. tom Dieck, *Transformation
Groups* (de Gruyter Studies in Mathematics 8, 1987) that are not already in the Bredon part above.
The book package `books/transformation-groups` states them in the book's form, by its numbering.
The results are in `TopComb`. The audits include `Audit/TransformationGroupsTomDieck.lean`,
`Audit/MultiplicativePushforward.lean`, `Audit/GroupInduction.lean`, `Audit/TwistedBundles.lean`,
`Audit/NumerableRefinement.lean`, `Audit/TwistedTranslation.lean`, `Audit/IntervalMesh.lean`,
`Audit/TwistedJoin.lean`, `Audit/TwistedJoinMetric.lean`, `Audit/TwistedClassifyingMetric.lean`,
`Audit/TwistedTransport.lean`, `Audit/TwistedMotion.lean`, `Audit/TwistedNumerableTransport.lean`
and `Audit/TwistedClassification.lean`.

* `TransformationGroups/ProperActions.lean`: proper actions in the book's form, through the map
  `θ(g, x) = (x, g x)` (`actionGraphMap`, `properSMul_iff_isProperMap_actionGraphMap`); orbit maps
  of proper actions are proper, isotropy groups compact, orbits closed, and `G ⧸ G_x → X` a closed
  embedding (`ProperSMul.isProperMap_smul_const`, `ProperSMul.isCompact_stabilizer`,
  `ProperSMul.isClosed_orbit`, `ProperSMul.isClosedEmbedding_ofQuotientStabilizer`); the criterion
  for free actions (`properSMul_iff_isClosed_range_and_continuous`); the neighbourhood criterion
  for locally compact Hausdorff groups and its discrete case
  (`properSMul_iff_forall_nhds_isCompact_closure`, `properSMul_iff_forall_nhds_finite`); for
  discrete groups, finite isotropy, `G_x`-invariant neighbourhoods disjoint from their other
  translates, open embeddings `U / G_x → X / G` and covering maps for free proper actions on
  Hausdorff spaces without local compactness (`ProperSMul.exists_isOpen_disjoint_smul`,
  `isOpenEmbedding_subOrbitMap`, `ProperSMul.isCoveringMap_quotientMk`).
* `TransformationGroups/FixedPointSets.lean`: points with larger isotropy as a union of fixed sets
  (`setOf_lt_stabilizer_eq_iUnion`), freeness of the Weyl group action on `G ⧸ H`
  (`rightTranslate_eq_self_iff`), `X^H ∩ X^K = X^{⟨H, K⟩}` (`fixedPoints_inter_fixedPoints`), and
  the continuous action of `G ⧸ N` on `X / N` for normal `N` (`normalQuotientMulAction`,
  `continuousSMul_normalQuotient`).
* `TransformationGroups/InductionAdjunction.lean`: induction `G ×_H −` is left adjoint to
  restriction, on equivariant maps (`TwistedProduct.inductionEquiv`) and on equivariant homotopy
  classes (`TwistedProduct.inductionHomotopyEquiv`).
* `GroupTheory/DoubleCosetOrbits.lean`: `G`-orbits on `G ⧸ H × G ⧸ K`, `H`-orbits on `G ⧸ K` and
  double cosets `H g K` correspond (`orbitProdQuotientEquiv`, `orbitQuotientEquivDoubleCoset`).
* `TransformationGroups/PrincipalBundleMaps.lean`: the translation function `τ_E` of a free action
  (`translationFunction`) and its continuity for principal bundles
  (`HasEquivariantCharts.continuous_translationFunction`); equivariant maps over a base between
  free spaces with continuous `τ` are homeomorphisms
  (`isHomeomorph_of_continuous_translationFunction`);
  induced bundles are principal and bundle maps are induced (`InducedBundle`,
  `HasEquivariantCharts.inducedBundle`, `HasEquivariantCharts.isHomeomorph_toInducedBundle`).
* `TransformationGroups/TwistedBundles.lean` (I(8.7), (8.9)) defines twisted principal bundles
  (`IsTwistedBundle`) using the product topology on `G ⋊[α] Γ`. The action of `(g, γ)` is
  `x ↦ g • (γ • x)`. The stabilizer over the identity coset of `Γ/Λ` is the graph of a twisted
  cocycle with the `G` coordinate inverted (`stabilizer_eq_graph`). The graph models give bundles
  over `Γ/Λ` when the quotient has local sections (`TwistedCocycle.isTwistedBundle`).
* `TransformationGroups/TwistedRealBundles.lean` (I(8.8)) treats complex conjugation on `U(n)`.
  The twisting law is equivalent to the induced involution `[v, x] ↦ [v̄, τ x]` on the associated
  bundle (`TwistedBundle.isTwistedBundle_iff_realAssociated`).
* `TransformationGroups/TwistedBundleLocal.lean` (I(8.9)–(8.10)) describes local objects over one
  orbit. For compact Lie groups `Γ` and `G` and a completely regular Hausdorff total space, the
  slice theorem gives local triviality (`IsTwistedBundle.isLocallyTrivial`).
* `TransformationGroups/TwistedBundleNumerable.lean` defines numerability by an invariant partition
  of unity and maps to the disjoint union of local models (`TwistedBundle.LocalFamily`). The rank
  partition reduces an arbitrary index set to a countable one (`isNumerable_of_partition`).
  Numerable bundles are locally trivial (`IsTwistedBundle.IsNumerable.isLocallyTrivial`).
* `TransformationGroups/TwistedJoin.lean` constructs the countable `MilnorJoin` with continuous
  weights and labels continuous where their weights are positive.
* `TransformationGroups/TwistedJoinBundle.lean` uses the join of local models for the numerable
  twisted bundle of I(8.11)–(8.12) (`TwistedBundle.joinNumerable`). Every numerable twisted
  bundle admits an equivariant map to this join (`TwistedBundle.exists_join_map`).
* `TransformationGroups/TwistedJoinHomotopy.lean` shifts the coordinates of equivariant maps to
  the join to disjoint sets of indices. Interpolation then proves uniqueness up to equivariant
  homotopy (`MilnorJoin.equivariant_homotopy`, I(6.14)).
* `TransformationGroups/TwistedTransport.lean` (I(8.13), (8.15)) gives the actions on pullbacks
  and shows that transport along a cylinder identifies the endpoint pullbacks
  (`pullbacksIso_of_transport`). For discrete structure groups, covering homotopy lifting supplies
  transport without a numerability hypothesis (`hasTransport_of_discrete`).
* `TransformationGroups/TwistedTransportFinite.lean` treats the local moves for finite acting
  groups. Gluing over the orbit space yields transport for locally trivial bundles and identifies
  pullbacks along equivariantly homotopic maps when the parameter space is `T₁` with paracompact
  Hausdorff orbit space (`hasTransport_of_finite`, `pullbacksIso_of_finite`).
* `TransformationGroups/NumerableRefinement.lean` proves Dold's subdivision lemma (I(8.14)).
  A numerable cover of `B × I` gives a numerable cover of `B` with a uniform subdivision of `I`
  over each member. Refinement preserves invariance and countability
  (`exists_invariant_numerable_tube_refinement`, `exists_countable_tube_refinement`).
* `TransformationGroups/TwistedTranslation.lean` extends the translation function equivariantly
  from pairs of points in one fibre to an invariant neighbourhood (`exists_translation_extension`)
  for compact Lie groups, Hausdorff total space `X` and normal `X × X`.
* `TransformationGroups/IntervalMesh.lean` uses minima over compact orbits to choose continuous
  invariant step sizes for transport over an interval (`exists_invariant_mesh`).
* `TransformationGroups/TwistedMotion.lean` converts a translation extension into motion between
  nearby fibres. Iterating the motion gives equivariant transport along sequences that stabilize
  locally (`TwistedMotion.follow`). A continuous step size on the path space of a metrizable
  base gives endpoint lifting over arbitrary parameter spaces (`TwistedMotion.liftEnd`).
* `TransformationGroups/TwistedJoinMetric.lean` proves metrizability of the countable join
  for any metrizable label space (`MilnorJoin.metrizableSpace`).
* `TransformationGroups/TwistedClassifyingMetric.lean` applies this to the local objects
  for compact Lie groups. Both the total space and base of the universal bundle are
  metrizable (`joinTotal_metrizableSpace`, `joinBase_metrizableSpace`).
* `TransformationGroups/TwistedNumerableTransport.lean` proves transport over a cylinder
  and invariance under equivariant homotopy for numerable bundles for compact Lie groups
  (`hasTransport_of_numerable`, `pullbacksIso_of_numerable`).
* `TransformationGroups/TwistedClassification.lean` identifies every numerable twisted
  bundle with a pullback of the join (`exists_iso_join_pullback`). For compact Lie groups
  the pullbacks are isomorphic exactly when the classifying maps are equivariantly
  homotopic (`pullbacksIso_iff`).
* `TransformationGroups/DoldDeformation.lean` glues local deformations over a numerable
  principal bundle. `DoldCylinder.lean` contracts the mapping path space of a homotopy
  equivalence over its target. `DoldFamily.lean` constructs equivariant families of inverses,
  `DoldAssociated.lean` descends them and their homotopies to associated bundles, and
  `DoldPrincipal.lean` supplies the partition of unity and paracompact versions of I(8.16).
  The checks are in `Audit/DoldAssociated.lean`.
* `TransformationGroups/UniversalTwistedMilnor.lean` and `UniversalTwistedJoin.lean` give
  maps to Milnor’s bundle and substitution into joins. `UniversalTwisted.lean` and
  `UniversalTwistedBorel.lean` compare the ordinary and equivariant classifying spaces and
  their Borel constructions for the trivial twist. `UniversalTwistedLift.lean` and
  `UniversalTwistedEquivalence.lean` give equivariant lifts of homotopies and the three
  equivalences in I(8.18). `UniversalTwistedQuotient.lean` gives the quotient bundle and
  the comparison square of I(8.17). See `Audit/UniversalTwisted.lean`.
* `TransformationGroups/BorelComparison.lean`, `BorelComparisonChange.lean`,
  `BorelComparisonClasses.lean`, `BorelComparisonFiber.lean`,
  `BorelComparisonFiberClasses.lean`, `BorelComparisonNatural.lean`,
  `BorelComparisonNaturality.lean`, `BorelComparisonOver.lean`,
  `BorelComparisonRepresentable.lean`, `BorelComparisonRestricted.lean`, and
  `BorelComparisonYoneda.lean` prove I(8.19) by evaluation on the identity, restriction to
  numerable principal spaces and comparison over the classifying space. See
  `Audit/BorelComparison.lean`.
* `TransformationGroups/AbelianBundleAlpha.lean`, `AbelianBundleBorel.lean`,
  `AbelianBundleClasses.lean`, `AbelianBundleClassifying.lean`, `AbelianBundleComparison.lean`,
  `AbelianBundleGeometric.lean`, `AbelianBundleGroup.lean`, `AbelianBundleIso.lean`,
  `AbelianBundleNumerable.lean`, `AbelianBundleOrdinary.lean`, `AbelianBundlePoints.lean`,
  `AbelianBundlePullback.lean`, and `AbelianBundleTotal.lean` construct the abelian group of
  bundle classes, its geometric Borel homomorphism and the comparison on homotopy classes for
  compact Lie groups in I(8.20). See `Audit/AbelianBundle.lean`.
* `TransformationGroups/Lashof.lean` proves the **Lashof–May–Segal isomorphism** I(8.21)
  on all bundle classes over a `G`-complex, more generally over any paracompact Hausdorff
  base, for compact Hausdorff `G` and compact abelian Lie `A`. `LashofLog.lean`,
  `LashofAverage.lean`, `LashofGauge.lean`, `LashofInjective.lean`, `LashofCorrection.lean`
  and `LashofImage.lean` use based logarithms and Haar averaging to prove injectivity and
  characterize the image by pullback to `EG × X`. `LashofNumerable.lean`,
  `LashofUnderlying.lean` and `LashofComparison.lean` give the isomorphisms on numerable
  bundles and on homotopy classes for compact Lie groups over arbitrary bases.
  `LashofCompact.lean`, `LashofSeparation.lean`, `LashofLayers.lean`, `LashofNormal.lean`,
  `LashofComplex.lean` and `LashofParacompact.lean` establish the paracompactness of
  `G`-complexes and their Borel constructions and remove the numerability assumption.
  See `Audit/Lashof.lean`.
* `TransformationGroups/AdmissiblePairs.lean`: `I(X, Y) = {(x, y) | G_x ⊆ G_y}`, the map
  `q : I(X, Y)/G → X/G` and admissible pairs (`isotropyPairs`, `IsAdmissible`); equivariant maps and
  equivariant homotopies as sections and homotopies of sections
  (`IsAdmissible.bijective_isotropyPairsSection`, `IsAdmissible.equivariantHomotopic_iff`);
  admissibility for compact groups, for principal bundles and for products with a trivial space
  (`isAdmissible_of_compactSpace`, `HasEquivariantCharts.isAdmissible`,
  `IsAdmissible.prod_trivial`).
* `TransformationGroups/FamilyExtension.lean`: extension of equivariant maps over one orbit type
  from `X(𝔉)` to `X(𝔉')` through the `H`-fixed points (`exists_extension_of_fixedPoints`,
  `eqOn_of_eqOn_fixedPoints`).
* `TransformationGroups/OrbitCategories.lean`: the orbit categories `Or(G)`, `Or(G, X)`, `π₀(G, X)`,
  `Tr(G, X)`, `Tr₀(G, X)`, `Q₀(G, X)` (`OrbitCat`, `OrbitOver`, `OrbitComponent`, `Transport`,
  `ComponentTransport`, `ComponentQuotient`); `G`-maps `G ⧸ H → X` and their homotopy classes as
  points and path components of `X^H` (`fixedPointEquiv`, `homotopyClassesEquiv`).
* `Algebra/CategoryModules/Tensor.lean`: the tensor product `M ⊗_Γ N` of modules over a small
  category and its universal property (`CatTensor`, `CatTensor.liftEquiv`); the adjunction
  isomorphism `Hom_Λ(A ⊗_Γ B, C) ≅ Hom_Γ(A, Hom_Λ(B, C))` (`CatTensor.homEquiv`).
* `TransformationGroups/MappingSpaces.lean`: the adjoint map `C(X × Y, Z) → C(X, C(Y, Z))` is
  continuous for Hausdorff `X`, an embedding for Hausdorff `X` and `Y`, and a homeomorphism if
  moreover `Y` is locally compact (`continuous_curry_of_t2Space`, `isEmbedding_curry`,
  `isHomeomorph_curry`); the homeomorphism group with the compact-open topology
  (`CompactOpenHomeo`), continuity of composition, evaluation and `G → Homeo(X)`, and its
  topological group structure for compact Hausdorff `X`; the action of `G` on `C(X, Y)`
  (`conjMap`, `continuous_conjMap`); `X^H ≅ C_G(G/H, X)` (`fixedPointHomeomorph`).
* `TransformationGroups/InvariantPartitions.lean`: Haar averages of functions and of partitions of
  unity (`invariantAverage`, `averagePartitionOfUnity`); invariant partitions of unity subordinate
  to invariant open covers of paracompact Hausdorff spaces
  (`exists_invariant_partitionOfUnity_isSubordinate`).
* `TransformationGroups/InductionFormulas.lean`: spaces over `G/H` are induced when `G → G/H` has a
  local section (`isHomeomorph_twistedSMul_fiber_of_hasLocalSection`); the fibre of
  `G ×_H A → G/H` (`twistedProj`, `isEmbedding_mk_one_fiber`) and `G`-maps over `G/H` as `H`-maps
  of fibres (`bijective_restrictFiber`); the double coset formula for discrete groups
  (`doubleCosetMap`, `isOpenEmbedding_doubleCosetMap`, `range_doubleCosetMap`).
* `TransformationGroups/RankCovers.lean`: the numerable cover `U_n = ⋃_{|S| = n} U(S)` of a locally
  finite partition of unity (`rankSet`, `rankFun`, `rankPartition`,
  `support_rankPartition_subset`).
* `TransformationGroups/Coinduction.lean`: coinduction `m_H^G X` (`Coinduced`,
  `Coinduced.continuousSMul`) and its adjunction with restriction (`Coinduced.equiv`); pull-backs
  of `G`-spaces and `p^* f_* = F_* P^*` (`fiberProduct`, `pullbackPushforwardHomeomorph`).
* `TransformationGroups/MultiplicativePushforward.lean` (I(4.13)) takes the product of the fibres
  of `X → A` over each fibre of `f : A → B` for discrete `G`-sets. Reindexing by the pullback
  square gives the equivariant homeomorphism `p^* f₍ₘ₎ X ≅ F₍ₘ₎ P^* X`, natural in `X`
  (`MultiplicativePushforward.baseChange`, `baseChange_natural`).
* `Algebra/CategoryModules/Induction.lean`: free modules on `Γ`-sets and `R Hom(?, y)`, their
  universal properties and projectivity (`freeModule`, `freeModuleHomEquiv`, `freeYonedaHomEquiv`,
  `projective_freeModule`); restriction and induction along functors and the adjunction
  `Ind_F ⊣ Res_F` (`restrictionFunctor`, `inductionFunctor`, `indAdjunction`, `indCompIso`).
* `Algebra/CategoryModules/GroupInduction.lean` (I(11.10)) identifies induction along a group
  homomorphism `G → H` viewed as a functor of one-object categories with induction of
  representations. Inversion converts right modules to left representations (`rightModuleRep`).
  The natural isomorphism `groupInductionIso` is explicit on tensors (`groupInductionIso_tensor`).
* `TransformationGroups/SmashProduct.lean`: pointed `G`-maps, pointed `G`-homotopy and the sets
  `[X, Y]^G_0` (`PointedEquivariantMap`, `PointedEquivariantHomotopyClasses`); the descent of
  equivariant maps and homotopies along `X → X/A` (`Collapse` of `GCW/Quotient.lean`) when they
  send `A` to a fixed point (`Collapse.descendEquivariant`, `Collapse.descendHomotopy`); smash
  products `X ∧ Y` and `Z₊` (`Smash`, `AddBasepoint`).
* `TransformationGroups/PointedInduction.lean`: `G₊ ∧_H X` as `G ×_H X` with `G ×_H {x₀}`
  collapsed (`PointedInduced`) and the pointed induction adjunction
  `[G₊ ∧_H X, Y]^G_0 ≅ [X, res Y]^H_0` (`PointedInduced.homotopyEquiv`).
* `TransformationGroups/RepresentationSpheres.lean`: for a linear isometric action, the fixed set
  `V^H` is a subspace and `S(V)^H` is homeomorphic to a unit sphere (`fixedSubspace`,
  `fixedSphereHomeomorph`); a `G`-space embedding equivariantly in an orthogonal representation of
  a compact Lie group is separable metrizable, finite-dimensional, with finitely many orbit types
  (`necessary_of_isEmbedding_orthogonal`).
* `TransformationGroups/SphereHomogeneous.lean`: tom Dieck I(2.13), `Sⁿ ≅ O(n + 1)/O(n)`: `O(n + 1)`
  acts transitively on the unit sphere (`orbit_single_zero_eq_sphere`), the equivariant
  homeomorphism `sphereHomeomorphQuotient`, and the isotropy group of `e₀` is `O(n)`
  (`stabilizerSphereMulEquiv`).
* `TransformationGroups/NumerableFamilies.lean`: Dold's lemma, a locally finite (and invariant)
  partition of unity with smaller supports from any partition of unity (`doldPartition`,
  `doldPartition_ne_zero`, `doldPartition_smul`); `𝔉`-numerable `G`-spaces and their pull-backs
  (`IsFamilyNumerable`, `IsFamilyNumerable.of_equivariant`).
* `Algebra/CategoryModules/Splitting.lean`: EI-categories (`IsEICategory`), the singular part
  and the splitting functor `S_x M = M(x)/M(x)_s` to modules over the full subcategory on `x`
  (`singularPart`, `splitting`); `S_x R Hom(?, y)` is zero for `y ≇ x` and `R[x]` for `y ≅ x`
  (`splitting_freeYoneda_isZero`, `splittingFreeYonedaIso`); induction of free modules
  (`inductionFreeYonedaIso`) and `S_y E_x = 0` for `x ≇ y` (`splitting_extension_subsingleton`).
* `Algebra/CategoryModules/EISplitting.lean` gives `S_x E_x ≅ id` naturally.
  `EISplittingFree.lean` deals with free presentations and finite type.
  `EISplittingCokernel.lean` removes an isomorphism class of maximal objects from a
  generating set. `EISplittingTheorem.lean` decomposes finite-type projective modules
  into the summands `E_x S_x M`, including a finite version. The checks for I(11.16)–(11.22)
  are in `Audit/EISplitting.lean`.
* `Algebra/CategoryModules/EIKFunctor.lean`, `EIKInduction.lean`, `EIKIrreducible.lean`,
  `EIKOne.lean`, `EIKQuotient.lean`, `EIKSplitting.lean`, `EIKTensor.lean`, `EIKTheory.lean`,
  and `EIKZero.lean` give presentations, splittings and induction for seven K-groups of
  EI-categories. The two K₀ comparisons use `TauCeti.SplitK0`. The restriction formulas use
  bimodules of irreducible arrows. See `Audit/EIKTheory.lean`.
* `Algebra/CategoryModules/EIExternal.lean`, `EIExternalGenerators.lean`,
  `EIExternalExtension.lean` and `EIExternalNatural.lean` compare extension and splitting
  with external tensor products of modules over EI-categories, naturally in both modules.
  `EIExternalExact.lean` and `EIExternalSequence.lean` identify the singular part at a pair
  of objects and give the right-exact sequence of coefficient modules without flatness
  assumptions. See `Audit/EIExternal.lean` for I(11.30)–(11.32).
* `Algebra/CategoryModules/EIRestriction.lean` and `EIRestrictionModules.lean` decompose
  restricted representables along admissible functors using orbits of irreducible arrows.
  `EIRestrictionCover.lean`, `EIRestrictionConverse.lean` and `EIRestrictionFinite.lean`
  detect admissibility by preservation of finite free modules over the integers or, for
  finite source automorphism groups, over any nontrivial commutative ring (I(11.38)–(11.39)).
  `EIRestrictionOrbits.lean`, `EIRestrictionWhitehead.lean` and `EIRestrictionKTheory.lean`
  prove the signed permutation relation in Whitehead groups
  and compute the restriction matrix on the seven K-groups by tensoring with the
  irreducible-arrow bimodules of I(11.42)–(11.43). See `Audit/EIRestriction.lean`.
* [`Algebra/CategoryModules/EIRestrictionResidual.lean`](TopComb/Algebra/CategoryModules/EIRestrictionResidual.lean)
  extends I(11.39)(i) over any nonzero commutative ring `R`. For an EI source,
  admissibility is equivalent to restriction preserving finite free modules if finite
  quotients detect each automorphism of prime order invertible in `R`
  (`kAdmissible_iff_detectable_prime_order`). This includes residually finite and
  virtually torsion-free source automorphism groups.
  See [`Audit/EIRestrictionResidual.lean`](Audit/EIRestrictionResidual.lean).
* [`EIPermutation.lean`](TopComb/Algebra/CategoryModules/EIPermutation.lean) and [`EIPermutationModules.lean`](TopComb/Algebra/CategoryModules/EIPermutationModules.lean) express equivariant changes of basis
  on permutation modules by finitely supported columns. [`EIPermutationBasis.lean`](TopComb/Algebra/CategoryModules/EIPermutationBasis.lean)
  bounds stabilizers, and [`EIPermutationCount.lean`](TopComb/Algebra/CategoryModules/EIPermutationCount.lean) proves the trace identity with
  stabilizer weights. [`EIPermutationLift.lean`](TopComb/Algebra/CategoryModules/EIPermutationLift.lean) lifts the finitely many coefficients to
  an integral polynomial ring and squares the two inverse errors at each iteration.
  Krull intersection gives an integer trace equality, even for coefficients of
  positive characteristic. [`EIRestrictionFixed.lean`](TopComb/Algebra/CategoryModules/EIRestrictionFixed.lean) applies this argument to prove
  I(11.39)(i) over any fixed nonzero commutative ring, with no finiteness
  restriction on the automorphism groups (`kAdmissible_iff_fixed_ring`).
  [`EIAdmissibleOver.lean`](TopComb/Algebra/CategoryModules/EIAdmissibleOver.lean) identifies the orbit and irreducible module conditions in
  I(11.38). See [`Audit/EIPermutationCount.lean`](Audit/EIPermutationCount.lean), [`Audit/EIPermutationLift.lean`](Audit/EIPermutationLift.lean) and
  [`Audit/EIRestrictionFixed.lean`](Audit/EIRestrictionFixed.lean).
* [`TransformationGroups/DiscreteFundamental.lean`](TopComb/TransformationGroups/DiscreteFundamental.lean)
  constructs the discrete equivariant fundamental category `DiscreteFundamental` of I(10.9)
  from orbit maps and path classes in equivariant mapping spaces.
  [`DiscreteSubgroup.lean`](TopComb/TransformationGroups/DiscreteSubgroup.lean),
  [`DiscreteOrbitLift.lean`](TopComb/TransformationGroups/DiscreteOrbitLift.lean),
  [`DiscreteChange.lean`](TopComb/TransformationGroups/DiscreteChange.lean) and
  [`DiscreteChangeFunctor.lean`](TopComb/TransformationGroups/DiscreteChangeFunctor.lean)
  lift paths of orbit maps and identify the subgroup category in ambient homogeneous
  coordinates (`DiscreteSubgroup.induced`).
* [`DiscreteAdmissible.lean`](TopComb/TransformationGroups/DiscreteAdmissible.lean),
  [`DiscreteIndex.lean`](TopComb/TransformationGroups/DiscreteIndex.lean) and
  [`DiscreteInduction.lean`](TopComb/TransformationGroups/DiscreteInduction.lean)
  prove admissibility of change of groups for a closed finite-index subgroup of a
  compact group. The index counts restricted orbits with the prescribed stabilizer
  and path component in the fixed space (`changeGroup_admissible`, `changeGroup_index`).
  [`DiscreteManifold.lean`](TopComb/TransformationGroups/DiscreteManifold.lean) gives the
  equal-dimensional case by invariance of domain (`manifoldChange_admissible`).
  See [`Audit/DiscreteAdmissible.lean`](Audit/DiscreteAdmissible.lean) for I(11.40).
* [`TransformationGroups/FundamentalOrbit.lean`](TopComb/TransformationGroups/FundamentalOrbit.lean)
  defines the equivariant fundamental category of a compact group and its projections.
  [`FundamentalOrbitUnderlying.lean`](TopComb/TransformationGroups/FundamentalOrbitUnderlying.lean)
  recovers the underlying fundamental groupoid for the trivial group.
  [`FundamentalOrbitExact.lean`](TopComb/TransformationGroups/FundamentalOrbitExact.lean),
  [`FundamentalOrbitComponents.lean`](TopComb/TransformationGroups/FundamentalOrbitComponents.lean)
  and [`FundamentalOrbitDiscrete.lean`](TopComb/TransformationGroups/FundamentalOrbitDiscrete.lean)
  give the automorphism sequences I(10.8) and I(10.10).
  [`FundamentalOrbitCover.lean`](TopComb/TransformationGroups/FundamentalOrbitCover.lean)
  constructs the contravariant universal covering functor I(10.13).
  [`FundamentalOrbitPullback.lean`](TopComb/TransformationGroups/FundamentalOrbitPullback.lean),
  [`FundamentalOrbitTopology.lean`](TopComb/TransformationGroups/FundamentalOrbitTopology.lean)
  and [`FundamentalOrbitGroup.lean`](TopComb/TransformationGroups/FundamentalOrbitGroup.lean)
  give the topology of the extension and prove continuity of the group operations.
* [`FundamentalOrbitLift.lean`](TopComb/TransformationGroups/FundamentalOrbitLift.lean)
  lifts loops and homotopy squares in a principal orbit quotient.
  [`FundamentalOrbitBorel.lean`](TopComb/TransformationGroups/FundamentalOrbitBorel.lean)
  and [`FundamentalOrbitComparison.lean`](TopComb/TransformationGroups/FundamentalOrbitComparison.lean)
  identify discrete automorphisms with the fundamental group of the Borel space
  (`FundamentalOrbit.borelEquiv`).
  [`FundamentalOrbitFibration.lean`](TopComb/TransformationGroups/FundamentalOrbitFibration.lean)
  proves the Hurewicz fibration property in Milnor's join model.
  [`FundamentalOrbitSequence.lean`](TopComb/TransformationGroups/FundamentalOrbitSequence.lean)
  compares the maps on fundamental groups from fibre inclusion and projection in I(10.12).
  See [`Audit/FundamentalOrbit.lean`](Audit/FundamentalOrbit.lean).

## Manifolds with boundary and one-manifolds

Topological manifolds with boundary, defined without a chosen atlas, and the classification of
one-manifolds with boundary, used for Section IV.4 of G. E. Bredon, *Introduction to Compact
Transformation Groups*. Namespace `TopComb`.

* `Manifold/WithBoundary.lean`: topological manifolds with boundary without a chosen atlas.
  `IsManifoldWithBoundaryOfDim X k`: every point has an open neighbourhood homeomorphic to an open
  subset of `EuclideanHalfSpace (k + 1)`; the boundary `manifoldBoundary X k` consists of the points
  sent to the boundary hyperplane by some such homeomorphism. Every chart detects boundary points
  (`mem_manifoldBoundary_iff_of_chart`, by TauCeti's invariance of the boundary), the boundary is
  closed (`isClosed_manifoldBoundary`), open subsets and homeomorphic spaces inherit the predicate
  and the boundary (`IsManifoldWithBoundaryOfDim.subtype`, `manifoldBoundary_subtype`,
  `isManifoldWithBoundaryOfDim_congr`), and the predicate is the existence of a
  `ChartedSpace (EuclideanHalfSpace (k + 1)) X`
  (`isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace`) with Mathlib's boundary
  (`manifoldBoundary_eq_boundary`).
* `Manifold/OneManifoldCharts.lean`, `Manifold/OneManifold.lean`: the classification of
  one-manifolds with boundary. Arcs are open partial homeomorphisms `ℝ → Y` with source a bounded
  open interval (`OneManifold.mkArc`); by the two-chart lemma (`OneManifold.exists_glue`), two arcs
  of a Hausdorff space whose targets meet either make the space a circle or glue to an arc whose
  target is the union of the two targets. By exhaustion, a connected, Hausdorff, second countable
  space covered by arcs is `ℝ` or the circle (`OneManifold.nonempty_homeomorph_real_or_circle`);
  the interior of a connected one-manifold with boundary is connected
  (`OneManifold.isPreconnected_compl_manifoldBoundary`), and each boundary point closes it at one
  end. Result: a connected, Hausdorff, second countable one-manifold with boundary is homeomorphic
  to `[0, 1]`, the circle, `[0, ∞)` or `ℝ`, with the boundary at the end points
  (`classification_oneManifold`, `classification_oneManifold_of_compactSpace`,
  `classification_oneManifold_of_noncompactSpace`).

| Result | Lean | File |
| --- | --- | --- |
| invariance of the boundary, closedness, `ChartedSpace` form | `mem_manifoldBoundary_iff_of_chart`, `isClosed_manifoldBoundary`, `isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace`, `manifoldBoundary_eq_boundary` | `Manifold/WithBoundary.lean` |
| the two-chart lemma for arcs | `OneManifold.exists_glue` | `Manifold/OneManifoldCharts.lean` |
| classification of connected one-manifolds with boundary | `classification_oneManifold`, `classification_oneManifold_of_compactSpace`, `classification_oneManifold_of_noncompactSpace` | `Manifold/OneManifold.lean` |

The audit is `Audit/OneManifold.lean`.

## Polygon models of closed surfaces (arXiv:2107.09816, Theorem 1.7(b), case `p = 2`)

The interface for the continuous injection of closed surfaces into `ℝ⁴` used in the proof of
Theorem 1.7(b) of arXiv:2107.09816 for `p = 2`. Namespace `TopComb.Surface`.

* `Manifold/Surface/Model.lean`: the models `Polygon w`, the closed unit disc of `ℂ` with its
  boundary circle divided into `2 n` arcs (`edgePoint`) identified in pairs by an edge pairing
  `w : EdgePairing n` (a fixed-point-free involution of the edges and, for each pair, whether the
  gluing reverses the counterclockwise direction), with the quotient topology; for example
  `EdgePairing.sphere` (word `a a⁻¹`) and `EdgePairing.projectivePlane` (word `a a`). Two
  propositions, both proved: `SurfaceNormalFormStatement` (every compact connected smooth surface
  without boundary is homeomorphic to a model; half A3, `surfaceNormalFormStatement`) and `ModelInjectsStatement` (every model admits a continuous injection
  into `ℝ⁴`; `BModelInjects.lean`). They imply `ClosedSurfaceInjectsStatement`, a
  continuous injection into `ℝ⁴` of every compact smooth surface without boundary, with any number
  of components (`closedSurfaceInjectsStatement_of_statements`), through the general
  `exists_continuous_injective_of_forall_connectedComponent` (a compact, locally connected space
  injects as soon as each of its connected components does).
* `Manifold/Surface/BModelInjects.lean`: `ModelInjectsStatement` is proved
  (`modelInjectsStatement`). In polar coordinates `r · exp (2 π i x / (6 n))` on the disc, the
  boundary circle runs through a closed walk of `6 n` vertices on the quotient graph of the
  boundary (vertex classes and two subdivision points per pair of edges), numbered by integers
  (`ModelInjects.code`). The closed polygon `C_s` in `ℝ³` has its vertices at the parameters
  `code k + s k / (6 n)` of the moment curve `t ↦ (t, t², t³)`; segments with endpoints on the
  moment curve meet only in common endpoints or coincide (`segment_moment`), so `C_s` is
  embedded for `0 < s ≤ 1` and `C_0` identifies exactly the points identified in the model. The
  injection is `r · exp (2 π i x / (6 n)) ↦ (r · C_{1 - r} (x), r)`. With
  `SurfaceNormalFormStatement` this gives `ClosedSurfaceInjectsStatement`
  (`closedSurfaceInjectsStatement_of_surfaceNormalFormStatement`).

| Result | Lean | File |
| --- | --- | --- |
| the polygon models | `EdgePairing`, `PolygonRel`, `Polygon`, `Polygon.mk_edgePointDisk` | `Manifold/Surface/Model.lean` |
| injections from the components | `exists_continuous_injective_of_forall_connectedComponent` | `Manifold/Surface/Model.lean` |
| the two halves imply the injection of closed surfaces | `closedSurfaceInjectsStatement_of_statements` | `Manifold/Surface/Model.lean` |
| segments with endpoints on the moment curve in `ℝ³` | `segment_moment` | `Manifold/Surface/BModelInjects.lean` |
| the closed polygons `C_s`: embedded for `s > 0`, the quotient graph for `s = 0` | `ModelInjects.eq_of_wcoord_eq`, `ModelInjects.mk_bpt_eq_of_wcoord_eq`, `ModelInjects.wcoord_pair` | `Manifold/Surface/BModelInjects.lean` |
| every model injects into `ℝ⁴` | `modelInjectsStatement`, `ModelInjects.exists_continuous_injective` | `Manifold/Surface/BModelInjects.lean` |
| the normal form gives the injection of closed surfaces | `closedSurfaceInjectsStatement_of_surfaceNormalFormStatement` | `Manifold/Surface/BModelInjects.lean` |

The audits are `Audit/SurfaceModel.lean` and `Audit/SurfaceBModelInjects.lean`.

Half A1 (the induction over the handles of a Morse function):

* `Manifold/Surface/A1HandleInduction.lean`: `HandleClosed n P`, the closure of a property
  `P X B` of spaces with a distinguished subset under empty spaces, homeomorphisms and the
  attachment of finitely many handles `𝔻 k × 𝔻 (n - k)` along `B` in the pushout form of TauCeti's
  `IsMorse.exists_isPushout_sublevel_handles`. For a Morse function `f` on a compact manifold,
  `P {f ≤ a} f⁻¹(a)` holds for every regular value `a` (`HandleClosed.sublevel`, by induction over
  the critical values with TauCeti's `exists_sublevelHomeomorph` across regular bands), hence
  `P M ∅` (`HandleClosed.holds`). The interface `HandleModelStatement` for halves A2 and A3 gives
  `SurfaceNormalFormStatement` (`surfaceNormalFormStatement_of_handleModelStatement`).
* `Manifold/Surface/A1SingleHandle.lean`: `SingleHandleClosed n P`, the same with one handle at a
  time, implies `HandleClosed n P` (`SingleHandleClosed.handleClosed`: the intermediate spaces are
  closed subspaces of the family pushout, each a pushout by TauCeti's closed-cover criterion); the
  interface `SingleHandleModelStatement` (`surfaceNormalFormStatement_of_singleHandleModelStatement`).

| Result | Lean | File |
| --- | --- | --- |
| induction over handles | `HandleClosed`, `HandleClosed.sublevel`, `HandleClosed.holds` | `Manifold/Surface/A1HandleInduction.lean` |
| one handle at a time | `SingleHandleClosed`, `SingleHandleClosed.handleClosed`, `SingleHandleClosed.holds` | `Manifold/Surface/A1SingleHandle.lean` |
| interface for A2 and A3 | `SingleHandleModelStatement`, `surfaceNormalFormStatement_of_singleHandleModelStatement` | `Manifold/Surface/A1SingleHandle.lean` |

The audit is `Audit/SurfaceA1.lean`.

## Whitney's generic projection

The strong Whitney embedding theorem up to smoothness, for Theorem 1.7(b) of arXiv:2107.09816
(row 75): generic linear projections of a compact smooth manifold, the reduction to connected
manifolds, the case of curves, Whitney's kinks with the pairing of the double points for the
Whitney trick, the Whitney pairs in chart form, and a continuous injection of every compact smooth
`p`-manifold, `p ≥ 1`, into `ℝ^{2p}`. Namespace `TopComb.StrongWhitney`; the
paths are in `Manifold/StrongWhitney/`.

* `DimLE.lean`: sets of dimension at most `a` (countably many `C¹` images of open subsets of
  `ℝ^a`), regular level sets,
  Haar-nullity in higher dimension, spheres, and the parameter count: the solutions `(q, A)` of an
  equation `Ψ (q, A) = 0` that is linear and onto in `A` have dimension at most
  `dim q + dim A - (number of equations)` (`smoothDimLE_solve_linear`, `smoothDimLE_bad_params`).
* `Veronese.lean`: the cubic lift `z ↦ (z, ‖z‖², ‖z‖² z, z ⊗ z)`; its secants and tangent vectors
  at two distinct points are linearly independent, and so are the two secants from a point to two
  others (`veronese_secant_tangent_indep`, `veronese_secant_indep`).
* `Generic.lean`: for a countable family of immersed pieces `φ i : ℝ^p → F` in general position
  (`GeneralPosition`), almost every linear `A : F → ℝ^m` gives immersions, separates values for
  `m = 2p + 1` (`GeneralPosition.exists_odd`), and for `m = 2p` has transverse double points and
  no triple points (`GeneralPosition.exists_even`).
* `Charts.lean`: injectivity and image of the derivative of a map on a manifold, read in a chart
  (`fderiv_comp_extChartAt_symm`, through Mathlib's `mvfderiv`); local injectivity of maps with
  injective derivative (`exists_mem_nhds_injOn_of_injective_fderiv`).
* `Defs.lean`: `IsSelfTransverseImmersion p f`: `f : M → ℝ^d` is a smooth immersion with finitely
  many double points, transverse branches at each, and no triple points. `IsWhitneyPaired p f`:
  the double points of `f : M → ℝ^{2p}` are paired, in one chart `φ`, by disjoint Whitney arcs
  (chart segments meeting the double points only at their ends) with opposite signs relative to
  the arcs (the chart derivatives at the two double points differ by a map of negative
  determinant).
* `Projection.lean`: Mathlib's embedding `M → ℝ^N` lifted by `veronese` is in general position in
  finitely many charts (`exists_generalPosition`); hence **the weak Whitney embedding theorem**
  and self-transverse immersions into `ℝ^{2p}` for `1 ≤ p`.
* `Components.lean`: a compact, locally connected space has a continuous injection into `ℝ^d`,
  `d ≥ 1`, once each connected component has one (finitely many open components, shrunk into
  disjoint balls); a compact Hausdorff manifold modelled on `ℝ¹` has a continuous injection into
  `ℝ²` (each component is a circle, by lib's classification of one-manifolds).
* `Kink.lean`: Whitney's kink `v ↦ (v - c s β(v) e, β(v) e + s β(v) (v - s e))` (`s = ⟪e, v⟫`,
  `β` a bump of `‖v‖²`): the inclusion `v ↦ (v, 0)` off a ball, an immersion with exactly one
  double point `±e`, at which the branches are transverse.
* `KinkLocal.lean`: the kink glued into a chart expression `g` with injective derivative, in the
  graph coordinates of `g` (inverse function theorem): one new transverse double point at two
  prescribed nearby points, a sign chosen by a reflection (`exists_localKink`).
* `KinkGlue.lean`: chart signs of double points (`chartPair`, `chartDet`) and kinks on a
  self-transverse immersion of a compact manifold (`exists_kink`).
* `Pairs.lean`: self-transverse immersions are invariant under diffeomorphisms; the double points
  are carried onto a moment curve in one chart (TauCeti's homogeneity of finite configurations),
  each is paired with a kink of opposite sign, and the Whitney arcs are chords of the moment curve
  (`disjoint_segment_moment`, `moment_not_mem_segment`): `exists_isWhitneyPaired`.
* `ChartForm.lean`: Whitney pairs in chart form (`WhitneyChartPair.IsFor`) from a Whitney pairing
  (`exists_whitneyChartPairs`): thin affine boxes around the chords (`exists_box`), opposite
  2-intersection signs from a relation `[A' | B'] = [A | B] ∘ T`, `det T < 0`
  (`sign₂_eq_neg_of_coprod`), and generic apices of the cones over the Whitney circles, by a
  dimension count (`smoothDimLE_badApex`, `exists_apices`; `p + 2 < 2p` and `2 + 2 < 2p`).
* `Injection.lean`: the Whitney moves of a Whitney pairing
  (`exists_continuous_injective_of_isWhitneyPaired`, from `exists_injective_of_whitneyChartPairs`
  and the PL move `whitneyMoveCellsIn`) and **continuous injections of closed manifolds into
  `ℝ^{2p}`** (`exists_continuous_injective_two_mul`; `p = 1` by the circles, `p = 2` by the normal
  form of closed surfaces, `p ≥ 3` component by component by the Whitney trick).

| Result | Lean | File |
| --- | --- | --- |
| weak Whitney embedding: a compact smooth `p`-manifold embeds smoothly in `ℝ^{2p+1}` | `exists_embedding_two_mul_add_one` | `Manifold/StrongWhitney/Projection.lean` |
| a compact smooth `p`-manifold, `1 ≤ p`, has a self-transverse immersion into `ℝ^{2p}` | `exists_isSelfTransverseImmersion`, `IsSelfTransverseImmersion` | `Manifold/StrongWhitney/Projection.lean`, `Manifold/StrongWhitney/Defs.lean` |
| generic linear projections of pieces in general position | `GeneralPosition.exists_odd`, `GeneralPosition.exists_even` | `Manifold/StrongWhitney/Generic.lean` |
| the cubic lift is in general position | `veronese_secant_tangent_indep`, `veronese_secant_indep` | `Manifold/StrongWhitney/Veronese.lean` |
| parameter counts | `smoothDimLE_solve_linear`, `smoothDimLE_bad_params` | `Manifold/StrongWhitney/DimLE.lean` |
| continuous injections from the connected components | `exists_continuous_injective_of_components` | `Manifold/StrongWhitney/Components.lean` |
| closed curves: a compact `1`-manifold has a continuous injection into `ℝ²` | `exists_continuous_injective_two_of_one` | `Manifold/StrongWhitney/Components.lean` |
| a compact connected smooth `p`-manifold, `p ≥ 3`, has a self-transverse immersion into `ℝ^{2p}` with Whitney-paired double points | `exists_isWhitneyPaired`, `IsWhitneyPaired` | `Manifold/StrongWhitney/Pairs.lean`, `Manifold/StrongWhitney/Defs.lean` |
| kinks: a new transverse double point of prescribed sign at two prescribed points | `exists_kink`, `exists_localKink` | `Manifold/StrongWhitney/KinkGlue.lean`, `Manifold/StrongWhitney/KinkLocal.lean` |
| Whitney's kink: one double point, transverse | `Kink.model_eq_model_iff`, `Kink.injective_fderiv_model`, `Kink.bijective_coprod_fderiv_model` | `Manifold/StrongWhitney/Kink.lean` |
| diffeomorphisms of the source preserve self-transverse immersions | `IsSelfTransverseImmersion.comp_diffeomorph_symm` | `Manifold/StrongWhitney/Pairs.lean` |
| Whitney pairs in chart form from a Whitney pairing, with disjoint cubes and cones | `exists_whitneyChartPairs`, `exists_box`, `sign₂_eq_neg_of_coprod`, `exists_apices` | `Manifold/StrongWhitney/ChartForm.lean` |
| a self-transverse immersion with a Whitney pairing, `p ≥ 3`, gives a continuous injection | `exists_continuous_injective_of_isWhitneyPaired` | `Manifold/StrongWhitney/Injection.lean` |
| a compact smooth `p`-manifold, `p ≥ 1`, has a continuous injection into `ℝ^{2p}` | `exists_continuous_injective_two_mul`, `exists_continuous_injective_two_mul_of_three_le` | `Manifold/StrongWhitney/Injection.lean` |

The audit is `Audit/StrongWhitney.lean`.

### Half A2: polygon complexes and their homeomorphisms

Models of compact surfaces with boundary for `SurfaceNormalFormStatement` (proved in half A3).

* `Manifold/Surface/A2Quotient.lean`: homeomorphisms between quotient spaces from quotient maps
  with the same fibres (`homeomorphOfFibers`) and from maps matching the relations
  (`quotHomeomorphOfMap`).
* `Manifold/Surface/A2Disk.lean`: polar coordinates in turns (`polarD`), angle maps (lifts of
  orientation-preserving homeomorphisms of the circle) and the homeomorphisms of the disc they
  induce (`AngleMap.diskHomeomorph`), piecewise linear angle maps (`AngleMap.pl`), and the squash
  maps `squashUp`, `squashDown` of the disc onto its two halves, which glue two discs along a
  boundary arc.
* `Manifold/Surface/A2Complex.lean`: polygon complexes `PolyComplex` (finitely many discs, the
  boundary circle of each divided into edges of equal length, the edges glued in pairs or free),
  their spaces `PolyComplex.Space`, homeomorphisms from maps of the discs, rotations and
  reflections of discs.
* `Manifold/Surface/A2Merge.lean`: two discs glued along an edge form one disc
  (`MergeData.mergeHomeomorph`); a connected polygon complex without free edges, with at least two
  edges on each disc, is homeomorphic to a polygon model (`exists_homeomorph_polygon`).
* `Manifold/Surface/A2Handle.lean`: the 0-, 1- and 2-handle operations as one operation, a new
  disc glued along some of its edges to free edges of a complex (`GlueData.toComplex`); the
  adjunction space, a quotient of `P.Space ⊕ Disk`, is homeomorphic to the space of the new
  complex (`GlueData.glueHomeomorph`), and its free boundary is described by
  `GlueData.freeBoundary_toComplex`.
* `Manifold/Surface/A2Subdivide.lean`: a free edge divided at an interior parameter becomes two
  free edges (`SubdivData.homeomorph`, with its values on the edges).

| Result | Lean | File |
| --- | --- | --- |
| homeomorphisms of quotients | `homeomorphOfFibers`, `quotHomeomorphOfMap` | `Manifold/Surface/A2Quotient.lean` |
| homeomorphisms of the disc | `AngleMap.diskHomeomorph`, `AngleMap.pl`, `squashUp_eq_squashDown_iff` | `Manifold/Surface/A2Disk.lean` |
| polygon complexes | `PolyComplex`, `PolyComplex.Space`, `rotateHomeomorph`, `reflectHomeomorph` | `Manifold/Surface/A2Complex.lean` |
| normal form of polygon complexes | `MergeData.mergeHomeomorph`, `exists_homeomorph_polygon` | `Manifold/Surface/A2Merge.lean` |
| attaching a disc (handles) | `GlueData.toComplex`, `GlueData.glueHomeomorph`, `GlueData.freeBoundary_toComplex` | `Manifold/Surface/A2Handle.lean` |
| subdividing a free edge | `SubdivData.toComplex`, `SubdivData.homeomorph` | `Manifold/Surface/A2Subdivide.lean` |

The audits are `Audit/SurfaceA2Quotient.lean`, `Audit/SurfaceA2Disk.lean`,
`Audit/SurfaceA2Complex.lean`, `Audit/SurfaceA2Merge.lean`, `Audit/SurfaceA2Handle.lean` and
`Audit/SurfaceA2Subdivide.lean`.

### Half A3: the handle steps and the normal form

`SurfaceNormalFormStatement` is proved: the property "`(X, B)` has a polygon complex model with
boundary cycles" (`HasModel`) is closed under attaching single handles (`SingleHandleClosed 2`),
and at the top level a connected model without free edges is a polygon model.

* `Manifold/Surface/A3Circle.lean`: continuous injections of the circle into itself are onto, an
  embedded arc of the circle lifts to a strictly monotone angle (`exists_lift_arc`), embedded
  circles and arcs in a periodic curve (`exists_homeomorph_of_range_subset`,
  `exists_lift_of_range_subset`), the cone over a homeomorphism of the circle
  (`coneHomeomorph`).
* `Manifold/Surface/A3Boundary.lean`: boundary cycles of a polygon complex (`PolyComplex.Bdry`:
  cycles of oriented free edges, every free edge once, starting points distinct), their curves
  (`PolyComplex.curve`), injective with disjoint images (`Bdry.curve_inj`); interior points of
  free edges are glued to nothing (`eq_point_of_proj_eq`).
* `Manifold/Surface/A3Subdiv.lean`: boundary cycles after a subdivision; every point of the free
  boundary becomes a vertex (`PolyComplex.exists_isStart`).
* `Manifold/Surface/A3Glue.lean`: a TopCat pushout attaching a handle to a modelled space is the
  space of a complex with a new disc (`exists_homeomorph_glue`).
* `Manifold/Surface/A3Disks.lean`, `A3Square.lean`: the handles as closed discs; the `1`-handle
  with prescribed boundary map (`SqData.exists_squareHomeomorph`).
* `Manifold/Surface/A3Lift.lean`, `A3Parts.lean`, `A3OneBdry.lean`: boundary cycles after a `0`-,
  `2`- and `1`-handle (`bdryZero`, `bdryTwo`, `bdryOfParts`, `bdryOfArcsA`, `…B`, `…C`).
* `Manifold/Surface/A3Handles.lean`, `A3Arc.lean`, `A3OneGlue.lean`, `A3HandleOne.lean`: models
  (`Model`) and the three handle steps (`exists_model_zero`, `exists_model_two`,
  `exists_model_one`), with the normalization of the attaching arcs (`Bdry.normalize_arc`).
* `Manifold/Surface/A3NormalForm.lean`: `singleHandleClosed_hasModel`,
  `singleHandleModelStatement`, `surfaceNormalFormStatement`.

| Result | Lean | File |
| --- | --- | --- |
| embedded circles and arcs | `exists_homeomorph_of_range_subset`, `exists_lift_of_range_subset` | `Manifold/Surface/A3Circle.lean` |
| boundary cycles | `PolyComplex.Bdry`, `Bdry.curve_inj`, `PolyComplex.exists_isStart` | `Manifold/Surface/A3Boundary.lean`, `A3Subdiv.lean` |
| handle as a new disc | `exists_homeomorph_glue` | `Manifold/Surface/A3Glue.lean` |
| handle steps | `exists_model_zero`, `exists_model_one`, `exists_model_two` | `Manifold/Surface/A3Handles.lean`, `A3HandleOne.lean` |
| normal form of closed surfaces | `singleHandleModelStatement`, `surfaceNormalFormStatement` | `Manifold/Surface/A3NormalForm.lean` |

The audit is `Audit/SurfaceA3.lean`.

## Locally smooth actions (G. E. Bredon, Chapter IV)

The library results behind Sections IV.1, IV.3 and IV.4 (principal orbits, the dimensions of the
orbit-type strata and the manifold part of the orbit space), Lemma IV.5.1, Proposition IV.9.1 and
Exercises II.2 and IV.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*. The book
package `books/compact-transformation-groups` states them by the book's numbering. Namespace
`TopComb`. Locally smooth actions are defined through linear slices; the book's linear tubes
`G ×_{G_x} ℝᵐ → X` (p. 170) are the tubes of such slices
(`isLocallySmooth_iff_forall_exists_linearTube`).

* `TransformationGroups/LocallySmooth.lean`: linear slices (`IsLinearSlice`: a slice `S` at `x`
  with a continuous orthogonal representation `G_x →* O(m)` and an equivariant homeomorphism
  `S ≃ₜ ℝᵐ`), locally smooth actions (`IsLocallySmooth`) and principal isotropy groups
  (`IsPrincipalIsotropy`: an isotropy group of which every isotropy group contains a conjugate).
* `TransformationGroups/LocallySmoothTube.lean`: linear slices from tubes with linear fibres
  (`isLinearSlice_of_isTube`), linear slices inside every neighbourhood, translates, images under
  equivariant embeddings, invariant open subsets (`IsLocallySmooth.subtype`), the book's
  definition through linear tubes (`isLocallySmooth_iff_forall_exists_linearTube`), and charts at
  stationary points in which the fixed set is a linear subspace
  (`IsLocallySmooth.exists_fixedPoints_chart`).
* `TransformationGroups/LocallySmoothDifferentiable.lean`: smooth actions of compact Lie groups on
  smooth manifolds without boundary (Hausdorff, second countable) are locally smooth
  (`isLocallySmooth_of_contMDiffSMul`, from the vendored slice theorem), and so are orthogonal
  actions on `ℝⁿ` (`isLocallySmooth_orthogonalMulAction`).
* `TransformationGroups/LocallySmoothRestrict.lean`: double coset slices in a compact Lie group
  (`exists_doubleCosetSlice`), restriction to closed subgroups (`IsLocallySmooth.subgroup`,
  Proposition IV.1.1), and locally smooth spaces are locally Euclidean
  (`IsLocallySmooth.exists_isOpen_homeomorph`).
* `TransformationGroups/LocallySmoothOrbitTypes.lean`: isotropy groups in a linear slice
  (`stabilizer_eq_map_of_linearSlice`) and finitely many orbit types near a compact set
  (`IsLocallySmooth.finite_image_orbitTypeOf`, Proposition IV.1.2).
* `TransformationGroups/LocallySmoothFixed.lean`: the normalizer `N(K)` acts locally smoothly on
  the fixed set `X^K` (`isLocallySmooth_fixedSubMulAction`, Lemma IV.5.1).
* `TransformationGroups/StationaryFundamentalGroup.lean`: an element of a path connected group
  fixing `x` acts on `π₁(X, x)` by an inner automorphism (`exists_mapOfEq_smul_eq_conj`,
  Proposition IV.9.1).
* `TransformationGroups/OrthogonalOrbitTypes.lean`: orthogonal actions of compact Lie groups have
  finitely many orbit types (`finite_range_orbitTypeOf_orthogonalMulAction`, Exercise II.2), also
  on the unit sphere, and the unit sphere of an orthogonal representation on `ℝⁿ` is locally
  smooth with linear slices of dimension less than `n`
  (`exists_isLinearSliceOfDim_orthogonalSphere`, `isLocallySmooth_orthogonalSphere`).
* `TransformationGroups/PrincipalOrbit.lean`: principal, exceptional and singular orbits
  (`IsPrincipalOrbit`, `IsExceptionalOrbit`, `IsSingularOrbit`, by the finiteness of `G_x/H` for a
  principal isotropy group `H ⊆ G_x`); the principal orbit theorem
  (`exists_isPrincipalIsotropy_of_isLocallySmooth`, Theorem IV.3.1), by induction on the dimension
  of orthogonal representations (`linearPrincipalOrbits`) and a passage from local to global
  (`exists_isPrincipalIsotropy_of_local`); Theorem IV.3.2 (`isPrincipalIsotropy_slice`,
  `isPrincipalOrbit_iff_forall_smul_eq`, `univ_smul_inter_pointsOfType_stabilizer`); and
  Exercise IV.1 for effective actions (`IsPrincipalIsotropy.eq_bot_of_commute`).
* `Dimension/ManifoldDimension.lean`: covering dimension of locally Euclidean spaces. A point
  is locally Euclidean of dimension `m` (`IsLocallyEuclideanAt x m`) when it has an open
  neighbourhood homeomorphic to `ℝᵐ`; this `m` is unique (`IsLocallyEuclideanAt.eq`), and a space
  all of whose points are locally `ℝᵐ` has dimension `m`
  (`coveringDim_eq_of_forall_isLocallyEuclideanAt`, `coveringDim_eq_of_chartedSpace`). Products
  and bundles (`coveringDim_le_add_of_forall_exists_prod`), and the sum theorem for countably many
  locally closed sets in the additive form `dim Z + k ≤ d`
  (`coveringDim_add_le_of_countable_isLocallyClosed_cover`).
* `TransformationGroups/StrataHomogeneous.lean`: dimensions of homogeneous spaces of compact Lie
  groups: `dim G/K = dim G/L + dim L/K` for `K ≤ L` (`coveringDim_quotient_eq_add`), `L/K` is
  finite iff `dim G/K = dim G/L` (`finite_quotient_iff_coveringDim_eq`), and
  `dim G(x) = dim G/G_x` (`coveringDim_orbit`).
* `TransformationGroups/StrataDimension.lean`: the strata `M*_(K)` (`quotientPointsOfType`),
  `B_(K)` and `E_(K)` (`singularSet`, `exceptionalSet`); `M_(K)` is locally closed
  (`isLocallyClosed_pointsOfType`) and, in a linear slice, corresponds to the fixed subspace of the
  representation (`mem_pointsOfType_iff_mem_orthogonalFixed`); cones in a slice give lower bounds
  for the dimensions near other strata (`IsSlice.exists_cone_le_coveringDim`).
* `TransformationGroups/StrataComponents.lean`: finite unions of preconnected sets
  (`IsFiniteUnionPreconnected`); for a locally smooth action every orbit has an invariant open
  neighbourhood meeting each stratum in finitely many components
  (`IsLocallySmooth.exists_finite_connectedComponents`), by induction over orthogonal
  representations.
* `TransformationGroups/StrataEstimates.lean`: Theorem IV.3.3 to (3.10) for compact Lie groups
  acting locally smoothly on Hausdorff, second countable spaces: the strata are locally Euclidean
  (`exists_isLocallyEuclideanAt_pointsOfType`), `dim C = ⨆ dim (C ∩ M_(K))`
  (`coveringDim_eq_iSup_inter_pointsOfType`), frontier bounds
  (`coveringDim_closure_diff_connectedComponentIn_add_one_le`), `dim B_(K) + 2 ≤ dim M_(K)` and
  `dim E_(K) + 1 ≤ dim M_(K)` (`coveringDim_singularSet_add_two_le`,
  `coveringDim_exceptionalSet_add_one_le`), `dim M/G + dim G/H = n`
  (`coveringDim_orbitSpace_add_eq`), and special exceptional orbits
  (`IsSpecialExceptionalOrbit`, `coveringDim_exceptionalSet_diff_add_two_le`). Local bounds at
  linear slices are combined by the countable sum theorem.

* `TransformationGroups/ConeModels.lean`, `TransformationGroups/LinearOrbitSpace.lean`,
  `TransformationGroups/ManifoldPart.lean`: the manifold part of the orbit space (Section IV.4).
  Open cones on a point, an arc and a circle are manifolds with boundary (a half-line, a
  half-plane, a plane: `isManifoldWithBoundaryOfDim_openCone_of_subsingleton`,
  `isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc`,
  `isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle`), and so are products with `ℝᵇ`
  (`IsManifoldWithBoundaryOfDim.prod_euclideanSpace`). The orbit space of an orthogonal
  representation splits as `ℝᵐ/K ≅ W/K × V^K` (`orthogonalFixedHomeomorph`) and is a manifold with
  boundary in codimension at most `2` (`isManifoldWithBoundaryOfDim_orthogonal_zero`,
  `isManifoldWithBoundaryOfDim_orthogonal_one`, the latter by the classification of
  one-manifolds). The codimension is read off the orbit space as the dimension of a dense set of
  Euclidean points, which passes through linear slices (`dense_isLocallyEuclideanAt_orbitSpace`).
  Lemmas IV.4.1 and IV.4.2 (`isManifoldWithBoundaryOfDim_orbitSpace_of_dense`,
  `discreteTopology_orbitSpace_of_dense`, `exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace`)
  and Theorem IV.4.3: the union `C*` of the components of the strata of dimension at most
  `n − d − 3` (`lowDimComponents`) is closed (`isClosed_lowDimComponents`), of dimension at most
  `n − d − 3` (`coveringDim_lowDimComponents_add_le`), and `M* − C*` is a manifold with boundary
  (`isManifoldWithBoundaryOfDim_compl_lowDimComponents`). The closedness of `C*` comes from the
  local data of the strata at a point.
* `TransformationGroups/CodimensionOne.lean`, `CodimensionOneSection.lean`,
  `CodimensionOneNoncompact.lean`: orbits of codimension one (Section IV.8). For a compact Lie group
  acting locally smoothly on a Hausdorff space whose orbit space has a dense set of points locally
  homeomorphic to `ℝ`, the orbit space is a `1`-manifold with boundary whose boundary points are
  exactly the nonprincipal orbits (`mk_mem_manifoldBoundary_iff`). This uses invariance of domain
  for points with Euclidean neighbourhoods (`IsLocallyEuclideanAt.notMem_manifoldBoundary`) and a
  codimension-one local model: an orthogonal action on `ℝᵐ` that is transitive on the sphere, with
  `ℝᵐ/K ≅ [0, ∞)` by the norm (`exists_homeomorph_euclideanHalfSpace_orthogonal`). With the
  classification of one-manifolds, `X/G` is an arc, a circle, a half-line or a line
  (`orbitSpace_codimOne_cases`). Cross sections of the orbit map with isotropy exactly `H`
  (`exists_section_stabilizer_eq`, Lemma II.6.1 for `N(H)` on `X^H`), the product `G/H × X/G ≅ X`
  they induce (`isHomeomorph_cosetSection`), and rays in linear slices at nonprincipal orbits
  (`exists_ray`) give Theorem IV.8.1 (`exists_prod_homeomorph_of_forall_isPrincipalOrbit`,
  `exists_twistedProduct_of_not_isPrincipalOrbit`,
  `eq_top_and_exists_homeomorph_of_euclideanSpace`); for `G : Type`, `G/K` is a retract of `ℝⁿ` only
  for `K = G`, by the mod 2 fundamental class (`eq_top_of_retract_euclideanSpace`).
* `TransformationGroups/MappingCylinderAction.lean`, `MappingCylinderDisk.lean`,
  `CodimensionOneCompact.lean`: mapping cylinders and compact orbit spaces of codimension one. An
  equivariant map `φ : X → Y` makes TauCeti's mapping cylinder a `G`-space, with
  `g • [t, x] = [t, g x]` and `g • y = g y` (`MappingCylinder.instMulAction`); the inclusions and
  the projection are equivariant, and the action is continuous for locally compact `G`
  (`MappingCylinder.instContinuousSMul`). For `K` acting linearly and isometrically on `V`,
  transitively on the unit sphere, with `H = K_v`, the disk bundle `G ×_K D` is the mapping cylinder
  of `G/H → G/K` (`exists_equivariantHomeomorph_mappingCylinder_twistedProduct`, the remark after
  IV.8.1). A path that meets each orbit once, with isotropy `H` before its end point and `K ⊇ H` at
  it, sweeps out a closed invariant set equivalent to that mapping cylinder
  (`exists_equivariantHomeomorph_sweep`). In codimension one, over an orbit space that is an arc,
  rays in linear slices at the ends and a cross section of the principal part give a cross section
  with isotropy `H` in the interior (`exists_section_codimOne_arc`), and so Theorem IV.8.2
  (`codimOne_compact_mappingCylinders`).
* `TransformationGroups/CodimensionTwo.lean`: orbits of codimension two, Proposition IV.8.3. If the
  points of the orbit space with a neighbourhood homeomorphic to `ℝ²` are dense, the boundary of the
  `2`-manifold `X/G` is `B* ∪ cl(SE*)` (`manifoldBoundary_eq_codimTwo`). Near `G(x)` the orbit space
  is the open cone on `S/K`, `S` the unit sphere of a linear slice and `K = G_x`; this cone is a
  plane or a half-plane, and the vertex is a boundary point iff some point of `S` is not
  `K`-principal (`orthogonal_codimTwo_cases`), by the codimension-one discussion for `K` on `S`. For
  singular orbits `dim S ≥ 2`, and a compact simply connected space has no open map onto a circle, a
  lift through `exp` being an open map to `ℝ` (`not_isOpenMap_circle`). For exceptional orbits `K`
  acts on `ℝ²` through a finite group; a small ball is then a slice for `K`
  (`exists_ball_isSlice_orthogonal`), and inside the slice it gives a slice for `G`
  (`IsSlice.exists_linearSlice_coe_symm`), which yields special exceptional orbits converging to
  `G(x)`.
* `TransformationGroups/CodimensionTwoCorners.lean`: the corners of `∂(X/G)` in codimension two,
  the sentence after Proposition IV.8.3 and Lemma IV.8.4. `C*` is the set of boundary points near
  which the orbit type of the boundary points is not constant (`orbitTypeCorners`). Near `x*` the
  orbit space is the open cone on `S/K`; when `S/K` is an arc the cone is a half-plane whose
  boundary is the vertex and two rays along which the orbit type is constant
  (`orthogonal_codimTwo_boundary`), so `C*` is discrete
  (`exists_mem_nhds_inter_orbitTypeCorners_subset`, `discreteTopology_orbitTypeCorners`). For
  Lemma IV.8.4, a vector `w ≠ 0` of the slice with finite `K`-orbit has an isotropy group `L` of
  finite index, and `ℝᵐ/L ≅ W/L × ℝ` with `L` transitive on the unit sphere of `W = w^⊥`
  (`orthogonal_fixed_line`); if `K` fixes `w` the orbit type is constant on the boundary near
  `x*`, and otherwise `x* ∈ cl(SE*)` (`not_finiteIndex_of_mem_orbitTypeCorners`). Hence at
  `x* ∈ C* − cl(SE*)` the orbit has smaller dimension than the nearby orbits
  (`coveringDim_orbit_lt_of_mem_orbitTypeCorners`).
| Book | Lean | File |
| --- | --- | --- |
| p. 170, linear tubes | `IsLinearSlice`, `IsLocallySmooth`, `isLocallySmooth_iff_forall_exists_linearTube` | `TransformationGroups/LocallySmooth.lean`, `TransformationGroups/LocallySmoothTube.lean` |
| p. 171, smooth and orthogonal actions are locally smooth | `isLocallySmooth_of_contMDiffSMul`, `isLocallySmooth_orthogonalMulAction` | `TransformationGroups/LocallySmoothDifferentiable.lean` |
| IV.1.1 | `IsLocallySmooth.subgroup` | `TransformationGroups/LocallySmoothRestrict.lean` |
| p. 171, locally Euclidean | `IsLocallySmooth.exists_isOpen_homeomorph` | `TransformationGroups/LocallySmoothRestrict.lean` |
| IV.1.2 | `IsLocallySmooth.finite_image_orbitTypeOf` | `TransformationGroups/LocallySmoothOrbitTypes.lean` |
| Exercise 2 of Chapter II | `finite_range_orbitTypeOf_orthogonalMulAction` | `TransformationGroups/OrthogonalOrbitTypes.lean` |
| IV.3.1 | `exists_isPrincipalIsotropy_of_isLocallySmooth` | `TransformationGroups/PrincipalOrbit.lean` |
| IV.3.2 | `isPrincipalOrbit_coe_symm_iff`, `isPrincipalIsotropy_slice`, `isPrincipalOrbit_iff_forall_smul_eq`, `univ_smul_inter_pointsOfType_stabilizer`, `univ_smul_inter_pointsOfType_map_subtype` | `TransformationGroups/PrincipalOrbit.lean` |
| IV.3.3 | `exists_isLocallyEuclideanAt_pointsOfType`, `isLocallyClosed_pointsOfType`, `closure_pointsOfType_subset` | `TransformationGroups/StrataEstimates.lean`, `TransformationGroups/StrataDimension.lean` |
| IV.3.4 | `IsLocallySmooth.exists_finite_connectedComponents` | `TransformationGroups/StrataComponents.lean` |
| IV.3.5 | `coveringDim_eq_iSup_inter_pointsOfType`, `coveringDim_eq_iSup_inter_quotientPointsOfType` | `TransformationGroups/StrataEstimates.lean` |
| IV.3.6 | `coveringDim_closure_diff_connectedComponentIn_add_one_le`, `coveringDim_closure_diff_quotientPointsOfType_add_one_le` | `TransformationGroups/StrataEstimates.lean` |
| IV.3.7 | `coveringDim_singularSet_add_two_le`, `coveringDim_exceptionalSet_add_one_le` | `TransformationGroups/StrataEstimates.lean` |
| IV.3.8 | `coveringDim_orbitSpace_add_eq`, `coveringDim_singularSet_add_two_le_and_union_add_one_le`, `coveringDim_image_singularSet_union_exceptionalSet_add_le` | `TransformationGroups/StrataEstimates.lean` |
| IV (3.10) | `coveringDim_exceptionalSet_diff_add_two_le`, `coveringDim_image_exceptionalSet_diff_add_le` | `TransformationGroups/StrataEstimates.lean` |
| IV.4.1 | `isManifoldWithBoundaryOfDim_orbitSpace_of_dense`, `discreteTopology_orbitSpace_of_dense`, `isManifoldWithBoundaryOfDim_orthogonal_one` | `TransformationGroups/ManifoldPart.lean` |
| IV.4.2 | `exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace` | `TransformationGroups/ManifoldPart.lean` |
| IV.4.3 | `isClosed_lowDimComponents`, `coveringDim_lowDimComponents_add_le`, `isManifoldWithBoundaryOfDim_compl_lowDimComponents` | `TransformationGroups/ManifoldPart.lean` |
| pp. 204–205 | `mk_mem_manifoldBoundary_iff`, `orbitSpace_codimOne_cases` | `TransformationGroups/CodimensionOne.lean` |
| IV.8.1 | `exists_prod_homeomorph_of_forall_isPrincipalOrbit`, `exists_twistedProduct_of_not_isPrincipalOrbit`, `eq_top_and_exists_homeomorph_of_euclideanSpace` | `TransformationGroups/CodimensionOneNoncompact.lean` |
| p. 206, `G ×_K D` is a mapping cylinder | `exists_equivariantHomeomorph_mappingCylinder_twistedProduct` | `TransformationGroups/MappingCylinderDisk.lean` |
| IV.8.2 | `orbitSpace_codimOne_compact_cases`, `codimOne_compact_mappingCylinders` | `TransformationGroups/CodimensionOneCompact.lean` |
| IV.8.3 | `manifoldBoundary_eq_codimTwo`, `isManifoldWithBoundaryOfDim_orbitSpace_codimTwo` | `TransformationGroups/CodimensionTwo.lean` |
| p. 207, `C*` is discrete | `discreteTopology_orbitTypeCorners`, `exists_mem_nhds_inter_orbitTypeCorners_subset` | `TransformationGroups/CodimensionTwoCorners.lean` |
| IV.8.4 | `coveringDim_orbit_lt_of_mem_orbitTypeCorners` | `TransformationGroups/CodimensionTwoCorners.lean` |
| IV.5.1 | `isLocallySmooth_fixedSubMulAction` | `TransformationGroups/LocallySmoothFixed.lean` |
| IV.9.1 | `exists_mapOfEq_smul_eq_conj` | `TransformationGroups/StationaryFundamentalGroup.lean` |
| Exercise 1 of Chapter IV | `IsPrincipalIsotropy.eq_bot_of_commute`, `isPrincipalIsotropy_bot_of_commute` | `TransformationGroups/PrincipalOrbit.lean` |

The audits are `Audit/LocallySmooth.lean` (`LocallySmoothTube.lean`,
`LocallySmoothDifferentiable.lean`, `LocallySmoothRestrict.lean`, `LocallySmoothOrbitTypes.lean`,
`LocallySmoothFixed.lean`, `StationaryFundamentalGroup.lean`), `Audit/PrincipalOrbit.lean`
(`OrthogonalOrbitTypes.lean`, `PrincipalOrbit.lean`), `Audit/StrataDimension.lean`
(`ManifoldDimension.lean`, `StrataHomogeneous.lean`, `StrataDimension.lean`,
`StrataComponents.lean`, `StrataEstimates.lean`), `Audit/ManifoldPart.lean` (`ConeModels.lean`,
`LinearOrbitSpace.lean`, `ManifoldPart.lean`), `Audit/CodimensionOne.lean` (`CodimensionOne.lean`,
`CodimensionOneSection.lean`, `CodimensionOneNoncompact.lean`), `Audit/CodimensionOneCompact.lean`
(`MappingCylinderAction.lean`, `MappingCylinderDisk.lean`, `CodimensionOneCompact.lean`),
`Audit/CodimensionTwo.lean` and `Audit/CodimensionTwoCorners.lean`.

## Simplicial `G`-complexes and Smith theory (G. E. Bredon, Chapter III)

The library results behind Chapter III, Sections 1–5 and 8, of G. E. Bredon, *Introduction to
Compact Transformation Groups*: regular `G`-complexes, the transfer, the Smith sequences in
homology and cohomology, Floyd's theorems, Smith's theorems on homology spheres and disks, acyclic
orbit spaces, their topological forms in singular homology, free actions on homology spheres, and
Exercises III.3–III.5, with the remark on p. 126 on contiguous maps and the cohomology forms of
Sections 4 and 5. The book package `books/compact-transformation-groups`
states them by the book's numbering. Namespace `TopComb.Smith` (`TopComb` for
`Smith/HomologyRank.lean`).

Chains are TauCeti's ordered simplicial chains. Under an orbit-compatible vertex order every `g`
and the orbit map are increasing on every face of a complex satisfying (A′)
(`Smith.strictMonoOn_smul`, `Smith.strictMonoOn_mk`), so `G` permutes cells without signs, as in
the book's choice of orientations (p. 126). Complexes may be infinite; ranks are taken in `ℕ∞`.

* `Smith/GComplex.lean`: conditions (A), (A′), (B) of pp. 115–116 (`Smith.ConditionA`,
  `Smith.ConditionA'`, `Smith.ConditionB` for a subgroup), regular actions
  (`Smith.IsRegularAction`, Definition III.1.2), Proposition III.1.1 for the action on the
  barycentric subdivision (`Smith.conditionA_barycentricSubdivision`,
  `Smith.conditionB_barycentricSubdivision`) and regularity of the second subdivision
  (`Smith.isRegularAction_sd_sd`); the fixed complex `K^G` on the fixed vertices
  (`Smith.fixedComplex`), relative fixed subcomplexes (`Smith.preFixedComplex`,
  `Smith.fixedSubcomplex`), images `L/G` of subcomplexes (`Smith.preQuotient`), invariant
  subcomplexes (`Smith.IsInvariant`); regularity for subgroups (`Smith.IsRegularAction.subgroup`);
  the faces over a face of `K/G` form one orbit
  (`Smith.ConditionB.exists_smul_eq_of_image_eq`, `Smith.image_mem_preQuotient_iff`).
* `Smith/Chains.lean`: relative ordered chains `C(K, L; R)` on TauCeti's ordered simplicial chains
  (`Smith.RelCell`, `Smith.RelChain`, `Smith.relChainComplex`), the chain maps of simplicial maps
  (`Smith.RelChain.map`, `Smith.relChainComplexMap`), the action of `G` (`Smith.chainRep`, a
  `Representation`, and `Smith.relChainComplexSmul`), the orbit map
  `π : C(K, L) → C(K/G, L/G)` (`Smith.quotientChainMap`, `Smith.quotientChainComplexMap`), the
  inclusion `C(K^G, L^G) → C(K, L)` (`Smith.fixedChainMap`, `Smith.fixedChainComplexMap`);
  orbit-compatible orders (`Smith.IsOrbitOrder`; canonical choice `Smith.orbitLinearOrder`,
  `Smith.orbitQuotientLinearOrder`, `Smith.isOrbitOrder_orbitLinearOrder`), under which `G`
  permutes cells without signs (`Smith.chainRep_single`) and `π` sends a cell to its image cell
  (`Smith.quotientChainMap_single_of_regular`); for `L = ⊥` the complex is TauCeti's ordered
  chain complex (`Smith.relChainComplexBotIso`).
* `Smith/Realization.lean`: realizations (p. 117): the realized orbit map `|K| → |K/G|`
  (`Smith.realizationOrbitMap`) is a quotient map under (A′)
  (`Smith.isQuotientMap_realizationOrbitMap`) whose fibres are the orbits for regular actions
  (`Smith.realizationOrbitMap_eq_iff`), giving `|K|/G ≅ |K/G|`
  (`Smith.realizationQuotientHomeomorph`); `|K^G| = |K|^G` (`Smith.range_fixedRealizationMap`).
* `Smith/Transfer.lean`: the transfer of a regular action of a finite group (Section III.2,
  pp. 118–121). The cells of `(K, L)` over one cell of `(K/G, L/G)` form an orbit
  (`Smith.orbitCell`, `Smith.exists_smul_eq_of_orbitCell_eq`) and every cell has one
  (`Smith.liftCell`), so `π` is onto (`Smith.quotientChainMap_surjective`); the norm
  `σ = ∑_g g` (`Smith.normMap`, `Smith.normChainComplexMap`); Lemma III.2.1, `ker σ = ker π`
  when `|G|` is not a zero divisor (`Smith.ker_normMap_eq_ker_quotientChainMap`); the transfer
  `μ : C(K/G, L/G) → C(K, L)`, `π c ↦ σ c` (`Smith.transferChainMap`,
  `Smith.transferChainComplexMap`) and `μ_*` (`Smith.transfer`); (2.2)
  (`Smith.transfer_comp_quotientHomologyMap`, `Smith.quotientHomologyMap_comp_transfer`); the
  action on homology (`Smith.homologyRep`) and (2.3) (`Smith.transfer_mem_invariants`,
  `Smith.transfer_quotientHomologyMap_of_mem_invariants`); Theorem III.2.4 when `|G|` is a unit
  (`Smith.bijective_quotientHomologyMap_invariants`, `Smith.bijective_transfer_invariants`,
  `Smith.ker_quotientHomologyMap_eq_ker_normHomologyMap`); for a subgroup `H`, the map
  `π_{G/H} : K/H → K/G` (`Smith.subgroupQuotientSimplicialMap`,
  `Smith.subgroupQuotientChainComplexMap`), the sums `π_H(∑ᵢ gᵢ c)` over right coset
  representatives (`Smith.rightCosetSumMap`, `Smith.rightCosetSumMap_eq_sum`), the transfer
  `μ_{G/H}` of (2.5) (`Smith.subgroupTransferChainMap`, `Smith.subgroupTransfer`) and (2.6)
  (`Smith.subgroupTransfer_comp_subgroupQuotientHomologyMap`), with the consequence that
  `(π_{G/H})_*` is onto when `[G : H]` is a unit (`Smith.surjective_subgroupQuotientHomologyMap`);
  naturality of the transfer for equivariant simplicial maps (`Smith.quotientSimplicialMap`,
  `Smith.transfer_naturality`). Coefficients are any commutative ring.
* `Smith/CoefficientSequence.lean`: the coefficient sequence `0 → C(K, L; ℤ) → C(K, L; ℤ) →
  C(K, L; 𝔽_p) → 0` (multiplication by `p`, reduction mod `p`), with `C(K, L; 𝔽_p)` regarded as
  a complex of abelian groups by restriction of scalars (`Smith.modPChainComplex`,
  `Smith.reductionChainMap`, `Smith.coefficientShortComplex`); it is short exact
  (`Smith.coefficientShortComplex_shortExact`), so Mathlib's homology sequence applies; the
  homology of the restricted complex is `H_n(K, L; 𝔽_p)` (`Smith.modPHomologyIso`); if
  `H_n(K, L; 𝔽_p) = 0`, multiplication by `p` on `H_n(K, L; ℤ)` is onto
  (`Smith.surjective_smul_of_subsingleton_modP`, p. 131).
* `Smith/PairSequence.lean`: the full subcomplex `K|S` on a set of vertices
  (`Smith.restrictSubcomplex`, `Smith.restrictIncl`) and the short exact sequence of the pair
  `0 → C(K|S) → C(K) → C(K, K|S) → 0` (`Smith.pairShortComplex`,
  `Smith.pairShortComplex_shortExact`); `K^G` as the full subcomplex of `K/G` on the orbits of
  the fixed vertices (p. 122): `Smith.fixedOrbits`, `Smith.fixedOrbitEquiv`, the chain
  isomorphism `Smith.fixedComplexChainIso`, whose composite with the inclusion is the chain map of
  `v ↦ v*` (`Smith.fixedComplexChainIso_hom_comp_pairInclusion`).
* `Smith/CyclicPermutation.lean`: the permutation module `X →₀ 𝔽_p` of a group of prime order
  `p` with generator `g` (proof of Theorem III.3.1): `τ = 1 − g` (`Smith.tauOp`),
  `σ = τ^{p−1} = 1 + g + ⋯ + g^{p−1}` (`Smith.tauOp_pow_pred`, `Smith.tauOp_pow_pred_apply`),
  `τ^p = 0`, `ker τ = σM + F` for the chains `F` on fixed points (`Smith.ker_tauOp`),
  `ker τ^i = τ^{p−i}M ⊕ F` for `1 ≤ i ≤ p − 1` (`Smith.ker_tauOp_pow`,
  `Smith.range_tauOp_pow_inf_fixedChains`), `ker τ ∩ τ^j M = σM`
  (`Smith.ker_tauOp_inf_range_tauOp_pow`); kernels of powers of a nilpotent operator
  (`Smith.ker_pow_eq_of_nilpotent`).
* `Smith/HomologyRank.lean` (namespace `TopComb`): the direct sum of chain complexes of modules
  (`prodChainComplex`) and its homology (`homologyProdEquiv`); ranks in `ℕ∞` (`rankENat`,
  `rankENat_le_of_exact`); the Euler characteristic of homology (`homologyEulerChar`, equal to
  Mathlib's `HomologicalComplex.homologyEulerChar` by `homologyEulerChar_eq_homologicalComplex`)
  is additive on short exact sequences of chain complexes with finite-dimensional bounded homology
  (`homologyEulerChar_shortExact`).
* `Smith/Sequence.lean`: the Smith sequences (Section III.3) for a group of prime order acting
  with (A′) and an order on which the group is increasing on faces
  (`Smith.SmulStrictMonoOnFaces`, `Smith.SmithHypotheses`,
  `Smith.SmithHypotheses.of_isRegularAction`): `ρ`-chains (`Smith.smithChains`,
  `Smith.smithChainComplex`), the special homology `H^ρ(K, L; 𝔽_p)` (`Smith.smithHomology`,
  Definition III.3.2), Theorem III.3.1 (`Smith.smithShortComplex_shortExact`), Theorem III.3.3
  (`Smith.exact_smithInclusion_smithProjection`, `Smith.exact_smithProjection_smithConnecting`,
  `Smith.exact_smithConnecting_smithInclusion`), (3.6)–(3.8) (`Smith.smithSquare_3_6_left`, …,
  `Smith.smithTauShortComplex_shortExact`). No finiteness is assumed.
* `Smith/SpecialHomology.lean`: `σ C(K, L; 𝔽_p) ≅ C(K*, K^G ∪ L*; 𝔽_p)` as chain complexes
  (`Smith.sigmaChainIso`), (3.4) `H^σ ≅ H(K*, K^G ∪ L*)` (`Smith.smithHomologySigmaIso`), (3.5)
  (`Smith.smithSquare_3_5_left`, `Smith.smithSquare_3_5_right`) and the short exact sequence of
  the triple `(K*, K^G ∪ L*, L*)` (`Smith.quotientTripleShortComplex_shortExact`).
* `Smith/Floyd.lean`: Floyd's theorems (Section III.4) for finite-dimensional, possibly infinite
  complexes with ranks in `ℕ∞`: Theorem III.4.1 (`Smith.floyd_rank_inequality`, by a descending
  induction without cancellation in `ℕ∞`, `Smith.rank_smithHomology_add_sum_le`;
  `Smith.rank_quotientSupHomology_le`), finiteness from a finite total rank
  (`Smith.finiteDimensional_of_sum_rankENat_lt_top`), `χ(K, L) = p χ(σ) + χ(K^G, L^G)`
  (`Smith.homologyEulerChar_eq_mul_add`), Theorem III.4.3 (`Smith.floyd_euler`,
  `Smith.floyd_euler_modEq`), and III.4.3 for finite complexes by counting simplices
  (`Smith.floyd_euler_of_finite`, from `Smith.card_add_mul_card_fixedPoints`:
  `|X| + (p − 1)|X^G| = p|X/G|` for a group of prime order, and Euler–Poincaré for relative
  chains, `Smith.homologyEulerChar_relChainComplex_eq`, through TauCeti's
  `ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology`).
* `Smith/FixedQuotient.lean`: for a normal subgroup `G'`, `G/G'` acts on the fixed complex
  `K^{G'}`, regularly if `G` acts regularly on `K` (`Smith.isRegularAction_fixedComplex`), with
  invariant `L^{G'}` (`Smith.isInvariant_preFixedComplex`), and `F(G, K) = F(G/G', F(G', K))`
  (`Smith.fixedPointsQuotientEquiv`, `Smith.relChainComplexFixedQuotientIso`); isomorphic pairs
  have isomorphic chain complexes (`Smith.relChainComplexIsoOfEquiv`); functoriality of
  `Smith.relChainComplexMap` (`Smith.relChainComplexMap_comp`, `Smith.relChainComplexMap_id`).
* `Smith/Spheres.lean`: mod `p` homology spheres and disks (`Smith.IsModHomologySphere`,
  `Smith.IsModHomologyDisk`), Theorems III.5.1 and III.5.2 for `p`-groups
  (`Smith.fixed_isModHomologySphere`, `Smith.fixed_isModHomologyDisk`), their prime-order cases
  (`Smith.prime_fixed_isModHomologySphere`, `Smith.prime_fixed_isModHomologyDisk`),
  `χ(K^G, L^G) ≡ χ(K, L) (mod p)` without the orbit space (`Smith.homologyEulerChar_fixed_modEq`),
  `H_0 ≠ 0` for a nonempty complex (`Smith.one_le_rankENat_homology_zero`, via the augmentation),
  and a central subgroup of order `p` in a nontrivial `p`-group
  (`Smith.exists_normal_subgroup_card_eq_prime`).
* `Smith/Acyclic.lean` (pp. 131–132): `K/G'` as a regular `G/G'`-complex for a normal subgroup
  `G'` (`Smith.isRegularAction_quotient`, with TauCeti's action of `G/G'` on `G'`-orbits) and
  `K/G ≅ (K/G')/(G/G')` (`Smith.quotientQuotientEquiv`, `Smith.relChainComplexQuotientQuotientIso`);
  mod `p` acyclicity passes to orbit complexes (`Smith.quotient_isModHomologyDisk_of_card_eq_prime`,
  `Smith.quotient_isModHomologyDisk_of_isPGroup`, `Smith.quotient_isModHomologyDisk`); reduced
  acyclicity through the augmentation (`Smith.IsReducedAcyclic`, `Smith.IsAcyclic`,
  `Smith.relAugmentation`, `Smith.homologyZeroEquivOfIsAcyclic`,
  `Smith.isAcyclic_zmod_of_isAcyclic_int`); Theorem III.5.4 (`Smith.isAcyclic_quotient`); the
  prime-order case of Theorem III.5.5 (`Smith.quotient_subsingleton_homology_of_card_eq_prime`),
  the step from a subgroup of index prime to `p`
  (`Smith.quotient_subsingleton_homology_of_subgroup`) and its integral clause
  (`Smith.quotient_subsingleton_homology_int`).
* `Smith/QuotientVanishing.lean`: Theorem III.5.5 (p. 132). Homology of full subcomplexes through
  supported chains (`Smith.SuppIn`, `Smith.ChainVanishing`,
  `Smith.subsingleton_homology_restrict_iff`); for `Z ⊴ P` of prime order and `Z ≤ Q`, the full
  subcomplex `X` on the vertices `v` with `Q v ⊆ Z v` (`Smith.qzVertices`), the vertex lemmas and
  the lemma that no face mixes isotropy groups, from (B) (`Smith.isoGroup_eq_of_le`,
  `Smith.isoGroup_le_of_mem_face`), vanishing on `X` (`Smith.chainVanishing_qzVertices`), `X` as
  a regular `Z`-complex (`Smith.isRegularAction_restrict`), `X^Z = K^Q` (`Smith.qzFixedEquiv`),
  `X/Z ≅ (K/Z)^{Q/Z}` (`Smith.qzQuotientEquiv`), `(K/Z)/(P/Z) ≅ K/P` for pairs
  (`Smith.relChainComplexQuotientQuotientIsoRel`); III.5.5 for `p`-groups
  (`Smith.quotient_subsingleton_homology_of_isPGroup`), for finite groups
  (`Smith.quotient_subsingleton_homology_of_pSubgroups`) and its integral clause
  (`Smith.quotient_subsingleton_homology_int_of_pSubgroups`).
* `Smith/Singular.lean`: the topological forms of Sections III.4–III.5 (pp. 126–131), in singular
  homology of the realization `|K|`, of the fixed set `|K|^G` of the realized action and of the
  orbit space `|K|/G`. Singular homology `H_n(X; R)` (`Smith.singularHomologyModule`, Mathlib's
  `singularHomologyFunctor`) is compared with simplicial homology through TauCeti's
  `orderedSimplicialHomologyIsoSingularHomology` and `Smith.relChainComplexBotIso`
  (`Smith.relHomologyBotIsoSingularHomology`, any vertex order). Rank conditions for spaces:
  `Smith.IsSingularModHomologySphere`, `Smith.IsSingularModAcyclic`, `Smith.singularEulerChar`,
  `Smith.IsSingularAcyclic` (`H_0 ≅ R`, `H_i = 0` for `i ≥ 1`), with their simplicial
  counterparts (`Smith.isModHomologySphere_iff_singular`, `Smith.isAcyclic_iff_singular`; so the
  simplicial conditions do not depend on the vertex order); acyclicity through any isomorphism
  `H_0(K; R) ≅ R` over a nonzero commutative ring (`Smith.isAcyclic_iff`). Spaces:
  `|K^G| ≅ |K|^G` (`Smith.fixedRealizationHomeomorph`), fixed sets and orbit spaces of a
  `G`-homeomorphism (`Smith.fixedPointsHomeomorph`, `Smith.orbitRelQuotientHomeomorph`), and the
  second barycentric subdivision as a regular model of a simplicial action, `G`-homeomorphic to
  `|K|` (`Smith.exists_regularModel`, p. 117). For simplicial actions on finite-dimensional
  complexes: Floyd's formula `χ(|K|) + (p − 1) χ(|K|^G) = p χ(|K|/G)`
  (`Smith.singular_floyd_euler`, III.4.3 for `L = ∅`), Smith's theorems
  (`Smith.singular_fixed_isModHomologySphere`, III.5.1; `Smith.singular_fixed_isModAcyclic`,
  III.5.2 for `L = ∅`), acyclic orbit spaces (`Smith.singular_quotient_isAcyclic`, III.5.4) and
  the fixed-point theorem for `p`-groups on complexes with mod `p` acyclic realization
  (`Smith.exists_fixedPoint_of_isPGroup`). Vertex types are in `Type` (singular homology is in
  `Type`).
* `Smith/VertexOrder.lean`: the chain complexes `C(K, L; R)` for two vertex orders are
  isomorphic (`Smith.relChainComplexOrderIso`), so the homology groups do not depend on the order
  (`Smith.relHomologyOrderIso`).
* `Smith/Cochains.lean`: cohomology with coefficients in a module `A` as the homology of the
  cochains `Hom(C(K, L), A)` (`Smith.relCochainComplex`, `Smith.relCohomology`), functorial in
  chain maps (`Smith.cohomologyMap`); the Smith cochains and groups `H^*_ρ(K, L)`
  (`Smith.smithCohomology`), the dual short exact sequence of Theorem III.3.1
  (`Smith.smithCochainShortExact`) and the Smith triangle (3.9) in cohomology
  (`Smith.exact_smithCohomologyProjection_inclusion`,
  `Smith.exact_smithCohomologyInclusion_connecting`,
  `Smith.exact_smithCohomologyConnecting_projection`); (3.10),
  `H^*_σ(K, L) ≅ H^*(K*, K^G ∪ L*)` (`Smith.smithCohomologySigmaIso`); the transfer in cohomology
  (`Smith.transferCohomology`) and Theorem III.2.4 in cohomology
  (`Smith.bijective_quotientCohomologyMap_invariants`,
  `Smith.bijective_transferCohomology_invariants`,
  `Smith.ker_transferCohomology_eq_ker_normCohomologyMap`).
* `Smith/TransferTower.lean`: `σ_G` as a sum over cosets of `σ_H`
  (`Smith.normMap_eq_sum_rightCoset`) and the composition of transfers `μ_H μ_{G/H} = μ_G` on
  chains, chain complexes and homology (`Smith.subgroupTransfer_comp_transfer`), in cohomology
  (`Smith.transferCohomology_comp_subgroupTransferCohomology`) and for the vertex order adapted to
  `H` (`Smith.transferChainComplexMap_tower`).
* `Smith/Naturality.lean`: naturality of the Smith sequences in equivariant simplicial maps
  (`Smith.smithChainMap`, `Smith.smithConnecting_naturality`), criteria for the connecting maps
  to be onto or one-to-one, and vertex orders adapted to a tower of subgroups
  (`Smith.liftLinearOrder`, `Smith.towerLinearOrder`).
* `Smith/Explicit.lean`: the explicit isomorphism (5.3) for homology disks: `r ≤ n`
  (`Smith.le_of_isModHomologyDisk_fixed`), the inclusion `H_n(K^G, L^G) → H_n(K, L)` for `r = n`
  (`Smith.bijective_fixedInclusion_top`), and for `r < n` the isomorphisms `i_*` and `δ_*`
  (`Smith.bijective_smithInclusion_top`, `Smith.bijective_fst_smithConnecting_disk`,
  `Smith.bijective_snd_smithConnecting_disk`) with their composite `Smith.smithDiskEquiv`.
* `Smith/QuotientSphere.lean`: the Smith groups of a homology sphere
  (`Smith.rankENat_smithHomology_sphere`) and the mod `p` homology of `K/G` for a homology sphere
  `K` (Exercise III.3: `Smith.rankENat_quotient_homology_of_sphere`,
  `Smith.rankENat_quotient_homology_of_isEmpty`).
* `Smith/FreeCyclic.lean`: norm elements and permutation modules of cyclic groups, and exactness of
  `0 → ρ̄C(K, L) → C(K, L) → ρC(K, L) → 0` over any commutative ring for free cyclic actions on the
  relative cells and for prime order with `K^G ⊆ L` (Exercise III.4:
  `Smith.smithSequence_exact_of_free`, `Smith.smithSequence_exact_of_fixed_le`).
* `Smith/EdgeCondition.lean`: the edge condition of Exercise III.5 (`Smith.EdgeCondition`); it
  implies regularity (`Smith.isRegularAction_of_edgeCondition`), not conversely
  (`Smith.exists_isRegularAction_not_edgeCondition`), and holds on the second barycentric
  subdivision (`Smith.edgeCondition_sd_sd`).
* `Smith/FreeActions.lean`: Section III.8 for finite-dimensional regular complexes. A group acts
  freely on `|K|` iff it acts freely on the vertices (`Smith.free_realization_iff`);
  `ℤ_p ⊕ ℤ_p` does not act freely on a mod `p` homology sphere
  (`Smith.not_free_of_card_eq_prime_sq`, III.8.1); abelian subgroups of a finite group acting
  freely on an integral homology sphere (`Smith.IsIntHomologySphere`) are cyclic
  (`Smith.isCyclic_of_free_of_isIntHomologySphere`, III.8.2); for even `n` such a group has
  order at most `2` (`Smith.card_le_two_of_free_of_isIntHomologySphere`, remark on p. 148). The
  proof of III.8.1 uses the Smith sequences of a subgroup `A ≅ ℤ_p` on `K` and of a
  complementary `B ≅ ℤ_p` on `K/A`, their naturality, and Floyd's theorems.
* `Smith/SingularFree.lean`: the same for simplicial actions and the singular homology of `|K|`
  (`Smith.singular_not_free_of_card_eq_prime_sq`, `Smith.singular_isCyclic_of_free`,
  `Smith.singular_card_le_two_of_free_of_even`), through a regular model.

* `Smith/Contiguity.lean`, `Smith/ContiguitySmith.lean`: contiguous simplicial maps induce
  chain-homotopic maps (remark on p. 126). The prism tuples `[f v₀, …, f vᵢ, g vᵢ, …, g vₙ]`
  (`Smith.prismTuple`) satisfy the prism identity for any function of tuples
  (`Smith.prism_identity`); through TauCeti's `tupleChain`, which allows repeated vertices, the
  prism operator `Smith.prism` gives `∂D + D∂ = g − f`, relative (`Smith.RelChain.prism`) and as a
  chain homotopy (`Smith.relChainHomotopy`), so the maps agree in homology and cohomology
  (`Smith.homologyMap_eq_of_areContiguous`, `Smith.cohomologyMap_eq_of_areContiguous`), also for
  contiguity classes. If every group element is increasing on faces
  (`Smith.SmulStrictMonoOnFaces`), the prism commutes with the action
  (`Smith.RelChain.prism_comp_chainRep`) and with `τ`; hence homotopies of the Smith chain maps
  on `ρ`-chains (`Smith.smithChainHomotopy`), of the fixed complexes (`Smith.fixedChainHomotopy`)
  and of the orbit complexes for any orders (`Smith.quotientChainHomotopy`).
* `Smith/CochainNaturality.lean`: naturality in equivariant simplicial maps of the connecting maps
  of cochain sequences (`Smith.cohomology_δ_naturality`) and of the Smith sequences in cohomology
  (`Smith.smithCohomologyConnecting_naturality`); the dual of (3.8), the short exact sequences
  `0 → Hom(τ^{j+1} C, A) → Hom(τ^j C, A) → Hom(σ C, A) → 0` (`Smith.smithTauCochainShortExact`),
  their exact cohomology sequences and their naturality
  (`Smith.smithTauCohomologyConnecting_naturality`).
* `Smith/RankEngine.lean`: the algebra of Floyd's theorems for graded vector spaces. The rank
  inequality from a family of exact triangles (`floyd_engine`, `floyd_engine_le`), with sums in `ℕ∞`
  as `tsum`s, and the Euler characteristic of a graded space (`gradedEulerChar`) under long exact
  sequences (`gradedEulerChar_of_exact_up`, `gradedEulerChar_of_exact_down`, `floyd_euler_algebra`).
* `Smith/CohomologyRank.lean`: cohomology over a field `k` with coefficients `k` lifted to the
  universe of the chains (`Smith.fieldCoeff`) is the dual of homology (`Smith.cohomologyDualEquiv`),
  with the same ranks (`Smith.rankENat_cohomology_eq`) and Euler characteristic
  (`Smith.cohomologyEulerChar_eq_homologyEulerChar`). Floyd's theorems in cohomology
  (`Smith.floyd_rank_inequality_cohomology`, `Smith.floyd_euler_cohomology`,
  `Smith.floyd_euler_cohomology_modEq`, III.4.1 and III.4.3), mod `p` cohomology spheres and disks
  (`Smith.IsModCohomologySphere`, `Smith.IsModCohomologyDisk`), equivalent to the homology notions
  (`Smith.isModCohomologySphere_iff`, `Smith.isModCohomologyDisk_iff`), and Smith's theorems in
  cohomology (`Smith.fixed_isModCohomologySphere`, `Smith.fixed_isModCohomologyDisk`, III.5.1 and
  III.5.2).
* `Smith/TopVanishing.lean`: Exercise III.9 (p. 168), Lemma 6.4 of arXiv:1502.02975. Vanishing of
  `H_i(K, L; 𝔽_p)` for all `i ≥ m` passes to `(K/G, L/G)` (prime order by III.4.1 for `ρ = σ`,
  (3.4) and the triple sequence; `p`-groups by induction; finite groups through a Sylow subgroup;
  `Smith.quotient_subsingleton_homology_ge`), and for finite complexes vanishing of `H^i(K, L; ℤ)`
  for all `i > n` passes to `(K/G, L/G)` (`Smith.quotient_subsingleton_cohomology_int_gt`, any
  vertex orders), through the coefficient sequence of `Hom(C(K, L; ℤ), −)`
  (`Smith.surjective_smul_relCohomology_int`),
  `Hom_ℤ(C(K, L; ℤ), ℤ/p) ≅ Hom_{𝔽_p}(C(K, L; 𝔽_p), 𝔽_p)`
  (`Smith.subsingleton_relCohomology_modP_iff`), finite generation of integral cohomology
  (`Smith.finite_relCohomology_int`) and Nakayama's lemma
  (`Smith.subsingleton_of_finite_of_surjective_smul`). Checked in `Audit/SmithTopVanishing.lean`.
* `Smith/TripleSequence.lean`: the chains of a triple `M ⊆ L ⊆ K` (`Smith.tripleChainComplex`), the
  split short exact sequence `0 → C(L, M) → C(K, M) → C(K, L) → 0`
  (`Smith.tripleShortComplex_shortExact`), its cochain sequence and the exact cohomology sequence of
  the triple (`Smith.exact_tripleCohomology₁`, `Smith.exact_tripleCohomology₂`,
  `Smith.exact_tripleCohomology₃`), natural in equivariant maps
  (`Smith.tripleCohomologyConnecting_naturality`).

The audits are `Audit/SmithGComplex.lean` (`GComplex.lean`, `Chains.lean`, `Realization.lean`),
`Audit/SmithTransfer.lean`, `Audit/SmithCoefficientSequence.lean`, `Audit/SmithPairSequence.lean`,
`Audit/SmithSequence.lean` (`CyclicPermutation.lean`, `HomologyRank.lean`, `Sequence.lean`,
`SpecialHomology.lean`), `Audit/SmithFloyd.lean`, `Audit/SmithSpheres.lean`
(`FixedQuotient.lean`, `Spheres.lean`), `Audit/SmithAcyclic.lean`,
`Audit/SmithQuotientVanishing.lean`, `Audit/SmithSingular.lean`, `Audit/SmithFree.lean`
(`Naturality.lean`, `FreeActions.lean`, `SingularFree.lean`), `Audit/SmithCohomology.lean`
(`VertexOrder.lean`, `Cochains.lean`, `TransferTower.lean`, `Explicit.lean`,
`QuotientSphere.lean`, `FreeCyclic.lean`, `EdgeCondition.lean`), `Audit/SmithContiguity.lean`
(`Contiguity.lean`, `ContiguitySmith.lean`) and `Audit/SmithAlgebra.lean` (`CochainNaturality.lean`,
`RankEngine.lean`, `CohomologyRank.lean`, `TripleSequence.lean`, `Cech/LimitLemma.lean`).

## Čech theory of `G`-spaces (G. E. Bredon, Section III.6)

The library results behind Section III.6 of G. E. Bredon, *Introduction to Compact
Transformation Groups*, and the Čech cohomology of `G`-pairs of pp. 136 and 141–143. The book
package `books/compact-transformation-groups` states them by the book's numbering. Namespace
`TopComb.Cech`. Coverings are self-indexed, as in the book.

* `Cech/Basic.lean`: `G`-coverings (`Cech.GCovering G X`: invariant open coverings with
  `U ∩ g U ≠ ∅ ⇒ g U = U`, p. 134); ordinary open coverings are `Cech.Covering X`, the coverings
  for the trivial group. The nerve `K(𝒰)` on the nonempty members (`Cech.GCovering.Vertex`,
  with the orbit orders of `TopComb.Smith`), with condition (A′)
  (`Cech.GCovering.conditionA'_nerve`); `K(𝒰|A)` and `K̄(𝒰|A)` (`nerveRel`, `nerveFull`,
  p. 136); refinement, regular coverings (`IsRegular`), the dimension of the nerve (`DimLE`) and
  finitistic spaces (`Cech.Finitistic`, Swan's condition, p. 133).
* `Cech/Refinement.lean`: `𝒰 ∩ 𝒱` (`Cech.GCovering.inf`); `G`-coverings form a directed set and a
  filtered category (`isDirectedOrder`, `isFiltered`); refinement projections (`IsProjection`),
  equivariant ones chosen on orbit representatives (`Refines.exists_equivariant`, p. 135); their
  simplicial maps `K(𝒱) → K(𝒰)`, `K(𝒱|A) → K(𝒰|A)`, `K̄(𝒱|A) → K̄(𝒰|A)`, and any two
  projections are contiguous on each (`IsProjection.areContiguous`, `areContiguous_relMap`,
  `areContiguous_fullMap`).
* `Cech/OrbitCovering.lean`: the covering `𝒰_G` of `X/G`, indexed by the orbits of vertices
  (`orbitSet`, `orbitNerve`); `K(𝒰)/G = K(𝒰_G)` for every `G`-covering
  (`nerve_quotient_eq_orbitNerve`), and faces with the same image are translates for regular
  coverings (`exists_smul_eq_of_image_eq`); every covering of `X/G` is `(π⁻¹𝒲)_G`
  (`orbitComap`, `range_orbitSet_orbitComap`).
* `Cech/StarRefinement.lean`, `Cech/StarRegular.lean`: star projections and star refinements;
  a star projection maps `K̄(𝒱|A)` into `K(𝒰|A)` (`IsStarProjection.image_mem_nerveRel`), and
  every `G`-covering of a paracompact `G`-space has a `G`-covering star refinement with an
  equivariant star projection (`Cech.GCovering.exists_isStarRefinement`), Lemma III.6.3.
* `Cech/ImageCover.lean`: the coverings `{w v} \ {∅}` of equivariant families of open sets over
  a simplicial `G`-complex `L` (`Cech.GCovering.imageCover`): `G`-coverings under (A′) on `L`,
  regular when `L` is regular, of dimension at most that of `L`, locally finite with the family
  (p. 134).
* `Cech/Regular.lean`: Theorem III.6.1. The invariant refinement `⋂_g g 𝒰` (`Cech.invSet`, of
  dimension at most `(n + 1)^|G| − 1`, p. 133), the averaged `G`-partition of unity
  (`Cech.averagePartition`), and the covering `k⁻¹L` for the second barycentric subdivision `L`
  of the nerve and the equivariant barycentric map `k` (`Cech.sdSdCover`): regular, locally
  finite, of bounded dimension and a star refinement, the star property from the barycentric
  coordinates of the subdivision homeomorphisms (`Cech.sdSdCover_star`). Results:
  `Cech.exists_regular_refinement`, `Cech.exists_regular_refinement_of_finitistic`,
  `Cech.exists_regular_star_refinement`.
* `Cech/FixedPoints.lean`: Proposition III.6.5 and the remark after it
  (`Cech.GCovering.exists_refines_fixedPoints`, `FixedMeets`).
* `Cech/Finitistic.lean`, `Cech/FinitisticOrbit.lean`: compact spaces and finite-dimensional
  paracompact Hausdorff spaces are finitistic (`Cech.finitistic_of_compactSpace`,
  `Cech.finitistic_of_coveringDimLE`), closed subspaces of finitistic spaces are finitistic
  (`Cech.Finitistic.subtype_of_isClosed`), finite-dimensional invariant coverings are cofinal
  (`Cech.Finitistic.exists_invariant_refines_dimLE`), and `X/G` is finitistic for a finite group
  and a finitistic paracompact Hausdorff `X` (`Cech.finitistic_orbitRel_quotient`).
* `Cech/Pullback.lean`: pullbacks `f⁻¹𝒰` along equivariant maps (`Cech.GCovering.comap`),
  regular if `𝒰` is (`isRegular_comap`), and projections along maps with their contiguity
  (`IsProjectionAlong`).
* `Cech/LimitLemma.lean`: Lemma III.6.4. A morphism `θ` of diagrams over a directed preorder, with
  for each `α` an index `β ≥ α` and a map `h` with `h θ_α = f_{α,β}` and `θ_β h = f_{α,β}`, induces
  an isomorphism of colimits (`Cech.isIso_colimMap_of_approx`) and, dually, of limits
  (`Cech.isIso_limMap_of_approx`), in any category with the colimits or limits.
* `Cech/Cohomology.lean`: Čech cohomology of `G`-pairs. `Cech.cohomology G X A M n` is the colimit
  over the filtered preorder of `G`-coverings of `Hⁿ(K(𝒰), K(𝒰|A); M)`, and
  `Cech.cohomology G X A M n .full` the same with `K̄(𝒰|A)` (`Cech.NerveKind`). The transition
  maps use chosen equivariant refinement projections and agree with the maps of any projection
  (`Cech.cohomologyDiagram_map`, `Cech.GCovering.IsProjectionAlong.cohomologyMap_eq`, p. 136).
  Cofinal sets of coverings give the same groups (`Cech.cohomologyIsoOfIsCofinal`), among them the
  regular coverings and, on finitistic spaces, the regular finite-dimensional ones
  (`Cech.isCofinal_isRegular`, `Cech.isCofinal_isRegular_dimLE`, p. 141); for a finite group and
  a paracompact Hausdorff space, `G`-coverings give the Čech cohomology of all open coverings
  (`Cech.cohomologyIsoCovering`). Equivariant maps of pairs induce maps through the pullbacks
  `f⁻¹𝒰`, functorially (`Cech.cohomologyMap`, `Cech.cohomologyMap_comp`). The Smith special
  groups `Ȟⁿ_ρ(X, A)` of (7.3) follow the same pattern (`Cech.smithCohomology`,
  `Cech.smithCohomologyMap`, p. 142).
* `Cech/StarFixed.lean`: a star projection composed with a refinement projection is a star
  projection, and every `G`-covering of a paracompact Hausdorff `G`-space (`G` finite) has a star
  refinement with an equivariant star projection whose invariant members meet `X^G` and a given
  closed set `A` (`Cech.GCovering.exists_isStarProjection_fixedMeets`), the coverings used for
  Theorems III.6.6 and III.6.7.
* `Cech/ExactColimit.lean`, `Smith/TripleContiguity.lean`, `Cech/Sequence.lean`,
  `Cech/FullRel.lean`: exact sequences of Čech triples and pairs. Filtered colimits of exact
  sequences of modules are exact (`Cech.exact_colimMap`). Contiguous simplicial maps induce
  chain-homotopic maps on the chains `C(L', L)` of triples of pre-complexes: the prism operator
  restricted to `C(L', L)` (`Smith.tripleCohomologyMap_eq_of_areContiguous`). For a `G`-space `X`
  and `B ⊆ A ⊆ X`, `Ȟⁿ_X(A, B; M)` is the colimit over the `G`-coverings of `X` of
  `Hⁿ(K(𝒰|A), K(𝒰|B); M)`, or of the same with `K̄` (`Cech.cohomologyIn`). The maps `j^*`, `i^*` and
  `δ` of the sequences of the triples `(K(𝒰), K(𝒰|A), K(𝒰|B))` are natural in `𝒰`, and their
  colimits give the long exact sequence `⋯ → Ȟⁿ(X, A) → Ȟⁿ(X, B) → Ȟⁿ_X(A, B) → Ȟⁿ⁺¹(X, A) → ⋯`
  (`Cech.exact_cohomologyMapOfSubset_cohomologyToIn`, `Cech.exact_cohomologyToIn_connecting`,
  `Cech.exact_connecting_cohomologyMapOfSubset`), natural in equivariant maps
  (`Cech.cohomologyInMap`). For `G` finite and `X` paracompact Hausdorff, the limits built on
  `K(𝒰|A)` and on `K̄(𝒰|A)` agree, for pairs and for pairs of subsets (`Cech.cohomologyFullIsoRel`,
  `Cech.cohomologyInFullIsoRel`, p. 139).
* `Cech/Trace.lean`, `Cech/FixedCohomology.lean`: the fixed point set (Theorem III.6.6). The trace
  `𝒰 ∩ S` of a `G`-covering on a subspace is the pullback of the underlying open covering along the
  inclusion (`Cech.GCovering.trace`). For a closed subspace of a Hausdorff space and a finite `G`,
  every open covering of `S` is refined by a trace, so the trace functor is final
  (`Cech.final_traceFunctor`), and `Ȟ(S, B)` is the colimit over the `G`-coverings of `X` of the
  cohomology of the nerves of the traces (`Cech.traceCohomologyIso`). The diagram
  `𝒰 ↦ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)` in the form of (3.9), for any ring and module, is
  `Cech.fixedCohomologyDiagram`. The comparison `θ = s^*` comes from the projections from the traces
  `𝒰 ∩ X^G` (`Cech.fixedPointsComparison`); its approximate inverses `r^*`, with
  `r(V) = π(V) ∩ X^G`, come from star refinements whose invariant members meet `X^G` and `A^G`.
  Lemma III.6.4 and the finality of the trace functor give Theorem III.6.6
  (`Cech.fixedPointsCohomologyIso`, `Cech.ι_fixedPointsCohomologyIso_hom`).
* `Cech/OrbitCohomology.lean`: the orbit space (Theorem III.6.7). For a `G`-covering `𝒰`, the
  coverings `𝒰* = {π(U)}` of `X* = X/G` are cofinal (`Cech.final_orbitCoveringFunctor`). Proposition
  III.6.2 identifies `Hⁿ(K(𝒰*), K(𝒰*|π(S)))` with the cohomology of the pair of orbit complexes
  `(K(𝒰)/G, K(𝒰|S)/G)` (`Cech.GCovering.orbitNerveCohomologyIso`), hence
  `lim→ Hⁿ(K(𝒰)/G, K(𝒰|S)/G; M) ≅ Ȟⁿ(X*, π(S); M)` for `G` acting by homeomorphisms
  (`Cech.orbitCohomologyIso`). Theorem III.6.7 identifies `lim→ Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)`
  with `Ȟⁿ(X*, A* ∪ X^G; M)` for a finite group acting on a paracompact Hausdorff space
  (`Cech.orbitFixedCohomologyIso`); the isomorphism is compatible with the maps from each nerve
  (`Cech.ι_orbitFixedCohomologyIso_hom`) and natural in equivariant maps
  (`Cech.orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom`), and the limit may be taken over
  any cofinal set of `G`-coverings, for instance the regular ones
  (`Cech.orbitFixedCohomologyIsoOfIsCofinal`, `Cech.orbitFixedCohomologyIsoRegular`).
* `Smith/SigmaNaturality.lean`, `Smith/QuotientTripleCohomology.lean`, `Cech/SmithSequence.lean`:
  Smith theory over `G`-coverings, the inputs for (7.5)–(7.8). The chain isomorphism
  `σ C(K, L; 𝔽_p) ≅ C(K*, K^G ∪ L*; 𝔽_p)` and the isomorphisms (3.4) and (3.10) commute with the
  maps induced by equivariant simplicial maps (`Smith.sigmaChainIso_hom_naturality`,
  `Smith.smithCohomologySigmaIso_naturality`). The bottom row of (3.5) is split in each degree, so
  it dualizes to the exact cohomology sequence of the triple `(K*, K^G ∪ L*, L*)`, natural in
  equivariant simplicial maps (`Smith.quotientTripleCochainShortExact`,
  `Smith.quotientTripleCohomologyConnecting_naturality`). The maps `ρ^*`, `i^*` and `δ^*` of (3.9)
  are natural transformations between the diagrams over the `G`-coverings for `G` of prime order,
  the hypotheses of Section III.3 holding on every nerve (`Cech.smithProjectionDiagram`,
  `Cech.smithInclusionDiagram`, `Cech.smithConnectingDiagram`). Colimits commute with pointwise
  products of diagrams of modules (`Cech.colimitProdIso`), and the colimit sequence
  `Ȟⁿ_ρ(X, A) → Ȟⁿ(X, A) → Ȟⁿ_ρ̄(X, A) × lim→ Hⁿ(K(𝒰)^G, K(𝒰|A)^G) → Ȟⁿ⁺¹_ρ(X, A)` is exact
  (`Cech.exact_smithCohomologyProjection_inclusion`,
  `Cech.exact_smithCohomologyInclusion_connecting`,
  `Cech.exact_smithCohomologyConnecting_projection`; Bredon, (7.5), p. 143).

| Book | Lean | File |
| --- | --- | --- |
| `G`-coverings are directed; equivariant projections; any two projections are contiguous (p. 135) | `Cech.GCovering.isFiltered`, `Cech.GCovering.Refines.exists_equivariant`, `Cech.GCovering.IsProjection.areContiguous` | `Cech/Refinement.lean` |
| III.6.1 | `Cech.exists_regular_refinement`, `Cech.exists_regular_refinement_of_finitistic` | `Cech/Regular.lean` |
| `dim ⋂_g g𝒰 ≤ (n + 1)^{\|G\|} − 1` (p. 133) | `Cech.exists_finset_invSet`, `Cech.GCovering.dimLE_invInter` | `Cech/Regular.lean`, `Cech/Finitistic.lean` |
| III.6.2 | `Cech.GCovering.nerve_quotient_eq_orbitNerve`, `Cech.GCovering.exists_smul_eq_of_image_eq` | `Cech/OrbitCovering.lean` |
| III.6.3 | `Cech.GCovering.IsStarProjection.image_mem_nerveRel`, `Cech.GCovering.exists_isStarRefinement` | `Cech/StarRefinement.lean`, `Cech/StarRegular.lean` |
| III.6.4 | `Cech.isIso_limMap_of_approx`, `Cech.isIso_colimMap_of_approx` | `Cech/LimitLemma.lean` |
| III.6.5 and the remark after it | `Cech.GCovering.exists_refines_fixedPoints` | `Cech/FixedPoints.lean` |
| `f⁻¹𝒰` is a (regular) `G`-covering (p. 141) | `Cech.GCovering.comap`, `Cech.GCovering.isRegular_comap` | `Cech/Pullback.lean` |
| Čech cohomology of `G`-pairs (pp. 136, 141), cofinal systems, naturality | `Cech.cohomology`, `Cech.cohomologyIsoOfIsCofinal`, `Cech.cohomologyIsoCovering`, `Cech.cohomologyMap` | `Cech/Cohomology.lean` |
| Čech Smith groups (7.3) | `Cech.smithCohomology`, `Cech.smithCohomologyMap` | `Cech/Cohomology.lean` |
| exact sequences of Čech triples and pairs, naturality | `Cech.exact_cohomologyMapOfSubset_cohomologyToIn`, `Cech.exact_cohomologyToIn_connecting`, `Cech.exact_connecting_cohomologyMapOfSubset`, `Cech.cohomologyInMap` | `Cech/Sequence.lean` |
| `K(𝒰\|A)` and `K̄(𝒰\|A)` give the same limits (p. 139) | `Cech.cohomologyFullIsoRel`, `Cech.cohomologyInFullIsoRel` | `Cech/FullRel.lean` |
| III.6.6 | `Cech.fixedPointsCohomologyIso`, `Cech.ι_fixedPointsCohomologyIso_hom` | `Cech/FixedCohomology.lean` |
| III.6.7, naturality, regular coverings (p. 141) | `Cech.orbitFixedCohomologyIso`, `Cech.ι_orbitFixedCohomologyIso_hom`, `Cech.orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom`, `Cech.orbitFixedCohomologyIsoRegular` | `Cech/OrbitCohomology.lean` |
| `lim→ Hⁿ(K(𝒰)/G, K(𝒰\|S)/G) ≅ Ȟⁿ(X*, π(S))` | `Cech.orbitCohomologyIso` | `Cech/OrbitCohomology.lean` |
| (7.5) in the limit, with (3.4), (3.5), (3.10) natural | `Cech.exact_smithCohomologyProjection_inclusion`, `Smith.smithCohomologySigmaIso_naturality`, `Smith.quotientTripleCohomologyConnecting_naturality` | `Cech/SmithSequence.lean`, `Smith/SigmaNaturality.lean`, `Smith/QuotientTripleCohomology.lean` |
| finitistic spaces: compact, finite-dimensional, closed subspaces, `X/G` | `Cech.finitistic_of_compactSpace`, `Cech.finitistic_of_coveringDimLE`, `Cech.Finitistic.subtype_of_isClosed`, `Cech.finitistic_orbitRel_quotient` | `Cech/Finitistic.lean`, `Cech/FinitisticOrbit.lean` |

The audits are `Audit/CechBasic.lean`, `Audit/CechCovers.lean` (`Refinement.lean`,
`OrbitCovering.lean`, `StarRefinement.lean`, `FixedPoints.lean`, `Finitistic.lean`,
`Pullback.lean`), `Audit/CechRegular.lean` (`ImageCover.lean`, `Regular.lean`,
`StarRegular.lean`, `FinitisticOrbit.lean`), `Audit/CechCohomology.lean`,
`Audit/CechStarFixed.lean`, `Audit/CechSequence.lean` (`ExactColimit.lean`, `TripleContiguity.lean`,
`Sequence.lean`, `FullRel.lean`), `Audit/CechFixed.lean` (`Trace.lean`, `FixedCohomology.lean`),
`Audit/CechOrbit.lean` and `Audit/SmithPrep.lean` (`SigmaNaturality.lean`,
`QuotientTripleCohomology.lean`, `SmithSequence.lean`); `Cech/LimitLemma.lean` is in
`Audit/SmithAlgebra.lean`.

## Smith theory in Čech cohomology (G. E. Bredon, Section III.7)

The library results behind Section III.7 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (pp. 141–145), in the namespace `TopComb.Cech`. `G` is a finite group
acting on a paracompact Hausdorff space `X` by homeomorphisms, and `A ⊆ X` is invariant; the Čech
cohomology of a space is `Cech.cohomology PUnit X A M n`, the colimit over its open coverings.

* `Cech/Cohomology.lean`, `Cech/OrbitCohomology.lean`: the regular `G`-coverings as a filtered
  category (`Cech.regularFunctor`, `Cech.isFiltered_regular`), and Theorem III.6.7 over them for
  every subset (`Cech.regularOrbitCohomologyIso`).
* `Smith/TransferNaturality.lean`, `Cech/Transfer.lean`: the transfer (7.1). The transfers of the
  nerves commute with the maps of equivariant simplicial maps, and contiguous equivariant maps
  induce the same map (`Smith.transferCohomology_naturality`,
  `Smith.transferCohomology_naturality_of_areContiguous`), so they form a natural transformation
  over the regular `G`-coverings (`Cech.transferNatTrans`) whose colimit is
  `μ^* : Ȟⁿ(X, A; M) → Ȟⁿ(X*, A*; M)` (`Cech.transferCohomology`). With `π^*`, the map of the
  orbit map (`Cech.quotientProjCohomologyMap`), and `g^*` (`Cech.smulCohomologyMap`):
  `μ^* π^* = |G|` and `π^* μ^* = ∑ g^*` (`Cech.quotientProjCohomologyMap_comp_transferCohomology`,
  `Cech.transferCohomology_comp_quotientProjCohomologyMap`). Over a field in which `|G|` is
  invertible, `π^*` is an isomorphism onto the invariants, `μ^*` is an isomorphism on them, and
  `ker μ^* = ker σ^*` (`Cech.bijective_quotientProjCohomologyMap_invariants`,
  `Cech.bijective_transferCohomology_invariants`,
  `Cech.ker_transferCohomology_eq_ker_sum_smulCohomologyMap`; Theorem III.7.2).
* `Cech/SubgroupTransfer.lean`: the transfer of a subgroup `H ≤ G`, the analog of (2.5) (p. 142).
  The `H`-coverings obtained from the regular `G`-coverings are cofinal
  (`Cech.final_regularRestrict`); `q^* : Ȟⁿ(X/G, A/G; M) → Ȟⁿ(X/H, A/H; M)` and the transfer
  satisfy `(μ_{G/H})^* q^* = [G : H]`
  (`Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology`), so `q^*` is injective
  when `[G : H]` is a unit of the coefficients (`Cech.injective_subgroupQuotientCohomologyMap`).
* `Cech/SmithFixed.lean`, `Cech/SmithTau.lean`: for `G` cyclic of prime order `p`, the sequence
  (7.5) with `Ȟ(X^G, A^G)`, the Čech cohomology of the subspace `X^G` relative to `A ∩ X^G`
  (`Cech.fixedPointsCohomology`), in place of the limit over the fixed subcomplexes, by Theorem
  III.6.6 (`Cech.exact_smithCohomologyProjection_fixedInclusion`,
  `Cech.exact_smithCohomologyFixedInclusion_connecting`,
  `Cech.exact_smithCohomologyFixedConnecting_projection`); the sequence of (3.8) over the
  `G`-coverings (`Cech.exact_smithCohomologyTau_sigmaInclusion`,
  `Cech.exact_smithCohomologySigmaInclusion_tauConnecting`,
  `Cech.exact_smithCohomologyTauConnecting_tau`). Filtered colimits of injective maps of modules
  are injective (`Cech.injective_colimMap`), so both sequences start with `0 →`
  (`Cech.injective_smithCohomologyProjection_zero`, `Cech.injective_smithCohomologyTau_zero`).
* `Cech/SmithOrbit.lean`: (7.6) and (7.8). The isomorphisms (3.10) over the regular
  `G`-coverings and Theorem III.6.7 give `Ȟⁿ_σ(X, A) ≅ Ȟⁿ(X*, A* ∪ X^G)`
  (`Cech.smithSigmaOrbitCohomologyIso`). The cohomology sequences of the bottom rows of (3.5),
  natural in the nerves, give in the limit the exact sequence of the triple
  `(X*, A* ∪ X^G, A*)` with `Ȟ(A* ∪ X^G, A*)` replaced by `Ȟ(X^G, A^G)`
  (`Cech.orbitTripleProjection`, `Cech.orbitTripleRestriction`, `Cech.orbitTripleConnecting` and
  their exactness), for any finite `G`; `π^*` is the colimit of the maps of the orbit maps of the
  nerves (`Cech.orbitProjectionCohomology`), and the three squares of (7.8) commute
  (`Cech.orbitTripleProjection_comp_orbitProjectionCohomology`,
  `Cech.orbitTripleRestriction_comp_smithFixedInr`,
  `Cech.orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv`).
* `Cech/Floyd.lean`: Floyd's inequality (Theorem III.7.9). On the nerve of a covering of dimension
  `d` the Smith groups vanish above `d`; for finitistic `X` every element of `Ȟⁿ_ρ(X, A)` comes
  from the nerve of a regular finite-dimensional `G`-covering, which gives the downward induction
  from infinity of p. 144 (`Cech.subsingleton_smithCohomology_of_finitistic`,
  `Cech.subsingleton_fixedPointsCohomology_of_finitistic`), and Floyd's descending induction
  (`TopComb.floyd_engine`) applied to (7.5) gives the inequality in `ℕ∞`
  (`Cech.floyd_rank_inequality`, `Cech.floyd_rank_lt_top`).
* `Cech/FloydEuler.lean`: Euler characteristics (Theorem III.7.10). If `rk Ȟ*(X, A; M) < ∞`,
  every group of (7.5), (3.8), (7.6) and of the sequence of the triple `(X*, A* ∪ X^G, A*)` is
  finite-dimensional and vanishes in large degrees; the exact sequences
  (`TopComb.gradedEulerChar_of_exact_up`) and (7.6) then give the identities of
  `TopComb.floyd_euler_algebra` (`Cech.floyd_euler`, `Cech.floyd_euler_modEq`). The Euler
  characteristic of a product is `TopComb.gradedEulerChar_prod`.
* `Cech/Spheres.lean`: Smith's theorems on spheres and disks (Theorem III.7.11). Čech cohomology
  is invariant under homeomorphisms (`Cech.cohomologyIsoOfHomeomorph`); a nonempty space has
  `Ȟ⁰(X; 𝔽_p) ≠ 0`, through a retraction onto a point, whose Čech cohomology is that of the
  terminal covering; the Čech cohomology of the empty space vanishes. For `H` normal in `G`,
  `G/H` acts on the closed, hence paracompact and finitistic, subspace `X^H` by homeomorphisms,
  and `(X^H)^{G/H} ≃ₜ X^G` (`Cech.fixedPointsQuotientHomeomorph`). For `|H| = p`, Theorem III.7.9
  and the congruence of Theorem III.7.10 bound the ranks of `Ȟ*(X^H, A^H)`
  (`Cech.exists_fixed_ranks`), and the numerical cores of Theorems III.5.1 and III.5.2
  (`Smith.sphere_ranks`, `Smith.disk_ranks`) conclude; `p`-groups follow by induction on `|G|`
  (`Cech.fixed_isModCohomologySphere`, `Cech.fixed_isModCohomologyDisk`).
* `Cech/Bockstein.lean`: the coefficient sequence `0 → ℤ → ℤ → ℤ_q → 0` in Čech cohomology. Maps
  of coefficients (`Cech.coefficientMap`) commute with maps of spaces; the chain modules of the
  nerves are free, so the integral cochains give short exact sequences of cochain complexes, whose
  connecting maps are natural and pass to the colimit as the Bockstein map
  `Ȟⁿ(X, A; ℤ_q) → Ȟⁿ⁺¹(X, A; ℤ)` (`Cech.bockstein`), with the exact sequence
  (`Cech.exact_coefficientMap_mul_reduction`, `Cech.exact_coefficientMap_reduction_bockstein`,
  `Cech.exact_bockstein_coefficientMap_mul`, `Cech.injective_coefficientMap_mul_zero`). The
  cohomology of integral cochains with values in `ℤ_q` is that with coefficients in `𝔽_q`
  (`Cech.modCohomologyIso`).
* `Cech/Acyclic.lean`: acyclic orbit spaces (Theorem III.7.12). For `H` normal in `G`, `G/H` acts
  on `X/H` by homeomorphisms and `(X/H)/(G/H) ≃ₜ X/G` (`Cech.quotientQuotientHomeomorph`). The
  proof of Theorem III.5.4 in Čech cohomology: mod `p` acyclicity passes to `X/G` for `G` of
  order `p`, by Theorems III.7.9 and III.7.11, (7.6) and the sequence of `(X*, X^G, ∅)`, then for
  `p`-groups by induction on `|G|`, and for every finite `G` through a Sylow subgroup and the
  transfer of a subgroup (`Cech.quotient_isModCohomologyDisk`). An acyclic space
  (`Cech.IsAcyclic`: nonempty, with `Ȟⁿ(pt; ℤ) ≅ Ȟⁿ(X; ℤ)` induced by `X → pt`) is mod `q`
  acyclic for every prime `q` (`Cech.IsAcyclic.isModCohomologyDisk`); the Bockstein sequence then
  leaves `Ȟⁿ(X/G; ℤ)` without `q`-torsion, and `μ^* π^* = |G|` concludes
  (`Cech.IsAcyclic.quotient`).
* `Cech/ProVanishing.lean`, `Cech/FixedUnion.lean`, `Cech/QuotientVanishing.lean`: Theorem
  III.7.13, the vanishing of `Ȟⁱ(X*, A*; ℤ_p)` for `i ≤ n` from that of `Ȟⁱ(X^P, A^P; ℤ_p)` for
  all `p`-subgroups `P`, and its integral clause. Systems of nerve pairs over the `Q`-coverings
  whose classes are killed by refinement (`Cech.NerveSystem.ProZero`) pass through excision and
  through decompositions into pieces meeting in a common subcomplex
  (`Cech.NerveSystem.proZero_of_iUnion`). With Theorem III.6.6 for each subgroup, a finite union of
  fixed sets `Y^{H_j}` with `H_j ⊔ H_k = Q` has vanishing cohomology if each `Y^{H_j}` and `Y^Q`
  have (`Cech.subsingleton_cohomology_of_iUnion_fixedPoints`). The step for `p`-groups applies this
  to `X_Q = {x | Qx ⊆ Zx}`, the union of the `X^H` with `H ⊔ Z = Q`, with
  `X_Q/Z ≃ₜ (X/Z)^{Q/Z}` (`Cech.qzQuotientHomeomorph`); a Sylow subgroup and the subgroup transfer
  give finite groups, and `μ^* π^* = |G|` with the Bockstein sequences the integral clause.

| Book | Lean | File |
| --- | --- | --- |
| (7.1), the transfer in Čech cohomology | `Cech.transferCohomology`, `Cech.quotientProjCohomologyMap_comp_transferCohomology`, `Cech.transferCohomology_comp_quotientProjCohomologyMap` | `Cech/Transfer.lean`, `Smith/TransferNaturality.lean` |
| III.7.2 in cohomology | `Cech.bijective_quotientProjCohomologyMap_invariants`, `Cech.bijective_transferCohomology_invariants`, `Cech.ker_transferCohomology_eq_ker_sum_smulCohomologyMap` | `Cech/Transfer.lean` |
| (2.5) in Čech cohomology (p. 142) | `Cech.subgroupTransferCohomology`, `Cech.subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology`, `Cech.injective_subgroupQuotientCohomologyMap` | `Cech/SubgroupTransfer.lean` |
| (7.5) with `Ȟ(X^G, A^G)` | `Cech.exact_smithCohomologyProjection_fixedInclusion`, `Cech.exact_smithCohomologyFixedInclusion_connecting`, `Cech.exact_smithCohomologyFixedConnecting_projection` | `Cech/SmithFixed.lean` |
| (3.8) in Čech cohomology (p. 143) | `Cech.exact_smithCohomologyTau_sigmaInclusion`, `Cech.exact_smithCohomologySigmaInclusion_tauConnecting`, `Cech.exact_smithCohomologyTauConnecting_tau` | `Cech/SmithTau.lean` |
| (7.6) | `Cech.smithSigmaOrbitCohomologyIso` | `Cech/SmithOrbit.lean` |
| (7.8) | `Cech.orbitTripleProjection_comp_orbitProjectionCohomology`, `Cech.orbitTripleRestriction_comp_smithFixedInr`, `Cech.orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv` | `Cech/SmithOrbit.lean` |
| vanishing from infinity (proof of III.7.9, p. 144) | `Cech.subsingleton_smithCohomology_of_finitistic`, `Cech.subsingleton_fixedPointsCohomology_of_finitistic` | `Cech/Floyd.lean` |
| III.7.9 | `Cech.floyd_rank_inequality`, `Cech.floyd_rank_lt_top` | `Cech/Floyd.lean` |
| III.7.10 | `Cech.floyd_euler`, `Cech.floyd_euler_modEq` | `Cech/FloydEuler.lean` |
| `Ȟ⁰(X; 𝔽_p) ≠ 0` for nonempty `X` | `Cech.one_le_rankENat_cohomology_zero` | `Cech/Spheres.lean` |
| `(X^H)^{G/H} = X^G` | `Cech.fixedPointsQuotientHomeomorph` | `Cech/Spheres.lean` |
| III.7.11 | `Cech.fixed_isModCohomologySphere`, `Cech.fixed_isModCohomologyDisk` | `Cech/Spheres.lean` |
| `(X/H)/(G/H) ≃ₜ X/G` | `Cech.quotientQuotientHomeomorph` | `Cech/Acyclic.lean` |
| the Bockstein sequence of `0 → ℤ → ℤ → ℤ_q → 0` | `Cech.bockstein`, `Cech.exact_coefficientMap_mul_reduction`, `Cech.exact_coefficientMap_reduction_bockstein`, `Cech.exact_bockstein_coefficientMap_mul` | `Cech/Bockstein.lean` |
| `Ȟⁿ(X, A; 𝔽_q) ≅ Ȟⁿ(X, A; ℤ_q)` | `Cech.modCohomologyIso` | `Cech/Bockstein.lean` |
| mod `p` acyclicity of `X/G` (proof of III.5.4) | `Cech.quotient_isModCohomologyDisk_of_card_eq_prime`, `Cech.quotient_isModCohomologyDisk_of_isPGroup`, `Cech.quotient_isModCohomologyDisk` | `Cech/Acyclic.lean` |
| acyclic spaces are mod `q` acyclic | `Cech.IsAcyclic.isModCohomologyDisk` | `Cech/Acyclic.lean` |
| III.7.12 | `Cech.IsAcyclic.quotient` | `Cech/Acyclic.lean` |
| III.7.13 for groups of prime order and for `p`-groups | `Cech.subsingleton_quotient_cohomology_of_card_eq_prime`, `Cech.subsingleton_quotient_cohomology_of_isPGroup` | `Cech/QuotientVanishing.lean` |
| III.7.13 | `Cech.subsingleton_quotient_cohomology_of_pSubgroups`, `Cech.subsingleton_quotient_cohomology_int_of_pSubgroups` | `Cech/QuotientVanishing.lean` |
| vanishing on a union of fixed sets (proof of III.5.5) | `Cech.subsingleton_cohomology_of_iUnion_fixedPoints`, `Cech.NerveSystem.proZero_of_iUnion` | `Cech/FixedUnion.lean`, `Cech/ProVanishing.lean` |

The audits are `Audit/CechSmithFixed.lean`, `Audit/CechTransfer.lean`
(`TransferNaturality.lean`, `Transfer.lean`, `SubgroupTransfer.lean`), `Audit/CechSmithOrbit.lean`
(`SmithTau.lean`, `SmithOrbit.lean`), `Audit/CechFloyd.lean` (`Floyd.lean`, `FloydEuler.lean`),
`Audit/CechSpheres.lean`, `Audit/CechAcyclic.lean` (`Bockstein.lean`, `Acyclic.lean`) and
`Audit/CechQuotientVanishing.lean` (`ProVanishing.lean`, `FixedUnion.lean`,
`QuotientVanishing.lean`).

## Free actions on Čech cohomology spheres (G. E. Bredon, Section III.8)

Theorems III.8.1 and III.8.2 in Čech cohomology, for finitistic paracompact Hausdorff spaces.

* `Cech/SmithNaturality.lean`: the action of `g ∈ G` on `Ȟⁿ(X, A; M)` over `G`-coverings
  (`Cech.cohomologySmul`), as the colimit of the simplicial action on the nerves; it is trivial on
  a group of rank `1` over `𝔽_p` when `g^p = 1`. The maps `ρ^*`, the Smith component of `i^*` and
  the connecting map of (7.5) commute with the maps induced by equivariant maps.
* `Cech/FreeActions.lean`: (7.6) for free actions (`Cech.smithSigmaOrbitCohomologyIsoOfIsEmpty`),
  Floyd's formula `χ(X, A) = p χ(X*, A*)` for free actions of order `p`, and Theorem III.8.1 with
  the Smith sequences of `A ≅ ℤ_p` on `X` and of a complementary `B ≅ ℤ_p` on `X/A`, as in the
  simplicial form; for even `n` with Euler characteristics (III.7.10). Integral cohomology
  spheres (`Cech.IsIntCohomologySphere`) are mod `p` cohomology spheres for every prime `p`, by
  the Bockstein sequence.

| Book | Lean | File |
| --- | --- | --- |
| naturality of (7.5) | `Cech.smithCohomologyProjection_naturality`, `Cech.smithCohomologyInclusion_fst_naturality`, `Cech.smithCohomologyConnecting_naturality` | `Cech/SmithNaturality.lean` |
| (7.6) for free actions | `Cech.smithSigmaOrbitCohomologyIsoOfIsEmpty` | `Cech/FreeActions.lean` |
| III.8.1 | `Cech.not_free_zmod_prod`, `Cech.not_free_of_card_eq_prime_sq` | `Cech/FreeActions.lean` |
| III.8.2 | `Cech.isCyclic_of_free_of_isIntCohomologySphere`, `Cech.isCyclic_of_free` | `Cech/FreeActions.lean` |
| the remark on p. 148, even `n` | `Cech.card_le_two_of_free_of_isIntCohomologySphere`, `Cech.card_le_two_of_free_of_even` | `Cech/FreeActions.lean` |
| integral cohomology spheres are mod `p` cohomology spheres | `Cech.IsIntCohomologySphere.isModCohomologySphere` | `Cech/FreeActions.lean` |

The audit is `Audit/CechFreeActions.lean`.

## Toral actions in Čech cohomology (G. E. Bredon, Section III.10)

The torus `Tᵏ` is `Fin k → Circle`. The elements of `p`-power order are dense in `Tᵏ` (Lemma
III.10.1), since the `pᵐ`-th roots of unity are dense in the circle. A proper subgroup of a
connected topological group has empty interior, so when `Tᵏ` acts continuously on a `T₁` space with
finitely many isotropy groups, `X^{Tᵏ} = X^{⟨g⟩}` for some `g` of `p`-power order, and Theorem
III.7.11 applies to the finite `p`-group `⟨g⟩`. Integral Čech cohomology spheres and disks are
recovered from their mod `p` reductions for all primes `p` when the integral cohomology has finite
type: by the coefficient sequences and Nakayama's lemma, a `p`-torsion class makes two consecutive
mod `p` groups nonzero, so the groups are free. Theorems III.10.2 and III.10.3 follow.

| Result | Lean | File |
| --- | --- | --- |
| III.10.1 | `Cech.dense_torus_orderOf_eq_prime_pow` | `Cech/TorusDensity.lean` |
| `X^G = X^g`, `g` of `p`-power order | `Cech.exists_fixedPoints_eq_zpowers`, `Cech.exists_fixedPoints_eq_zpowers_torus` | `Cech/TorusDensity.lean` |
| integral cohomology disks and their mod `p` reductions | `Cech.IsIntCohomologyDisk`, `Cech.IsIntCohomologyDisk.isModCohomologyDisk` | `Cech/IntegralSpheres.lean` |
| integral spheres and disks from mod `p` ones (finite type) | `Cech.isIntCohomologySphere_of_forall_prime`, `Cech.isIntCohomologyDisk_of_forall_prime` | `Cech/IntegralSpheres.lean` |
| III.10.2, III.10.3 mod `p`, without finite type | `Cech.torus_fixed_isModCohomologySphere`, `Cech.torus_fixed_isModCohomologyDisk` | `Cech/ToralSpheres.lean` |
| III.10.2 | `Cech.torus_fixed_isIntCohomologySphere` | `Cech/ToralSpheres.lean` |
| III.10.3 | `Cech.torus_fixed_isIntCohomologyDisk` | `Cech/ToralSpheres.lean` |

The audit is `Audit/CechToral.lean`.

## Orbit types of toral actions (G. E. Bredon, Theorem IV.1.3)

Lemma IV.1.4, Theorem IV.1.3 and Corollary IV.1.5 of G. E. Bredon, *Introduction to Compact
Transformation Groups*, for a compact commutative Lie group `G` acting
locally smoothly on a paracompact manifold `M` modelled on `ℝⁿ`. A sequence of subgroups `P i`
converges to `G` (`LowerConverges P univ`) when every nonempty open subset of `G` meets `P i` for
all large `i`; for a compact metric group this is convergence in the Hausdorff distance. Fixed
sets of tori and of finite `p`-groups extended by tori are mod `p` acyclic by Theorem III.7.11 and
Lemma III.10.1, hence connected, and two such fixed sets that agree near a point are equal, by a
clopen argument in linear charts. Lemma IV.1.4 is proved by induction on the dimension of the
subspace of a linear chart that represents `F(S, M)` for tori `S`, with a character `χ` of the
identity component that detects the action on that subspace. A paracompact manifold modelled on
`ℝⁿ` is finitistic, and a mod `p` acyclic space is connected.

For Corollary IV.1.5 with integral coefficients, let `M` be mod `p` acyclic for every prime `p`.
The action has only finitely many isotropy groups, and so has the action of every subgroup. For
every closed subgroup `S`, the orbit space `M/S` is metrizable of covering dimension at most `n`
(Exercise II.3), hence paracompact, Hausdorff and finitistic. All of this transfers along an
isomorphism of topological groups `G ≅ Tᵏ`, so `M` is `Tᵏ`-finitistic. A space is acyclic over the
integers exactly when it is an integral Čech cohomology `0`-disk relative to `∅`, and Corollary
III.10.14 with `n = 0` and `A = ∅` gives Corollary IV.1.5.

| Result | Lean | File |
| --- | --- | --- |
| mod `p` acyclic spaces are connected | `Cech.IsModCohomologyDisk.connectedSpace` | `Cech/ZeroConnected.lean` |
| paracompact manifolds are finitistic | `Cech.finitistic_of_chartedSpace` | `Cech/ManifoldFinitistic.lean` |
| fixed sets agreeing near a point | `fixedPoints_eq_of_eventually` | `TransformationGroups/ToralFixedSets.lean` |
| fixed sets of `P ⊔ S` are mod `p` acyclic | `isModCohomologyDisk_fixedPoints_sup`, `isModCohomologyDisk_fixedPoints_torus_sup` | `TransformationGroups/ToralFixedSets.lean` |
| convergent subsequences, limits that are tori | `exists_subseq_lowerConverges`, `exists_lowerConverges_torus` | `TransformationGroups/ToralSubgroups.lean` |
| convergence and the Hausdorff distance | `lowerConverges_univ_iff_tendsto_hausdorffEDist` | `TransformationGroups/ToralOrbitTypes.lean` |
| IV.1.4: `M^{P i} = M^G` for large `i` | `eventually_fixedPoints_eq` | `TransformationGroups/ToralOrbitTypes.lean` |
| IV.1.3 | `finite_image_orbitTypeOf_of_isModCohomologyDisk` | `TransformationGroups/ToralOrbitTypes.lean` |
| IV.1.5, mod `p` | `isModCohomologyDisk_fixedPoints_of_connectedSpace` | `TransformationGroups/ToralOrbitTypes.lean` |
| finitely many isotropy groups (IV.1.3, commutative form) | `finite_range_stabilizer_of_isModCohomologyDisk` | `TransformationGroups/ToralFinitistic.lean` |
| `M/S` finitistic for closed `S`, transport to `Tᵏ` | `finitistic_orbitRel_quotient_of_isModCohomologyDisk`, `finitistic_orbitRel_quotient_of_mulEquiv` | `TransformationGroups/ToralFinitistic.lean` |
| acyclic spaces are the integral `0`-disks | `Cech.isAcyclic_iff_isIntCohomologyDisk` | `TransformationGroups/ToralAcyclic.lean` |
| IV.1.5 | `isAcyclic_fixedPoints_of_connectedSpace` | `TransformationGroups/ToralAcyclic.lean` |

The audits are `Audit/ToralOrbitTypes.lean` and `Audit/ToralFinitistic.lean`.

## Homotopy invariance of Čech cohomology

Homotopic maps `f₀ ≃ f₁ : X → Y` from a paracompact Hausdorff space induce the same map
`Ȟⁿ(Y, B; M) → Ȟⁿ(X, A; M)` in Čech cohomology, for a homotopy carrying `[0, 1] × A` into `B`, in
every degree, for every coefficient module and for both nerve subcomplexes. The proof reduces to
the two ends `j₀, j₁ : X → [0, 1] × X` of the cylinder. For an open covering of `[0, 1] × X`, a
partition of unity gives a continuous scale `μ` and time functions `τ_k = min(1, kμ)`; the nerve
maps along `x ↦ (τ_k(x), x)` form a chain of contiguous maps that is eventually constant at every
vertex. The number of steps is unbounded when `X` is not compact, and the sum of the prism
operators of all steps is a chain homotopy (`Cech/ContiguityChain.lean`). Homotopy equivalences of
paracompact Hausdorff pairs and inclusions of deformation retracts induce isomorphisms.

| Result | Lean | File |
| --- | --- | --- |
| Chains of contiguous maps, eventually constant at every vertex, induce equal maps | `Smith.cohomologyMap_eq_of_seqContiguous`, `Smith.homologyMap_eq_of_seqContiguous` | `Cech/ContiguityChain.lean` |
| Ends of the cylinder: `j₀^* = j₁^*` | `Cech.cohomologyMap_prodMk_zero_eq_one` | `Cech/Homotopy.lean` |
| Homotopy invariance for pairs | `Cech.cohomologyMap_eq_of_homotopy` | `Cech/Homotopy.lean` |
| Homotopy equivalences induce isomorphisms | `Cech.cohomologyIsoOfHomotopyEquivPair`, `Cech.cohomologyIsoOfHomotopyEquiv` | `Cech/Homotopy.lean` |
| Deformation retracts | `Cech.isIso_cohomologyMap_of_deformationRetract` | `Cech/Homotopy.lean` |

The audit is `Audit/CechHomotopy.lean`.

## Mapping cylinders and maps of orbit spaces (G. E. Bredon, Corollary III.7.14)

The mapping cylinder `M_f` (`TauCeti.MappingCylinder f`) of a map `f : X → Y` of paracompact
Hausdorff spaces is paracompact Hausdorff: a partition of unity on `Y` and a scale on `X` give
locally finite refinements near the base and on the cylinder. For a closed subspace `S` of a
Hausdorff space `X`, the groups `Ȟⁿ_X(S)` of the exact sequence of the pair `(X, S)` are the Čech
groups `Ȟⁿ(S)`: the nerve of `(V ∩ S)` is isomorphic to `K(𝒰|S)` and contiguous to the nerve of the
trace, and traces are cofinal among the coverings of `S`. This gives the exact sequence of a closed
pair. For a closed embedding `X → Z` into a paracompact Hausdorff space retracting onto `Y` up to
homotopy, `Ȟⁱ(Z, X) = 0` for `i ≤ n` if and only if `f^*` is an isomorphism for `i < n` and a
monomorphism for `i = n`. For an equivariant `f` the deformation `[s, x] ↦ [max s t, x]` of `M_f`
onto `Y` is equivariant, so this applies to the fixed sets `((M_f)^P, X^P)` and, for finite `G`, to
the orbit spaces `(M_f/G, X/G)`; with Theorem III.7.13 for `(M_f, X)` this is Corollary III.7.14.

| Result | Lean | File |
| --- | --- | --- |
| `M_f` Hausdorff, paracompact | `MappingCylinder.t2Space`, `MappingCylinder.paracompactSpace` | `Cech/MappingCylinder.lean` |
| `Ȟⁿ_X(S) ≅ Ȟⁿ(S)` for closed `S` | `Cech.cohomologyInIsoOfClosed`, `Cech.cohomologyToIn_comp_cohomologyInIsoOfClosed_hom` | `Cech/ClosedSubspace.lean` |
| Exact sequence of a closed pair | `Cech.exact_closedPair₁`, `Cech.exact_closedPair₂`, `Cech.exact_closedPair₃`, `Cech.injective_cohomologyMapOfSubset_zero` | `Cech/ClosedSubspace.lean` |
| Retractions up to homotopy | `Cech.isIso_cohomologyMap_of_retraction` | `Cech/MappingCylinderSequence.lean` |
| Exact sequence of `(M_f, X)` | `Cech.subsingleton_cohomology_iff_of_retraction`, `Cech.subsingleton_cohomology_mappingCylinder_iff` | `Cech/MappingCylinderSequence.lean` |
| Equivariant deformation of `M_f` | `MappingCylinder.slide`, `MappingCylinder.slide_smul` | `Cech/MappingCylinderOrbits.lean` |
| Fixed sets and orbit spaces of `M_f` | `Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_iff`, `Cech.subsingleton_cohomology_orbits_mappingCylinder_iff`, `MappingCylinder.isClosedEmbedding_orbitIncl` | `Cech/MappingCylinderOrbits.lean` |
| III.7.14 | `Cech.orbitMap_cohomology_of_pSubgroups`, `Cech.orbitMap_cohomology_int_of_pSubgroups` | `Cech/OrbitMaps.lean` |

The audit is `Audit/CechMappingCylinder.lean`.

## Cup products in Čech cohomology

Cup products on the Čech cohomology of pairs `Ȟ(X, A; M)` over a commutative ring `R`, for an
`R`-bilinear pairing `μ : M₁ × M₂ → M₃` of coefficient modules (`Smith.smulPairing R M` for the
scalar multiplication `R × M → M`). On the nerve of a covering, the Alexander–Whitney product of
ordered cochains satisfies the Leibniz rule and is compatible with simplicial maps, hence with
refinements; the Čech product `Ȟᵖ(X, A; M₁) × Ȟ^q(X, B; M₂) → Ȟᵖ⁺^q(X, C; M₃)`, for `C ⊆ A ∪ B`,
is the induced map on the directed colimit. It is associative and unital, natural in the space and
in the coefficients, and nilpotent on finitistic spaces in positive degrees. On triples, the
connecting map of a pair `(A, B)` is a derivation: `δ(x ∪ y) = δx ∪ y` and
`δ(y ∪ x) = (-1)^q y ∪ δx` for `y` of degree `q`.

| Result | Lean | File |
| --- | --- | --- |
| Alexander–Whitney product on nerves, Leibniz rule | `Smith.cupCochain`, `Smith.cupCochain_leibniz` | `Smith/CupProduct.lean` |
| Products in the cohomology of nerves | `Smith.cupHom`, `Smith.cupHom_assoc`, `Smith.smulPairing` | `Smith/CupProduct.lean` |
| Naturality for simplicial maps | `Smith.cupHom_naturality` | `Smith/CupNaturality.lean` |
| Products on triples of nerve subcomplexes | `Smith.tripleLift`, `Smith.tripleProjection_cupCochain_left` | `Smith/CupTriple.lean` |
| Čech cup product | `Cech.cup` | `Cech/CupProduct.lean` |
| Associativity and the unit | `Cech.cup_assoc`, `Cech.one`, `Cech.one_cup`, `Cech.cup_one` | `Cech/CupProduct.lean` |
| Naturality in the space and in the coefficients | `Cech.cohomologyMap_cup`, `Cech.cohomologyMapOfSubset_cup`, `Cech.coefficientMap_cup` | `Cech/CupProduct.lean` |
| Powers on finitistic spaces | `Cech.cupPow`, `Cech.cupPow_cup_eq_zero` | `Cech/CupProduct.lean` |
| Products on triples and connecting maps | `Cech.cupIn`, `Cech.cupInLeft`, `Cech.cohomologyInConnecting_cupIn`, `Cech.cohomologyInConnecting_cupInLeft` | `Cech/CupConnecting.lean` |
| Connecting maps of closed subspaces | `Cech.closedConnecting_cup_restriction`, `Cech.closedConnecting_restriction_cup` | `Cech/CupConnecting.lean` |
| Bilinear maps of directed colimits | `Cech.colimitPairing` | `Cech/CupConnecting.lean` |

The audit is `Audit/CechCup.lean`.

## Mayer–Vietoris sequences, excision and tautness in Čech cohomology

For a paracompact Hausdorff space `X`, a closed set `A` and a covering `X = C₁ ∪ C₂` by closed
sets, the relative Mayer–Vietoris sequence

`⋯ → Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁) ⊕ Ȟⁿ(C₂, A ∩ C₂) → Ȟⁿ(C₁ ∩ C₂, A ∩ C₁ ∩ C₂) → Ȟⁿ⁺¹(X, A) → ⋯`

is exact and natural. It comes from a short exact sequence of nerve cochains for coverings that
refine `{C₁, C₂}` and from the identification of the cohomology of a closed subspace computed in
`X` with its own Čech cohomology (`Cech.cohomologyInIsoOfClosedPair`). Excision
`Ȟⁿ(X, A) ≅ Ȟⁿ(C₁, A ∩ C₁)` holds when `C₂ ⊆ A`. Closed neighbourhoods of a closed set `F` in a
paracompact Hausdorff space are taut: `Ȟⁿ(X, A ∪ F)` is the colimit of `Ȟⁿ(X, A ∪ N)` over the
closed neighbourhoods `N` of `F`. Products with the disk `D² ⊆ ℂ` and with the circle are computed
through the Mayer–Vietoris sequences of the upper and lower half-disks; in particular
`Ȟⁿ(C, C') ≅ Ȟⁿ⁺²(C × D², C × S¹ ∪ C' × D²)`, and `Ȟ²(D², S¹; ℤ) ≅ ℤ` has a chosen generator.

| Result | Lean | File |
| --- | --- | --- |
| Closed subspaces | `Cech.cohomologyInIsoOfClosedPair` | `Cech/SubspacePair.lean` |
| Nerve cochains of a covering by two closed sets | `Smith.MVQuad`, `Smith.MVQuad.mvF`, `Smith.MVQuad.mvG` | `Cech/MayerVietorisNerve.lean` |
| Mayer–Vietoris sequence | `Cech.mvToProd`, `Cech.mvFromProd`, `Cech.mvConnecting`, `Cech.exact_mvToProd_mvFromProd`, `Cech.exact_mvFromProd_mvConnecting`, `Cech.exact_mvConnecting_mvToProd` | `Cech/MayerVietoris.lean` |
| Naturality of the connecting map | `Cech.mvConnecting_naturality` | `Cech/MayerVietoris.lean` |
| Excision, two disjoint closed pieces | `Cech.excisionEquiv`, `Cech.disjointUnionEquiv` | `Cech/Excision.lean` |
| Tautness of closed sets | `Cech.tautIso`, `Cech.tautIsoAbs` | `Cech/Tautness.lean` |
| Products with the disk | `Cech.diskEquiv`, `Cech.diskEquiv_naturality` | `Cech/DiskProduct.lean` |
| Products with the circle, the point, the generator of `Ȟ²(D², S¹; ℤ)` | `Cech.circleProductEquiv`, `Cech.pointEquiv`, `Cech.diskBoundaryEquiv`, `Cech.diskGenerator`, `Cech.existsUnique_eq_zsmul_diskGenerator` | `Cech/CircleProduct.lean` |

The audit is `Audit/CechMayerVietoris.lean`.

## The Thom isomorphism and the Gysin sequence of a free circle action

Let the circle `T` act freely on a paracompact Hausdorff space `P` with finitistic orbit space
`B`. The mapping cylinder `D` of the orbit map `π : P → B` (`Cech.CircleCyl P`) is the disk
bundle of `P`, with `P` as its boundary. Over a closed set on which `π` has a section, `D` is a
product with the disk `D²`, and a finitistic orbit space is covered by finitely many families of
pairwise disjoint closed sets with sections (`Cech.exists_closed_cover_sections`). The Thom class
`u ∈ Ȟ²(D, P; R)` restricts to the generator of `Ȟ²(D², S¹)` on every chart; it is unique and
natural. Mayer–Vietoris arguments over these families, with the cup product on triples, show that
`a ↦ u ∪ p^*a` is an isomorphism `Ȟⁱ(B, K; M) ≅ Ȟⁱ⁺²(D, P ∪ D|K; M)` for closed `K ⊆ B`. With
the Euler class `e ∈ Ȟ²(B; R)`, the restriction of `u` along the zero section, the sequence of the
triple `(D, P ∪ D|K, D|K)` gives the Gysin sequence

`⋯ → Ȟⁱ(B, K; M) --e ∪--> Ȟⁱ⁺²(B, K; M) --π^*--> Ȟⁱ⁺²(P, π⁻¹K; M) → Ȟⁱ⁺¹(B, K; M) → ⋯`.

| Result | Lean | File |
| --- | --- | --- |
| Excision for triples | `Cech.bijective_cohomologyInMap_excision` | `Cech/TripleExcision.lean` |
| Cup products on unions | `Cech.cupInUnion` | `Cech/CupUnion.lean` |
| The Thom maps `a ↦ u ∪ p^*a` | `Cech.thomMap` | `Cech/ThomMaps.lean` |
| Gluing along closed coverings | `Cech.pairRestrict`, `Cech.exists_pairRestrict_eq` | `Cech/TripleGluing.lean` |
| The Thom class of a product with the disk | `Cech.diskThomClass`, `Cech.isThom_diskThomClass` | `Cech/DiskThom.lean` |
| Rotations of the disk | `Cech.cohomologyMap_diskRot_diskThomClass` | `Cech/DiskRotation.lean` |
| Closed coverings of finitistic spaces | `Cech.Finitistic.exists_closed_cover` | `Cech/FinitisticCover.lean` |
| Local sections of free circle actions | `Cech.exists_closed_cover_sections` | `Cech/CircleBundle.lean` |
| The Thom class, uniqueness | `Cech.IsThomClass`, `Cech.thomClass`, `Cech.IsThomClass.unique` | `Cech/ThomClass.lean` |
| Thom isomorphism | `Cech.bijective_thomMap_thomClass` | `Cech/ThomIsomorphism.lean` |
| Euler class and naturality | `Cech.eulerClass`, `Cech.cohomologyMap_eulerClass_thomClass`, `Cech.cohomologyMap_thomClass_subMulAction`, `Cech.cohomologyMap_eulerClass_subMulAction` | `Cech/ThomIsomorphism.lean` |
| Gysin sequence | `Cech.gysinCup`, `Cech.gysinConnecting`, `Cech.exact_gysinCup_pullback`, `Cech.exact_pullback_gysinConnecting`, `Cech.exact_gysinConnecting_gysinCup` | `Cech/Gysin.lean` |
| Degrees `0` and `1` | `Cech.bijective_circlePullback_zero`, `Cech.injective_circlePullback_one` | `Cech/Gysin.lean` |

The audit is `Audit/CechThom.lean`.

## The Smith–Gysin sequence (G. E. Bredon, Section III.10)

Lemma III.10.4, the Smith–Gysin sequences (10.5) and (10.6) and the description of `μ^*` as a cup
product (pp. 160–162). A group `G` acts on a paracompact Hausdorff space `X` with closed
orbit map `π : X → X*`. `M_π` (`Cech.OrbitCyl G X`) is the mapping cylinder of `π`, `F` the
mapping cylinder of `π` over `X^G` and `X' = X ∪ F`; `M_A` is the part of `M_π` over `A ⊆ X`. The
cohomology of `M_π` relative to `M_A`, of `(X' ∪ M_A, M_A)` and of `(F ∪ M_A, M_A)` is that of
`(X*, A*)`, `(X, A)` and `(X^G, A^G)`, and the braid of the triple `(M_π, X' ∪ M_A, F ∪ M_A)`
(Barratt–Whitehead) gives the sequence once `Ȟ(M_π, X' ∪ M_A)` is identified. For a semifree
circle action with finitistic orbit space, `Ȟⁱ⁺²(M_π, X' ∪ M_A) ≅ Ȟⁱ(X*, A* ∪ X^G)` is the direct
limit, over the closed neighbourhoods `N*` of `X^G` in `X*`, of excisions and of the Thom
isomorphisms of the free circle spaces `π⁻¹(X* ∖ int N*)`. For finitely many isotropy groups and
coefficients in a `ℚ`-algebra, Theorem III.7.2 for a cyclic subgroup `μ_N` containing the proper
isotropy groups reduces to the semifree action on `X/μ_N`. The homomorphism `μ^*` is the cup
product with the Euler class of the free part, after excision.

| Result | Lean | File |
| --- | --- | --- |
| The mapping cylinder of an orbit map, `F` and `X'` | `Cech.OrbitCyl`, `Cech.orbitCylFixed`, `Cech.orbitCylAug` | `Cech/OrbitCylinder.lean` |
| The replacements of p. 161 | `Cech.orbitCylOverIso`, `Cech.isIso_cohomologyMap_orbitCylAugIncl`, `Cech.isIso_cohomologyMap_orbitCylFixedIncl` | `Cech/OrbitCylinderCohomology.lean` |
| The braid of a triple | `Cech.exact_tripleBraid₁`, `Cech.exact_tripleBraid₂`, `Cech.exact_tripleBraid₃` | `Cech/TripleBraid.lean` |
| Tautness at the fixed set, excision of a neighbourhood of `F` | `Cech.orbitCylTautIso`, `Cech.orbitCylAugExcisionEquiv` | `Cech/OrbitCylinderTaut.lean` |
| `M_π` over a closed subset of `X*` | `Cech.orbitCylRestrictHomeomorph`, `Cech.orbitCylOutsideIso` | `Cech/OrbitCylinderRestrict.lean` |
| The fixed part on the side of `X*`, limits through natural isomorphisms | `Cech.orbitCylFixed_connecting`, `Cech.orbitCylTautTransfer` | `Cech/OrbitCylinderBase.lean` |
| Finitely many isotropy groups of the circle | `Cech.exists_stabilizer_le_circleRoots` | `Cech/CircleIsotropy.lean` |
| `G` acts trivially on `Ȟ(M_π)`; Theorem III.7.2 for `M_π` | `Cech.smulCohomologyMap_orbitCyl_eq_one`, `Cech.bijective_quotientProjCohomologyMap_orbitCyl` | `Cech/OrbitCylinderAction.lean` |
| `M_π / H` as a mapping cylinder | `Cech.subOrbitMap`, `Cech.orbitCylToSub` | `Cech/OrbitCylinderQuotient.lean` |
| Orbit spaces of quotient actions | `Cech.quotOrbitHomeomorph` | `Cech/SemifreeQuotient.lean` |
| The semifree quotient `X/μ_N`, rationally | `Cech.RootsQuot`, `Cech.rootsQuot_semifree`, `Cech.bijective_rootsCylCohomologyMap` | `Cech/CircleRootsQuotient.lean` |
| III.10.4, semifree | `Cech.semifreeEquiv`, `Cech.restrictMap_semifreeEquiv`, `Cech.semifreeThomIso` | `Cech/SemifreeThom.lean` |
| (10.5), (10.6) | `Cech.smithGysinPullback`, `Cech.smithGysinMap₂`, `Cech.smithGysinMap₃`, `Cech.exact_smithGysin₁`, `Cech.exact_smithGysin₂`, `Cech.exact_smithGysin₃`, `Cech.injective_smithGysinPullback_zero` | `Cech/SmithGysin.lean` |
| `Ȟᵏ(M_π, X' ∪ M_A) = 0` for `k < 2` | `Cech.subsingleton_cohomology_orbitCylAug_union` | `Cech/SmithGysin.lean` |
| `μ^*` and the Euler class | `Cech.smithGysinEuler`, `Cech.smithGysinEuler_restrictMap` | `Cech/SmithGysin.lean` |
| III.10.4, rational | `Cech.rationalThomIso`, `Cech.subsingleton_cohomology_orbitCylAug_rational` | `Cech/SmithGysinRational.lean` |

The audit is `Audit/CechSmithGysin.lean`.

## Reduction to semifree circle actions (G. E. Bredon, Section III.10)

For a continuous action of the circle on `X` and a closed invariant `A ⊆ X`, the circle space
`X/μ_N` (`Cech.RootsQuot`) has the same fixed set and the same orbit space as `X`, relative to
`A/μ_N` and to `A*`, `A* ∪ X^T` (pp. 161–165). With coefficients in a `ℚ`-algebra, the quotient map
`X → X/μ_N` induces isomorphisms in the Čech cohomology of `(X/μ_N, A/μ_N)` and `(X, A)`.
Integrally, vanishing above a degree and finite generation in every degree pass from `(Y, B)` to
`(Y/G, B/G)` for a finite commutative group `G` acting on a paracompact Hausdorff finitistic space
`Y`: by induction over `G`, one subgroup of prime order at a time, with the coefficient sequences,
Theorems III.7.9 and III.7.10, the triple `(Y/K, B/K ∪ Y^K/K, B/K)` and the transfer.

| Result | Lean | File |
| --- | --- | --- |
| `X^T ≃ₜ (X/μ_N)^T` | `Cech.rootsFixedHomeomorph`, `Cech.rootsFixedCohomologyIso` | `Cech/RootsQuotPair.lean` |
| `(X/μ_N)* ≃ₜ X*` relative to `A*` and `A* ∪ X^T` | `Cech.rootsQuotOrbitCohomologyIso`, `Cech.rootsQuotOrbitFixedCohomologyIso` | `Cech/RootsQuotPair.lean` |
| `Ȟ(X/μ_N, A/μ_N) ≅ Ȟ(X, A)` rationally | `Cech.bijective_rootsMkCohomologyMap`, `Cech.rootsMkCohomologyIso` | `Cech/RootsQuotPair.lean` |
| prime order: vanishing and finite generation pass to `Y/K` | `Cech.subsingleton_quotient_intCohomology_of_card_eq_prime`, `Cech.finite_quotient_intCohomology_of_card_eq_prime` | `Cech/QuotientIntegral.lean` |
| finite commutative groups | `Cech.quotient_induction`, `Cech.subsingleton_quotient_intCohomology_of_finitistic`, `Cech.finite_quotient_intCohomology_of_finitistic` | `Cech/QuotientIntegral.lean` |
| `X/μ_N`, integral coefficients | `Cech.subsingleton_rootsQuot_intCohomology`, `Cech.finite_rootsQuot_intCohomology` | `Cech/RootsQuotIntegral.lean` |

The audit is `Audit/CechRootsQuot.lean`.

## Applications of the Smith–Gysin sequence (G. E. Bredon, Section III.10)

Proposition III.10.7 and Theorem III.10.13 (pp. 162–166). `Cech/GradedFinite.lean` defines
finitely generated graded modules (`Cech.GradedFG`: finitely generated terms, zero in large
degrees) and finitely generated Čech cohomology `Cech.CohomologyFG X A M`, with transfer along
isomorphisms and the two-out-of-three property for long exact sequences over Noetherian rings, in
particular for the exact sequence of a triple. For a semifree circle action with finitistic orbit
space, above the top degree of `Ȟ*(X, A)` the map `(a, h) ↦ μ^* a − δh` of the Smith–Gysin
sequence (10.6) is injective. On the image of `Ȟ(X*, A* ∪ N*)`, `μ^*` is the cup product with the
Euler class over `B_N`, whose powers kill every class by Lemma III.10.8. So `Ȟⁱ(X*, A* ∪ X^T) = 0`
for `i ≥ n` and `Ȟⁱ(X^T, A^T) = 0` for `i > n`. Finite generation follows by descending
induction and the triple `(X*, A* ∪ X^T, A*)`, with `Ȟ_{X*}(A* ∪ X^T, A*) ≅ Ȟ(X^T, A^T)`. For
finitely many orbit types, as in the book, a cyclic subgroup `μ_N` of `T` contains the finite
isotropy groups; `T` acts semifreely on `X/μ_N` with the same orbit space and fixed set, and
vanishing above `n` and finite generation pass to `(X/μ_N, A/μ_N)`: rationally by
`Ȟ(X/μ_N, A/μ_N) ≅ Ȟ(X, A)`, integrally through the transfer.

| Result | Lean | File |
| --- | --- | --- |
| finitely generated graded modules and Čech cohomology | `Cech.GradedFG`, `Cech.CohomologyFG` | `Cech/GradedFinite.lean` |
| two out of three in long exact sequences | `Cech.GradedFG.of_longExact_middle`, `Cech.GradedFG.of_longExact_right`, `Cech.GradedFG.of_longExact_left`, `Cech.CohomologyFG.of_triple_middle`, `Cech.CohomologyFG.of_triple_right` | `Cech/GradedFinite.lean` |
| `μ^*` injective above the top degree | `Cech.injective_smithGysinMap₃`, `Cech.injective_smithGysinEuler` | `Cech/SmithGysinVanishing.lean` |
| descent along powers of the Euler class | `Cech.restrictMap_eq_zero_of_cup_eq_zero` | `Cech/SmithGysinVanishing.lean` |
| III.10.7, semifree | `Cech.subsingleton_cohomology_orbit_of_vanishing`, `Cech.subsingleton_cohomology_fixed_of_vanishing` | `Cech/SmithGysinVanishing.lean` |
| III.10.13, semifree | `Cech.cohomologyFG_fixed_of_semifree`, `Cech.cohomologyFG_orbit_union_of_semifree`, `Cech.cohomologyFG_orbit_of_semifree` | `Cech/SmithGysinVanishing.lean` |
| `Ȟ_{X*}(A* ∪ X^T, A*) ≅ Ȟ(X^T, A^T)` | `Cech.orbitFixedTripleEquiv` | `Cech/SmithGysinVanishing.lean` |
| from `X/μ_N` to `X^T` and `X*` | `Cech.subsingleton_of_rootsQuot`, `Cech.cohomologyFG_of_rootsQuot` | `Cech/SmithGysinGeneral.lean` |
| III.10.7 | `Cech.subsingleton_fixed_orbit_of_vanishing_rational`, `Cech.subsingleton_fixed_orbit_of_vanishing_integral` | `Cech/SmithGysinGeneral.lean` |
| III.10.13 | `Cech.cohomologyFG_fixed_orbit_of_intCohomologyFG` | `Cech/SmithGysinGeneral.lean` |

The audit is `Audit/CechSmithGysinApplications.lean`.

## Rational Floyd theorems and toral actions (G. E. Bredon, Section III.10)

Theorem III.10.9 and Corollaries III.10.10, III.10.11 and III.10.14 (pp. 163–166). For a semifree
circle action with finitistic orbit space, the Smith–Gysin sequence (10.6) gives Floyd's descending
induction in steps of two degrees, the sums `∑ rk Ȟʲ(X^T, A^T) = ∑ rk Ȟʲ(X, A)` in `ℕ∞` from
short exact sequences, using the vanishing of `Ȟ(X*, A* ∪ X^T)` in one parity (the powers of the
Euler class vanish on `B_N`), and `χ(X, A) = χ(X^T, A^T)`. Rational Čech cohomology spheres and
disks are defined by ranks with coefficients `Smith.fieldCoeff ℚ`. For finitely many orbit types,
`Ȟ*(X/μ_N, A/μ_N; M) ≅ Ȟ*(X, A; M)` in characteristic `0` carries these results from the semifree
case to the circle. A `Tᵏ`-finitistic space has finitistic orbit spaces for every subtorus. The
fixed set of `Tᵏ` is reached by fixing the coordinate circles one at a time, each step a circle
action on a closed invariant subspace with finitistic orbit space and finitely many orbit types;
this gives Corollaries III.10.10 and III.10.11 for `Tᵏ`, and Corollary III.10.14, where Theorem
III.10.13 at each step shows that `Ȟ*(X^{Tᵏ}; ℤ)` is finitely generated.

| Result | Lean | File |
| --- | --- | --- |
| III.10.9, semifree: inequalities | `Cech.shiftRank_add_tsum_fixed_le`, `Cech.tsum_fixed_even_le` | `Cech/SmithGysinRank.lean` |
| III.10.9, semifree: Euler characteristics | `Cech.gradedEulerChar_eq_of_semifree` | `Cech/SmithGysinRank.lean` |
| III.10.11, semifree | `Cech.fixed_odd_of_semifree`, `Cech.fixed_even_of_semifree` | `Cech/SmithGysinRank.lean` |
| vanishing in one parity | `Cech.subsingleton_cohomology_orbit_of_parity` | `Cech/SmithGysinRank.lean` |
| rational cohomology spheres and disks | `Cech.IsRatCohomologySphere`, `Cech.IsRatCohomologyDisk` | `Cech/RationalSpheres.lean` |
| III.10.10 for a semifree circle | `Cech.circle_fixed_isRatCohomologySphere_of_semifree`, `Cech.circle_fixed_isRatCohomologyDisk_of_semifree` | `Cech/RationalSpheres.lean` |
| `Tᵏ`-finitistic spaces (p. 164) | `Cech.TorusFinitistic` | `Cech/ToralIteration.lean` |
| iteration over the coordinate circles | `Cech.torus_fixed_induction`, `Cech.torus_fixed_induction_of_torusFinitistic` | `Cech/ToralIteration.lean` |
| III.10.9 | `Cech.shiftRank_add_tsum_fixed_le_of_finite`, `Cech.cohomologyFG_fixed_orbit_of_rational`, `Cech.gradedEulerChar_eq_of_finite` | `Cech/FloydCircle.lean` |
| III.10.11 | `Cech.fixed_odd_of_finite`, `Cech.fixed_even_of_finite` | `Cech/FloydCircle.lean` |
| III.10.10 for the circle | `Cech.circle_fixed_isRatCohomologySphere`, `Cech.circle_fixed_isRatCohomologyDisk` | `Cech/FloydCircle.lean` |
| III.10.10 | `Cech.torus_fixed_isRatCohomologySphere`, `Cech.torus_fixed_isRatCohomologyDisk` | `Cech/FloydTorus.lean` |
| III.10.11 for `Tᵏ` | `Cech.torus_fixed_odd`, `Cech.torus_fixed_even` | `Cech/FloydTorus.lean` |
| III.10.13 for `Tᵏ` | `Cech.torus_cohomologyFG_fixed_int` | `Cech/FloydTorus.lean` |
| III.10.14 | `Cech.torus_fixed_isIntCohomologySphere_of_torusFinitistic`, `Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic` | `Cech/FloydTorus.lean` |

The audit is `Audit/CechToralRational.lean`.

## Borel's formula (G. E. Bredon, Theorem III.10.12)

Theorem III.10.12 (pp. 164–165), in Čech cohomology. The torus `Tᵏ = Fin k → Circle` has the
circle subgroups `Cech.torusCircle c` (`w ↦ (w^{c_j})`) and the characters `Cech.torusChar a`
(`t ↦ ∏ t_j^{a_j}`); every continuous character is one of these, by TauCeti's classification of
the continuous endomorphisms of the circle. The subtori of dimension `k − 1` are the kernels of the
characters with primitive weights (`Cech.codimOneSubtori`). Without stationary points and with
finitely many isotropy groups, some circle subgroup `S` has no fixed points. The fixed set of `Tᵏ`
on `Z/S` is the finite disjoint union of the closed sets `π(Z^H) ≅ Z^H/S`, and ranks of Čech
cohomology add over finite disjoint unions of closed sets. The rational Smith–Gysin sequence with
empty fixed set computes the orbit space of a circle acting without fixed points on a rational
cohomology `r`-sphere. For a primitive weight `a`, the kernel of `torusChar a` is the image of the
continuous endomorphism `t ↦ t · (χ_a t)^{-x}` with `a · x = 1` (Bézout), so Corollary III.10.10
applies to it and `Z^H` is a rational sphere or empty. `Tᵏ` acts on `Z/S` with isotropy groups
`G_z S`, and `(Z/S)/K ≅ Z/(S K)` with `S K` a subtorus, so `Z/S` is `Tᵏ`-finitistic. Corollary
III.10.11 for `Tᵏ` on `Z/S` then gives `n + 1 = ∑_H (r(H) + 1)`. `Tᵏ` acts on `Z/S` and on `Z^H`
through the scoped instances `Cech.quotientGroupMulAction` and `Cech.fixedPointsMulAction`
(`open scoped TopComb.Cech.QuotientAction`).

| Result | Lean | File |
| --- | --- | --- |
| ranks over finite disjoint unions of closed sets | `Cech.rankENat_cohomology_eq_sum` | `Cech/FiniteDisjointUnion.lean` |
| `Ȟ(Y*; ℚ)` for a circle without fixed points on a rational `r`-sphere (`r` odd) | `Cech.odd_and_rankENat_orbit_of_sphere`, `Cech.odd_and_rankENat_orbit_of_sphere_range` | `Cech/CircleSphereOrbit.lean` |
| continuous characters of `Tᵏ` | `Cech.torusChar`, `Cech.exists_eq_torusChar` | `Cech/TorusCharacters.lean` |
| subtori of dimension `k − 1` | `Cech.codimOneSubtori` | `Cech/TorusCharacters.lean` |
| a circle subgroup without fixed points | `Cech.exists_torusCircle_fixedPoints_eq_empty` | `Cech/TorusCharacters.lean` |
| `S z` is fixed iff `z ∈ Z^H` for some `H` of dimension `k − 1` | `Cech.orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori` | `Cech/TorusCircleQuotient.lean` |
| the `Z^H` are disjoint, finitely many are nonempty | `Cech.eq_of_mem_fixedPoints_codimOneSubtori`, `Cech.finite_codimOneSubtori_nonempty` | `Cech/TorusCircleQuotient.lean` |
| `(Z/S)^{Tᵏ}` as the union of the closed sets `π(Z^H) ≅ Z^H/S` | `Cech.fixedPoints_torus_quotient_eq_iUnion`, `Cech.pairwiseDisjoint_image_fixedPoints`, `Cech.fixedPointsOrbitHomeomorph` | `Cech/TorusCircleQuotient.lean` |
| III.10.10 for the image of a torus, `Z^H` a rational sphere | `Cech.fixed_range_isRatCohomologySphere`, `Cech.fixedPoints_codimOneSubtori_isRatCohomologySphere` | `Cech/BorelFormula.lean` |
| `Z/S` is `Tᵏ`-finitistic | `Cech.quotientSupHomeomorph`, `Cech.torusFinitistic_quotient` | `Cech/BorelFormula.lean` |
| `rk Ȟ((Z/S)^{Tᵏ}) = ∑_H rk Ȟ(Z^H/S)` | `Cech.rankENat_fixedPoints_torus_quotient` | `Cech/BorelFormula.lean` |
| III.10.12, with `r(H)` odd | `Cech.borel_formula` | `Cech/BorelFormula.lean` |

The audit is `Audit/CechBorel.lean`.

## Čech cohomology of disks and spheres

`Cech/EuclideanDisks.lean` and `Cech/EuclideanSpheres.lean`, for any coefficient module `M`. Let
`V` be a real inner product space of finite dimension `n`, `Dⁿ` its closed unit ball and `Sⁿ⁻¹` the
unit sphere; then `Ȟⁱ(Dⁿ, Sⁿ⁻¹; M)` is `M` for `i = n` and `0` otherwise. The proof is by induction
on `n`: the halves `{±⟪x, e⟫ ≥ 0}` of the disk deform into the sphere along a unit vector `e`, so
the Mayer–Vietoris connecting map is an isomorphism `Ȟⁱ(D(eᗮ), S(eᗮ)) ≅ Ȟⁱ⁺¹(D(V), S(V))`, the step
of `Cech.diskSuspensionEquiv` in every dimension. On the one-point compactification `V⁺`, the
blow-up of a closed ball `B` is a homotopy from the identity to a map sending `V⁺ − int B` to `∞`,
so the restriction `Ȟⁱ(V⁺, V⁺ − int B) → Ȟⁱ(V⁺, {∞})` is bijective, and closed excision identifies
`Ȟⁱ(V⁺, V⁺ − int B)` with `Ȟⁱ(Dⁿ, Sⁿ⁻¹)`. A finitely generated Čech group of a compact space comes
from the nerve of a single finite covering.

| Result | Lean | File |
| --- | --- | --- |
| `Ȟⁿ(Dⁿ, Sⁿ⁻¹; M) ≅ M`, `0` in other degrees | `Cech.unitDiskTopEquiv`, `Cech.subsingleton_cohomology_unitDisk` | `Cech/EuclideanDisks.lean` |
| suspension of the disk | `Cech.unitDiskSuspension` | `Cech/EuclideanDisks.lean` |
| blow-up homotopy on `V⁺` | `Cech.continuous_blowUp`, `Cech.onePointBallIso` | `Cech/EuclideanSpheres.lean` |
| `Ȟⁱ(V⁺, V⁺ − int B) → Ȟⁱ(V⁺, {∞})` bijective | `Cech.bijective_restrictMap_onePointBallCompl` | `Cech/EuclideanSpheres.lean` |
| `Ȟⁱ(V⁺, V⁺ − int B) ≅ Ȟⁱ(Dⁿ, Sⁿ⁻¹)` | `Cech.onePointBallEquiv` | `Cech/EuclideanSpheres.lean` |
| `Ȟⁿ(V⁺, {∞}; M) ≅ M`, `0` in other degrees | `Cech.onePointSphereEquiv`, `Cech.subsingleton_cohomology_onePoint` | `Cech/EuclideanSpheres.lean` |
| nested balls | `Cech.bijective_restrictMap_onePointBallCompl_of_subset` | `Cech/EuclideanSpheres.lean` |
| one finite covering | `Cech.exists_finite_surjective_toCohomology`, `Cech.exists_finite_surjective_toCohomology_onePoint` | `Cech/EuclideanSpheres.lean` |
| the case `ℝⁿ = EuclideanSpace ℝ (Fin n)` | `Cech.euclideanDiskTopEquiv`, `Cech.euclideanSphereEquiv`, `Cech.euclideanBallTopEquiv` | `Cech/EuclideanSpheres.lean` |

The audit is `Audit/CechEuclideanSpheres.lean`.

## Top-degree Čech cohomology of open sets in `ℝⁿ`

`Cech/TopDegreeBasic.lean`, `Cech/TopDegreeBalls.lean`, `Cech/TopDegree.lean` and
`Cech/TopDegreeCollapse.lean`. Let `W ⊆ ℝⁿ` be open and connected, with one-point compactification
`W⁺`. The groups `Ȟⁱ(W⁺, C; M)` vanish above `n` (nerves of refinements of order at most `n + 1`).
For every closed ball `B ⊆ W` the restriction `Ȟⁿ(W⁺, W⁺ − int B; M) → Ȟⁿ(W⁺, ∞; M)` is bijective:
injective through the map `ℝⁿ⁺ → W⁺` that collapses `ℝⁿ⁺ − W` to `∞` and excision, and surjective
by tautness of `{∞}`, the relative Mayer–Vietoris sequence of two closed sets in degree `n` and the
independence of the ball (nested and overlapping balls, `W` connected). So `Ȟⁿ(W⁺, ∞; M) ≅ M`, and
for `n > 0` the restriction to a proper closed subset is zero. The collapse `W⁺ → ℝⁿ⁺` of the
outside of a ball pulls back a finite covering whose nerve carries `Ȟⁿ(W⁺, ∞; M)`; refinements
keep this property. These are the top-degree facts used for Newman's theorem (G. E. Bredon,
Theorems III.9.4 and III.9.5).

| Result | Lean | File |
| --- | --- | --- |
| vanishing above the covering dimension | `Cech.subsingleton_cohomology_of_coveringDimLE` | `Cech/TopDegreeBasic.lean` |
| relative Mayer–Vietoris in degree `n` | `Cech.surjective_restrictMap_inter_add` | `Cech/TopDegreeBasic.lean` |
| refinements of a covering carrying `Ȟⁿ` | `Cech.surjective_toCohomology_of_refines` | `Cech/TopDegreeBasic.lean` |
| excision for the collapse `Z⁺ → W⁺` | `Cech.bijective_cohomologyMap_onePointRestrict` | `Cech/TopDegreeBalls.lean` |
| `Ȟⁱ(W⁺, C) = 0` for `i > n` | `Cech.subsingleton_cohomology_onePoint_euclidean` | `Cech/TopDegree.lean` |
| independence of the ball | `Cech.ballImage_eq` | `Cech/TopDegree.lean` |
| `Ȟⁿ(W⁺, W⁺ − int B) → Ȟⁿ(W⁺, ∞)` bijective | `Cech.bijective_restrictMap_onePointTrace` | `Cech/TopDegree.lean` |
| `Ȟⁿ(W⁺, ∞; M) ≅ M` | `Cech.onePointTopEquiv` | `Cech/TopDegree.lean` |
| restriction to a proper closed subset is zero | `Cech.cohomologyMap_subtype_eq_zero`, `Cech.cohomologyMap_subtype_eq_zero_of_ne_univ` | `Cech/TopDegree.lean` |
| the collapse onto a ball, bijective on `Ȟⁿ` | `Cech.bijective_cohomologyMap_onePointCollapse` | `Cech/TopDegreeCollapse.lean` |
| a finite covering carrying `Ȟⁿ(W⁺, ∞)` | `Cech.exists_finite_covering_onePoint` | `Cech/TopDegreeCollapse.lean` |

The audit is `Audit/CechTopDegree.lean`.

## Newman's theorem (G. E. Bredon, Section III.9)

Lemma III.9.1 to Corollary III.9.7 (pp. 154–158), in Čech cohomology. For a surjective map
`π : X → Y`, the nerve of `π⁻¹𝒱` is that of `𝒱`, so `π^*` is onto when a nerve map onto
`Ȟⁿ(X, A)` factors through a covering pulled back from `Y` (Lemma III.9.1). Theorem III.9.2 follows
the book: saturated open sets give a covering of `X*`, Lemma III.9.1 makes `π^*` onto, Theorem 7.9
and the Smith sequences give `Ȟⁿ(X^G, A^G) = 0` and make `σ^*` and `i^*` onto, and
`σ^* i^* = ∑ g^* = 0` since `g^* = 1` on `Ȟⁿ(X, A) ≅ ℤ_p`. Theorem III.9.3 reduces the integral
hypotheses mod `p` with the coefficient sequence and applies 9.2 to the subgroup generated by an
element of prime order, which every nontrivial compact Lie group has
(`TransformationGroups/PrimeOrder.lean`). On a connected Hausdorff space with charts to `ℝⁿ`, the
top-degree facts are used only for connected open subsets of `ℝⁿ`, through one chart. Theorem
III.9.5 (`int M^G = ∅` for a nontrivial compact Lie group acting effectively) is proved by a local
argument at a boundary point of `int M^G`: its saturated chart neighbourhood carries an effective
action of a cyclic group of prime order modulo the kernel, fixing a ball
(`TransformationGroups/PrimeOrderKernel.lean`). Theorem III.9.4 follows from the book's disk
construction for every connected `M`, and Corollaries III.9.6 and III.9.7 by the Lebesgue number
argument and rescaling.

| Result | Lean | File |
| --- | --- | --- |
| Lemma III.9.1 | `Cech.surjective_cohomologyMap_of_refines` | `Cech/NerveSurjective.lean` |
| Theorem III.9.2 (`𝔽_p`-modules `M`) | `Cech.false_of_forall_orbit_subset` | `Cech/NewmanSmith.lean` |
| restriction to `X^G` in (7.5) | `Cech.smithCohomologyFixedInclusion_snd` | `Cech/NewmanSmith.lean` |
| reduction mod `p` of the hypotheses | `Cech.subsingleton_modCohomology`, `Cech.nonempty_linearEquiv_modCohomology`, `Cech.cohomologyMap_modCohomology_eq_zero`, `Cech.surjective_toCohomology_modCohomology` | `Cech/NewmanIntegral.lean` |
| Theorem III.9.3 | `Cech.false_of_forall_orbit_subset_of_prime_orderOf`, `Cech.false_of_forall_orbit_subset_int` | `Cech/NewmanIntegral.lean` |
| elements of prime order in compact Lie groups | `exists_prime_orderOf_of_isFiniteDimRealLieGroup` | `TransformationGroups/PrimeOrder.lean` |
| an element of prime order modulo a closed proper subgroup | `exists_prime_pow_mem_of_isClosed` | `TransformationGroups/PrimeOrderKernel.lean` |
| Newman's theorem in a chart | `Cech.forall_smul_eq_of_forall_blowUpFun_mem` | `Cech/NewmanManifold.lean` |
| Theorem III.9.5 | `Cech.interior_fixedPoints_eq_empty` | `Cech/NewmanManifold.lean` |
| Theorem III.9.4 | `Cech.exists_finite_covering_not_forall_orbit_subset` | `Cech/NewmanManifold.lean` |
| Corollary III.9.6 | `Cech.exists_pos_forall_exists_lt_diam_orbit` | `Cech/NewmanDiameter.lean` |
| Corollary III.9.7 | `Cech.not_exists_forall_diam_orbit_le` | `Cech/NewmanDiameter.lean` |

The audits are `Audit/CechNewman.lean` and `Audit/CechNewmanManifold.lean`.

## Orientation in Čech cohomology (G. E. Bredon, Sections IV.2 and IV.3)

For a Hausdorff space `X` that is locally Euclidean of dimension `n` (`Cech.IsLocallyEuclidean`:
every point lies in an open `n`-cell, an open set homeomorphic to `ℝⁿ`), the groups
`Ȟⁱ(X⁺, X⁺ − U; M)` of the open `n`-cells `U` of the one-point compactification vanish outside
degree `n` and are `M` in degree `n` (through the collapse `X⁺ → U⁺`). For second countable `X`,
`Ȟⁱ(X⁺, C; M) = 0` above `n` (covering dimension), and for connected `X` every cell carries
`Ȟⁿ(X⁺, ∞; M)` (tautness, finite coverings by cells and the relative Mayer–Vietoris sequence). An
`R`-orientation is a choice of generators of the groups `Ȟⁿ(X⁺, X⁺ − U; R)` compatible with the maps
for nested cells (`Cech.IsOrientation`, `Cech.IsOrientable`). Orientability is equivalent to the
bijectivity of `Ȟⁿ(X⁺, X⁺ − U; R) → Ȟⁿ(X⁺, ∞; R)` for connected `X`, by gluing the coordinates of an
orientation over finite unions of cells; then `Ȟⁿ(X⁺, ∞; R) ≅ R`. Every space is `𝔽₂`-orientable,
and `ℤ`-orientability is equivalent to `Ȟⁿ(X⁺, ∞; 𝔽_p) ≠ 0` for an odd prime `p`. Orientability
passes to open subspaces, homeomorphic spaces, disjoint unions, components and products with `ℝᵐ`
(through the suspension); for compact `X` the top group is `Ȟⁿ(X; R)`. A homeomorphism exchanging
two disjoint open sets and fixing their complement acts by `−1` on `Ȟⁿ(X⁺, ∞; M)` (reflections), a
deck transformation of a local homeomorphism into an orientable space acts trivially, and a proper
map that is a homeomorphism near a cell detects the top class.

| Result | Lean | File |
| --- | --- | --- |
| top group of a cell, `Ȟⁿ(X⁺, X⁺ − U; M) ≅ M` | `Cech.cellEquiv` | `Cech/ManifoldCells.lean` |
| vanishing above the dimension | `Cech.subsingleton_cohomology_onePoint_of_isLocallyEuclidean` | `Cech/ManifoldTopDegree.lean` |
| every cell carries `Ȟⁿ(X⁺, ∞)` | `Cech.surjective_toInftyMap` | `Cech/ManifoldTopDegree.lean` |
| orientations; orientability and bijectivity | `Cech.IsOrientation`, `Cech.IsOrientable`, `Cech.IsOrientable.bijective_toInftyMap`, `Cech.isOrientable_of_injective_toInftyMap` | `Cech/Orientation.lean` |
| `Ȟⁿ(X⁺, ∞; R) ≅ R`; uniqueness up to a unit | `Cech.IsOrientable.nonempty_linearEquiv`, `Cech.IsOrientation.exists_unit_smul` | `Cech/Orientation.lean` |
| coefficients `𝔽₂`, `𝔽_p` and `ℤ` | `Cech.isOrientable_zmod_two`, `Cech.IsOrientable.zmod`, `Cech.isOrientable_int_iff_nontrivial` | `Cech/OrientationCoeff.lean` |
| open subspaces, homeomorphisms, unions, components, compact spaces | `Cech.IsOrientable.subtype`, `Cech.IsOrientable.of_homeomorph`, `Cech.isOrientable_iff_connectedComponent`, `Cech.IsOrientable.nonempty_linearEquiv_of_compactSpace` | `Cech/OrientationSubspace.lean` |
| reflections act by `−1` | `Cech.cohomologyMap_onePointCongr_eq_neg`, `Cech.cohomologyMap_coordReflection_eq_neg` | `Cech/OrientationReflection.lean` |
| relative homeomorphisms of compact pairs | `Cech.bijective_cohomologyMap_of_relHomeomorph` | `Cech/StrongExcision.lean` |
| products with `ℝᵐ` | `Cech.isOrientable_prod_iff` | `Cech/OrientationProduct.lean` |
| deck transformations act trivially | `Cech.cohomologyMap_onePointCongr_eq_self_of_isOrientable` | `Cech/OrientationCovering.lean` |
| top classes through proper maps | `Cech.nontrivial_cohomology_of_isProperMap`, `Cech.nontrivial_cohomology_zmod_two_of_isProperMap` | `Cech/OrientationProper.lean` |

The audit is `Audit/CechOrientation.lean`.

## Fixed sets of maps of prime period (G. E. Bredon, Section IV.2)

Theorems IV.2.1 and IV.2.2 and Corollaries IV.2.3–IV.2.5 (pp. 175–178). A locally smooth action has
invariant linear cells at its fixed points (`HasLinearFixedCells`), so the components of the fixed
set are open in it and locally Euclidean. For `G = ℤ_p` acting on the one-point compactification, a
chain of connecting maps of the Smith sequences III.(7.5) into the top Smith group `≅ ℤ_p` makes
`Ȟʳ(X^G, B^G) → Ȟʳ(X^G, ∞)` injective for an invariant cell (the proof of IV.2.1); with the
retraction of `(M^G)⁺` onto a component `F⁺`, `Ȟʳ(F⁺, ∞; ℤ_p) ≠ 0`, so `F` is orientable for odd
`p`. Finite solvable groups of odd order are handled by induction through normal subgroups of prime
index, and tori through the finite subgroups `T[3ᵏ]`, which have the same fixed components for large
`k`. For a group of prime order on a compact connected `ℤ_p`-orientable manifold, the map `θ` and
the diagram III.(7.8) show that `M^G` is homologous to zero mod `p` in `M*` (IV.2.2), with the
corollaries on one fixed point, on isolated fixed points of involutions and on retractions.

| Result | Lean | File |
| --- | --- | --- |
| linear fixed cells of locally smooth actions | `IsLocallySmooth.hasLinearFixedCells`, `HasLinearFixedCells.exists_cell` | `TransformationGroups/FixedSetComponents.lean` |
| components of `M^T` as components of `M^{T[pᵏ]}` | `exists_connectedComponentIn_fixedPoints_torsionByIn_eq` | `TransformationGroups/FixedSetComponents.lean` |
| the Smith-sequence argument of the proof of IV.2.1 | `Cech.injective_fixedPointsCohomologyMap_of_smith` | `Cech/FixedSetSmith.lean` |
| the fixed cell on `F⁺` | `Cech.injective_extendMap_fixedPoints` | `Cech/FixedSetCells.lean` |
| IV.2.1 for `ℤ_p`, `p` odd | `Cech.exists_isOrientable_connectedComponent_fixedPoints` | `Cech/FixedSetOrientation.lean` |
| IV.2.1 for solvable groups of odd order and for tori | `exists_isOrientable_connectedComponentIn_fixedPoints_of_odd`, `exists_isOrientable_connectedComponentIn_fixedPoints_torus` | `TransformationGroups/OddOrderFixed.lean` |
| IV.2.2 | `Cech.exists_fixedPoints_homologous_zero` | `Cech/FixedSetHomologous.lean` |
| IV.2.3, IV.2.4, IV.2.5 | `Cech.fixedPoints_ne_singleton`, `Cech.even_card_fixedPoints`, `Cech.not_exists_retraction_connectedComponent` | `Cech/FixedSetCorollaries.lean` |

The audit is `Audit/FixedSetsPrimePeriod.lean`.

## Orientability of orbits (G. E. Bredon, Section IV.3)

Propositions IV.3.9 and IV.3.11 (pp. 184–186). The slice map `G/H × S → M`, `(gH, s) ↦ g s`, is an
open embedding at a principal orbit, so a principal orbit `P` has an open neighborhood `P × ℝᵐ` and
is orientable when `M` is. At a special exceptional orbit `G/K` the group `K/H ≅ ℤ₂` acts on the
slice by a reflection; since the neighborhood `(G/H) ×_{K/H} ℝᵐ` is orientable and `G/H` is
connected, the deck involution of `G/H → G/K` cannot act trivially on the top group, so `G/K` is not
orientable. Orbits are locally Euclidean, `G(x) ≅ G/G_x`. The form for orthogonal actions on `ℝᵐ` is
used for Theorem IV.5.2. For Proposition IV.3.9, the twisted product `W = G ×_{N(K)} F` over the
part `F` of `M^K` of one local dimension is locally Euclidean, the action map `W → G(M^K)` is proper
and a homeomorphism near a cell of `M_(K)`, and a proper map that is a homeomorphism near a cell
detects `Ȟᵏ(G(M^K)⁺, ∞; 𝔽₂) ≠ 0`.

| Result | Lean | File |
| --- | --- | --- |
| orbits are locally Euclidean | `exists_isLocallyEuclidean_orbit` | `TransformationGroups/PrincipalOrbitOrientation.lean` |
| IV.3.11, principal orbits | `IsPrincipalOrbit.isOrientable_orbit`, `isOrientable_orbit_of_isSlice` | `TransformationGroups/PrincipalOrbitOrientation.lean` |
| IV.3.11, special exceptional orbits | `IsSpecialExceptionalOrbit.not_isOrientable_orbit`, `not_isOrientable_orbit_of_isSlice` | `TransformationGroups/PrincipalOrbitOrientation.lean` |
| principal orbits of orthogonal actions | `isOrientable_orbit_orthogonal` | `TransformationGroups/PrincipalOrbitOrientation.lean` |
| twisted products `G ×_N A` are locally Euclidean | `isLocallyEuclideanAt_twistedProduct` | `TransformationGroups/FixedStratumCohomology.lean` |
| IV.3.9 | `nontrivial_cohomology_zmod_two_univ_smul_fixedPoints` | `TransformationGroups/FixedStratumCohomology.lean` |
| the remark after IV.3.9, over `𝔽₂` | `nontrivial_cohomology_zmod_two_of_subset` | `TransformationGroups/FixedStratumCohomology.lean` |

The audits are `Audit/PrincipalOrientation.lean` and `Audit/FixedStratumCohomology.lean`.

## Reduction to finite principal isotropy groups (G. E. Bredon, Section IV.5)

Theorems IV.5.2 and IV.5.3 and Corollary IV.5.4 (pp. 191–196). For a maximal torus `T` of the
principal isotropy group `H` (`IsMaximalTorusOf H T`), `N(T)` is transitive on `(G/K)^T` when `T` is
a maximal torus of `K`. The union `X₀^T` of the components of `X^T` meeting `X_(H)`
(`principalFixedComponents`) and the set `D` of orbits of larger rank give the homeomorphism
`X₀^T/N(T) ≅ X/G` (`fixedOrbitHomeomorph`); it takes the principal orbits of `N(T)` onto those of
`G`, by Proposition IV.3.11 for the slice orbit `K/H` and Corollary IV.2.3 for an element of prime
order of `T` (`forall_smul_eq_of_isTorus`). The rank `lieRank K` of a subgroup is the largest
dimension of a torus in `K`. Theorem IV.5.3, `dim X^T + dim G/H + rank G ≤ n + rank H`, is proved by
induction over orthogonal representations and reduced to linear slices; on rational cohomology
spheres without torus fixed points, Borel's formula gives `dim G/H + rank G ≤ n + 1 + rank H`.
Corollary IV.5.4 follows for the action of `T` on `G/H`.

| Result | Lean | File |
| --- | --- | --- |
| maximal tori of subgroups; `N(T)` transitive on `(G/K)^T` | `IsMaximalTorusOf`, `IsMaximalTorusOf.exists_normalizer_smul` | `TransformationGroups/MaximalRankOrbits.lean` |
| IV.5.2, the homeomorphism | `fixedOrbitHomeomorph`, `isPrincipalIsotropy_principalFixedComponents` | `TransformationGroups/ReductionPrincipal.lean` |
| IV.5.2, principal orbits | `image_fixedOrbitHomeomorph_principal`, `isPrincipalOrbit_normalizer_iff` | `TransformationGroups/FixedPrincipalOrbits.lean` |
| rank of a subgroup | `lieRank`, `isMaximalTorusOf_iff_coveringDim_eq` | `TransformationGroups/LieRank.lean` |
| reduction to linear slices | `add_le_of_isLinearSlice` | `TransformationGroups/FixedTorusLocal.lean` |
| IV.5.3 and IV.5.4 | `coveringDim_fixedPoints_add_le`, `lieRank_add_lieRank_le_coveringDim_quotient` | `TransformationGroups/FixedTorusDimension.lean` |
| IV.5.3 on rational cohomology spheres | `coveringDim_quotient_add_le_of_fixedPoints_eq_empty` | `TransformationGroups/FixedTorusSphere.lean` |

The audits are `Audit/ReductionPrincipal.lean` and `Audit/FixedTorusDimension.lean`.

## Actions on tori (G. E. Bredon, Section IV.9)

Theorem IV.9.2, Lemma IV.9.4 and the first part of Theorem IV.9.3 (pp. 214–216). The torus
`Tᵏ = ℝᵏ/ℤᵏ` is `Fin k → AddCircle (1 : ℝ)`, with universal covering `Torus.cover k : ℝᵏ → Tᵏ`,
the quotient map by the discrete lattice `ℤᵏ`. An action of a compact Lie group fixing `x` lifts to
`ℝᵏ` fixing a point over `x` (Theorem I.9.2). The elements whose lift commutes with the translations
by `ℤᵏ` form a closed subgroup, which acts on `ℝᵏ` with orbits of bounded diameter (the cube
`[0, 1]ᵏ` is a compact fundamental domain), so Corollary III.9.7 makes it trivial; elements acting
trivially on `π₁(Tᵏ, x)` belong to it, by homotopy lifting (Theorem IV.9.2). A path from `1` to an
element of an isotropy group lifts to a homotopy commuting with the translations, so compact
connected Lie groups act freely. For the circle, the lift of `(s, y) ↦ e^{is} • p y` is an action of
`ℝ` on `ℝᵏ`; it is not periodic, since a periodic lift would give an effective circle action on `ℝᵏ`
with bounded orbits, so a loop in an orbit that is null-homotopic in `Tᵏ` lifts to a closed path in
`ℝ` (Lemma IV.9.4).

| Result | Lean | File |
| --- | --- | --- |
| `ℝᵏ → Tᵏ` is a covering map | `Torus.isCoveringMap_cover` | `TransformationGroups/TorusActions.lean` |
| bounded orbits from a fundamental domain | `Torus.exists_forall_dist_le` | `TransformationGroups/TorusActions.lean` |
| lifts commuting with `ℤᵏ` are trivial | `Torus.eq_one_of_mem_commSubgroup` | `TransformationGroups/TorusActions.lean` |
| Theorem IV.9.2 | `Torus.injective_mapOfEq`, `Torus.eq_one_of_forall_mapOfEq_eq` | `TransformationGroups/TorusActions.lean` |
| Theorem IV.9.3, first part (free actions) | `Torus.eq_one_of_smul_eq` | `TransformationGroups/TorusActions.lean` |
| the covering action of `ℝ` for a circle action | `Torus.exists_circleLift`, `Torus.eq_zero_of_forall_circleLift_eq` | `TransformationGroups/TorusCircleActions.lean` |
| Lemma IV.9.4 | `Torus.injective_fundamentalGroup_map_orbit` | `TransformationGroups/TorusCircleActions.lean` |

The audit is `Audit/TorusActions.lean`.

## Top-degree Čech cohomology and fixed sets of codimension one (G. E. Bredon, Theorems IV.2.6 and IV.3.12)

Theorems IV.2.6 (p. 179) and IV.3.12 (p. 185) by top-degree Čech cohomology. For a connected space
`X` that is locally Euclidean of dimension `k + 1` and a closed set `D`, the sequence of the triple
`(X⁺, D⁺, ∞)` and `Ȟᵏ⁺¹(V⁺, ∞; 𝔽₂) ≅ 𝔽₂` for connected `V` show that `X − D` is not connected when
`Ȟᵏ(X⁺, ∞; 𝔽₂) → Ȟᵏ(D⁺, ∞; 𝔽₂)` is not onto; on a compact connected `n`-manifold the restriction of
`Ȟⁿ` to a proper closed set vanishes. For IV.3.12, Proposition IV.3.9 gives
`Ȟⁿ⁻¹(G(M^K)⁺, ∞; ℤ₂) ≠ 0` at a special exceptional orbit, so `M − G(M^K)` would be disconnected,
while it is a union of connected orbits over the connected dense set of principal orbits. For
IV.2.6, `Σ^G` is a mod 2 cohomology `(n − 1)`-sphere (III.7.11), so `Σ − Σ^G` is not connected; the
involution acts on linear slices at fixed points by reflections and exchanges the two sides,
`M₁ = C ∪ Σ^G` maps homeomorphically onto `Σ*` (the cross section), the halves `M₁`, `M₂` and `Σ*`
are acyclic (a section with values in a proper closed set kills the top class), and the
Mayer–Vietoris sequence of `Σ = M₁ ∪ M₂` makes `Σ^G = M₁ ∩ M₂` an integral cohomology
`(n − 1)`-sphere (the book uses Poincaré–Lefschetz duality there).

| Result | Lean | File |
| --- | --- | --- |
| non-surjectivity in top degree disconnects the complement | `Cech.not_isPreconnected_compl_of_not_surjective`, `Cech.not_isPreconnected_compl_of_not_surjective_of_compactSpace` | `Cech/TopDegreeComponents.lean` |
| top classes vanish on proper closed subsets | `Cech.cohomologyRestriction_eq_zero_of_ne_univ` | `Cech/TopDegreeComponents.lean` |
| acyclicity from a section into a proper closed set | `Cech.isAcyclic_of_section` | `Cech/SphereHalves.lean` |
| the intersection of acyclic halves of a sphere is a sphere | `Cech.isIntCohomologySphere_inter` | `Cech/SphereHalves.lean` |
| a connected principal orbit makes all orbits connected | `isPreconnected_orbit_of_isPrincipalOrbit`, `preconnectedSpace_of_isPreconnected_orbit` | `TransformationGroups/SpecialExceptionalAbsent.lean` |
| IV.3.12 | `not_isSpecialExceptionalOrbit`, `coveringDim_exceptionalSet_add_two_le` | `TransformationGroups/SpecialExceptionalAbsent.lean` |
| the two sides of the fixed set of an involution | `exists_two_sides_of_involution`, `exists_halfSpace_of_isLocallySmooth` | `TransformationGroups/ReflectionFixed.lean` |
| IV.2.6 | `isIntCohomologySphere_fixedPoints_of_card_eq_two` | `TransformationGroups/ReflectionFixed.lean` |

The audit is `Audit/TopDegreeComponents.lean`.

## Nonprincipal orbits on acyclic manifolds (G. E. Bredon, Lemma IV.7.1 and Theorem IV.7.2)

Lemma IV.7.1 and Theorem IV.7.2 (p. 201). `Cech/FloydPGroup` proves Floyd's congruence
`χ(X^P) ≡ χ(X)` mod `p` for finite `p`-groups and for extensions of finite `p`-groups, with the
matching form of Theorem III.7.11. `TransformationGroups/PGroupNormalizer` proves Lemma IV.7.1 for
extensions `Q` of finite `p`-groups by tori: some conjugate of `Q` lies in `N(T′)`; the congruence
`χ(G/N(T′)) ≡ χ((G/N(T′))^{T′}) = 1` mod `p` comes from Floyd's theorem for a finite `p`-subgroup of
`T′` with the same fixed points. `TransformationGroups/NonprincipalConnected` shows that every
nonprincipal isotropy group contains such a `Q` that is not conjugate into a principal isotropy
group, so that `M^Q` is a mod `p` acyclic set of nonprincipal points, and proves Theorem IV.7.2.

| Result | Lean | File |
| --- | --- | --- |
| Floyd's congruence for `p`-groups and their extensions | `Cech.floyd_pGroup`, `Cech.floyd_extension` | `Cech/FloydPGroup.lean` |
| IV.7.1 | `exists_map_conj_le_normalizer`, `exists_map_conj_le_normalizer_of_isPGroup` | `TransformationGroups/PGroupNormalizer.lean` |
| IV.7.2 | `isPreconnected_singular_union_exceptional`, `isPreconnected_nonprincipal_of_stationary`, `isPreconnected_nonprincipal_of_lieRank_lt` | `TransformationGroups/NonprincipalConnected.lean` |

The audit is `Audit/NonprincipalConnected.lean`.

## Clc at infinity (G. E. Bredon, Lemma IV.10.1 and Corollary IV.10.2)

Lemma IV.10.1 (p. 218) and Corollary IV.10.2 (p. 219). `Cech/ClosedUnionSequence` gives the
Mayer–Vietoris sequence of a union of two closed subsets relative to a closed set, with natural
connecting map. `Cech/ConvexUnions` shows that finite unions of compact convex sets, embedded in a
space away from `A`, have finitely generated Čech cohomology. `Cech/LocalFiniteness` proves that a
locally Euclidean space is cohomologically locally connected in the form "the images `Ȟⁱ(L) → Ȟⁱ(K)`
are finitely generated for compact `K ⊆ int L`", and that a compact space locally Euclidean of
dimension `n` has finitely generated `Ȟⁱ(X; M)`, zero above `n`. `Cech/ClcInfinity` defines finite
type in the Čech form (`Ȟⁱ(X⁺, ∞; ℤ)` finitely generated) and proves that `X⁺` is clc at `∞` with
integral and mod `p` coefficients, uniformly in `p`, with neighbourhoods invariant under a compact
group.

| Result | Lean | File |
| --- | --- | --- |
| Mayer–Vietoris of closed `P ∪ Q` | `Cech.exact_unionToProd_prodToInter`, `Cech.exact_unionConnecting_unionToProd`, `Cech.unionConnecting_naturality` | `Cech/ClosedUnionSequence.lean` |
| finite unions of compact convex sets | `Cech.module_finite_cohomology_biUnion_image_convex` | `Cech/ConvexUnions.lean` |
| locally Euclidean spaces are clc | `Cech.hasFiniteImages_of_isCompact` | `Cech/LocalFiniteness.lean` |
| compact locally Euclidean spaces: finitely generated, zero above `n` | `Cech.module_finite_cohomology_of_isLocallyEuclidean`, `Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace`, `Cech.rankENat_cohomology_fieldCoeff_lt_top` | `Cech/LocalFiniteness.lean` |
| naturality of the Bockstein | `Cech.cohomologyMap_comp_bockstein` | `Cech/ClcInfinity.lean` |
| `X⁺` is clc at `∞` (over `ℤ`, over `ℤ_p`, invariant) | `Cech.exists_subsetRestrict_eq_zero`, `Cech.exists_subsetRestrict_mod_eq_zero`, `Cech.exists_smul_subset_subsetRestrict_eq_zero` | `Cech/ClcInfinity.lean` |

The audit is `Audit/CechClc.lean`.

## Finiteness of the number of orbit types (G. E. Bredon, Section IV.10)

Lemma IV.10.3 and Theorems IV.10.4 and IV.10.5 (pp. 219–221). `Cech/SmithFixedNaturality` shows that
the fixed-set terms of the Smith sequence are natural in equivariant maps. `Cech/SmithNeighborhoods`
proves Lemma IV.10.3 for decreasing invariant closed sets of a compact space by the book's chase
through the Smith sequences for `σ` and `τ`. `TransformationGroups/PGroupFixedComponents` proves
Lemma IV.10.3 on manifolds and Theorem IV.10.4, by an induction along a normal series of a finite
`p`-group that works on `F⁺ = F ∪ {∞}` for the components `F` of the fixed sets.
`TransformationGroups/OrbitTypeFiniteness` proves Theorem IV.10.5 for compact commutative Lie groups
from Theorem IV.10.4 and the local finiteness of isotropy groups (Proposition IV.1.2), without
Theorem III.10.13: the fixed sets of the subgroups whose fixed components all meet the compact set
of Theorem IV.10.4 are finitely many, and the fixed set of every isotropy group is an intersection
of such sets.

| Result | Lean | File |
| --- | --- | --- |
| Lemma IV.10.3 (compact spaces) | `Cech.restrict_inter_fixedPoints_eq_zero` | `Cech/SmithNeighborhoods.lean` |
| Lemma IV.10.3 (manifolds) | `subsetRestrict_inter_fixedPoints_onePoint_eq_zero` | `TransformationGroups/PGroupFixedComponents.lean` |
| Theorem IV.10.4 | `exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty` | `TransformationGroups/PGroupFixedComponents.lean` |
| the components of `F(S, M)` meet `K` (proof of IV.10.5) | `inter_connectedComponentIn_fixedPoints_sup_nonempty` | `TransformationGroups/OrbitTypeFiniteness.lean` |
| Theorem IV.10.5 | `finite_image_orbitTypeOf_of_isFiniteType` | `TransformationGroups/OrbitTypeFiniteness.lean` |

The audit is `Audit/OrbitTypeFiniteness.lean`.

## Weyl's theorem and compact groups acting on tori (G. E. Bredon, Theorems 0.6.10 and IV.9.3)

Theorem 0.6.10 (p. 30) and the conclusion of Theorem IV.9.3 that `G` is a torus (p. 216). For a
covering homomorphism `p : E → G` onto a compact connected group, `ker p` is central, discrete and
finitely generated, and additive maps `ker p → ℝ` extend to continuous homomorphisms `E → ℝ` by Haar
averaging over `G`. If `G` has no nontrivial continuous homomorphism to the circle, `ker p` is
finite and `E` is compact. A compact connected Lie group with finite centre has none, as its Lie
algebra has trivial centre and every Lie algebra map to an abelian Lie algebra vanishes; with
TauCeti's universal covering group this gives Theorem 0.6.10, in the forms "finite centre" and
"`T₀ = {1}`", which are equivalent. The same averaging gives a compact subgroup of `E` that contains
all commutators and meets `ker p` in a finite group; for a compact connected Lie group acting
effectively on `Tᵏ`, the universal covering group acts on `ℝᵏ`, and Corollary III.9.7 makes the
image of that subgroup trivial, so `G` is commutative, and a torus by Theorem 0.5.4.

| Result | Lean | File |
| --- | --- | --- |
| the kernel of a covering homomorphism is finitely generated | `SemisimpleCover.fg_ker` | `CompactLie/SemisimpleCoverKernel.lean` |
| Haar-averaged extension of `ker p → ℝ` | `SemisimpleCover.exists_continuous_additive_extension` | `CompactLie/SemisimpleCoverAveraging.lean` |
| finite kernel without characters; a compact subgroup containing the commutators | `SemisimpleCover.finite_ker_of_forall_eq_one`, `SemisimpleCover.exists_isCompact_subgroup` | `CompactLie/SemisimpleCover.lean` |
| no characters for finite centre; Theorem 0.6.10 (finite centre); `π₁(G)` finite | `SemisimpleCover.eq_one_of_finite_center`, `SemisimpleCover.compactSpace_universalCover_of_finite_center`, `SemisimpleCover.finite_fundamentalGroup_of_finite_center` | `CompactLie/SemisimpleCoverLie.lean` |
| finite centre if and only if `T₀ = {1}`; Theorem 0.6.10 | `SemisimpleCover.finite_center_iff`, `SemisimpleCover.compactSpace_universalCover_of_connectedComponentIn_center` | `CompactLie/SemisimpleCenter.lean` |
| Theorem IV.9.3: groups acting effectively on `Tᵏ` are commutative, and tori | `Torus.mul_comm_of_faithfulSMul`, `Torus.exists_continuousMulEquiv_pi_circle_of_faithfulSMul` | `TransformationGroups/ToralGroupActions.lean` |

The audit is `Audit/SemisimpleCover.lean`.

## Toral actions on tori are products (G. E. Bredon, Theorem IV.9.5)

Theorem IV.9.5 (p. 216): an effective action of a compact connected commutative Lie group `G` on
`Tᵏ` is a product, `Tᵏ ≅ G × Tᵏ/G` equivariantly over the orbit space. The action lifts to an action
`Φ` of `ℝʳ` on `ℝᵏ` commuting with `ℤᵏ`, in which `ℤʳ` acts by translations `L : ℤʳ → ℤᵏ`. A Smith
step (a homeomorphism of prime period of `ℝᵏ` has a fixed point, by Theorem III.7.11) and the
freeness of the action (Theorem IV.9.3) show that `L(n) ∈ p ℤᵏ` implies `n ∈ p ℤʳ`, so `L` has a
left inverse. Averaging a lift over `Tʳ` with Haar measure gives an equivariant map `Tᵏ → G`, and an
equivariant map from a compact Hausdorff `G`-space to the compact group `G` splits the space as
`G × X/G`. There are no classifying spaces or obstruction theory.

| Result | Lean | File |
| --- | --- | --- |
| a homomorphism `ℤʳ → ℤᵏ` with `L n ∈ p ℤᵏ ⇒ n ∈ p ℤʳ` has a left inverse | `Torus.exists_comp_eq_id_of_prime_dvd` | `TransformationGroups/ToralProductLattice.lean` |
| homeomorphisms of prime period of `ℝᵏ` have fixed points | `Torus.exists_apply_eq_of_pow_eq_one` | `TransformationGroups/ToralProduct.lean` |
| the lifted action of `ℝʳ` on `ℝᵏ`; the Smith step on its translations | `Torus.exists_isLiftedAction`, `Torus.IsLiftedAction.eq_one_of_apply_zero_eq_smul` | `TransformationGroups/ToralProduct.lean` |
| the averaged lift; an equivariant map `Tᵏ → G` | `Torus.IsLiftedAction.exists_average`, `Torus.exists_equivariant_map` | `TransformationGroups/ToralProduct.lean` |
| an equivariant map to `G` gives `X ≅ G × X/G` | `Torus.exists_homeomorph_prod_of_equivariant` | `TransformationGroups/ToralProduct.lean` |
| Theorem IV.9.5 | `Torus.exists_homeomorph_prod_orbitRel_quotient` | `TransformationGroups/ToralProduct.lean` |

The audit is `Audit/ToralProduct.lean`.

## Free involutions on spheres (G. E. Bredon, Theorems III.8.3 and III.8.4)

Theorems III.8.3 and III.8.4 (pp. 150–152), the remark after Corollary III.7.15 on `S^∞` (p. 148)
and the remark after Proposition IV.3.9 over `ℤ` (p. 185). Unit spheres of real inner product spaces
are mod `p` Čech cohomology spheres. A free involution `τ` of `Sⁿ`, `n ≥ 1`, and a map `f` with
`τ f ≠ f τ` pointwise give `f^* = 0` on `Ȟⁿ(Sⁿ; ℤ₂)`. The route is the book's: on `Sⁿ × Sⁿ − Δ` the
involution `(x, y) ↦ (τ y, τ x)` has a fixed set that is a deformation retract along chords, so the
Smith groups vanish, and `(f, τ f τ)` is equivariant. Consequently, in a group acting freely on `Sⁿ`
the elements of order `2` are central. The finitely supported unit sphere `S^∞ ⊆ ℓ²(ℕ)` is
contractible and Čech acyclic, and by Theorem III.7.11 not finitistic. For a nonorientable
`k`-manifold `U ⊆ A ∩ M_(K)` open in `A`, the group `Ȟᵏ(A⁺, ∞; ℤ)` has `2`-torsion.

| Result | Lean | File |
| --- | --- | --- |
| unit spheres are mod `p` Čech cohomology spheres | `Cech.isModCohomologySphere_sphere` | `Cech/UnitSpheres.lean` |
| Theorem III.8.4 | `Cech.cohomologyMap_eq_zero_of_free_involution` | `Cech/FreeInvolutionSpheres.lean` |
| Theorem III.8.3 | `Cech.mul_comm_of_free_sphere` | `Cech/FreeInvolutionSpheres.lean` |
| contractible spaces are Čech acyclic; `S^∞` is not finitistic | `Cech.isAcyclic_of_contractibleSpace`, `Cech.not_finitistic_infiniteSphere` | `Cech/InfiniteSphere.lean` |
| `2`-torsion in top degree for nonorientable cells | `Cech.exists_two_torsion_of_not_isOrientable` | `Cech/OrientationIntegral.lean` |
| the remark after Proposition IV.3.9 over `ℤ` | `exists_two_torsion_cohomology_of_subset` | `TransformationGroups/FixedStratumIntegral.lean` |

The audit is `Audit/FreeInvolutionSpheres.lean`.

## The collaring theorem (G. E. Bredon, Section V.1)

Lemmas V.1.1–V.1.3 and Theorems V.1.4 and V.1.5 (pp. 225–229). A structured space is a space with a
function `s : X → S`; for orbit spaces `s` is the orbit structure. Collars of open sets `U` of a
closed `B ⊆ X` are maps `B × [0, 1) → X` that are open embeddings on `U × [0, 1)` with `h(b, 0) = b`
(`Collaring.IsCollarOn`); they convert to and from TauCeti's `IsCollar`. Tame collars have vertical
segments that stay near `B`, and they are normal in Bredon's sense. Spindle neighbourhoods `S_μ` and
the maps `φ_μ` modify one collar to agree with another near an overlap, and two tame collars glue. A
partition of unity subordinate to local collars gives Milnor's countable decomposition into
disjoint, locally finite layers, and an induction over `ℕ` glues them into a collar of `B`. For a
compact Lie group acting locally smoothly on a metrizable manifold with boundary, the orbit space of
the boundary is collared in `M/G`, preserving the orbit structure, and the covering homotopy theorem
II.7.1 lifts the collar to an equivariant collar of `∂M`.

| Result | Lean | File |
| --- | --- | --- |
| open `F_σ` sets are cozero sets | `Collaring.exists_cozero_of_iUnion` | `TransformationGroups/CollaringLemmas.lean` |
| Lemma V.1.1 | `Collaring.exists_homeomorph_eq_id_near` | `TransformationGroups/CollaringLemmas.lean` |
| Lemma V.1.2 | `Collaring.exists_collar_eq_near` | `TransformationGroups/CollaringLemmas.lean` |
| Lemma V.1.3 for tame collars | `Collaring.exists_collar_union`, `Collaring.exists_glue` | `TransformationGroups/CollaringLemmas.lean` |
| normalization of collars (p. 227) | `Collaring.exists_isTameOn_scale`, `Collaring.IsCollarOn.isNormalOn` | `TransformationGroups/CollaringCollar.lean` |
| Theorem V.1.4 | `Collaring.exists_isCollar_of_locally`, `Collaring.exists_isCollarOn_univ` | `TransformationGroups/CollaringTheorem.lean` |
| local smoothness at boundary points | `IsLinearBoundarySlice`, `IsLocallySmoothWithBoundary` | `TransformationGroups/CollaringBoundary.lean` |
| local collars of `∂M/G` in `M/G` | `Collaring.exists_local_collar_orbitSpace` | `TransformationGroups/CollaringBoundary.lean` |
| Theorem V.1.5 | `Collaring.exists_equivariant_collar` | `TransformationGroups/CollaringEquivariant.lean` |

The audit is `Audit/Collaring.lean`.

## The complementary dimension theorem (G. E. Bredon, Section V.2)

Theorem V.2.1(a) and (b) (pp. 230–231) in integral Čech cohomology. A compact `n`-manifold, `n ≥ 2`,
that is an integral Čech cohomology sphere is acyclic after removing a point, by a radial
deformation onto the complement of a ball. At a fixed point an equivariant chart `V^G × W` shows
that `G` is transitive on the unit sphere of `W` and `G/H ≅ S(W)`; Theorem IV.7.2 on `M − {x₀}`
gives part (a). Part (b) splits into the cases where a maximal torus `T` of `G` lies in `H` or not;
in the first, `M^T` is an `(n − d)`-sphere by Theorem III.10.2 and Theorem IV.5.3, `N(T)` acts on it
through a sign `N(T) → ℤ₂`, and Theorem IV.2.6 applies.

| Result | Lean | File |
| --- | --- | --- |
| `M − {x}` is acyclic | `Cech.isAcyclic_compl_singleton` | `Cech/PuncturedManifold.lean` |
| the chart at a fixed point | `exists_homeomorph_sphere_of_transitive`, `forall_exists_orthogonalOp_eq_of_chart` | `TransformationGroups/ComplementaryDimensionLocal.lean` |
| Theorem V.2.1(a) | `complementaryDimension_principal`, `complementaryDimension_orbit` | `TransformationGroups/ComplementaryDimension.lean, TransformationGroups/ComplementaryDimensionSphere.lean` |
| Theorem III.10.2 for a torus subgroup | `exists_isIntCohomologySphere_fixedPoints_torus` | `TransformationGroups/ComplementaryDimensionTorus.lean` |
| local smoothness for finite quotient groups | `IsLocallySmooth.of_surjective` | `TransformationGroups/ComplementaryDimensionTorus.lean` |
| Theorem V.2.1(b) | `complementaryDimension_sphere` | `TransformationGroups/ComplementaryDimensionSphere.lean` |

The audit is `Audit/ComplementaryDimension.lean`.

## Reductions of the structure group (G. E. Bredon, Sections V.3 and V.4)

Theorems V.3.1 and V.3.2 and Proposition V.4.3 (pp. 233–246). `IsReduction S p_X p_Y f` is an
`S`-reduction of a principal `T`-bundle `Y → B`: a principal `S`-bundle `X → B` with an
`S`-equivariant map over `B`. The book's right actions are read as left actions through inverses, so
`S\T` is `T⧸S`. Reductions correspond to cross sections of `(T⧸S) ×_T Y` (Theorem V.3.1), and for
`T = N(H)/H` to `G`-maps of the associated `G/H`-bundles (Theorem V.3.2). T- and S-equivalences of
associated bundles are characterized by induced maps. Equivariant maps `G/H → G/K` up to equivalence
correspond to orbits of `N(H) × N(K)` on `(G/K)^H` and to simultaneous conjugacy classes of pairs
(Proposition V.4.3).

| Result | Lean | File |
| --- | --- | --- |
| principal bundles from local sections | `hasEquivariantCharts_of_localSection` | `TransformationGroups/StructureReduction.lean` |
| Theorem V.3.1 | `exists_isReduction_reductionSection_eq`, `reductionSection_eq_iff` | `TransformationGroups/StructureReduction.lean` |
| the remark after Theorem V.3.1, first half | `exists_homotopy_reductionSection` | `TransformationGroups/StructureReduction.lean` |
| `S\Y ≅ (S\T) ×_T Y`; local sections of `T → T⧸S` for compact Lie `S` | `orbitBalancedHomeomorph`, `exists_localSection_coset_of_lieGroup_subgroup` | `TransformationGroups/StructureReduction.lean` |
| T- and S-equivalences | `isGroupEquivalence_top_iff`, `isGroupEquivalence_iff_exists_equivariantMap`, `exists_inverse_isGroupEquivalence` | `TransformationGroups/StructureReductionEquivalence.lean` |
| Theorem V.3.2 | `bijective_reductionExtension` | `TransformationGroups/StructureReductionHomogeneous.lean` |
| Proposition V.4.3 | `areEquivalentMaps_iff`, `equivalenceClassesEquiv`, `areEquivalentMaps_iff_exists_conj`, `exists_stabilizer_conj_eq`, `forall_areEquivalentMaps_iff`, `forall_areEquivalentMaps_of_isPreconnected` | `TransformationGroups/StructureReductionCosetMaps.lean` |
| the remark after Proposition V.4.3 | `forall_areEquivalentMaps_of_sphere` | `TransformationGroups/StructureReductionCosetMaps.lean` |

The audit is `Audit/StructureReduction.lean`.

## The Straightening Lemma (G. E. Bredon, Section V.4)

Lemma V.4.1 and the statement on `S(π)` (pp. 238–242). For a compact group `G` and closed subgroups
`H ⊆ K`, `straighteningGroup` is the group `Homeo_I^G(M_π)` of equivariant self-homeomorphisms over
`I` of the mapping cylinder of `π : G/H → G/K`. It carries the topology induced from the
compact-open topology of `C(M_π, M_π)`; for compact Hausdorff `X`, the group `X ≃ₜ X` with this
topology is a topological group. `N(H) ∩ N(K)` acts by right translations with kernel `H`, and
`[N(H) ∩ N(K)]/H` embeds as a closed subgroup. A cross-section model identifies `Homeo_I^G(M_π)`
with a space of sections `I → M_π`. For a compact Lie group `G`, a deformation of `G/H` near
`[N(H) ∩ N(K)]/H`, built from an orthogonal neighbourhood retract of `G/H` and an orbit retraction,
and three deformations of sections prove Lemma V.4.1. Transport along `M_π' ≅ M_π` gives `S(π)` for
a general equivariant `π`.

| Result | Lean | File |
| --- | --- | --- |
| `X ≃ₜ X` is a topological group for compact Hausdorff `X` | `isTopologicalGroup_homeomorph` | `TransformationGroups/EquivariantHomeomorphGroup.lean` |
| the cross-section model of `Homeo_I^G(M_π)` | `sectionHomeomorph` | `TransformationGroups/StraighteningCylinder.lean` |
| the deformation of `G/H` near `[N(H) ∩ N(K)]/H` | `exists_straighteningDeformation` | `TransformationGroups/StraighteningDeformation.lean` |
| `[N(H) ∩ N(K)]/H → Homeo_I^G(M_π)` is a closed embedding | `isClosedEmbedding_straighteningQuotient` | `TransformationGroups/StraighteningLemma.lean` |
| Lemma V.4.1 | `exists_strongDeformationRetraction_straighteningGroup` | `TransformationGroups/StraighteningLemma.lean` |
| `S(π)` is a strong deformation retract | `exists_strongDeformationRetraction_straighteningSubgroup` | `TransformationGroups/StraighteningGeneral.lean` |

The audit is `Audit/Straightening.lean`.

## Numerable bundles and homotopies of reductions (G. E. Bredon, Section V.3)

Theorem V.3.3 and the second half of the remark after Theorem V.3.1 (pp. 235–237). A principal
bundle with equivariant charts over a paracompact Hausdorff base is numerable (tom Dieck I (8.9)),
so homotopies of the base lift equivariantly, and associated bundles with contractible fibre have
sections that are unique up to vertical homotopy (I (8.16)). This gives the converse half of the
remark after Theorem V.3.1, Theorem V.3.3(a) for a contractible `T⧸S`, and Theorem V.3.3(b) for a
homotopy equivalence `S ⊆ T`, through Theorem II.2.7 with a parameter and Dold's equivariant
homotopy inverses. `T⧸S` is contractible when `S ⊆ T` is a homotopy equivalence and `T⧸S` is
paracompact, and principal bundles over `B × I` are products.

| Result | Lean | File |
| --- | --- | --- |
| principal bundles over paracompact bases are numerable | `Dold.isNumerablePrincipal_of_paracompact` | `TransformationGroups/NumerableCharts.lean` |
| equivariant covering homotopy | `Dold.exists_equivariantLift_of_paracompact` | `TransformationGroups/NumerableCharts.lean` |
| sections with contractible fibre: existence, uniqueness up to homotopy | `Dold.exists_section_of_contractible`, `Dold.exists_sectionHomotopy_of_contractible` | `TransformationGroups/NumerableCharts.lean` |
| the remark after Theorem V.3.1, second half | `exists_equivariantHomotopy_of_sectionHomotopy` | `TransformationGroups/ReductionHomotopy.lean` |
| Theorem V.3.3(a) | `exists_reduction_of_contractible`, `exists_homotopy_areEquivalentReductions` | `TransformationGroups/ReductionHomotopy.lean` |
| Theorem II.2.7 with a parameter | `familyHomotopy`, `isGroupEquivalence_familyHomotopyAt` | `TransformationGroups/ReductionHomotopyEquivalence.lean` |
| Theorem V.3.3(b) | `exists_homotopy_isGroupEquivalence` | `TransformationGroups/ReductionHomotopyEquivalence.lean` |
| contractible `T⧸S` | `contractibleSpace_of_homotopyEquiv` | `TransformationGroups/ReductionHomotopyCosets.lean` |
| principal bundles over `B × I` are products | `exists_homeomorph_bottom_prod` | `TransformationGroups/ReductionHomotopyProduct.lean` |

The audit is `Audit/ReductionHomotopy.lean`.

## The bundle of mapping cylinders and the Tube Theorem (G. E. Bredon, Sections V.4 and V.5)

Theorem V.4.2 and the spaces `W(ρ, σ, ψ)` of Section V.5 (pp. 242–247). The straightening
deformation commutes with right multiplication by `S(π)`, so `Homeo_I^G(M_π)⧸S(π)` is contractible
and has cross sections. A bundle with structure group `T ⊆ Homeo(F)` has a principal `T`-bundle of
frames `Y` with `W ≅ F ×_T Y`. A `G`-space over `I × B` with cross sections of isotropy `K` over
`0 × B` and `H` elsewhere is a bundle with fibre `M_π` and group `Homeo_I^G(M_π)`; the subgroup `H`
is determined up to `N(K)`, and over a connected base one `H` serves everywhere. The cross sections
exist over a hereditarily paracompact `I × B`, by slices and the covering homotopy theorem. Theorem
V.3.3 reduces the frame bundle to `S(π)`: `W ≅ M_π ×_S X` for a principal `S`-bundle `X`, unique up
to equivalence, and `M_{π ×_S X} ≅ M_π ×_S X` for every `S`-space `X`. Gluing the mapping cylinder
of an equivariant map `ψ` over `B` to `E(ρ)` along a collar gives a `G`-space `W(ρ, σ, ψ)` over `X`,
whose equivalence class depends only on the equivariant homotopy class of `ψ`.

| Result | Lean | File |
| --- | --- | --- |
| the straightening deformation commutes with `N(H) ∩ N(K)` | `exists_straighteningDeformation_equivariant` | `TransformationGroups/StraighteningDeformation.lean` |
| `Homeo_I^G(M_π)/S(π)` is contractible (p. 242) | `contractibleSpace_straighteningGroup_quotient`, `contractibleSpace_straighteningSubgroup_quotient` | `TransformationGroups/StraighteningQuotient.lean` |
| cross sections of `T → T/S` | `exists_section_straighteningGroup_quotient`, `exists_localSection_straighteningGroup_quotient` | `TransformationGroups/StraighteningQuotient.lean` |
| the principal bundle of a bundle with group `T` | `hasEquivariantCharts_frameBundle`, `frameEquiv`, `hasEquivariantCharts_frameBundle_homeomorphSubgroup` | `TransformationGroups/FrameBundle.lean` |
| `W` is an `M_π`-bundle with group `Homeo_I^G(M_π)`, `W ≅ M_π ×_T Y` (p. 243) | `isStructureBundle_cylinderCharts_of_hasCylinderSections`, `exists_cylinderFrame` | `TransformationGroups/CylinderBundle.lean` |
| the choice of `H` up to `N(K)`, uniform over a connected `B` (p. 243) | `exists_mem_normalizer_map_conj_eq`, `hasCylinderSections_of_preconnectedSpace` | `TransformationGroups/CylinderBundleSubgroup.lean` |
| the cross sections of p. 243 | `exists_hasCylinderSections` | `TransformationGroups/TubeTheoremSections.lean` |
| Theorem V.4.2 | `exists_tubeReduction`, `exists_tubeReduction_unique`, `exists_tubeTheorem` | `TransformationGroups/TubeTheoremAssembly.lean` |
| Theorem V.4.2, second part | `balancedCylinderHomeomorph`, `exists_straighteningCylinder` | `TransformationGroups/TubeTheoremCylinder.lean, TransformationGroups/TubeTheoremStraightening.lean` |
| `W(ρ, σ, ψ)` is a `G`-space over `X` | `glueSpaceOver` | `TransformationGroups/SpaceOverGluingCollar.lean` |
| homotopy invariance of `W(ρ, σ, ψ)` | `glueSpaceOver_equivalent_of_homotopy` | `TransformationGroups/SpaceOverGluingHomotopy.lean` |

The audits are `Audit/CylinderBundle.lean` and `Audit/TubeTheorem.lean`.

## Brieskorn varieties and orthogonal spaces (G. E. Bredon, Sections V.9–V.11)

Lemma V.9.1, Theorem V.9.4, Corollary V.9.5, Proposition V.10.1 and Theorem V.11.3 (pp. 273–290).
The `O(n)`-orbit space of `ℂⁿ` is `{(r, μ) ∈ ℝ × ℂ : |μ| ≤ r}`, through `(∑ |z_j|², ∑ z_j²)`. The
Brieskorn variety `Σ(a) = {∑ z_j^{a_j} = 0, ‖z‖ = 1}` carries the actions of `ℤ_{a_k}` on one
coordinate and of `S¹` with weights `∏_{j≠i} a_j`; the orbit space `Σ(a)/ℤ_{a_k}` is a round sphere,
so a transfer argument shows that `a_k` kills the middle Čech cohomology when `a_k` is coprime to
the other exponents, and with two such exponents `Σ(a)` is an integral Čech cohomology sphere.
`G`-spaces over a space with an orbit structure correspond, up to equivalence, to `G`-spaces over
the complement of the fixed part. For a compact finitistic `O(n)`-space with isotropy types `O(n)`,
`O(n − 1)` and `O(n − 2)`, the fixed set of a mod `2` cohomology sphere is empty or a mod `2`
cohomology sphere, and for even `n` the integral form holds under a finite-type hypothesis; the
proof applies Smith theory to the cyclic subgroups generated by `−1` and by a rotation of prime
order.

| Result | Lean | File |
| --- | --- | --- |
| round spheres and `(ℝᵐ)⁺` are integral Čech cohomology spheres | `Cech.isIntCohomologySphere_sphere`, `Cech.isIntCohomologySphere_onePoint` | `TransformationGroups/BrieskornRoundSphere.lean` |
| the coprime transfer criterion for integral cohomology spheres | `Cech.isIntCohomologySphere_of_coprime` | `TransformationGroups/BrieskornTransfer.lean` |
| Lemma V.9.1 | `orthogonalOrbitHomeomorph`, `orthogonalOrbitHomeomorph_mk` | `TransformationGroups/BrieskornOrthogonal.lean` |
| `Σ(a)/ℤ_{a_k}` is a sphere; Theorem V.9.4; Corollary V.9.5 | `Brieskorn.orbitHomeomorph`, `Brieskorn.smul_eq_zero`, `Brieskorn.isIntCohomologySphere` | `TransformationGroups/BrieskornVariety.lean` |
| Proposition V.10.1 | `SpaceOver.equivalent_iff_delete`, `SpaceOver.exists_delete_equivalent` | `TransformationGroups/OrthogonalSpaceOver.lean` |
| Theorem V.11.3 | `fixed_isModCohomologySphere_two`, `fixed_isIntCohomologySphere` | `TransformationGroups/OrthogonalSpaceFixed.lean` |

The audit is `Audit/Brieskorn.lean`.


## The Burnside ring of a finite group (T. tom Dieck, *Transformation Groups*, I(2.18), IV)

General results for T. tom Dieck, *Transformation Groups* (de Gruyter 1987), I(2.18) and Chapter IV
for finite groups (the book package `books/transformation-groups` states them by the book's
numbering). Namespace `TopComb.BurnsideRing` (`TopComb` for `GSet.lean`, `DoubleCoset.lean` and
`GroupTheory/PResidual.lean`, `TopComb.LocallyConstantSpectrum` for
`LocallyConstantSpectrum.lean`).

* `BurnsideRing/GSet.lean`: `G`-equivariant bijections (`GSetEquiv`), cardinalities of fixed point
  sets `S^H` (vendored PaperLib `MulAction.fixedPointsSet`) under bijections, conjugation, sums,
  products and sigma types, the orbit decomposition `S ≅ ⊔_ω G/G_x` (`orbitDecomposition`),
  `G/K ≅ G/gKg⁻¹` (`quotientConjEquiv`), `(G/K)^H ≠ ∅ ↔ (H) ≤ (K)` and `|(G/H)^H| = |WH|`.
* `BurnsideRing/Basic.lean`: `BurnsideRing G`, the free abelian group on the orbit types
  (vendored `OrbitType G`) with the ring structure pulled back along the marks; classes `classOf S`
  of finite `G`-sets with `[S ⊔ T] = [S] + [T]`, `[S × T] = [S][T]`, `[S] = [T] ↔ S ≅ T`
  (`classOf_eq_classOf_iff`) and `x = [S] - [T]` (`eq_classOf_sub_classOf`); the marks
  `mark H : A(G) →+* ℤ` with `mark H [S] = |S^H|`, the injective ghost map `ghostHom` (triangular
  table of marks with diagonal `|WH|`), the basis `[G/H]` (`basis`), additive maps given on the
  basis (`lift`) and ring homomorphisms detected by marks (`ringHomOfMarks`).
* `BurnsideRing/DoubleCoset.lean`: orbits of `G/H × G/K` ↔ `H`-orbits of `G/K` ↔ double cosets.
* `BurnsideRing/Functoriality.lean`: restriction `res α` along `α : G₁ →* G₂` and the fixed point
  homomorphism `fixedPointHom H : A(G) →+* A(WH)` (`WeylFixed H S` is `S^H` as a `WH`-set).
* `BurnsideRing/Induction.lean`: the induced `G`-set `IndGSet H X = G ×_H X`, the fixed point
  formula `|(G ×_H X)^K| = Σ_{gH ∈ (G/H)^K} |X^{g⁻¹Kg}|` (`card_fixedPointsSet_indGSet`) and
  induction `ind H : A(H) →+ A(G)` with `ind H [X] = [G ×_H X]` (`ind_classOf`).
* `GroupTheory/PResidual.lean`: `pResidual p H = O^p(H)`, generated by the elements of order prime
  to `p`: normal in `H` with `p`-group quotient, minimal, monotone, conjugation invariant.
* `BurnsideRing/Primes.lean`: the prime ideals `primeIdeal H p = q(H, p)`, `[G/H]x ≡ φ_H(x)[G/H]`
  modulo lower terms (`orbitClass_mul_eq`), the classification of the primes
  (`existsUnique_primeIdeal_eq`), ring homomorphisms into domains (`exists_eq_mark_of_isDomain`),
  `φ_H ≡ φ_K mod p` along `p`-extensions (`mark_sub_mark_dvd`) and `q(H, p) = q(K, p) ↔
  (O^p H) ≤ (K) ≤ (H)` for `p ∤ |WH|` (`primeIdeal_eq_iff`).
* `BurnsideRing/Congruences.lean`: `Σ_g φ_⟨g⟩(x) ≡ 0 mod |G|`, free actions and `|WH| ∣ |(G/H)^K|`,
  the basis `|WH|⁻¹ φ(G/H)` of the ghost ring (`ghostBasis`), Dress's characterization of the image
  of the marks (`mem_range_ghostHom_iff`), the downward induction over supports
  (`mem_of_downward`) and the Möbius congruence `Σ_H μ(1, H) φ_H(x) ≡ 0 mod |G|`
  (`card_dvd_sum_mu_mark`).
* `BurnsideRing/Idempotents.lean`: derived series of subgroups and the solvable residual `H_s`
  (`solvableResidual`), `φ_H(e) = φ_{H_s}(e)` for idempotents, the idempotents of the ghost ring
  that lie in `A(G)` (`idempotent_mem_range_iff`), the indecomposable idempotents `e_P` for the
  perfect subgroups (`bijective_primitiveIdempotent`) and Dress's criterion for solvability
  (`isSolvable_iff_idempotents`).
* `BurnsideRing/LocallyConstantSpectrum.lean`: IV (4.11), (4.13)(i): for a compact, totally
  disconnected Hausdorff space `X` and a field `K`, `x ↦ {f | f(x) = 0}` is a homeomorphism
  `X ≅ Spec C(X, K)` (`LocallyConstantSpectrum.pointPrimeHomeomorph`, `C(X, K)` the ring of
  locally constant functions).
* `BurnsideRing/Rational.lean`: IV (4.9), (4.10), (4.12), (4.13)(ii), (iii): the rational
  Burnside ring `ℚ ⊗ A(G)`, the isomorphism `φ ⊗ ℚ` onto the functions on conjugacy classes
  (`bijective_rationalGhost`), the primes `ker(φ_H ⊗ ℚ)` (`bijective_rationalPrime`) and the
  discreteness of `Spec(ℚ ⊗ A(G))`.
* `BurnsideRing/CongruenceCoefficients.lean`: IV (5.5): the coefficients `n(H, K)`
  (`congruenceCoeff`, `n(H, H) = 1`) of the congruences `Σ n(H, K) φ_K(x) ≡ 0 mod |WH|`
  (`card_dvd_sum_congruenceCoeff_mark`).
* `BurnsideRing/Localization.lean`: Frobenius reciprocity `e(y · r x) = e(y) · x`
  (`ind_mul_res`), `G ×_K (K/D) ≅ G/D` (`ind_classOf_quotient`), prime ideals containing
  `ker φ_L` or the kernel of a restriction (going up), the localizations `ℤ(L)_{q(K,p)}` and
  `A(H)_{q(K,p)}` of IV (10.8) (`nontrivial_localizedModule_markModule_iff`,
  `nontrivial_localizedModule_resBurnside_iff`) and IV (9.8) (`exists_intCast_eq_add_sum_ind`).
* `BurnsideRing/Over.lean` (namespace `TopComb.BurnsideOver`): the Burnside group
  `A(G; X) = BurnsideOver G X` of finite `G`-sets over a `G`-set `X` (tom Dieck's `U(G; X)` for
  finite `G`), free on the conjugacy classes of pairs `(L, x)` with `x ∈ X^L` (`basis`); classes
  `classOver Y f` of finite `G`-sets over `X`, the marks `markOver K x` (numbers of `K`-fixed
  points over `x`, `markOver_classOver`), which detect elements for finite `G` (`ext_markOver`);
  push-forward `push f`, pullback `pull f` and the fibre product over `X`, a commutative ring for
  finite `G` and `X` (`markOver_push`, `markOver_pull`, `markOver_mul`, `classOver_mul`).
* `BurnsideRing/CyclicCongruences.lean`: IV (5.3), (5.4): the number of `g` with `⟨g⟩` conjugate
  to `H` is `|H*| |G : NH|` (`card_zpowers_isConjugate`, with `card_conjugates`), and the
  congruences `Σ_(H) |H*| |G/NH| φ_H(x) ≡ 0 mod |G|` (`card_dvd_sum_generators_mark`) and their
  Weyl group form (`weylCard_dvd_sum_generators_mark`).
* `BurnsideRing/QuotientNormal.lean`: IV (2.18): the orbit set `X/L` of a normal subgroup as a
  `G/L`-set (`OrbitsNormal`) and the additive map `A(G) → A(G/L)`, `[X] ↦ [X/L]`
  (`quotientNormalHom_classOf`).
* `BurnsideRing/MultiplicativeInduction.lean`: IV (2.16): `|Hom_Γ(Y, X)| = Π_{ω} |X^{Γ_y}|`
  (`card_mulActionHom`); `Hom_K(G, X)` (`MulInd`) and its fixed points; the multiplicative
  induction `mulInd K : A(K) → A(G)` on all of `A(K)`, through marks and Dress's congruences
  (`exists_ghostHom_eq_mulIndMark`), with `[X] ↦ [Hom_K(G, X)]`, products and `1` preserved.
* `BurnsideRing/OverQuotient.lean` (namespace `TopComb.BurnsideOver`): the ring isomorphisms
  `A(G; G/H) ≅ A(H)`, `[f : Y → G/H] ↦ [f⁻¹(eH)]` (`quotientEquiv`, inverse
  `[X] ↦ [G ×_H X → G/H]`), and `A(G; P) ≅ A(G)` for a one-point `G`-set `P` (`pointEquiv`) of
  IV (8.10); push-forward along `G/H → P` is induction and pullback is restriction
  (`pointEquiv_push`, `quotientEquiv_pull`).

* `BurnsideRing/NormalFixedPoints.lean`: IV (10.11): the fixed points `S^N` of a normal subgroup as
  a `K/N`-set (`NormalFixed`), the ring homomorphism `A(K) → A(K/N)`, `[S] ↦ [S^N]`
  (`normalFixedHom`), onto (`normalFixedHom_surjective`, through inflation), with kernel the ideal
  `A(K; F)` of the subgroups not containing `N` (`ker_normalFixedHom`); the ideal `A(G; F)`
  generated by the `[G/L]`, `L ∈ F` (`familyIdeal`).
* `BurnsideRing/FamilyIdeals.lean`: IV (10.9), (10.11)–(10.13): for `q(L, p) ≠ q(K, p)` some
  `s ∉ q(K, p)`, `t ∉ q(L, p)` have `s t = 0` (`exists_mul_eq_zero_of_primeIdeal_ne`), hence
  `(A(G)_{q(L, p)})_{q(K, p)} ≠ 0` iff `q(L, p) = q(K, p)`
  (`nontrivial_localizedModule_localization_iff`); the families `F_H`, `F₀H`
  (`subconjFamily`, `primeFamily`), the quotients `A(G; F₁, F₂)` (`FamilyQuotient`) and the
  integers prime to `p` (`pSubmonoid`); `A(H)/A(H; F'_H) ≅ A(H/H_p)` for `p ∤ |WH|`
  (`exists_familyQuotient_ringEquiv`); localized at `q(H, p)`, `A(G; F_H) → A(G)` and
  `A(G; F_H) → A(G; F_H, F'_H)` are bijective (`bijective_map_familyIdeal_subtype`,
  `bijective_map_familyQuotient_mkQ`, through the general `bijective_isLocalizedModule_map`);
  `u ∉ q(H, p)` acts on `A(G; F_H, F'_H)` triangularly with `p`-prime diagonal
  (`exists_mul_sub_mem`), so its `(p)`-localization is its `q(H, p)`-localization
  (`isLocalizedModule_familyQuotient`).
* `BurnsideRing/LocalSplitting.lean`: IV (10.10): if distinct maximal ideals `m ≠ m'` of `R` have
  `(R_m)_{m'} = 0`, then `M → Π_{m ∈ J} M_m` is bijective for every finite `J` containing the `m`
  with `M_m ≠ 0` (`bijective_toPiLocalized`, checked at each maximal ideal); the prime ideals of
  `A(G)` meeting no integer prime to `p` (`eq_primeIdeal_or_eq_ker`) and the hypothesis for
  `A(G)_(p)` (`exists_mul_eq_zero_of_isMaximal`), hence (10.10)
  (`bijective_toPiLocalized_burnside`).
* `BurnsideRing/BlockIdempotents.lean` (IV(10.14)) constructs `e(H)` in `A(G)_(p)` for
  `p ∤ |WH|`. Its mark at `K` equals one if `q(K,p) = q(H,p)` and zero otherwise
  (`blockIdempotent`). Multiplication by `e(H)` identifies the localized family quotient
  with the ideal it generates (`familyQuotientBlockEquiv`).
* `BurnsideRing/StableElements.lean` (IV(10.15)) identifies stability under conjugation and
  restriction with equality of marks on subgroups whose inverse images in `H` are conjugate
  in `G` (`mem_stableSubring_iff`). Restriction followed by `H_p`-fixed points gives the ring
  isomorphism from `A(G)_(p)` to the product of stable subrings of `A(H/H_p)_(p)` over
  conjugacy classes with `p ∤ |WH|` (`stableProductEquiv`). The block idempotents are
  orthogonal and sum to one (`blockIdempotent_mul_eq_zero`, `sum_blockIdempotent`).
* `BurnsideRing/ModuleBlocks.lean` isolates the summand of a `p`-local module at
  `q(H,p)`. `FamilyModules.lean` identifies it with the relative module for the two
  families at `H`. `FamilyLocalization.lean` gives the localization criterion for a
  general family pair.
* `Mackey/Localization.lean` treats restriction, transfer and localized Burnside scalars.
  `Amitsur.lean` proves exactness of both localized augmented complexes in every degree.
  `StableSplitting.lean` and `StableNaturality.lean` give the stable restriction, its
  weighted transfer section and the product decomposition. `Audit/MackeyLocalization.lean`
  checks IV(10.1)–(10.7), (10.16) and (10.17) in this algebraic model.
* `BurnsideRing/CartanBundleMaps.lean`, `CartanBundleSupport.lean`, `CartanBundles.lean`,
  `CartanCharacters.lean`, `CartanFiniteness.lean`, `CartanSplitting.lean`,
  `CartanSubgroups.lean`, and `CartanTori.lean` prove finiteness of Cartan classes for compact
  Lie groups and develop permutation characters, support of representation rings and splitting
  of equivariant K₀ of discrete sets for finite groups in IV(2.7), (2.8) and (10.18)–(10.21).
  See `Audit/Cartan.lean`.
* [`BurnsideRing/CartanContinuousMatrix.lean`](TopComb/BurnsideRing/CartanContinuousMatrix.lean)
  and [`CartanContinuousBundle.lean`](TopComb/BurnsideRing/CartanContinuousBundle.lean)
  present complex equivariant bundles as retracts of products `X × V` with continuous
  matrix entries. [`CartanContinuousAverage.lean`](TopComb/BurnsideRing/CartanContinuousAverage.lean)
  turns an underlying presentation with continuous action matrices into an equivariant
  one by averaging over a finite group (`Averaging.Presentation.equivariant`).
* [`CartanContinuousSum.lean`](TopComb/BurnsideRing/CartanContinuousSum.lean),
  [`CartanContinuousTensor.lean`](TopComb/BurnsideRing/CartanContinuousTensor.lean) and
  [`CartanContinuousCategory.lean`](TopComb/BurnsideRing/CartanContinuousCategory.lean)
  give direct sums and symmetric tensor products. In the split Grothendieck ring `ContinuousK`,
  [`CartanContinuousRetract.lean`](TopComb/BurnsideRing/CartanContinuousRetract.lean)
  writes every class as a bundle minus a product bundle.
  [`CartanContinuousDiscrete.lean`](TopComb/BurnsideRing/CartanContinuousDiscrete.lean)
  recovers `DiscreteK` on finite discrete spaces (`continuousKDiscreteEquiv`).
* [`CartanContinuousK.lean`](TopComb/BurnsideRing/CartanContinuousK.lean) and
  [`CartanContinuousMaps.lean`](TopComb/BurnsideRing/CartanContinuousMaps.lean) split
  `p`-local equivariant K⁰ of compact Hausdorff spaces for finite groups into factors
  indexed by `p`-regular Cartan classes, naturally under pullback (`continuousKCartanEquiv`).
  [`CartanContinuousInverse.lean`](TopComb/BurnsideRing/CartanContinuousInverse.lean),
  [`CartanContinuousComparison.lean`](TopComb/BurnsideRing/CartanContinuousComparison.lean)
  and [`CartanContinuousHomotopy.lean`](TopComb/BurnsideRing/CartanContinuousHomotopy.lean)
  compare nearby idempotents to prove homotopy invariance for compact sources
  (`pullContinuousK_homotopy`). See [`Audit/CartanContinuous.lean`](Audit/CartanContinuous.lean)
  for IV(10.21).
* [`BurnsideRing/BundleRetractAtlas.lean`](TopComb/BurnsideRing/BundleRetractAtlas.lean)
  constructs a finite presentation from local complex bundle charts, using square
  roots of a partition of unity on a compact Hausdorff space.
  [`BundleRetractMaps.lean`](TopComb/BurnsideRing/BundleRetractMaps.lean) and
  [`BundleRetract.lean`](TopComb/BurnsideRing/BundleRetract.lean) compare continuity
  in charts with the ambient matrix test and produce the equivariant retract for
  finite groups (`BundleAtlas.equivariant`).
  [`BundleRetractVector.lean`](TopComb/BurnsideRing/BundleRetractVector.lean)
  takes Mathlib vector bundles with continuous action to these charts and proves
  that the total-space embedding has a continuous equivariant left inverse.
* [`BundleRetractCharts.lean`](TopComb/BurnsideRing/BundleRetractCharts.lean) and
  [`BundleRetractEquivalence.lean`](TopComb/BurnsideRing/BundleRetractEquivalence.lean)
  recover local trivializations by comparing nearby projections and prove the
  equivalence of categories (`AtlasBundle.equivalence`).
  [`BundleRetractK.lean`](TopComb/BurnsideRing/BundleRetractK.lean) identifies the
  split Grothendieck rings (`atlasKEquiv`) and proves IV(10.21) for local bundles
  (`atlasKCartanEquiv`). [`BundleRetractPull.lean`](TopComb/BurnsideRing/BundleRetractPull.lean)
  proves naturality and homotopy invariance by pulling back charts.
  See [`Audit/BundleRetract.lean`](Audit/BundleRetract.lean).

`Audit/BurnsideIdempotents.lean` checks the idempotents and the stable element decomposition.

## Chapter II of T. tom Dieck, *Transformation Groups*: Mackey functors, (6.1), (8.6)

General results for T. tom Dieck, *Transformation Groups* (de Gruyter 1987), Chapter II §§6, 8, 9
(the book package `books/transformation-groups` states them by the book's numbering). Namespace
`TopComb` (`TopComb.MackeyFunctor`, `TopComb.OrbitFunction`, `TopComb.GreenModule`);
`Mackey/Green.lean` serves Chapter IV §§8–9.

* `Mackey/Basic.lean`: Mackey functors on finite `G`-sets (`Action FintypeCat G`), II (9.2), (9.3):
  `MackeyFunctor G` with `push f = f_*`, `pull f = f^*`, the Mackey axiom for pullback squares
  and additivity for coproducts; the functors `covariant`, `contravariant`; `f^* f_* = id` for
  monomorphisms and `f_* f^* = id` for isomorphisms (`pull_push_of_mono`, `push_pull_of_isIso`).
* `Mackey/OrbitFunctions.lean`: II (9.8), the Mackey functor `MackeyFunctor.orbitFunctions G K`
  of functions on orbits, `f_* a (D) = Σ_{f C = D} a(C)`, `f^* b (C) = (|C| / |f C|) b(f C)`; the
  fibres of `C → f C` have `|C| / |f C|` points (`OrbitFunction.fiberCard_mul_card`), the Mackey
  axiom for pullbacks of sets (`OrbitFunction.push_pull_of_isPullback`) and additivity
  (`OrbitFunction.bijective_pull_pull`).
* `Mackey/Green.lean`: IV (8.9) and §9: pairings of Mackey functors (`MackeyPairing`), Green
  functors (`GreenFunctor`) and their modules (`GreenModule`); for an induction system `T` with
  `π_* : U(T) → U(pt)` onto, `pr_* : M(T × S) → M(S)` is split surjective and `pr^*` split
  injective (`GreenModule.exists_splitting`, (9.5)), and `M(T × T) → M(T) → M(pt) → 0` is exact
  (`GreenModule.exact_push`, (9.7)).
* `Mackey/BurnsideCategory.lean`: the Burnside category `Ω(G)` (`BurnsideCat G`, IV §8): objects
  the finite `G`-sets, morphisms `A(G; S × T)`, composition `pr₁₃_*(pr₁₂^* a · pr₂₃^* b)`
  (`BurnsideOver.spanComp`, a matrix product of marks, `markOver_spanComp`; the pullback of spans,
  `spanComp_classOver`), preadditive; ordinary and transfer morphisms with their functors, every
  span is `α^! ≫ β` (`classOver_eq_transfer_comp_ordinary`), and the duality `Ω(G) → Ω(G)ᵒᵖ`.
* `Mackey/SpanAction.lean`: Mackey functors on finite `G`-sets and additive functors on `Ω(G)`
  (IV pp. 277–278): `M(∅) = 0` and the decomposition `x = i_* i^* x + j_* j^* x` along a
  coproduct; the action `MackeyFunctor.spanAct` of spans, `S ←α Y →β T` acting as `α_* β^*`
  (`spanAct_classOver`, by induction over the orbits of `Y`), compatible with composition
  (`spanAct_spanComp`); the functors `MackeyFunctor.toBurnside` and `BurnsideCat.toMackey`.
* `Mackey/BurnsideGreen.lean`: IV (8.10)–(8.13): the universal Green functor `burnsideGreen G`,
  `S ↦ A(G; S)`; `δ : A(G; S) → End_Ω(S)` (`BurnsideCat.deltaRingHom`); every Mackey functor is a
  module over it (`MackeyFunctor.burnsideModule`); for a Green functor `U` the maps
  `h_S[f : X → S] = f_*(1)` (`GreenFunctor.unitMap`), ring homomorphisms natural for push-forwards
  and pullbacks.
* `Mackey/InductionSets.lean`: IV (9.1), (9.2), (9.6): the induction and restriction maps of an
  induction system `(G/H_j)_j` (`MackeyFunctor.systemInduction`, `systemRestriction`, projective
  and injective systems); the induction map `⊕_{(H) ∈ E} M(G/H) → M(G/G)`
  of a finite set of conjugacy classes (`MackeyFunctor.inductionMap`), induction sets and their
  order (`InductionLE`); push-forward from a `G`-set with bounded isotropy
  (`range_push_le_range_inductionMap`); common refinements of induction sets of a Green functor
  and the defect set (`GreenFunctor.existsUnique_defectSet`).
* `Mackey/Hyperelementary.lean`: IV (9.9)–(9.12): the ring `U(S)` of a Green functor
  (`GreenFunctor.ring`); (9.9) for `A(G; −)` (`BurnsideOver.exists_intCast_eq_add_sum_push`);
  (9.10) (`GreenFunctor.exists_zsmul_eq_sum_push`); `p`-hyperelementary subgroups and (9.11)
  (`isPHyperelementary_of_primeIdeal_eq`); the Hyperelementary Induction Theorem
  (`GreenFunctor.hyperelementary_induction`).
* `LinAlg/EquivariantIsomorphismHomotopy.lean`: II (6.1), two equivariant isomorphisms of
  finite-dimensional complex representations of any monoid are homotopic through equivariant
  isomorphisms (`exists_equivariant_linearEquiv_homotopy`), by a path in `ℂ` avoiding the roots
  of `z ↦ det(1 + z(f₀⁻¹ f₁ - 1))`.
* `TransformationGroups/NeighborhoodRetractEmbedding.lean`: II (8.6) for compact `G`: a `G`-ENR
  (`IsOrthogonalNeighborhoodRetract`) is locally compact, its embedded images are locally closed,
  and its image under any equivariant embedding into an orthogonal representation is an
  equivariant retract of an invariant open neighbourhood
  (`exists_equivariant_retraction_of_isOrthogonalNeighborhoodRetract`).

The audits are `Audit/Mackey.lean`, `Audit/EquivariantIsomorphismHomotopy.lean` and
`Audit/NeighborhoodRetractEmbedding.lean`.

## Functorial additive invariants (T. tom Dieck, *Transformation Groups*, IV (1.28)–(1.33))

Lück's functorial additive invariants (the book package `books/transformation-groups` states
them by the book's numbering). Namespace `TopComb`. Checked in `Audit/AdditiveInvariant.lean`.

* `AdditiveInvariant/Basic.lean`: small categories with an additive structure (`AdditiveStructure`:
  homotopy, homotopy equivalences, distinguished pushout squares, an empty object); functorial
  additive invariants and additive invariants, universality; the invariant `B(P)` of a terminal
  object (`isUniversal_toAdditiveInvariant`, (1.30)); the Grothendieck construction
  (`AdditiveStructure.universal`, `isUniversal_universal`, (1.31)); invariants pulled back along
  structure-preserving functors and the restriction formula (`exists_unique_restriction`); the
  natural pairing `U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)` of a bifunctor (`exists_unique_pairing`, (1.32),
  (1.33)).
* `AdditiveInvariant/GSpaces.lean`: `G`-spaces for a topological group `G` (`GSpaceCat`),
  `G`-homotopy, `G`-homotopy equivalences, `G`-cofibrations; admissible full subcategories of
  (1.28) (`GSpaceCat.Admissible`) and their additive structure (1.29); a one-point object is
  terminal.

## Hausdorff and Gromov–Hausdorff distances (arXiv:2309.16648)

These modules serve the formalization of arXiv:2309.16648 (Adams, Frick, Majhi, McBride,
"Hausdorff vs Gromov–Hausdorff distances"). The Gromov–Hausdorff distance is PaperLib's
correspondence distance `Metric.correspondenceEGHDist`, with values in `[0, ∞]`.

* `GromovHausdorff/Hausdorff.lean`: `d_GH(X, Y) ≤ d_H(φ(X), ψ(Y))` for isometric embeddings `φ`,
  `ψ` into a common space (`correspondenceEGHDist_le_hausdorffEDist_range`, `_image`), in
  particular `d_GH(X, Y) ≤ d_H(X, Y)` for subsets of one space
  (`correspondenceEGHDist_le_hausdorffEDist`).
* `GromovHausdorff/ConvexHull.lean`: in a real normed space,
  `d_H(conv X, conv Y) ≤ d_H(X, Y)` (`hausdorffEDist_convexHull_le`).
* `GromovHausdorff/CechInterleaving.lean`: for `X ⊆ Z` with `r > 2 d_GH(X, Z)`, simplicial maps
  `Č(Z; ε) → Č(X; r + ε) → Č(Z; 3r + 2ε)` between ambient Čech complexes whose composite is
  contiguous to the inclusion (`exists_cech_interleaving_of_correspondenceEGHDist_lt`; Lemma 2.1
  of the paper, for pseudometric spaces).
* `Manifold/OpenSubset.lean`: a proper open subset of a connected Hausdorff manifold modelled on
  `ℝⁿ` has no compact connected component, so its singular homology vanishes in all degrees
  `k ≥ n`, with any coefficients (`isZero_singularHomology_opens_of_ne_univ`, from TauCeti's
  vanishing theorem for noncompact manifolds); this gives Lemma 2.5 of the paper.
* `Circle/Arcs.lean` (namespace `TopComb.AddCircle`): distances on `AddCircle p` through lifts to
  `ℝ`, contractibility of finite intersections of balls of radius at most `p / 4`
  (`contractibleSpace_iInter_ball`), and `VR(X; r) = Č(X; r/2)` for `X ⊆ AddCircle p` and
  `0 < r < p / 3` (`vietorisRipsComplex_eq_cechComplex`; Lemma 4.4 of the paper).
* `Circle/Homology.lean`: for the circle `S¹ = AddCircle (2 * π)`, `H₁(S¹; R) ≠ 0` for a
  nontrivial ring `R` (`AddCircle.not_isZero_singularHomology_one`), and `H₁(U; N) = 0` for a
  proper open subset `U` of `S¹` (`AddCircle.isZero_singularHomology_one_of_isOpen_ne_univ`).

These modules depend on Mathlib, TauCeti and the PaperLib modules
`Topology/MetricSpace/Correspondence.lean` and
`AlgebraicTopology/SimplicialComplex/{MetricComplex,NerveTheorem}.lean`.
`Audit/GromovHausdorff.lean` guards the transitive axioms of their public results. The application
is [`papers/2309.16648`](../papers/2309.16648/README.md).

## Riemannian convexity and the mod-2 fundamental class (arXiv:2309.16648)

These modules serve the Riemannian part of arXiv:2309.16648 (Theorems 1 and 3). The Riemannian
setting is Mathlib's `IsRiemannianManifold` (the metric is the Riemannian distance) with TauCeti's
geodesics and exponential map.

* `Riemannian/KarcherComparison.lean`, `Riemannian/KarcherMidpoint.lean`: strict midpoint
  convexity of the squared Riemannian distance in a convex normal ball below the spherical
  half-radius (spherical hinge comparison at the midpoint, convexity of `cos √x` on `[0, π²]`),
  and under nonpositive sectional curvature. Used by `papers/1706.04876` (Section 4, Karcher
  means); `Audit/KarcherComparison.lean`.
* `Riemannian/Convexity.lean`: metric segments `IsMetricSegment` (curves `[0, 1] → M` with
  `dist (γ s) (γ t) = |s - t| · dist x y`, the minimizing geodesic segments), geodesic convexity
  `GeodesicallyConvex` (a unique segment of the ambient space, lying in the set) and the convexity
  radius `convexityRadius M : ℝ≥0∞` (Definition 2.2 of the paper), for any pseudometric space;
  intersections of geodesically convex sets (`GeodesicallyConvex.biInter`) and convexity of balls
  of radius `0 < s < ρ(M)` (`geodesicallyConvex_ball_of_lt_convexityRadius`). It imports no
  Riemannian geometry.
* `Riemannian/ConvexContractible.lean`: on a complete Riemannian manifold, minimizing radial
  geodesics are metric segments (`isMetricSegment_riemannianExp_smul`, `exists_isMetricSegment`),
  metric segments are smooth inside (`IsMetricSegment.contMDiffAt`), a nonempty bounded
  geodesically convex set is contractible (`GeodesicallyConvex.contractibleSpace`), and nonempty
  finite intersections of balls of radius `0 < s < ρ(M)` are contractible
  (`contractibleSpace_biInter_ball`), so these balls form good covers.
* `Manifold/FundamentalClassModTwo.lean`: for a compact connected Hausdorff space modelled on a
  real normed space of dimension `n`, `Hₙ(M; ℤ/2) ≅ ℤ/2` without orientability
  (`singularHomologyZModTwoEquiv`, `exists_ne_zero_singularHomology_zmod_two`,
  `not_isZero_singularHomology_zmod_two`), from TauCeti's description of top homology by
  transport-invariant local classes; `chartedSpaceOfBoundaryless` passes from a boundaryless model
  with corners to charts in the vector space.
* `GromovHausdorff/FillingRadius.lean`: the Kuratowski embedding `kuratowskiLinfty` of a compact
  metric space `M` into `ℓ^∞(M)` (an isometry), the union `fillingNbhd M r` of the balls of
  radius `r` around its image, and Gromov's filling radius `fillingRadius M n : ℝ≥0∞` with `ℤ/2`
  coefficients (the infimum of the `r > 0` for which `Hₙ(M) → Hₙ(U_r)` is not injective);
  `injective_of_lt_fillingRadius`, and `exists_dist_kuratowskiLinfty_lt`, which says that
  `VR(M; 2r)` lies in the Čech complex of the image at scale `r`.

`Audit/Riemannian.lean` (the two `Riemannian/` modules) and `Audit/GromovHausdorff.lean` (the
other two) guard the transitive axioms of their main results.

## Dekster's Jung theorem on Riemannian manifolds (arXiv:2309.16648, Theorem 7.1)

`Riemannian/Jung/` proves Theorem 7.1 of arXiv:2309.16648 (after B. V. Dekster) for a compact
Riemannian manifold (Mathlib's `IsRiemannianManifold`, TauCeti's exponential map) from TauCeti's
Rauch comparison theorem, for sectional curvature `K ≤ κ` with `κ < 0`, `κ = 0` and `κ > 0`, in the
printed forms and in the squared and chord forms used by Lemma 7.3 of the paper.

* `Circumradius.lean`: `radiusAt A m = sup_{a ∈ A} d(a, m)`, the circumradius `circumradius A`
  and circumcenters `IsCircumcenter` in a metric space; existence in a compact (or proper) space,
  and approximation of the circumradius of a compact set by finite subsets
  (`exists_finite_lt_circumradius`), so that bounds `f(R(A')) ≤ b` for the finite subsets pass to
  the set for continuous monotone `f` (`le_of_forall_finite_circumradius_le`).
* `Euclidean.lean`: Jung's lemma (`exists_finrank_mul_inner_le_of_zero_mem_convexHull`: vectors of
  norm `R` with `0` in their convex hull have a pair with `n ⟪u, v⟫ ≤ -R²`), the circumcenter
  condition in an inner product space, the classical Jung theorem `euclidean_jung` and uniqueness
  of Euclidean circumcenters (`isCircumcenter_unique`).
* `Rauch.lean`: the hypothesis `SectionalCurvatureLE I M κ` (sectional curvature of the
  Levi-Civita connection at most `κ` on linearly independent pairs) and the lower bounds for
  `d(exp_p)_v` it gives (`model_le_norm_sq_mfderiv_riemannianExp`,
  `injective_mfderiv_riemannianExp`).
* `NormalBall.lean`: a tangent ball of radius `s` on which minimizers are unique and `d exp` is
  injective is a normal domain (`isNormalDomain_ball_of_unique`).
* `FirstVariation.lean`: the first variation inequality
  (`eventually_dist_riemannianExp_smul_lt`) and the circumcenter condition on a manifold
  (`zero_mem_convexHull_of_isCircumcenter`).
* `Hinge.lean`: the hinge comparison through a normal domain (`norm_sub_le_of_hinge`,
  `norm_sub_le_of_hinge_id`).
* `Dekster.lean`: `dekster_jung_nonpos` (`2 (n + 1) R(A)² ≤ n diam(A)²` for `K ≤ 0` and
  `diam A < ρ(M)`) and `dekster_jung_nonpos_sqrt` (the printed form).
* `ModelSpace.lean`: the model space of constant curvature `K` in geodesic polar coordinates on an
  inner product space `V`: the model metric `modelNormSq`, the law of cosines `modelCos` (spherical
  for `K > 0`, hyperbolic for `K < 0`) and its value for two vectors of norm `R`
  (`modelCos_of_norm_eq`), the Cauchy–Schwarz inequality for the quadric `c² + K ‖X‖² = 1`
  (`sq_modelForm_le`, reversed for `K < 0`), and the comparison of distance and length: a curve in
  `V \ {0}` of model speed at most `ℓ` on `[0, 1]` has `arccos(modelCos K v₀ v₁) ≤ √K ℓ` for
  `K > 0` (`arccos_modelCos_le`) and `arcosh(modelCos K v₀ v₁) ≤ √(-K) ℓ` for `K < 0`
  (`arcosh_modelCos_le`); the laws of cosines in the form of Jung's bound
  (`two_mul_arcsin_le_arccos_modelCos`, `two_mul_arsinh_le_arcosh_modelCos`).
* `ModelHinge.lean`: the hinge comparison against the model spaces: the lift `log_c(exp_a(t u))`
  of a geodesic through a normal domain has model speed at most `‖u‖` under `K ≤ κ`
  (`exists_modelCurve_of_hinge`), hence `arccos(modelCos κ v_a v_b) ≤ √κ d(a, b)` for `κ > 0`
  (`arccos_modelCos_le_of_hinge`) and `arcosh(modelCos κ v_a v_b) ≤ √(-κ) d(a, b)` for `κ < 0`
  (`arcosh_modelCos_le_of_hinge`).
* `DeksterModel.lean`: `dekster_jung_neg` (`diam A ≥ (2/√(-κ)) arsinh(√((n+1)/(2n))
  sinh(√(-κ) R(A)))` for `K ≤ κ < 0` and `diam A < ρ(M)`) and `dekster_jung_pos_arcsin`
  (`diam A ≥ (2/√κ) arcsin(√((n+1)/(2n)) sin(√κ R(A)))` for `K ≤ κ`, `κ > 0`, `diam A < ρ(M)` and
  `R(A) ≤ π/(2√κ)`), through the hinge at a circumcenter of a finite set
  (`exists_hinge_of_finite`).
* `DeksterPos.lean`: the chord form `dekster_jung_pos` (`2 (n + 1) sin²(√κ R(A)) ≤ n κ diam(A)²`
  for `K ≤ κ`, `κ > 0`, `diam A < ρ(M)` and `R(A) ≤ π/(2√κ)`), from `dekster_jung_pos_arcsin` and
  `sin x ≤ x`, as in the proof of Lemma 7.3 of the paper.

`Audit/Riemannian.lean` and `Audit/JungModel.lean` (the three model-space modules) guard the
transitive axioms of their main results.


## The flat torus (arXiv:2309.16648, Example 7.5)

`Riemannian/FlatTorus.lean` (namespace `TopComb.FlatTorus`) builds the flat torus
`Tⁿ = S¹ × ⋯ × S¹` (circles of circumference `2π`) as a closed Riemannian manifold in the setting
of `Riemannian/`: `FlatTorus n` is the quotient of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`) by the
lattice `2π ℤⁿ` (`lattice n`), with TauCeti's quotient manifold structure, the Riemannian metric
descended from the Euclidean metric (`flatMetric`, by TauCeti's
`Bundle.ContMDiffRiemannianMetric.descend`) and its Riemannian distance as metric
(`TauCeti.MetricSpace.ofRiemannianMetric`), so `IsRiemannianManifold`, `CompactSpace` and
`ConnectedSpace` hold.

* The projection `mk : ℝⁿ → Tⁿ` is a local Riemannian isometry (`isLocalRiemannianIsometry_mk`).
  It intertwines the exponential maps, so every distance `d(x̄, q)` is the length of a lift
  (`exists_mk_add_eq`), and the distance is the quotient distance
  `d(x̄, ȳ) = min_{l ∈ 2π ℤⁿ} ‖x - y + l‖` (`dist_mk_mk`); up to `π` the projection is isometric
  (`dist_mk_eq`).
* Metric segments (`IsMetricSegment`) of length `< π` are the projections of Euclidean segments
  (`isMetricSegment_mk`, `eq_of_isMetricSegment`); balls of radius `≤ π/2` are geodesically
  convex (`geodesicallyConvex_ball`), and `ρ(Tⁿ) = π/2` for `n ≥ 1` (`convexityRadius_eq`).
* The sectional curvatures are `0` (`sectionalCurvature_eq_zero`, `sectionalCurvatureLE_zero`),
  by TauCeti's naturality of curvature under local isometries.

`Audit/FlatTorus.lean` guards the transitive axioms of its main results.
## Embedding spaces and chirality (arXiv:2010.11996)

`Embedding/` contains compact-open embedding and almost-embedding spaces with the involution
that reverses the first `ℓ` target coordinates. Its declarations are in `TopComb.Embedding`.
Topological embeddings are represented by `Topology.IsEmbedding`; on the realization of a finite
complex this is equivalent to injectivity. The disjoint-support definition of almost-embedding
is equivalent to the condition on pairs of disjoint faces.

| Content | Main declarations | File |
| --- | --- | --- |
| Embedding spaces and equivariant families | `Emb`, `AEmb`, `embFlip`, `aembFlip`, `coindexGE_emb_iff`, `coindexGE_aemb_iff` | `Embedding/Spaces.lean` |
| Disjoint-face characterization | `mem_aemb_iff_disjoint_faces` | `Embedding/Faces.lean` |
| Polynomial and complex-polynomial bilinear maps | `Nonsingular`, `exists_nonsingular_polynomial`, `exists_nonsingular_complex` | `Embedding/Bilinear.lean` |
| Restrictions, exchanged factors and direct sums of nonsingular bilinear maps | `exists_nonsingular_mono`, `exists_nonsingular_flip`, `exists_nonsingular_sum`, `exists_nonsingular_mul` | `Embedding/BilinearSum.lean` |
| Hurwitz–Radon bilinear constructions | `exists_nonsingular_radonHurwitz`, `exists_nonsingular_complex_multiple`, `exists_nonsingular_quaternion_multiple`, `exists_nonsingular_octonion_multiple` | `Embedding/HurwitzRadon.lean` |
| Skew-linear and dimension lower bounds; monotonicity in `d` | `coindexGE_emb_of_skewLinear`, `coindexGE_emb_of_bilinear`, `coindexGE_emb_of_dimension`, `coindexGE_aemb_of_bilinear`, `coindexGE_aemb_mono` | `Embedding/Lower.lean` |
| Configuration-space upper bounds | `not_coindexGE_emb_of_configuration`, `not_coindexGE_aemb_of_configuration` | `Embedding/Upper.lean` |
| Constraint maps from colorings of `kneserGraph K.nonfaces` | `nonfacePolynomial`, `exists_constraint_map` | `Embedding/Constraint.lean` |
| Mixed-action coindex obstructions | `exists_equivariant_extension`, `aemb_coindex_obstruction`, `aemb_coindex_obstruction_of_coloring` | `Embedding/TestMap.lean` |
| Skeletons and joins of three-point sets | `skeleton_kneser_colorable`, `threeJoin_kneser_colorable`, `threeJoin_eq_rainbowComplex`, `skeletonEmbedding_isEmbedding`, `threeJoinEmbedding_isEmbedding` | `Embedding/Complexes.lean` |
| Explicit projective-plane complexes | `rp2Six`, `cp2Nine`, `rp2Six_nonfaces_colorable_one`, `cp2Nine_nonfaces_colorable_one`, `rp2Six_disjoint_card`, `cp2Nine_disjoint_card` | `Embedding/ProjectiveComplexes.lean` |
| Almost-embeddings and embeddings on the stretched moment curve | `momentCurveMap`, `momentCurveMap_eq_of_card_le`, `momentCurveMap_mem_aemb`, `momentCurveMap_isEmbedding` | `Embedding/MomentCurve.lean` |
| Monotonicity of `Emb` in `d`; precomposition with embeddings, injections and maps that separate disjoint faces; fixed points of the reflection | `coindexGE_emb_mono`, `coindexGE_emb_of_isEmbedding`, `coindexGE_aemb_of_injective`, `coindexGE_aemb_of_disjoint`, `ne_of_disjoint_of_injective`, `embFlip_fixedPoint_iff` | `Embedding/Transfer.lean` |
| Embeddings `ℝP² → ℝ⁴` and `ℂP² → ℝ⁸` | `rp2Veronese`, `rp2Embedding`, `rp2Embedding_isEmbedding`, `cp2Hermitian`, `cp2Embedding`, `cp2Embedding_isEmbedding` | `Embedding/ProjectivePlanes.lean` |
| Embedding `ℂP² → ℝ⁷` (stereographic projection of `cp2Embedding`) | `cp2Hermitian_quadric`, `cp2Stereo`, `cp2Stereo_injOn`, `cp2Embedding7`, `cp2Embedding7_injective`, `cp2Embedding7_isEmbedding` | `Embedding/ProjectivePlaneSeven.lean` |
| Homeomorphism of the six-vertex complex `rp2Six` with `ℝP²` (radial projection of a perturbed icosahedron): continuous injection, surjection, homeomorphism | `hemiIcosahedronMap`, `hemiIcosahedronMap_injective`, `hemiIcosahedronMap_surjective`, `hemiIcosahedronHomeomorph` | `Embedding/HemiIcosahedron.lean` |
| Continuous map from the nine-vertex complex `cp2Nine` to `ℂP²`, adapted to the decomposition of Kühnel and Banchoff, that sends points with disjoint supports to different points; not shown to be injective (solid tori `[1 : u : w]` and cones over the special vertices) | `KuehnelBanchoff.u_cocycle`, `KuehnelBanchoff.u_ne_of_disjoint`, `KuehnelBanchoff.kuehnelBanchoffMap`, `KuehnelBanchoff.kuehnelBanchoffMap_ne` | `Embedding/KuehnelBanchoff/` |
| Complexes on `n + 2` vertices with no face containing `1, …, n+1` (for instance faces of at most `n` vertices) embed into `ℝ^n` | `differenceMap`, `differenceMap_isEmbedding`, `exists_isEmbedding_of_card_le` | `Embedding/Schlegel.lean` |
| Two-point configuration spaces; coindex and height of manifolds; Hopf obstruction for embedding spaces | `Config2`, `coindexGE_config2_of_chartedSpace`, `heightGE_config2_of_chartedSpace`, `not_coindexGE_emb_of_heightGE` | `Embedding/Configuration.lean` |
| Spaces of `C¹` immersions with the compact-open topology on differentials | `IsImm`, `Imm`, `immFlip`, `continuous_immFlip`, `exists_skewLinear_of_coindexGE_imm`, `coindexGE_imm_of_skewLinear` | `Embedding/Immersion.lean` |

The Kneser graph of nonfaces is `TopComb.kneserGraph` of `TopComb.Cx.nonfaces`, from `Kneser/`.
The constraint map uses one weight coordinate and one coordinate for each nonface color class.
For a class `C`, the polynomial `Σ s ∈ C, ∏ v ∈ s, x_v` detects whether a nonnegative
barycentric vector contains a nonface of that color. The intersection property of each color class
ensures that two disjoint supports cannot both have a positive value. The mixed obstruction then
applies `ramos_mixed` to an equivariant extension of the family of maps. Unlike
`exists_kgConstraint` (`Kneser/Sarkaria.lean`), the polynomials need no normalization by the join
weights.

`Index/Joined.lean` supplies `coindexGE_one_iff`, identifying coindex at least one with a path
from some point to its image under a continuous involution (its "if" direction is
`ConnectedCover.next` for `n = 0`); it is in namespace `TopComb`.

The homeomorphism `hemiIcosahedronHomeomorph` gives `|Z(K₆ ∖ C₅)| ≅ ℝP²` in `papers/2210.11316`
(§1 of arXiv:2210.11316).

`Audit/Embedding.lean` checks the principal statements and their transitive axioms. The package
`papers/2010.11996` contains their numbered paper formulations and exact coindex corollaries.

## Coupled embeddability (arXiv:2107.09816)

`Coupled/` (namespace `TopComb.Coupled`) treats coupled embeddings and coupled almost-embeddings
through rectangular differences. For a map `f` on a product, the rectangular difference
`f(x₁,y₁) + f(x₂,y₂) - f(x₁,y₂) - f(x₂,y₁)` is required to be nonzero whenever both coordinate
pairs are distinct. For finite
complexes, coupled almost-embeddings impose this condition on pairs with disjoint barycentric
supports in each factor, and for a complex with a sphere on disjoint supports and distinct sphere
points.

| Content | Main declarations | File |
| --- | --- | --- |
| Rectangular differences and coupled embeddability | `rectangularDifference`, `IsCoupledEmbedding`, `IsCoupledAlmostEmbedding`, `CoupledEmbeddable`, `CoupledAlmostEmbeddable`, `IsCoupledEmbedding.injective_sub_left` | `Coupled/Basic.lean` |
| Axis-aligned parallelograms of a decomposition `V = A ⊕ B` | `IsAxisAlignedParallelogram`, `IsAxisAlignedParallelogram.rectangularDifference_eq_zero`, `IsDecompositionCoupledEmbedding`, `CoupledEmbeddable.exists_decomposition` | `Coupled/Basic.lean` |
| Nonsingular bilinear constructions; universal upper bound `2p+2q+1` | `isCoupledEmbedding_bilinear_iff`, `coupledEmbeddable_of_nonsingular`, `coupledAlmostEmbeddable_of_nonsingular`, `coupledEmbeddable_polynomial`, `coupledEmbeddable_of_face_card_le` | `Coupled/Constructions.lean` |
| Biskew maps and configuration spaces | `IsBiskew`, `coupledZ2Embeddable_iff`, `exists_configuration_difference`, `biskew_of_configuration_coindices` | `Coupled/Biskew.lean` |
| Obstructions from two nonface colorings | `exists_rectangular_testMap`, `exists_discrete_parallelogram_of_coloring`, `not_coupledAlmostEmbeddable_of_coloring` | `Coupled/TestMap.lean` |
| Embedding-space coindex and sphere factors | `coindexGE_emb_of_coupled`, `coindexGE_aemb_of_coupled`, `coupledAlmostEmbeddableSphere_of_nonsingular`, `not_coupledAlmostEmbeddableSphere_of_coloring` | `Coupled/Coindex.lean` |

Every axis-aligned parallelogram of a decomposition `V = A ⊕ B` satisfies the parallelogram
equation, but a flat parallelogram satisfies the equation without such a decomposition. So
excluding the equation is the stronger condition: `IsCoupledEmbedding` implies
`IsDecompositionCoupledEmbedding`, and existence results carry over.

The two-complex obstruction extends a map on the product of the realizations to the product of
the ambient coordinate spaces (Tietze). Each deleted-join factor supplies a nonface constraint
`exists_constraint_map`, and the rows of the deleted-join points are scaled by `2`. Ramos's
mixed-character zero theorem `ramos_mixed` then gives two pairs of disjoint-support points whose
four images satisfy the parallelogram equation. Antipodal differences in a sphere factor turn a
coupled embedding into an equivariant family of embeddings (`coindexGE_emb_of_coupled`, for
compact Hausdorff sources) or of almost-embeddings.

[`Manifold/Multijet/`](TopComb/Manifold/Multijet/) (namespace `TopComb.Multijet`) treats
finite tuples of distinct moving points on a smooth manifold. The graph of the tuple of
evaluations is generically transverse to a smooth map into the product
(`generic_graphTransverse`). The test is open for a compact test manifold. The statements
hold for the weak and strong Whitney topologies, and `ResidualGδ` gives an exact countable
intersection of open dense sets. The Baire theorems `baireSpace_smoothMaps_weak` and
`baireSpace_smoothMaps_strong` give density on σ-compact sources with Banach target.

For any surjective linear map on the tuples, `generic_testMap` gives regular zeros after
subtracting a smooth reference map. Compactly supported bumps realize translations locally,
so Sard's theorem applies on each piece of a countable compact cover. Joint continuity of
the first derivatives in charts gives openness of the tests on these pieces.
`isEmbeddedOfDimension_regular_zero` gives the dimension of the resulting submanifold,
and `range_mfderiv_regular_zero` identifies its tangent image with the differential's
kernel. [`Audit/Multijet.lean`](Audit/Multijet.lean) checks these results.

`Manifold/ProductCharts.lean` (namespace `TopComb`) serves Proposition 3.9 of the paper on
products of smooth manifolds. For maps on `M × N`, with `M` and `N` modelled on normed spaces
through `𝓘(𝕜, E)` and `𝓘(𝕜, F)`, it shows that the coordinate expression
`z ↦ f (e.symm z.1, e'.symm z.2)` in charts `e`, `e'` of the maximal atlases is `C^n`
(`contDiffAt_comp_prod_symm_of_mem_maximalAtlas`), and that the mixed second derivative of
`g ∘ (α × β)` on `(u, 0)`, `(0, v)` is that of `g` on `(Dα u, 0)`, `(0, Dβ v)`
(`fderiv_fderiv_prodMap_apply`). With TauCeti's transition-map lemmas
(`contDiffAt_symm_trans_of_mem_maximalAtlas`, `exists_hasFDerivAt_symm_trans`) these make coupled
nonsingularity independent of the product chart.

`Audit/Coupled.lean` checks these results and guards their transitive axioms, and
`Audit/ProductCharts.lean` those of `Manifold/ProductCharts.lean`. The package
`papers/2107.09816` contains their numbered paper formulations and the exact dimensions of
Theorem 1.9 and Corollary 4.9.

## Gluing, stable equivalences and nerve complexes of circular arcs (arXiv:1410.4336)

`TopComb/Nerve/` (namespace `TopComb.Nerve`, the circular complexes in `TopComb.Nerve.Circular`)
determines homotopy types of finite simplicial complexes by combinatorial means: gluing along
contractible subcomplexes, removing vertices with contractible links, the simplicial suspension
`K ∗ S⁰`, the fiber lemma for simplicial maps with contractible preimages, and two models, the
boundary of the cross-polytope (a sphere) and points joined with it (a wedge of spheres). The
polyhedron of a precomplex `P` on `ι` is `Poly P`, its polyhedron in the weak realization of the
full simplex on `ι` (`Nerve/Polyhedron.lean`). Results are stated as stable equivalences:
`StablyEquiv P Q` says that `Poly (P ∗ L) ≃ Poly (Q ∗ L)` for every finite `L`, and `L = ⊥` gives
`Poly P ≃ Poly Q` (`StablyEquiv.nonempty_homotopyEquiv`). Stable equivalences survive joins and
suspensions, so iterated suspensions need no topological suspension functor.

| Result | Lean name | File |
|---|---|---|
| Gluing lemma: if `N` and `M ⊓ N` are contractible, the inclusion `M → M ⊔ N` is a homotopy equivalence; the inclusion `\|P\| ↪ \|Q\|` for `P ≤ Q` | `exists_homotopyEquiv_inclusion_sup`, `polyInclusion`, `isInclusion_polyInclusion` | `Nerve/Gluing.lean` |
| Removing a vertex with contractible link; dominated vertices | `exists_homotopyEquiv_deletion_of_contractible_link`, `contractibleSpace_of_deletion_dominated` | `Nerve/Gluing.lean` |
| A join with a contractible complex is contractible | `contractibleSpace_poly_join` | `Nerve/Gluing.lean` |
| Stable equivalence: joins, suspension `Σ P = P ∗ S⁰`, gluing | `StablyEquiv`, `StablyEquiv.join`, `StablyEquiv.suspension`, `stablyEquiv_sup` | `Nerve/Stable.lean` |
| arXiv:1410.4336, Lemma 3.4 (arXiv:1007.0418, Lemma 3.3): a union of two contractible subcomplexes is `Σ(K₁ ∩ K₂)`; stable form | `nonempty_homotopyEquiv_suspension_inf`, `stablyEquiv_suspension_inf` | `Nerve/TwoCones.lean` |
| The boundary of the `(d+1)`-dimensional cross-polytope is `S^d` | `crossBoundary`, `nonempty_homeomorph_crossBoundary` | `Nerve/Models.lean` |
| `m ≥ 1` points joined with `∂(j`-cross-polytope`)` are `⋁^{m-1} S^j` (a shelling and Kozlov's theorem) | `pointsJoinCross`, `nonempty_homotopyEquiv_pointsJoinCross` | `Nerve/Wedge.lean` |
| Fiber lemma for a monotone map from an arbitrary poset to a finite poset (McCord, Quillen; arXiv:1005.0538, Theorem 1.1); the inclusion of `Q` into the mapping cylinder has the retraction `x ↦ f x` as homotopy inverse (Quillen's monotone homotopy lemma) | `exists_homotopyEquiv_orderComplexMap` | `Nerve/FiberLemma.lean`, `Nerve/MappingCylinder.lean` |
| Simplicial fiber lemma: if the preimage of every closed simplex is contractible, `|φ|` is a homotopy equivalence (arXiv:1005.0538, Theorem 4.2, homotopy part); stable form | `exists_homotopyEquiv_realizationMap_of_contractible_preimage`, `nonempty_homotopyEquiv_of_contractible_preimage`, `stablyEquiv_of_contractible_preimage` | `Nerve/FiberLemma.lean` |
| Order complexes: the order complex of an ordinal sum `α ⊕ₗ β` is the join; a poset with an element above all others, or with a zigzag `id ≤ f₁ ≥ f₂ ≤ const` of monotone self-maps, has a contractible order complex; inverse antitone maps induce inverse maps of realizations | `orderComplex_sumLex`, `contractibleSpace_realization_orderComplex_of_forall_le`, `contractibleSpace_realization_orderComplex_of_zigzag'`, `realizationMap_orderComplexMapOfAntitone_comp` | `Nerve/OrderComplex.lean` |
| Neighbourhood complexes (L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25 (1978); Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 5.9.4): `N(G)`, the nonempty vertex sets with a common neighbour (namespace `TopComb.NeighborhoodComplex`); if `N(G)` is `(m - 1)`-connected then `χ(G) ≥ m + 2` (the box complex `B₀(G)` is then `m`-connected, by the fiber lemma for the map of its face poset to `{L, R} ⊕ Q`, `Q` the faces on both shores, and for the left shore `Q → N(G)`); `N(KG(n, k))` is `(n - 2k - 1)`-connected for `k ≥ 1` (the union of the sets of a face maps onto the subsets with `k` to `n - k` elements, with cones as fibers); Kneser's conjecture `χ(KG(n, k)) ≥ n - 2k + 2` (the exact value is `SimpleGraph.chromaticNumber_kneserGraph_fin`); the coordinate model of a reflexive flag complex is homeomorphic to its realization | `neighborhoodPre`, `NeighborhoodComplex.natCast_le_chromaticNumber`, `NeighborhoodComplex.connGE_points`, `NeighborhoodComplex.connGE_kneser`, `NeighborhoodComplex.chromaticNumber_kneser_ge`, `FlagComplex.pointsHomeomorph` | `Nerve/NeighborhoodComplex.lean` |
| Nerve lemma: a precomplex, possibly with infinitely many faces, covered by finitely many nonempty subcomplexes whose nonempty intersections are contractible is homotopy equivalent to the nerve of the cover (homotopy part of Theorem 4.3 of arXiv:1005.0538; Björner, Theorem 10.6; arXiv:1410.4336, Theorem 2.2); the case of finitely many faces | `nonempty_homotopyEquiv_nerve_of_finite_cover`, `nonempty_homotopyEquiv_nerve`, `nonempty_homotopyEquiv_realization_nerve` | `Nerve/NerveLemma.lean` |
| arXiv:1410.4336, Definition 3.2 and the regimes after it: `N(n, k)`; `N(n, 0)` is `n` points, `N(n, k)` is a simplex for `k ≥ n - 1` and `N(n, n - 2) = ∂Δⁿ⁻¹`; `N(n, k) ≃ S¹` for `1 ≤ k < n/2` (with a stable form) | `Circular.nerveComplex`, `Circular.nervePre_zero`, `Circular.nervePre_eq_simplex`, `Circular.nervePre_eq_simplexBoundary`, `Circular.nonempty_homotopyEquiv_nerveComplex_circle`, `Circular.stablyEquiv_nerveComplex_crossBoundary_two` | `Nerve/Circular/Basic.lean`, `Nerve/Circular/HomotopyType.lean`, `Nerve/Circular/Suspension.lean`, `Nerve/Circular/Circle.lean` |
| arXiv:1410.4336, Proposition 3.5: `N(n, k) ≃ Σ² N(k, 2k - n)` for `n/2 ≤ k < n`; stable form | `Circular.nonempty_homotopyEquiv_nerveComplex_suspension_suspension`, `Circular.stablyEquiv_nerveComplex_suspension_suspension` | `Nerve/Circular/Suspension.lean` |
| arXiv:1410.4336, Theorem 3.6: `N(n, k) ≃ S^{2l+1}` or `⋁^{n-k-1} S^{2l}`; stable forms; every `k < n` lies in a regime | `Circular.nonempty_homotopyEquiv_nerveComplex_odd`, `Circular.nonempty_homotopyEquiv_nerveComplex_even`, `Circular.stablyEquiv_nerveComplex_odd`, `Circular.stablyEquiv_nerveComplex_even`, `Circular.exists_regime` | `Nerve/Circular/HomotopyType.lean` |
| arXiv:1410.4336, Definition 8.1: `N̄(n, k)`, the clique complex of the `1`-skeleton of `N(n, k)` | `Circular.cliqueComplex`, `Circular.mem_cliqueComplex`, `Circular.cyclePower_adj_iff` | `Nerve/Circular/Clique.lean` |
| arXiv:1410.4336, Theorem 8.5: `i ↦ i mod n` is a simplicial, surjective homotopy equivalence `N̄(n + k, k) → N(n, k)` (each preimage of a face is a cone; the simplicial fiber lemma); stable form | `Circular.modMap`, `Circular.modSimplicialMap`, `Circular.exists_image_modMap_eq`, `Circular.isCone_fullSub_modMap`, `Circular.exists_homotopyEquiv_modMap`, `Circular.stablyEquiv_cliquePre_add` | `Nerve/Circular/Clique.lean` |
| arXiv:1410.4336, Theorem 8.2 (Adamaszek): for `2k < n`, `N̄(n, k) ≃ S^{2l+1}` or `⋁^{n-2k-1} S^{2l}`, from Theorems 8.5 and 3.6; stable forms | `Circular.nonempty_homotopyEquiv_cliqueComplex_odd`, `Circular.nonempty_homotopyEquiv_cliqueComplex_even`, `Circular.stablyEquiv_cliqueComplex_odd`, `Circular.stablyEquiv_cliqueComplex_even` | `Nerve/Circular/Clique.lean` |
| The shift `i ↦ i + c` is a simplicial automorphism of `N̄(n, k)`; for `n = pm` the shifts by multiples of `m` give a simplicial action of `ℤ/p` (`Multiplicative (ZMod p)`), hence a continuous action on the realization; the affine extension of an equivariant vertex map is equivariant (for a linear representation) | `Circular.image_add_mem_cliqueComplex`, `Circular.shiftAut`, `Circular.shiftAction`, `Circular.isSimplicialAction_shiftAction`, `TopComb.OddMaps.affineExtension_smul` | `Nerve/Circular/Shift.lean` |
| Zeros on cliques (the finite-sample step of Theorem 1.3 of arXiv:2503.19729): for `p` prime, `2k < pm` and `l/(2l+1) < k/(pm) < (l+1)/(2l+3)`, every vertex map `F : Fin (pm) → E` with `F(i + m) = ρ(1) F(i)`, for a representation `ρ` of `ℤ/p` without nonzero fixed vectors on a space of dimension at most `2l + 1`, has `0` in the convex hull of its values on a face of `N̄(pm, k)` (Volovikov's theorem on the realization, which is `2l`-connected) | `Circular.exists_mem_cliqueComplex_zero_mem_convexHull` | `Nerve/Circular/Shift.lean` |
| The Vietoris–Rips complex of `N` evenly spaced points of `S¹` at scale `2πj/N ≤ r < 2π(j+1)/N` is `N̄(N, j)` (arXiv:1410.4336, equation (3)) | `Rips.circleSample`, `Rips.angle_samplePoint`, `Rips.vr_circleSample_eq_map` | `Rips/CircleSample.lean` |
| For even `N` in the odd regime of Theorem 8.2, that Rips complex is `2l`-connected (the finite-sample analogue of Theorem 8 of arXiv:1907.06276 (Adamaszek–Adams) used for its Theorems 1–2) | `Rips.connectedBelow_vr_circleSample` | `Rips/CircleSample.lean` |
| arXiv:1410.4336, Definitions 5.3 and 5.5: the trigonometric moment curve `γ̃_{2d}` and the homogeneous trigonometric polynomial `p_z(t) = ⟪z, γ̃_{2d}(t)⟫` of degree `d`; their space is the span of the coordinates of `γ̃_{2d}`, invariant under translation; the values at `d + 1` equally spaced nodes sum to `0`; `γ̃_{2d}` has period one | `Circle.trigMomentCurve`, `Circle.trigMomentCurve_add_nat`, `Circle.homTrigPoly`, `Circle.homTrigSpace`, `Circle.mem_homTrigSpace_iff`, `Circle.homTrigSpace_translate`, `Circle.sum_nodes_eq_zero` | `Circle/TrigPoly.lean` |
| arXiv:1410.4336, Theorem 5.6 (Gilbert–Smyth, Corollary 1): for `d ≥ 1` and `θ < d/(d+1)` some `p_z`, `z ≠ 0`, is positive on `[0, θ]`; no `p_z` is positive on `[0, d/(d+1)]`. Corollary 5.7: for `d ≥ 1` and `y − x < d/(d+1)` some `p_z`, `z ≠ 0`, is positive on `[x, y]` | `Circle.exists_homTrigPoly_pos`, `Circle.not_forall_pos_homTrigPoly`, `Circle.exists_homTrigPoly_pos_Icc` | `Circle/TrigPoly.lean` |
| arXiv:1410.4336, Theorem 5.12: a homogeneous trigonometric polynomial of degree `d` without zeros on `(x, y)` has `y − x ≤ d/(d+1)`; in particular successive roots are at most `d/(d+1)` apart | `Circle.sub_le_of_ne_zero_on_Ioo` | `Circle/TrigPoly.lean` |
| arXiv:1410.4336, Proposition 5.4 (Gale): the points `γ̃_{2d}(v/n)` have the same supporting hyperplanes as the moment-curve points `γ(u_v)`, `u_v = −cot(π(2v+1)/(2n))` (affine functions of `γ̃_{2d}` are `sin^{2d}` times polynomials of degree `≤ 2d` in `−cot`); they are `d`-neighborly, simplicial, and have `0` in the interior of their hull | `Polytope.trigCyclicPts`, `Polytope.cotParam`, `Polytope.mem_boundaryCx_trigCyclicPts_iff`, `Polytope.isExactFace_trigCyclicPts_iff`, `Polytope.isSimplicialConfig_trigCyclicPts`, `Polytope.zero_mem_interior_hull_trigCyclicPts` | `Polytope/TrigCyclic.lean` |

Definitions and conventions:

* `Σ K` is the simplicial suspension `K ∗ S⁰` (`suspension`, with `S⁰ = sphereZero` on `Bool`);
  its polyhedron is homeomorphic to the unreduced suspension, and `Σ ⊥ = S⁰`, as Lemma 3.4 of
  arXiv:1410.4336 needs when `K₁ ∩ K₂` is void.
* `N(n, k)` has vertex set `Fin n`; the arcs `[i, i + k]_n` are `Circular.cyclicInterval n i k`.
* Spheres are `Examples.Sphere d`, the unit sphere of `EuclideanSpace ℝ (Fin (d + 1))`; the wedge
  `⋁^m S^d` is the vendored `TopCat.sphereBouquet m d`, a point for `m = 0`.
* Theorem 3.6 is one statement per regime, with the inequalities `l/(l+1) < k/n < (l+1)/(l+2)`
  and `k/n = l/(l+1)` cleared of denominators, plus the arithmetic `Circular.exists_regime`. The
  statements hold for all `k < n`; the paper states them for `k ≤ n - 2` (for `k = n - 1` both
  sides are contractible).
* The regime `1 ≤ k < n/2` (`N(n, k) ≃ S¹`) is proved with Lemma 3.4 (two runs of arcs, each a
  contractible union of simplices) instead of the Nerve Theorem used in the paper.
* Theorem 2.2 of arXiv:1410.4336 (Björner, Theorem 10.6) is printed for arbitrary complexes and
  covers; the library proves it for finite covers, of finite complexes
  (`nonempty_homotopyEquiv_nerve`) and of arbitrary ones
  (`nonempty_homotopyEquiv_nerve_of_finite_cover`).
* The simplicial fiber lemma takes the preimage of a closed simplex `τ` to be the full subcomplex
  `fullSub K (φ ⁻¹' τ)` on its vertices, as in arXiv:1005.0538; only the homotopy-equivalence part
  of Theorem 4.2 there (not simple homotopy) is formalized, for finite complexes.
* The angle on `S¹` is the geodesic distance `Rips.θ` of circumference `2π`, and Vietoris–Rips
  complexes contain the edges at distance `≤ r` (`Rips.vr`).
* Theorem 5.6 of arXiv:1410.4336 is proved by an elementary argument: the upper bound by the
  quadrature at the nodes `m/(d+1)`, the existence by the product of sines
  `sin(πt) sin(π(t − d/(d+1))) ∏_{m=1}^{d−1} sin²(π(t − m/(d+1)))` (a homogeneous trigonometric
  polynomial by `Circle.prod_sin_mem_span_trigGen`, built from `Circle.mul_sin_mem_span_trigGen`
  and `Circle.mul_cos_mem_span_trigGen`, and the quadrature), shifted and added to itself.
  Theorem 5.12 (successive roots are at most `d/(d+1)` apart) follows from the second part of
  Theorem 5.6 by translation and the intermediate value theorem.

`Audit/Nerve.lean` checks these results and guards their axioms; `Audit/NerveShift.lean` checks
those of `Nerve/Circular/Shift.lean`, `Audit/TrigPoly.lean` those of `Circle/TrigPoly.lean`, and
`Audit/TrigCyclic.lean` those of `Polytope/TrigCyclic.lean` and of `Polytope/EvenBlocks.lean`,
`Polytope/BoundaryPoly.lean` (under "Polytopes and barycenters") and `Homotopy/SphereFactor.lean`
(under "PL manifolds, unknotting and homotopy").

## The functorial nerve lemma for open covers (arXiv:2309.16648)

For a family `U : ι → Set X` of nonempty sets, the vendored PaperLib module `NerveHomotopyColimit`
builds Hatcher's homotopy colimit `ΔX ⊆ X × |N(U)|` with projections to `X` and to the realization
`|N(U)|` of the nerve, and `HomotopyNerve` proves Hatcher's homotopy nerve theorem `X ≃ₕ |N(U)|` for
good open covers of paracompact normal spaces (`AbstractSimplicialComplex.nerveHomotopyEquiv`). The
modules below show that the two projections are themselves homotopy equivalences, and deduce the
functorial nerve lemma and its form for Čech complexes of good ball covers (Lemma 2.3 and Corollary
2.4 of Adams, Frick, Majhi, McBride, *Hausdorff vs Gromov–Hausdorff distances*,
[`papers/2309.16648`](../papers/2309.16648/README.md)).

| Result | Lean name | File |
|---|---|---|
| The projections `ΔX → X` (open cover of a paracompact normal space) and `ΔX → \|N(U)\|` (good cover) are homotopy equivalences (Hatcher, Proposition 4G.2) | `TopComb.Nerve.exists_homotopyEquiv_projSpace`, `TopComb.Nerve.exists_homotopyEquiv_projRealization` | `Nerve/HomotopyNerveMap.lean` |
| Two-out-of-three for homotopy equivalences; a map homotopic to a homotopy equivalence is one (shared with the fiber lemma) | `TopComb.Nerve.exists_homotopyEquiv_of_comp_left`, `TopComb.Nerve.exists_homotopyEquiv_of_comp_right`, `TopComb.Nerve.exists_homotopyEquiv_of_homotopic_comp`, `TopComb.Nerve.exists_homotopyEquiv_of_homotopic` | `Nerve/TwoOutOfThree.lean` |
| Functorial nerve lemma: for good open covers `U i ⊆ U' i` of a paracompact normal space, the inclusion `\|N(U)\| → \|N(U')\|` is a homotopy equivalence | `TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve` | `Nerve/Functorial.lean` |
| If the balls of radius `r > 0` form a good cover of a pseudometric space `M`, then `M ≃ₕ \|Č(M; r)\|`; for good ball covers at `r ≤ r'`, the inclusion `\|Č(M; r)\| → \|Č(M; r')\|` is a homotopy equivalence | `TopComb.Nerve.IsGoodBallCover`, `TopComb.Nerve.nonempty_homotopyEquiv_cechComplex`, `TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex` | `Nerve/CechHomotopy.lean` |
| For a family of nonempty sets whose nonempty intersections of at most `m` members are contractible, the part of `ΔX` with at most `n ≤ m` support vertices is homotopy equivalent, over the nerve, to the points of `\|N(U)\|` with at most `n` support vertices | `TopComb.Nerve.exists_homotopyEquiv_stage` | `Nerve/HomotopyNerveMap.lean` |
| Under the same hypothesis with `2 ^ k + 1 ≤ m`, the projections of that part of `ΔX` to `X` and to `\|N(U)\|` are bijective on `π_k` (`k = card N`), so `π_k(X, x)` and `π_k(\|N(U)\|)` at a vertex of a member containing `x` correspond, as groups for `k ≥ 1` | `TopComb.Nerve.bijective_homotopyGroupMap_stageProj`, `TopComb.Nerve.bijective_homotopyGroupMap_stageCoord`, `TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve`, `TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve` | `Nerve/LevelN.lean` |
| A surjective map `f : Y' → Y` with an open cover `W` of `Y` such that the nonempty intersections of at most `m` members of `W` and of `f⁻¹ W` are contractible is bijective on `π_k` for `2 ^ k + 1 ≤ m` [2206.08812, Theorem 1] | `TopComb.Nerve.bijective_homotopyGroupMap_of_levelN` | `Nerve/LevelN.lean` |
| Partitions of a cube `M → I` subordinate to an open cover with at most `card M + 1` nonzero members at each point (hat functions of the Freudenthal–Kuhn triangulation); maps of cubes lift to `ΔX` with at most `card M + 1` support vertices, equal to a base point on a closed set | `TopComb.Nerve.card_filter_hat_ne_zero_le`, `TopComb.Nerve.exists_cube_partition_sharp`, `TopComb.Nerve.exists_lift_cube_sharp` | `Nerve/LevelNSharp.lean` |
| For a family of nonempty sets whose nonempty intersections of at most `m` members are contractible, `projSpace ∘ e⁻¹` (for the stage equivalence `e`) extends over the points of `\|N(U)\|` with at most `m + 1` support vertices | `TopComb.Nerve.exists_extend_stageProj_inv` | `Nerve/LevelNSharp.lean` |
| For an open cover by nonempty sets whose nonempty intersections of at most `m` members are contractible and `k + 1 ≤ m` (`k = card N`), `π_k(X, x)` and `π_k(\|N(U)\|)` at a vertex of a member containing `x` correspond, as groups for `k ≥ 1` (the range of Björner's and Nagórko's nerve theorems) [2206.08812, Lemma 5.1] | `TopComb.Nerve.surjective_homotopyGroupMap_stageProj_sharp`, `TopComb.Nerve.surjective_homotopyGroupMap_stageCoord_sharp`, `TopComb.Nerve.map_stageProj_eq_iff_map_stageCoord_eq`, `TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp`, `TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve_sharp` | `Nerve/LevelNSharp.lean` |

Definitions and conventions:

* `Nerve/HomotopyNerveMap.lean` repeats private constructions of the vendored PaperLib modules
  `HomotopyNerve` and `NerveHomotopyColimit` (Apache-2.0, as stated in the file), whose public
  theorems only assert the existence of some homotopy equivalence; the file records the
  underlying maps. The nerve projection result and the functorial nerve lemma take `X` and the
  index type in one universe (the universe transfer of `HomotopyNerve` is not repeated).
* A homotopy equivalence with a given underlying map `f` is stated as
  `∃ e : A ≃ₕ B, ⇑e = f` (or `e.toFun = f`).
* `Č(M; r)` is the vendored `cechComplex (Set.univ : Set M) r hr`, the nerve of the open balls of
  radius `r` (`cechComplex_eq_nerve`).
* `Nerve/LevelN.lean` lifts maps of cubes to `ΔX` with at most `2 ^ k + 1` support vertices
  (Lebesgue number of the cover, partition of unity on a grid of the cube), and compares the
  truncated nerve with its skeleton by TauCeti's connectivity of skeleta of CW complexes. Its
  results need no paracompactness or normality of `X`; the space and the index type are in one
  universe.
* `Nerve/LevelNSharp.lean` replaces the grid partition of `Nerve/LevelN.lean` by the hat functions
  `max(0, 1 − (max(0, maxᵢ yᵢ) − min(0, minᵢ yᵢ)))`, `y = R x − v`, of the Freudenthal–Kuhn
  triangulation, and compares the two projections of the part of `ΔX` with at most `m` support
  vertices through their common fibres on `π_k`; in the top degree `k = m − 1` it extends
  `projSpace ∘ e⁻¹` over the `m`-cells of `|N(U)|` (TauCeti's cell-by-cell extension). Its results
  need no paracompactness or normality of `X`; the space and the index type are in one universe.

`Audit/NerveFunctorial.lean` and `Audit/NerveLevelNSharp.lean` check these results and guard their
axioms.

## Coverings of spheres by regular polytopes and the codistortion formula (arXiv:2301.00246)

General parts of the formalization of Adams et al., *Gromov–Hausdorff distances, Borsuk–Ulam
theorems, and Vietoris–Rips complexes* ([`papers/2301.00246`](../papers/2301.00246/README.md)).

* `GromovHausdorff/Codistortion.lean`: the Kalton–Ostrovskii formula
  `2 d_GH(X, Y) = inf_{g, h} max {dis g, dis h, codis(g, h)}` for Mathlib's
  `GromovHausdorff.ghDist` on nonempty compact metric spaces, the infimum over all functions
  `g : X → Y`, `h : Y → X` (`ofReal_two_mul_ghDist_eq_iInf_codistortion`, real form
  `two_mul_ghDist_eq_toReal_iInf_codistortion`; from PaperLib's
  `Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist`), and `d(x, h (g x)) < ε`,
  `d(g (h y), y) < ε` when `codis(g, h) < ε` (`dist_comp_lt_of_pairECodistortion_lt`). The
  codistortion is PaperLib's `Metric.pairECodistortion`.
* `OddMaps/IcosahedronCover.lean`: every point of `S²` is within angle
  `arccos √((5 + 2√5)/15)` of a vertex of the icosahedron, measured in `ℝP²` against the six
  lines `icosahedronLines` of `OddMaps/Icosahedron.lean`
  (`exists_abs_inner_icosahedronLines_ge`, `exists_sep_icosahedronLines_le`), from the
  inequality `(2 + 3φ)(a² + b² + c²) ≤ 3 max(b + φc, φa + c, a + φb)²` for `a, b, c ≥ 0`
  (`icosa_quadratic_le`).
* `OddMaps/Hexacosichoron.lean` (namespace `TopComb.OddMaps.Hexacosichoron`): the 120 vertices
  of the 600-cell, stored exactly with coordinates in `¼ ℤ[√5]` (`vertices`, `Vec.toR`); the
  finite checks are decided by the kernel. Distinct vertices are at angle at least `π/5` and
  distance at least `φ⁻¹` (`pi_div_five_le_angle`, `inv_goldenRatio_le_dist`; up to sign,
  `abs_inner_le`), the 60 lines through them give `π/5 ≤ p_{60}(ℝP³)`
  (`pi_div_five_le_projCode`), and every point of `S³` is within angle
  `arccos ((3 + √5)/(4√2))` of a vertex (`exists_inner_ge`), which is attained at the centre of a
  cell (`cellCentre_inner_le`, `cellCentre_inner_eq`). The covering proof moves the nearest
  vertex to `e₀` by quaternion multiplication (the vertices form the binary icosahedral group)
  and bounds the cone over the Voronoi cell of `e₀` with `icosa_quadratic_le`.

`Audit/Spheres.lean` checks these results and guards their axioms.

## Presentations of free abelian groups and of edge-path groups (arXiv:2109.11952)

General parts of the formalization of Frick and Superdock, *Vertex numbers of simplicial complexes
with free abelian fundamental group* ([`papers/2109.11952`](../papers/2109.11952/README.md)).

* `GroupTheory/FreeAbelianDeficiency.lean`: the case `G = ℤⁿ` of Epstein's inequality
  `def G ≤ rank H₁(G) − s(H₂(G))`, as `C(n, 2) + |S| ≤ |R| + n` for every finite presentation
  `⟨S | R⟩` of `ℤⁿ` (`choose_two_add_card_le_card_add`, with `ℤⁿ` as
  `Multiplicative (Fin n → ℤ)`), the standard presentation by the commutators `[gᵢ, gⱼ]`, `i < j`
  (`commRelsEquiv`), and the deficiency `def ℤⁿ = n − C(n, 2)` (`deficiency`,
  `deficiency_multiplicative_fin_int`). The proof uses no group homology: it maps the free group
  to the free nilpotent group of class two over `ℚ` (`Heis`, on `ℚⁿ × ℚ^{LtPair n}`) and counts
  dimensions of the span of the relators' images (`exists_presLin`: the induced linear map
  `ℚ^S → ℚⁿ` is onto, and the span contains its kernel times the central part). A presentation
  of `ℤⁿ` also has at least `n` generators (`le_card`).
* `Simplicial/EdgePathCocycle.lean`: tools for PaperLib's edge-path groups
  `K.EdgePathGroup v₀` (vendored, `Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/`). A
  cocycle `w : ι → ι → G`, `w a b * w b c = w a c` on the triangles of `K` (`IsEdgeCocycle`),
  gives a homomorphism to `G` (`IsEdgeCocycle.edgePathGroupHom`); a vertex map sending faces into
  faces (`IsSimplicialVertexMap`) induces homomorphisms (`IsSimplicialVertexMap.edgePathGroupHom`);
  and a path system (`EdgePathSystem`), a choice of edge paths from `v₀` to the vertices of its
  component (`EdgeReachable`), gives loops `EdgePathSystem.elem` of the edges that satisfy the
  triangle relations and generate the group (`EdgePathSystem.mem_of_forall_elem_mem`).
* `Simplicial/EdgePathPresentation.lean`: for a linearly ordered vertex type, the presentation of
  `K.EdgePathGroup v₀` by the edges `a < b` of the component of `v₀` outside a breadth-first
  spanning tree and the relators `x_ab x_bc x_ac⁻¹` of the triangles `a < b < c`, with the letters
  of tree edges omitted (`edgePresentationEquiv`; the tree is `bfsPathSystem`, from the
  distances `edgeDist`).
* `LinAlg/IntegerLattice.lean`: sublattices of `ℤⁿ` and their real spans (Lemmas 3.15 and 3.16
  there). The rank of the lattice spanned by a set `s ⊆ ℤⁿ` is the dimension of the real span of
  `s` (`finrank_span_int_eq`, from Mathlib's `Real.finrank_eq_int_finrank_of_discrete`), and for
  the real span `U` of `s`, of dimension `d`, there are a surjection `ℤⁿ → ℤ^{n − d}` whose kernel
  is the saturated lattice `U ∩ ℤⁿ` (`satLattice`) and `d` vectors generating `U ∩ ℤⁿ`
  (`exists_proj_ker_eq`; the quotient is free as a finitely generated torsion-free `ℤ`-module).

The files declare in the namespace `TopComb`, not in PaperLib's `AbstractSimplicialComplex`.

`Audit/Presentations.lean` checks these results and guards their axioms.

## Finitely presented groups as fundamental groups of polyhedra in `ℝ⁴` (arXiv:1602.04131)

General parts of the formalization of Adamaszek, Frick and Vakili, *On homotopy types of
Euclidean Rips complexes* ([`papers/1602.04131`](../papers/1602.04131/README.md)), Theorem III:
the theorem of A. N. Dranishnikov and D. Repovš (Bull. Austral. Math. Soc. 47 (1993)) that every
finitely presented group is the fundamental group of a `2`-dimensional polyhedron in `ℝ⁴`. The
proof is an explicit construction, without general position.

* `Simplicial/EdgePathTree.lean`: for PaperLib's edge-path groups, the path system of a tree given
  by a parent function and a depth (`IsParentTree`, `parentPathSystem`), with trivial loops on
  tree edges (`parentPathSystem_elem_par`) and trivial products of cocycles along tree paths
  (`edgeCocycleProd_parentPath`); cocycles from coboundaries on the faces of a generating family
  (`isEdgeCocycle_of_potential`); and the propagation of identities `elem = φ ∘ w` across a
  triangle (`EdgePathSystem.elem_eq_of_elem_eq`).
* `Simplicial/GridCycles.lean`: the three-row grid `{0, …, N} × {0, 1, 2}` with labels `y k` on
  the top edges (`lab`), simple cycles in it (`IsGridCycle`) and the products of the labels along
  them (`pathProd`): the boundaries of the bottom squares (`fillerCycle`), of the rectangles over a
  block of top edges (`blockCycle`, product `y a ⋯ y (a + d - 1)`) and of two-finger combs
  (`fingerCycle`, product `y (k + e) * y k`).
* `Simplicial/PresentationComplex.lean`: for generators `x₀, …, x_{n-1}` and a list of relators,
  a `2`-dimensional complex (`PresentationComplex.complex`) on the grid points and one apex per
  `2`-cell, every `2`-simplex a cone over an edge of one of these cycles, whose edge-path group is
  the presented group (`PresentationComplex.edgePathGroupEquiv`). Relator `j` occupies a block of
  top edges, the top edges `R + 2 i`, `R + 2 i + 1` carry `xᵢ`, `xᵢ⁻¹`, and each letter is joined
  to the top edge of its inverse by a comb. The proof uses an explicit tree path system and the
  cocycle of the labels: the loop of every edge is the image of its label, shown cell by cell,
  each cell having one unknown edge. Complexes generated by a family of finite sets
  (`PresentationComplex.genComplex`) are on the subtype of their vertices.
* `Simplicial/ConeGluing.lean`: gluing cones `insert (a j) s`, `s` in a down-closed family of
  faces, to a geometric simplicial complex on which two linear functionals `f`, `g` vanish, with
  `f (a j) = 1` and pairwise distinct `g (a j)`, gives a geometric simplicial complex
  (`Simplicial.coneGlue`).
* `Simplicial/PresentationR4.lean`: straight-line graphs as geometric complexes
  (`Simplicial.graphComplex`); the realization of the complex of a presentation in `ℝ⁴`, the grid
  point `(c, r)` at `(c, r, 0, 0)` and the apex with code `h` at `(0, 0, 1, h)`
  (`PresentationComplex.geomComplex`), with finitely many faces of at most three vertices; its
  polyhedron `|vertexComplex L|` is homeomorphic to the realization of the abstract complex
  (`PresentationComplex.polyHomeomorph`), path-connected, and has the presented group, and for
  a finitely presented group `G` the group `G`, as fundamental group at every point
  (`PresentationComplex.exists_geomComplex_fundamentalGroup`,
  `PresentationComplex.exists_geomComplex_of_isFinitelyPresented`).

The files declare in the namespace `TopComb`. `Audit/PresentationR4.lean` checks these results
and guards their axioms.

## Reay numbers and thrackles (arXiv:1608.04279)

General parts of the formalization of Asada, Chen, Frick, Huang, Polevy, Stoner, Tsang and
Wellner, *On Reay's relaxed Tverberg conjecture and generalizations of Conway's thrackle
conjecture* ([`papers/1608.04279`](../papers/1608.04279/README.md)). The thrackle bounds and the
planar three-ray construction are in the package.

* `Convex/HyperplaneFace.lean`: a point of a convex hull on the zero hyperplane of a linear
  functional that is nonnegative on the generators lies in the convex hull of the generators on
  that hyperplane (`mem_convexHull_zero_of_nonneg`, with `linearMap_nonneg_of_mem_convexHull`);
  fewer than `#K` points miss a member of a disjoint family indexed by `K`
  (`exists_mem_disjoint_of_card_lt`); the coordinate maps `initLinear` and `lastLinear` of
  `Fin (d + 1) → ℝ`.
* `LinAlg/AffineCodimensionBound.lean` bounds the codimension of a span by the number of
  generating points, sums codimensions in strong general position, and averages lower bounds
  over subsets (`dim_add_one_le_card_add_acodim`, `StrongGenPos.sum_acodim_le_of_mem`,
  `card_mul_le_mul_sum_of_subsets`).
* `Combinatorics/Fisher.lean` proves the nonuniform Fisher inequality for pairwise intersections
  of size one and distinct traces (`card_le_of_injective_pairwise_inter`,
  `card_le_of_distinct_traces`). The common-point case is counted directly; the other case uses
  Mathlib's de Bruijn–Erdős inequality for finite incidence configurations.
* `Convex/Trace.lean` recovers a convex hull from its trace on a generating ambient set
  (`convexHull_inter_eq_of_subset`, `injective_convexHull_inter`). `Convex/Parabola.lean` gives
  arbitrary finite planar configurations in convex position (`exists_convex_position_plane`).
  `Combinatorics/ProjectivePlane.lean` records nontriviality and distinctness of lines in finite
  projective planes.

`Audit/Reay.lean` and `Audit/ThrackleIncidence.lean` check these results and guard their axioms.

## Set-indexed simplicial chains and Garland's method (arXiv:2210.11316)

General parts of the formalization of Frick and Newman, *Random complexes with free involution*
([`papers/2210.11316`](../papers/2210.11316/README.md)). A complex is a family `S` of finite
subsets of a linearly ordered type, closed under subsets; a chain is a finitely supported
function `Finset α →₀ R`, a face standing for the simplex with its vertices in increasing order.

| Result | Lean name | File |
|---|---|---|
| Augmented alternating boundary, `∂ ∘ ∂ = 0` | `SetChain.bd`, `SetChain.bd_bd` | `Simplicial/Homology/SetChains.lean` |
| Vanishing of reduced homology `H̃_k(S; R)` | `SetChain.HZero` | `Simplicial/Homology/SetChains.lean` |
| Real cohomology vanishing gives rational homology vanishing | `SetChain.hZero_rat_of_cocycle_real` | `Simplicial/Homology/SetChains.lean` |
| `H̃_k(S; ℤ) = 0` gives `H̃_k(S; ℚ) = 0` | `SetChain.hZero_rat_of_hZero_int` | `Simplicial/Homology/SetChains.lean` |
| Betti number inequality `β_k ≥ f_k − f_{k−1} − f_{k+1}`, as nonvanishing | `SetChain.not_hZero_of_card_lt` | `Simplicial/Homology/SetChains.lean` |
| Comparison with TauCeti's ordered chains and singular homology, degrees `≥ 1` | `SetChain.isZero_homology_iff_hZero`, `SetChain.isZero_singularHomology_iff_hZero` | `Simplicial/Homology/Bridge.lean` |
| Variational spectral gap of a finite graph | `Spectral.HasGap`, `Spectral.gap`, `Spectral.hasGap_gap` | `Simplicial/Garland.lean` |
| Garland's method (Ballmann–Świątkowski; arXiv:2210.11316, Theorem 6) | `SetChain.garland_cocycle`, `SetChain.garland`, `SetChain.garland_gap` | `Simplicial/Garland.lean` |
| Oriented simplex `[v₀, …, vₘ]` of any vertex list (`[] = ∅`, `[v, w₀, …] = v * [w₀, …]`): `±` its face, `0` with a repeated vertex, the face itself when increasing; exchanging adjacent vertices changes the sign, moving a vertex over `j` vertices gives `(-1)^j`, permuting vertex pairs changes nothing, exchanging the vertices of `m` pairs gives `(-1)^m` | `SetChain.oriented`, `SetChain.oriented_of_not_nodup`, `SetChain.oriented_of_pairwise`, `SetChain.oriented_swap`, `SetChain.oriented_append_cons`, `SetChain.oriented_flatten_perm`, `SetChain.oriented_flatten_swap` | `Simplicial/OrientedChains.lean` |
| `∂[v₀, …, vₘ] = ∑ⱼ (-1)^j [v₀, …, v̂ⱼ, …, vₘ]` for every list without repetitions; `∂(v * c) = c - v * ∂c` | `SetChain.bd_oriented`, `SetChain.bd_cone` | `Simplicial/OrientedChains.lean` |
| `∂(v * c) = c - v * ∂c` for every chain (both sides vanish on faces containing `v`), `v * (v * c) = 0`, the coefficient of `v * c` on `insert v t` and the support of `v * c`; the oriented simplex of a list without repetitions is `±` its face | `SetChain.bd_cone_eq`, `SetChain.cone_cone_self`, `SetChain.cone_bdFace_of_mem`, `SetChain.cone_apply_insert`, `SetChain.exists_of_cone_apply_ne_zero`, `SetChain.oriented_apply_toFinset_eq_or` | `Simplicial/OrientedChains.lean` |
| Signed chain maps of vertex maps (`f [v₀, …, vₘ] = [f v₀, …, f vₘ]`), functorial, commuting with `∂` for injective maps (rotations and reflections of a cyclically ordered vertex set, which TauCeti's naturality for maps increasing on simplices does not cover) | `SetChain.chainMap`, `SetChain.chainMap_oriented`, `SetChain.chainMap_comp`, `SetChain.chainMap_id`, `SetChain.bd_chainMap`, `SetChain.supp_chainMap` | `Simplicial/OrientedChains.lean` |
| Reduced homology `H̃_d(S; R)` as a module, classes, induced maps, the Kronecker pairing with cocycles | `SetChain.RedHom`, `SetChain.homClass`, `SetChain.homClass_eq_zero_iff`, `SetChain.RedHom.map`, `SetChain.RedHom.map_homClass`, `SetChain.IsCocycle`, `SetChain.isCocycle_of_forall`, `SetChain.RedHom.pairing`, `SetChain.RedHom.pairing_homClass` | `Simplicial/OrientedChains.lean` |
| `H̃_d(cxFaces K; R)` (`d ≥ 1`) is the homology of TauCeti's ordered chain complex and the singular homology of `\|K\|`, as modules | `SetChain.orderedHomologyLinearEquiv`, `SetChain.redHomSingularLinearEquiv` | `Simplicial/OrientedChains.lean` |
| A family with a dual family of functionals is linearly independent, and spans a module isomorphic to `R^m` (Orzech) | `linearIndependent_of_dual`, `span_eq_top_of_dual` | `Simplicial/OrientedChains.lean` |
| For complexes `K ≤ L`, a bijection `H̃_{m+1}(cxFaces K; R) → H̃_{m+1}(cxFaces L; R)` induced by the inclusion gives bijections on the homology of TauCeti's ordered chain complexes and on the singular homology `H_{m+1}(\|K\|) → H_{m+1}(\|L\|)` | `SetChain.redHomInclusion`, `SetChain.toSet_map_inclusion`, `SetChain.bijective_homologyMap_inclusion`, `SetChain.bijective_singularHomologyMap_inclusion` | `Simplicial/SubcomplexHomology.lean` |
| Chain map `f#` of any vertex map with coefficients `ℤ/2` (a face goes to its image, or to `0` when `f` is not injective on it), equal to `SetChain.chainMap (ZMod 2) f`: `∂ f# = f# ∂` for every vertex map (not only injective ones), functorial, determined by `f` on the vertices of the chain; its coefficients count preimages | `SetChain.pushTwo`, `SetChain.pushTwo_eq_chainMap`, `SetChain.bd_pushTwo`, `SetChain.pushTwo_comp`, `SetChain.pushTwo_congr`, `SetChain.pushTwo_apply` | `Simplicial/ChainMapModTwo.lean` |
| A finite triangulation of `Sᵈ`, `d ≥ 1` (any complex, or a subcomplex `S ≤ A` whose polyhedron is homeomorphic to `Sᵈ`): the sum of its `d`-simplices is a mod-2 cycle, and every mod-2 `d`-cycle is `0` or that sum | `SphereCycles.bd_topChain`, `SphereCycles.eq_zero_or_eq_topChain`, `SphereCycles.bd_faceChain`, `SphereCycles.eq_zero_or_eq_faceChain` | `Simplicial/SphereCyclesModTwo.lean` |
| A subcomplex `J ≤ A` whose polyhedron is homeomorphic to `Bᵏ`, `k ≥ 1`, with exactly the polyhedron of `J' ≤ J` on `Sᵏ⁻¹`: mod 2, the boundary of the sum of the `k`-simplices of `J` is the sum of the `(k − 1)`-simplices of `J'`; the cone `J ∪ (⊥ * J')` triangulates `Sᵏ` | `BallCycles.bd_faceChain_ball`, `BallCycles.cone`, `BallCycles.coneHomeomorph` | `Simplicial/BallCyclesModTwo.lean` |
| A triangulation of `Bⁿ` whose hemispheres `Hₖ^±` are subcomplexes `P k`, `N k`: for `1 ≤ k < n` the polyhedron of `P k` (`N k`) is a ball `Bᵏ`, and mod 2 `∂` of the sum of its `k`-simplices is the sum of the `(k − 1)`-simplices of `P (k − 1)` and `N (k − 1)`; `P k` and `N k` share no `k`-simplex; `ν` exchanges them | `HemisphereTriangulation`, `HemisphereTriangulation.bd_faceChain_P_N`, `HemisphereTriangulation.card_le_of_mem_P_of_mem_N`, `HemisphereTriangulation.faceChain_boundary`, `HemisphereTriangulation.pushTwo_faceChain` | `Simplicial/HemisphereTriangulation.lean` |
| The mod-2 degree of a simplicial map `f` from the boundary of a triangulated `Bⁿ` to an antipodally symmetric triangulation `L` of `Sⁿ⁻¹` (`SphereTriangulation`, equivalently `CSTriangulation`; Matoušek 2.4.1): the `(n − 1)`-simplices of `L` all have an even or all an odd number of preimages; even if `f` extends to the ball; odd if `f` is antipodal and the ball respects the hemispheres | `SphereTriangulation`, `SphereTriangulation.toCSTriangulation`, `preimageCount`, `DegreeModTwo.even_or_odd`, `DegreeModTwo.even_of_extends`, `DegreeModTwo.odd_of_antipodal` | `Simplicial/DegreeModTwo.lean` |

* `Simplicial/Homology/SetChains.lean`: the boundary `∂ s = ∑_{v ∈ s} (-1)^{#{w ∈ s | w < v}}
  (s \ {v})`, which sends a vertex to the empty face, so that `HZero R S k` is the vanishing of
  reduced homology in every degree `k ≥ 0`; the evaluation of rational chains on real cochains.
* `Simplicial/Homology/Bridge.lean`: for a TauCeti `AbstractSimplicialComplex K`, the family
  `cxFaces K` (the faces and `∅`) and the identification of the set-indexed chains with
  `TauCeti.orderedSimplicialChainComplex K R` in degrees `≥ 1`.
* `Simplicial/Garland.lean`: the link graph `SetChain.linkGraph S σ` (vertices outside the link
  are isolated and contribute nothing to the Rayleigh quotients), and the local-to-global
  proof: a cocycle orthogonal to the coboundaries (`SetChain.exists_orth`, for the inner product
  weighted by the number of top faces) has localizations with weighted mean zero, total weighted
  norm `d ‖h‖²` and total energy `(d − 1) ‖h‖² + ‖δh‖²`.
* `Simplicial/OrientedChains.lean`: oriented simplices of arbitrary vertex lists, defined by
  joining vertices in front (`SetChain.cone`), so that signs of permutations never appear
  explicitly; the chain map of a vertex map `f` sends a face to `[f v₀, …, f vₘ]` of its increasing
  enumeration, `0` if `f` is not injective on it. `SetChain.RedHom R S d` is the image of the
  cycles in the chains modulo boundaries. Used for Propositions 6.1 and 7.2 of arXiv:1410.4336.
  The library has three comparisons of augmented chains with TauCeti's ordered chain complex and
  singular homology: `SetChain.isZero_homology_iff_hZero` (`Simplicial/Homology/Bridge.lean`,
  vanishing only), `augChainsHomologyIso` (`Connectivity/AugChains.lean`, integer coefficients,
  as a chain complex) and `SetChain.redHomSingularLinearEquiv` (this file, as modules).
* `Simplicial/SubcomplexHomology.lean`: the naturality for inclusions goes through TauCeti's
  homology classes of kernel elements (`HomologicalComplex.moduleCatKerHomologyClass`) and the
  naturality of the comparison of ordered simplicial with singular homology for maps increasing on
  simplices (vendored `orderedSimplicialHomologyIsoSingularHomology_hom_naturality`). Used for
  Remark 6.2 of arXiv:1410.4336 with the homological Whitehead theorem.
* `Simplicial/SphereCyclesModTwo.lean`: the triangulation need not be combinatorial. Simplicial and
  singular homology are compared through `SetChain.isZero_singularHomology_iff_hZero`.
  `H_d(Sᵈ; ℤ/2) ≠ 0` (`not_isZero_singularHomology_zmod_two`) gives a nonzero `d`-cycle; for a
  `d`-simplex `τ`, radial projection from its barycenter (`SphereCycles.retract`) retracts `|K|`
  minus the barycenter onto `|K ∖ τ|`, and the former is an open proper subset of `Sᵈ`, with
  `H_d = 0` (`isZero_singularHomology_opens_of_ne_univ`); so every nonzero `d`-cycle contains every
  `d`-simplex. The version for a subcomplex `S ≤ A`, and for vertex types in any universe, numbers
  the vertices of `S` in increasing order by `Fin N` (`SphereCycles.onVerts`, `vertEmb`) and
  relabels chains with `SetChain.cmap`; the comparison with singular homology is in universe `0`.
* `Simplicial/BallCyclesModTwo.lean`: the cone on `WithBot α` goes to `Sᵏ` by sending the ball to
  the upper hemisphere through `g` and the cone `t ⊥ + (1 − t) p` (`p ∈ |J'|`) to
  `((1 − t) g(p), −√(1 − (1 − t)²))`; the theorem for `Sᵏ` then counts, for a `(k − 1)`-simplex
  `ρ` of `J`, the `k`-simplices of `J` through `ρ` and, if `ρ ∈ J'`, the cone simplex `⊥ * ρ`.
  With `Simplicial/ChainMapModTwo.lean` these are the inputs of the chain arguments of
  Proposition 2.4.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*.
* `Simplicial/HemisphereTriangulation.lean`: the hemisphere `Hₖ^ε` (`hemi n k ε`) goes to `Bᵏ` by
  the first `k` coordinates (`hemiBall`); a common simplex of `P k` and `N k` lies in
  `Hₖ^+ ∩ Hₖ^- ≅ Sᵏ⁻¹` and so has at most `k` vertices (`card_le_of_injective_sphere`).
* `Simplicial/DegreeModTwo.lean`: the book's proof. For `n ≥ 2` part (i) is the theorem on the top
  cycles of `L`; for `n = 1`, `L` has at most two vertices. Part (iii) runs the book's induction
  down the hemispheres (`DegreeModTwo.false_of_chains`): a `ν`-symmetric chain without
  `ν`-invariant faces splits as `E + ν#E` (`exists_split`, by the colex order), and
  `ε(c) = ∑_{w < ν w} c({w})` is `1` on `{a} + {ν a}` and `0` on `∂(E + ν#E)`.
  `SphereTriangulation (d + 1)` is `CSTriangulation d` (`SphereTriangulation.toCSTriangulation`,
  `SphereTriangulation.ofCSTriangulation`), indexed by the ambient dimension like
  `BallTriangulation n`.

`Audit/Garland.lean` checks these results and guards their axioms. `Audit/OrientedChains.lean` checks those of
`Simplicial/OrientedChains.lean`, `Audit/SubcomplexHomology.lean` those of
`Simplicial/SubcomplexHomology.lean`. `Audit/ModTwoCycles.lean` checks those of
`Simplicial/ChainMapModTwo.lean`, `Simplicial/SphereCyclesModTwo.lean`,
`Simplicial/BallCyclesModTwo.lean`, `Simplicial/HemisphereTriangulation.lean` and
`Simplicial/DegreeModTwo.lean`.

## Random graphs (from arXiv:2210.11316)

The probability layer of the formalization of Frick and Newman, *Random complexes with free
involution* ([`papers/2210.11316`](../papers/2210.11316/README.md)), in
`Probability/RandomGraph/` (namespace `TopComb.RandomGraph`). It builds on Mathlib's binomial
random graph `G(V, p)` (`SimpleGraph.binomialRandom`) and the vendored PaperLib inhomogeneous
random graph `SimpleGraph.inhomogeneousRandomMeasure`; only these modules and the papers that use
them import the vendored random-graph closure.

* `Basic.lean`: superpolynomially small sequences `SuperPolySmall f` (`f n ≤ n^{-M}` eventually,
  for every `M`) with their closure rules, among them the union bound over polynomially many terms
  (`SuperPolySmall.sum_card_le`) and `exp (-c n^ε)` (`SuperPolySmall.exp_neg_rpow`); the edge
  probability `pw α n = n^{-α}` and its asymptotics (`pw_coe`, `pw_pow`, `tendsto_pw`,
  `tendsto_natCast_rpow_neg`, `eventually_one_sub_pw_pow_ge`); "with high probability" `WHP p P` (the probability under
  `G(n, p n)` tends to `1`) and "with overwhelming probability" `WOP p P` (the failure probability
  is superpolynomially small), with `WOP.whp`, `WOP.and`, the union bound `WOP.forall_of_card_le`,
  `WHP.and`, `WHP.mono`.
* `Restrict.lean`: the subgraph induced along an embedding is again an independent-edge random
  graph (`map_comap_inhomogeneousRandomMeasure`, `real_induce_inhomogeneousRandomMeasure`);
  events reading pairwise disjoint sets of pairs are independent
  (`real_iInter_inhomogeneousRandomMeasure`), which replaces "conditioning" arguments by products;
  `P(G(V, p) disconnected) ≤ |V|² e^{-p|V|/2}` (`binomialRandom_real_not_connected_le`) and its
  form for induced subgraphs (`real_not_connected_induce_le`); the probability that a vertex has
  no neighbour in a set (`real_forall_not_adj_inhomogeneousRandomMeasure`) and that two vertices
  have no common neighbour in a set (`real_forall_not_common_adj_inhomogeneousRandomMeasure`).
* `Tail.lean`: a Chernoff-type lower tail for the number of vertices of independent random type
  (`sum_prod_mul_ite_card_le_le`).
* `InducedCopies.lean`: the pairs `pairsIn s` inside a finite set (`card_pairsIn`), the
  probability that all pairs of a set are edges (`real_forall_mem_edgeSet`), and induced copies
  of a graph `H` on `Fin m` in `G(V, p)` (`Induced H G e`, `real_induced`, `real_induced_adj`,
  `real_induced_inter_of_card_le_one`). For a balanced `H` (`a · eIn H U ≤ b |U|` for every set
  `U` of vertices, `eIn H U` the edges inside `U`), the second moment of the number of copies
  (`variance_copyCount_le`, `sum_overlap_copy_le`) through the vendored
  `variance_sum_indicator_one_le`, and `whp_exists_induced_free`: if `α > 0`, `α b < a` and
  `α |Xᵢ| > 1` for two sets `X₁`, `X₂` of vertices of `H`, then with high probability
  `G(n, n^{-α})` contains an induced copy of `H` with no outside vertex adjacent to all of `X₁` or
  to all of `X₂` (Chebyshev for the copies, Markov for the vertices adjacent to all of one set).
  It gives the copies of two linked cones over cross-polytope boundaries in `papers/2210.11316`.
* `Janson.lean`: the weights of `G(V, p)` (`bwt`, log-modular: `bwt_mul_bwt`), the Harris
  inequality for two nonnegative decreasing functions on an increasing event (`harris_indicator`,
  from Mathlib's FKG inequality), the factorization `E[1[A ⊆ E(G)] h] = p^{|A|} E[h]` for `h`
  reading only the pairs outside `A` (`sum_indicator_mul_eq_of_sdiff`), and **Janson's
  inequality** for the number `X = evCount A s` of increasing events "all pairs of `A_i` are
  edges": `P(X ≤ μ − t) ≤ exp(−λ t + λ² Δ̄ / 2)` for `λ ≥ 0` (`real_evCount_le_sub_le`) and
  `P(X ≤ μ / 2) ≤ exp(−μ² / (8 D))` for `Δ̄ ≤ D` (`real_evCount_le_half_le`), with
  `μ = evMean` and `Δ̄ = jansonDelta` (the Laplace-transform proof; the key estimate is
  `janson_key`).
* `MomentTail.lean`: high moments of such counts. If the extension sums
  `∑_i p^{|A_i ∖ pairsIn W|}` are at most `B` for every set `W` of at most `K` vertices, then
  `E[X^r] ≤ B^r` for `(r − 1) h ≤ K` (`integral_evCount_pow_le`); in `G(n, n^{-α})`, extension
  sums `O(n^Φ)` give `X ≤ n^{Φ + δ}` with overwhelming probability (`wop_evCount_le`), and the
  number of `k`-cliques is at most `n^{max(k − α C(k, 2), 0) + δ}` with overwhelming probability
  (`wop_cliqueCount_le`); `WOP.finset_forall` combines finitely many such properties. They give
  Theorem 28 of `papers/2210.11316` with overwhelming probability.

`Audit/RandomGraph.lean` checks these results and guards their axioms.

## Spectral gaps of random graphs (from arXiv:2210.11316)

Spectral gaps (`Spectral.HasGap`, the variational gap of `Simplicial/Garland.lean`) of random
graphs with independent edges, from the operator-norm concentration of the centered adjacency
matrix (the vendored Füredi–Komlós and Talagrand bound
`SimpleGraph.inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le`).

| Result | Lean name | File |
|---|---|---|
| Gap criterion: the adjacency form splits as `Q_r + Q_e`, `Q_r ≤ 0` on a hyperplane, `Q_e ≤ θ ∑ deg · h²` | `Spectral.hasGap_of_split` | `Simplicial/GapCriterion.lean` |
| Relabelled vertices; isolated vertices outside a set `S` | `Spectral.hasGap_of_comap_equiv`, `Spectral.hasGap_of_induce` | `Simplicial/GapCriterion.lean` |
| Gap from the operator norm: `λ₂ ≥ 1 − ‖A − P‖ / δ_min` | `RandomGraph.hasGap_of_opNorm` | `Probability/RandomGraph/Spectral.lean` |
| Lower tail of a degree, `P(deg u ≤ m_u / 2) ≤ e^{-m_u/8}` | `RandomGraph.real_deg_le_half_le` | `Probability/RandomGraph/Spectral.lean` |
| Gap of an independent-edge random graph, explicit failure probability | `RandomGraph.real_not_hasGap_le` | `Probability/RandomGraph/Spectral.lean` |
| Gap of `G(m, p)`, explicit; for `m p ≥ m^c`, failure `≤ (m + 2) e^{-mp/16}` | `RandomGraph.binomialRandom_real_not_hasGap_le`, `RandomGraph.eventually_binomialRandom_real_not_hasGap_le` | `Probability/RandomGraph/Spectral.lean` |
| Gap `≥ 1 − ε` of `G(n, p_n)` with overwhelming probability when `n p_n ≥ n^c` | `RandomGraph.wop_hasGap` | `Probability/RandomGraph/Spectral.lean` |
| Subgraph of `G(V, q)` induced on a fixed set `S`, compared with `G(|S|, q)` | `RandomGraph.binomialRandom_real_not_hasGap_induce_le` | `Probability/RandomGraph/Spectral.lean` |
| Gap of the random bipartite graph with fixed parts `A`, `Aᶜ` | `RandomGraph.crossProb_real_not_hasGap_le` | `Probability/RandomGraph/Spectral.lean` |

* `Simplicial/GapCriterion.lean` is deterministic and imports only `Simplicial/Garland.lean`. The
  proof restricts to the plane spanned by the constant function and a function `f` with
  `∑ deg · f = 0`; no eigenvalue decomposition is used.
* `Probability/RandomGraph/Spectral.lean`: `hasGap_of_opNorm` applies the criterion with
  `Q_r = hᵀ P h` for a matrix `P` (the expected adjacency matrix) and `Q_e = hᵀ (A − P) h`. For
  `G(m, p)`, `P = p (J − I)` and the hyperplane is `∑ h = 0`; for the bipartite graph `P` is `q`
  on the crossing pairs, and on `∑ h = 0` its form is `−2 q (∑_A h)² ≤ 0`
  (`quadForm_expected_crossProb_nonpos`). The failure probability is
  `N e^{-δ/4} + 2 e^{-t²/128}` as soon as `16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t ≤ ε δ`, where every
  expected degree is at least `2 δ` and `σ²` bounds the edge variances.

`Audit/RandomGraphSpectral.lean` checks these results and guards their axioms.

## Joins of set-indexed chains and random bipartite gaps (arXiv:2210.11316)

The gluing step (Lemma 21) and the link estimates of the proof of Theorem 17 of Frick and Newman,
*Random complexes with free involution* ([`papers/2210.11316`](../papers/2210.11316/README.md)),
and the joins of chains on two blocks of a linear order used there for cycles of `Z̃(G)` and
`Z(G)`.
The vertex type `α ⊕ₗ α` has the "plus" vertices `ip a` before the "minus" vertices `im b`; a set
of vertices is a join `jf P M` of a plus part `P` and a minus part `M`.

| Result | Lean name | File |
|---|---|---|
| Pointwise boundary `(∂c)(t) = ∑_{v ∉ t} ± c(t ∪ {v})`; its form on joins | `SetChain.bd_apply`, `SetChain.bd_jf` | `Simplicial/Homology/Join.lean` |
| Acyclicity in a degree, `HZero R S k ↔ Acyc R S (k + 1)` | `SetChain.Acyc`, `SetChain.hZero_iff_acyc` | `Simplicial/Homology/Join.lean` |
| Reduction of a cycle to small plus / minus parts when the links of large parts are acyclic | `SetChain.reduce_plus_iter`, `SetChain.reduce_minus_iter`, `SetChain.reduce` | `Simplicial/Homology/Join.lean` |
| Chain-level Mayer–Vietoris step; `H̃₀ = 0` for a connected edge graph | `SetChain.acyc_union`, `SetChain.acyc_one_of_reach` | `Simplicial/Homology/Join.lean` |
| Join `x ⋆ y` of chains on two blocks of a linear order: `∂(x ⋆ y) = ∂x ⋆ y + (-1)^m x ⋆ ∂y`, `(x ⋆ y)(s ∪ t) = x(s) y(t)` | `SetChain.bjoin`, `SetChain.bd_bjoin`, `SetChain.bjoin_apply_union` | `Simplicial/Homology/BlockJoin.lean` |
| The cycle `(b₁ − a₁) ⋆ ⋯ ⋆ (b_k − a_k)` of the boundary of the cross-polytope, its faces and its coefficient `(-1)^k` at `{a₁, …, a_k}` | `SetChain.crossChain`, `SetChain.bd_crossChain`, `SetChain.crossChain_ne_zero`, `SetChain.crossChain_apply_fst` | `Simplicial/Homology/BlockJoin.lean` |
| Images of chains under order embeddings commute with the boundary | `SetChain.cmap`, `SetChain.bd_cmap` | `Simplicial/Homology/BlockJoin.lean` |
| A cycle with a nonzero coefficient at a face contained in no larger face is not a boundary | `SetChain.not_hZero_of_maximal` | `Simplicial/Homology/BlockJoin.lean` |
| Gap of a graph mapped along an embedding | `Spectral.hasGap_map` | `Simplicial/GapCriterion.lean` |
| Upper tail for the number of vertices of random type | `RandomGraph.sum_prod_mul_ite_le_card_le` | `Probability/RandomGraph/Bipartite.lean` |
| Cutting an independent-edge random graph along a fixed graph | `RandomGraph.map_inf_inhomogeneousRandomMeasure` | `Probability/RandomGraph/Bipartite.lean` |
| Gap of the subgraph induced on a set with constant edge probability, compared with `G(|S|, q)` | `RandomGraph.real_not_hasGap_induce_le_of_const` | `Probability/RandomGraph/Bipartite.lean` |
| Gap of the bipartite graph between `A` and `S \ A`, explicit failure probability | `RandomGraph.real_not_hasGap_inf_biGraph_le` | `Probability/RandomGraph/Bipartite.lean` |

* `Simplicial/Homology/Join.lean` is deterministic and imports only
  `Simplicial/Homology/SetChains.lean`. `SetChain.reduce` replaces, for a cycle `z` of `S` with
  `N` vertices, `z` by a homologous cycle all of whose faces `jf P M` have `|P| ≤ a`, `|M| ≤ b`,
  provided the links `{M | jf P M ∈ S}` with `|P| > a` and `{P | jf P M ∈ S}` with `|M| > b` are
  acyclic in the degree that the boundary formula of a join needs.
* `Simplicial/Homology/BlockJoin.lean` imports only `Simplicial/Homology/Join.lean`. Its joins
  `bjoin` are joins of chains whose faces lie in two blocks of one linear order (all vertices of
  the first block below those of the second); `bd_jf` is the case of the blocks `ip`, `im` of
  `α ⊕ₗ α`. They give the cycles behind the nonvanishing of `H̃_{2d+2}` for the configuration of two
  cones over boundaries of cross-polytopes with adjacent apexes (`papers/2210.11316`).
* `Probability/RandomGraph/Bipartite.lean`: `biGraph S A` is the complete bipartite graph between
  `A` and `S \ A`; the gap bound is the one of `RandomGraph.crossProb_real_not_hasGap_le`
  transported to the vertices of `S`.

`Audit/JoinChains.lean` checks these results and guards their axioms.

## Homology of flag complexes and of random induced subcomplexes (arXiv:2210.11316)

The vanishing of the homology of clique complexes in high degrees behind Theorem 2 (5) and the
vanishing of the homology of `Z̃(G)` and `Z(G)` in high degrees in Frick and Newman, *Random
complexes with free involution* ([`papers/2210.11316`](../papers/2210.11316/README.md)). Chains
are the set-indexed chains of `Simplicial/Homology/SetChains.lean`; `cliqueFaces G W` is the
induced subcomplex `X[W]` of the clique complex of `G`, with `∅`.

| Result | Lean name | File |
|---|---|---|
| Cones are acyclic; the star of a vertex (a Mayer–Vietoris step) | `SetChain.acyc_of_cone`, `SetChain.acyc_of_link` | `Simplicial/Homology/FlagVanishing.lean` |
| A flag complex on at most `2j + 1` vertices has `H̃_j = 0` | `SetChain.hZero_cliqueFaces_of_card_le` | `Simplicial/Homology/FlagVanishing.lean` |
| `H̃_q(X[U]) = 0` for `q ≥ d + 1` if `U` is `(2d + 1)`-degenerate | `SetChain.Degenerate`, `SetChain.hZero_cliqueFaces_of_degenerate` | `Simplicial/Homology/FlagVanishing.lean` |
| `H̃_q(X[W]) = 0` for all `W` and `q ≥ d + 1` if every strong class of cliques lies in a `(2d + 1)`-degenerate set | `SetChain.StrongAdj`, `SetChain.hZero_cliqueFaces_of_strongClass` | `Simplicial/Homology/FlagVanishing.lean` |
| Separated join of `X[U₁]` and `X[U₂]`: `H̃_j = 0` for `j ≥ c + d + 1` if the cliques in `U₁` have at most `c` vertices | `SetChain.sepFaces`, `SetChain.hZero_sepFaces` | `Simplicial/Homology/FlagVanishing.lean` |
| Some `m` vertices span `e` edges: probability at most `|V|^m C(C(m,2), e) p^e`; fails w.h.p. for `m < α e` | `RandomGraph.HasDense`, `RandomGraph.real_hasDense_le`, `RandomGraph.whp_not_hasDense` | `Probability/RandomGraph/SmallSubgraphs.lean` |
| Finitely many properties w.h.p. hold together w.h.p. | `RandomGraph.WHP.forall_lt` | `Probability/RandomGraph/SmallSubgraphs.lean` |
| Minimum degree `2k` gives `k` edges per vertex; growth of a strong class | `RandomGraph.hasDense_of_le_degree`, `RandomGraph.hasDense_of_strongClass` | `Probability/RandomGraph/SmallSubgraphs.lean` |
| Clique number of `G(n, n^{-α})` at most `c` w.h.p. for `α c > 2` | `RandomGraph.whp_isClique_card_le` | `Probability/RandomGraph/SmallSubgraphs.lean` |
| `H̃_q(X[W]; ℤ) = 0` for every `W` and `q ≥ d + 1` w.h.p. for `α (d + 1) > 1` (homological form of Malen's theorem, arXiv:1903.05055) | `RandomGraph.whp_hZero_induced` | `Probability/RandomGraph/SmallSubgraphs.lean` |

* `Simplicial/Homology/FlagVanishing.lean` is deterministic and imports only
  `Simplicial/Homology/Join.lean` and Mathlib's clique API. The strong classes are the classes of
  the reflexive-transitive closure of `StrongAdj G d` (cliques with at least `d + 2` vertices
  sharing at least `d + 1`); a cycle in degree `q ≥ d + 1` splits along the classes, and each part
  is a cycle, because two faces of the cycle through a common face of codimension one are related.
  `sepFaces G U₁ U₂` (for disjoint `U₁`, `U₂`) is the family of sets in `U₁ ∪ U₂` in which two
  distinct vertices are adjacent iff they lie on the same side; it is the link of a vertex in the
  complex `Z(G)` of arXiv:2210.11316.
* `Probability/RandomGraph/SmallSubgraphs.lean` uses `pairsIn` and `real_forall_mem_edgeSet` of
  `InducedCopies.lean`. `whp_hZero_induced` replaces Malen's collapses (his Theorem 3.1 with
  Lemma 3.6 and Kahle's Lemma 5.1) by two first moments: no `M` vertices span
  `(d + 1)(M − d − 2)` edges, and no `m ≤ M` vertices span `(d + 1) m` edges.

`Audit/FlagVanishing.lean` checks these results and guards their axioms.

## Rational Hurewicz theorem and Bilu–Linial (arXiv:2210.11316)

General part of the formalization of Frick and Newman, *Random complexes with free involution*
([`papers/2210.11316`](../papers/2210.11316/README.md)): the rational Hurewicz theorem used for its
Theorem 9 (2) and Theorem 1 (3), and its Theorem 22.

* `Homotopy/RationalHurewicz.lean`: **the rational Hurewicz theorem in a range** (Serre): a simply
  connected space `Y` with `Hᵢ(Y; ℚ) = 0` for `1 ≤ i ≤ N` has torsion homotopy groups `πᵢ(Y)`,
  `1 ≤ i ≤ N` (`isAddTorsion_homotopyGroup_of_subsingleton_rat_homology`, and
  `…_pathComponent` for a path component). No finite generation or CW structure is assumed. The
  proof follows Tau Ceti's mod-two vanishing theorem along the Whitehead tower, with the
  ingredients: `Hₙ(X; ℚ) = 0` makes `Hₙ(X; ℤ)` torsion (flatness of `ℚ`,
  `isAddTorsion_singularHomology_int_of_subsingleton_rat`); `K(A, n)` spaces are `k`-acyclic
  when the element orders of `A` are units of `k`
  (`IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf`); a Serre
  fibration with `K(A, n)` fibres, `A` torsion, is a rational homology isomorphism in every
  degree (`isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion`,
  `isIso_singularHomologyMap_nConnectedCoverProj_rat`).

* `LinAlg/BiluLinial.lean`: **discrepancy bounds the spectral radius** (Bilu–Linial, Lemma 3.3;
  Theorem 22 of arXiv:2210.11316), with an explicit absolute constant: a real symmetric matrix
  with row `ℓ₁`-norms at most `K`, diagonal entries at most `β` in absolute value and
  `|uᵀ M v| ≤ ε ‖u‖ ‖v‖` for indicator vectors of disjoint sets has
  `|xᵀ M x| ≤ (β + 32 ε (t + 1) + 2 K / 2ᵗ) ‖x‖²` for every `t` (`BiluLinial.abs_quadForm_le`),
  and for `0 < ε ≤ K` all eigenvalues at most `β + ε (66 + 32 log₂(K/ε))` in absolute value
  (`BiluLinial.abs_eigenvalues_le`).

`Audit/RationalHurewicz.lean` and `Audit/BiluLinial.lean` check these results and guard
their axioms.

## Füredi's rank bound (arXiv:1710.07722)

Part of the formalization of Frick and Zerbib, *Colorful coverings of polytopes and piercing
numbers of colorful d-intervals* ([`papers/1710.07722`](../papers/1710.07722/README.md)): the
general half of Füredi's theorem (Combinatorica 1 (1981), Theorem 1), cited there as Theorem 4.1.
The partite half is the vendored `Hypergraph.IsPartite.fracMatchingWeight_le_of_matchingNum_le`.

* `Combinatorics/Furedi.lean`: **`ν*(H) ≤ (r - 1 + 1/r) ν(H)`** for a finite hypergraph whose
  hyperedges are nonempty and have at most `r ≥ 1` vertices, for every fractional matching
  (`fracMatchingWeight_le_of_rank_le`, with `ν(H) ≤ p` in
  `fracMatchingWeight_le_of_rank_le_of_matchingNum_le`) and for the fractional covering number
  (`exists_isFracVertexCover_cost_le_of_rank_le`). The proof is the fractional local-ratio
  argument of Chan and Lau as written by Parekh and Pritchard (arXiv:1604.00322, §2): after the
  vendored extreme-point support reduction, double counting gives a positive hyperedge `f` with
  `w f ≥ 1/r` (`exists_heavy_edge_of_rank_le`); the hyperedges meeting `f` carry weight at most
  `r - 1 + 1/r`, and deleting the vertices of `f` lowers the matching number by one. It uses the
  definitions of the vendored PaperLib hypergraph modules (`Hypergraph.matchingNum`,
  `IsFracMatching'`, `fracMatchingWeight`).

`Audit/Furedi.lean` checks these results and guards their axioms.

## Homological degrees on products of spheres (arXiv:1502.02975)

For the degree lemmas of Section 5 of Blagojević, Frick, Haase and Ziegler, *Topology of the
Grünbaum–Hadwiger–Ramos hyperplane mass partition problem*
([`papers/1502.02975`](../papers/1502.02975/README.md)), on TauCeti's homological degree
`TauCeti.HomologicalOrientation.degree`.

* `Index/SphereDegree.lean` (namespace `TopComb.SphereDegree`): `(Sⁿ)ᵏ = Fin k → Examples.Sphere n`
  as a manifold modelled on `Fin k → ℝⁿ` (`instChartedSpaceSpherePow`, the charts of
  `piChartedSpace`); products of simply connected spaces are simply connected
  (`simplyConnectedSpace_pi`), so `(Sⁿ)ᵏ` and the unit sphere of an inner product space of
  dimension at least three are orientable (`nonempty_orientation_spherePow`,
  `nonempty_orientation_sphere`); a map homotopic to a constant has degree `0`
  (`degree_eq_zero_of_homotopic_const`); the inclusion of the products of equators
  `equatorPow : (Sⁿ)ᵏ → (Sⁿ⁺¹)ᵏ` is homotopic to a constant (`equatorPow_homotopic_const`), so
  `ψ ∘ equatorPow` has degree `0` for every `ψ` (`degree_comp_equatorPow_eq_zero`); the test
  space `U_k^{⊕j} ⊆ ℝ^{[j] × (ℤ/2)^k}` with the standard inner product (`testSpace`, of
  dimension `(2^k − 1)j`, `finrank_testSpace`) and its unit sphere `testSphere`, orientable for
  `(2^k − 1)j ≥ 3` (`nonempty_orientation_testSphere`).
* `Index/BoundaryDegree.lean` (namespace `TopComb.BoundaryDegree`): the degree on the boundary is
  the local degree at the zeros (`degree_boundary_eq`). For a compact Hausdorff space `X`
  containing an oriented `(m + 2)`-manifold `M` as an open subset whose complement `∂X` is
  collared and a closed connected oriented `(m + 1)`-manifold, there is a sign `ε = ±1`, depending
  only on the orientations, such that for every continuous `φ : X → V` (`V` a real inner product
  space of dimension `m + 2`) without zeros on `∂X` the degree of `φ/|φ| : ∂X → S(V)`
  (`boundaryMap`) is `ε` times the local degree of `φ` at `0`. On the way: a fundamental class of
  a closed connected oriented manifold is `±[B]` (`eq_zsmul_fundamentalClass_of_isFundamentalClass`)
  and the connecting morphism of `(V, V ∖ {0})` followed by radial projection carries the local
  orientation at `0` to `±[S(V)]` (`radialδ`, `radialδ_localOrientation`). With the boundary
  orientations there is no sign and `∂X` need not be connected (Lemma 2.1 of arXiv:1902.00935):
  the boundary orientation class `∂[X, ∂X]` (`boundaryClass`, a fundamental class,
  `isFundamentalClass_boundaryClass`) goes under `φ/|φ|` to the local degree of `φ` at `0` times
  the radial image of the local orientation of `V` (`sphereClass`; `map_boundaryClass_eq`,
  `map_boundaryClass_eq_sum_localIndex`), and with these orientations the degree of `φ/|φ|` is the
  sum of the local indices at finitely many zeros (`degree_boundary_eq_sum_localIndex`). An
  integral fundamental class determines an orientation
  (`exists_orientation_of_isFundamentalClass`, `exists_orientation_fundamentalClass_eq`), which
  gives the boundary orientation (`exists_boundaryOrientation`) and the sphere orientation of an
  orientable `S(V)` (`exists_orientation_fundamentalClass_eq_sphereClass`).
* `Manifold/RegularLevel.lean` (namespace `TopComb.Manifold`): a regular level set of a `C^∞` map
  `Φ : V → F` of finite-dimensional real normed spaces (`IsRegularLevel`) is a `C^∞` manifold of
  dimension `dim V − dim F` (`IsRegularLevel.chartedSpace`, `IsRegularLevel.isManifold`, TauCeti's
  implicit-function atlas); its inclusion is `C^∞` with injective differential of range `ker DΦ`
  (`IsRegularLevel.contMDiff_coe`, `IsRegularLevel.injective_tangentMap_and_range`), and `C^m` maps
  into `V` with values in it are `C^m` into it (`IsRegularLevel.contMDiff_codRestrict`). Used by
  the codimension statement before Corollary 3.5 of arXiv:1902.00935.
* `Manifold/RegularFiber.lean` restricts the inverse function theorem to a scalar fiber. It gives a
  local homeomorphism for a map whose combined derivative with the scalar equation is bijective.
* `Manifold/RegularZeroCobordism.lean` constructs the smooth zero curve of a transverse homotopy
  with regular endpoint slices. Its boundary is exactly the zeros on those slices.
* `Index/BallSphereDegree.lean` (namespace `TopComb.BallSphereDegree`): `W = Bⁿ⁺¹ × Sⁿ`
  (`BallSphere`) with interior `ℝⁿ⁺¹ × Sⁿ` (`BallSphereInt`, product charts, embedded by
  `Homeomorph.unitBall`; orientable for `n ≥ 2`, `nonempty_orientation_ballSphereInt`), boundary
  `(Sⁿ)²` (`ballSphereBoundary`) and collar `((x, y), t) ↦ ((1 − t) x, y)`
  (`isCollared_ballSphere`); for `φ : W → V` without zeros on the boundary
  (`dim V = 2n + 1`), the degree of `φ/|φ| : (Sⁿ)² → S(V)` (`bdryMap`) is `±` the local degree of
  `φ` on the interior at `0`, with a sign depending only on the orientations
  (`degree_ballSphere_eq`). This is the first step of the proof of Lemma 5.6 of arXiv:1502.02975.
* `Index/OrientationCalculus.lean` (namespace `TopComb.OrientationCalculus`): the local degree of
  `T ∘ f` for a homeomorphism `T` is the local degree of `f` times that of `T`, which is `±1`
  (`localDegree_comp_homeomorph`, `localDegree_homeomorph_eq_one_or`); pulling back a homological
  orientation of a vector space along a continuous linear equivalence keeps it or reverses it
  according to the sign of the determinant (`comap_continuousLinearEquiv_of_det_pos`,
  `comap_continuousLinearEquiv_of_det_neg`).
* `Index/BallSphereCharts.lean` (namespace `TopComb.BallSphereDegree`): the hemisphere charts
  `{q_i ≷ 0} ⊆ ℝⁿ⁺¹ × Sⁿ → B(ℝⁿ⁺¹) × B(ℝⁿ)`, `(x, q) ↦ (x/√(1 + |x|²), q without q_i)`
  (`hemi`, `hemiHomeo`); `ℝⁿ⁺¹ × Sⁿ` is connected for `n ≥ 1` (`connectedSpace_ballSphereInt`);
  the reflection `(x, q) ↦ (x, −q)` reverses every orientation (`comap_reflBS`), so the two
  hemisphere charts at `q₀ = 0` induce opposite orientations (`comap_hemi_neg`).

* `Index/DegreeExcision.lean`, `Index/ProductDegree.lean` (namespace `TopComb.SphereDegree`):
  degrees compared on open neighbourhoods of a fibre (excision), and the degree of a product with
  the identity (`degree_prodMap_id`, for arbitrary orientations and chart models). Used by
  `papers/2210.15423` ((5.1)–(5.3)); `Audit/ProductDegree.lean`.
* `Index/EquivHopf/Orbits.lean` (namespace `TopComb.EquivHopf`): if a finite group `G` acts on a
  connected oriented manifold `P` by homeomorphisms and on `V` (`dim V = dim P`) by linear
  automorphisms, an equivariant `F : P → V` with finitely many zeros, all free, has local degree
  at `0` divisible by `|G|` (`card_dvd_localDegree`); along an orbit the local indices differ by a
  sign that does not depend on the point (`exists_localIndex_apply_eq`).
* `Index/EquivHopf/Cylinder.lean` (namespace `TopComb.EquivHopf`): for a closed connected oriented
  manifold `M` and `φ, ψ : M → S(V)`, the local degree at `0` of `(1 − t) φ + t ψ` on the open
  cylinder `M × (0, 1)` (`cylMap`, `ioo`) is `ε (deg ψ − deg φ)` with `ε = ±1` depending only on
  the orientations (`localDegree_cylMap_eq`); the ends of `M × [0, 1]` are collared
  (`isCollared_cylBdry`), the boundary class is `ι₁ c − ι₀ c` (`exists_singularHomologyδ_eq`) and
  `c` is a fundamental class of `M` (`isFundamentalClass_of_sub`).
* `Index/EquivHopf/Regular.lean`, `Index/EquivHopf/Perturb.lean` (namespace
  `TopComb.EquivHopf`): on `Z = (S^m)^k × ℝ ⊂ Y = (ℝ^{m+1})^k × ℝ`, a smooth `H : Y → V` is read
  through the factorwise normalization (`nrm`, `hat`); its regular zero points (`IsRegZ`, from a
  surjective derivative of `H ∘ nrm`, `isRegZ_of_isRegPt`) are isolated in `Z`
  (`eventually_ne_of_isRegZ`, `dim V = km + 1`). For a finite group acting on `(ℝ^{m+1})^k` by
  linear isometries commuting with `nrm` and on `V` by linear isometries (`SphAct`), every
  continuous equivariant `F : Y → V` is uniformly approximated by smooth equivariant maps whose
  zeros in a compact set of free points of `Z` are regular zero points
  (`SphAct.exists_regular_approx`): smoothing and averaging, then symmetrized bumps on free balls
  (`SphAct.symOp`, `SphAct.exists_step`) with constants chosen by TauCeti's Morse–Sard theorem.
* `Index/EquivHopf/Spheres.lean` (namespace `TopComb.EquivHopf`): **the theorem of Kushkuley and
  Balanov for products of spheres** (Theorem 5.3 of arXiv:1502.02975, for `(S^m)^k`, `m ≥ 2`, and
  linear actions as in `SphAct`, `dim V = km + 1`): equivariant `φ, ψ : (S^m)^k → S(V)` with
  `φ(x) ≠ −ψ(x)` at every point with nontrivial stabilizer satisfy `|G| ∣ deg φ − deg ψ` for all
  orientations (`card_dvd_degree_sub`).
* `MassPartition/WkDegree.lean` (namespace `TopComb.MassPartition`): `W_k` acting on
  `(ℝ^{n+1})^k` by signed permutations (`wkAmb`) and on `testSpace j k` by permuting the orthant
  labels (`wkTest`, `tgtLin`) as a `SphAct` (`wkSphAct`); `|W_k| = 2^k k!` (`card_wk`); a point
  of `(S^n)^k` with a nontrivial stabilizer is not free (`not_mem_freeConfig_of_wkAct_eq`); and
  for `n ≥ 2` and `W_k`-maps `φ, ψ : (S^n)^k → S(U_k^{⊕j})` never antipodal outside
  `Z_{n,k}`, `2^k k! ∣ deg φ − deg ψ` (`card_wk_dvd_degree_sub`). Used by Corollary 5.4 of
  arXiv:1502.02975.
* `Homotopy/Backport/Cylinder.lean` (namespace `TopComb.CylinderPair`): Tau Ceti's computation of
  the relative homology of the cylinder `(X × I, X × ∂I)` and of its connecting morphism
  (`singularHomologyδ_cylinderBoundaryPair`: `ι₁ − ι₀`), copied from the pin `d91980bd` (the
  module is in the pin but not built in the shared package directory) with the namespace renamed.

`Audit/SphereDegree.lean`, `Audit/BoundaryDegree.lean` and `Audit/RegularLevel.lean` check these
results and guard their axioms; `Audit/StandardDegree.lean` checks those of
`OrientationCalculus.lean`, `BallSphereCharts.lean` and of
`MassPartition/MomentCurve/Standard.lean` and `StandardDegree.lean`; `Audit/EquivHopf.lean`
checks the product-of-spheres comparison and `MassPartition/WkDegree.lean`.

## Equivariant degree comparison on manifolds (Kushkuley and Balanov, Chapters 1–2)

The following modules in `Index/EquivHopf/` use `TauCeti.HomologicalOrientation`.
The namespace is `TopComb.EquivHopf`.

* `Relative.lean` identifies degree on a compact collared pair with degree on its boundary.
  `Products.lean` uses the ordered product orientation. `CircleDegree.lean` identifies
  homological degree with winding number and computes the degree of signed power maps.
* `Additivity.lean` sums local degrees over open pieces disjoint on the fibre.
  `OrbitIndex.lean` treats the orientation character and finite orbits with stabilizers.
  `OrbitPieces.lean` counts a compact fibre partitioned into translates of compact pieces.
  When the total degree is nonzero, a translate has the same degree as its representative.
* `ManifoldEmbedding.lean` records all translates of a Whitney embedding in an orthogonal
  direct sum. `ManifoldRetraction.lean` gives the smooth equivariant nearest-point
  retraction on a uniform tube and identifies it with the normal tube.
* `ManifoldApprox.lean`, `ManifoldOpen.lean` and `ManifoldPerturb.lean` give equivariant
  smoothing and local perturbations at free points. `ManifoldLocalDegree.lean` proves
  divisibility of the local degree by the group order when a small sublevel is compact and
  free. `ManifoldOrientation.lean` constructs the orientation of the open cylinder.
* `ManifoldExtension.lean` and `ManifoldCutoff.lean` extend the prescribed homotopy and
  isolate its zeros while preserving its unit values. `ManifoldComparison.lean` proves
  `card_dvd_degree_sub_manifold` for a finite group acting smoothly on a closed connected
  oriented manifold of positive dimension, with an orthogonal representation sphere as
  target. The maps need only be continuous.

In `Dimension/`, `FiniteOrbit.lean` treats quotients by finite groups and
`RelativeExtension.lean` treats extension into compact Euclidean neighbourhood retracts.
In `TransformationGroups/`, `FiniteOrbitSlice.lean`, `PartitionTrivialization.lean` and
`DenseSection.lean` give slices at finite orbits, trivializations over open partitions and
sections on dense open sets. `LargeFiniteSubgroups.lean` constructs finite subgroups of
unbounded order in an infinite compact Lie group. `RationalDual.lean` gives a compact
Hausdorff group which is not totally disconnected and has no nontrivial finite subgroup.
`PadicAction.lean` constructs an injective homomorphism from the additive p-adic integers
into the homeomorphism group of a positive-dimensional sphere.

`Audit/KushkuleyBalanovDegree.lean` and `Audit/KushkuleyBalanovTopology.lean` check
these results and guard their axioms.

## Dimension and sections (Kushkuley and Balanov, Sections 1.1–1.2)

* In `Dimension/`, `SeparableFrontier.lean` finds open neighbourhoods of a closed
  set with lower-dimensional frontier inside a prescribed open neighbourhood in a
  separable metrizable space. `InductiveEquality.lean` proves `ind = Ind = dim` and
  characterizes `dim X < n` by a cover by `n` zero-dimensional subspaces.
* In `TransformationGroups/`, `SectionFrontier.lean` joins local sections over disjoint
  open subsets of the base. When the closures cover and the omitted subset has smaller
  dimension, `SectionDimension.lean` gives the dimension of the section and its closure.
* `TransformationGroups/FreeOrbitDimension.lean` identifies the dimension of the
  preimage of any subset under a free compact Lie orbit projection with the dimension
  of its product with the group. It gives upper bounds and cases of additivity.
  `PrincipalPreimage.lean` combines estimates over orbit types for locally smooth actions.
* `Dimension/CechSeparation.lean` detects failure of zero-dimensionality by relative
  Čech cohomology in degree one. `Morita.lean` iterates suspension to obtain the
  Euclidean product formula when relative cohomology detects covering dimension.
  This includes every metrizable space of dimension at most one.
* `Dimension/StratifiedFrontier.lean` constructs one frontier meeting countably many
  locally closed strata in dimension below their respective bounds.
  `TransformationGroups/CountableStrata.lean` supplies countability of the orbit types
  of a compact Lie action on a second-countable Tychonoff space.

## Fixed-set comparison and local degree (Kushkuley and Balanov, Chapter 3)

* `TransformationGroups/DenseChains.lean` proves stabilization of fixed sets along dense
  increasing chains for actions with finitely many stabilizers. For chains of finite
  p-groups it proves uniform divisibility of nontrivial orbit sizes by powers of p
  under the connectedness and finiteness hypotheses.
* `TransformationGroups/NormSqProduct.lean` bounds the directional derivative of a
  product of squared norms of linear maps. It gives a range of regular positive levels
  on the unit sphere near the union of the kernels.
* `Index/EquivHopf/TriadCap.lean` constructs the cap product of an excisive triad by
  passing from the sum of the two relative chain subcomplexes to chains on their
  union. The projection formula is natural under maps of triads.
* In `Index/EquivHopf/`, `LocalProduct.lean` pairs products of local classes with
  cycles using excision and sphere charts. `NormalSupport.lean` proves injectivity
  of extension of supports into the zero section of a product in positive degrees
  at most the normal rank, and detection on normal fibres at the rank.
* `TriadPairing.lean` and `SupportedCap.lean` give the Kronecker pairing with
  two relative factors and naturality of capping with supports. `CupOrientation.lean`,
  `OrientationGlue.lean` and `OrderedProduct.lean` construct the ordered product
  orientation from the local cup pairing. `CapNormalization.lean` computes the sign.
  `ProductCap.lean`, `ProductCapSupport.lean` and `RetractCap.lean` project the
  cap and restrict supports. `TubeClass.lean` extends a normal class by excision.
  `NormalChart.lean` tests the class on one fibre. `BundleChart.lean`,
  `BundleThom.lean` and `BundleRetraction.lean` supply the charts, Thom class
  and contraction for vector bundles. `IntBundleThom.lean` identifies the
  integral coefficient conventions of the Thom and cap constructions.
* In `TransformationGroups/`, `RegularSphereProduct.lean` restricts the product
  estimate to isometrically embedded subspheres and gives smooth frontiers.
  `SphereTube.lean` constructs radial arcs, smooth coordinates and a collar of the
  punctured tube about a linear subsphere. `ArrangementTube.lean` gives
  equivariant deformations for finite unions of subspheres, using projections
  to intersections. `ArrangementDimension.lean` bounds the Hausdorff dimension
  of every time slice by decomposing the formula into differentiable pieces.
* `Dimension/Hausdorff.lean` bounds covering dimension in terms of Hausdorff
  dimension in finite-dimensional real normed spaces. `Dimension/RegularImage.lean`
  bounds the Hausdorff dimension of differentiable images of regular traces.
* In `Index/EquivHopf/`, `ManifoldFamily.lean` builds equivariant perturbations supported
  in an invariant open set. `ManifoldOpen.lean` treats smooth families with independent
  parameter and target dimensions. `ManifoldTransverse.lean` gives simultaneous
  transversality to finitely many kernels on a compact free set by lifting residual
  sets of regular values. `ManifoldAvoid.lean` glues small perturbations to prescribed
  values disjoint from an invariant closed cone.
* `Dimension/RegularLevel.lean` bounds the covering dimension of subsets of regular
  fibres by the difference of the model dimensions, including countable families of
  levels and the empty case.

## Extension and topological comparison (Kushkuley and Balanov, Sections 1.3 and 2.1)

The extension problem starts with an equivariant map on a closed invariant subset. The
orbit types outside that subset determine the fixed sets in which to solve the ordinary
extension problems.

* `Dimension/FiniteSections.lean` gives continuous choices on `n + 1` closed sets from
  local continuous choices on a paracompact Hausdorff base of dimension at most `n`.
  `TransformationGroups/StratumSections.lean` supplies representatives in the fixed
  subspace. `OrbitTypeInduction.lean` adjoins one relative stratum at a time.
  `SaturationGlue.lean` and `RelativeOrbitExtension.lean` extend across a closed section
  and all its translates. The latter treats global and neighbourhood extension by specifying
  where a neighbourhood must be covered.
* In `TransformationGroups/`, `GENRExtension.lean` gives equivariant retractions for
  the Weyl action on a fixed set. `HomotopyDimension.lean` controls the quotient dimension
  on a cylinder. `HomotopyExpansion.lean` and `CylinderData.lean` handle the prescribed
  homotopy and its endpoints. `SphereAction.lean` and `TrivialFixed.lean` describe
  induced sphere actions and fixed sets for the trivial subgroup.
* In `Dimension/`, `SmallFrontier.lean`, `CompactFrontier.lean` and
  `DisjointRefinement.lean` bound the dimension of frontiers and disjoint refinements
  in locally Euclidean spaces. `Sphere.lean` treats connectivity and retraction for
  spheres. `FreeTarget.lean` gives a dimension obstruction for maps to free spaces.
* `Dimension/ZeroMesh.lean` uses a partition of unity with signed coefficients to
  approximate a real function with control of the zero set at one scale.
  `SimultaneousFrontier.lean` uses Baire category and Tietze extension to impose
  all scales on countably many closed subspaces of a compact metrizable space.
  `TransformationGroups/MixedCover.lean` applies this result to translated fixed sets
  to construct finite slice covers with a separate frontier bound for each subgroup.
* `Dimension/EmptyInterior.lean` bounds the dimension of a closed nowhere dense set
  in a manifold by translating it off the rational grid in each chart.
  `TransformationGroups/FinitePrincipal.lean` and `FiniteManifold.lean` identify the
  principal stabilizer with the kernel and bound the dimension of the nonprincipal
  locus. `FiniteSubgroupModulus.lean` gives the least common multiple of the orders
  of finite subgroups of an abstract group, including the unbounded case.
* In `TransformationGroups/`, `InvariantFrontier.lean` and `FreeCover.lean` give
  invariant neighbourhoods and covers by translates of small sets. `FreePieces.lean` and
  `MixedPieces.lean` partition a compact invariant set missing their frontiers.
  `OrbitDivisor.lean` relates free subgroups and orbit sizes. `TorusPrimeSubgroups.lean`
  finds large prime-order subgroups avoiding finitely many proper closed subgroups of a
  torus. `CircleTranslation.lean` gives the compactified translation example.
* In `Index/EquivHopf/`, `RadialAction.lean` extends sphere homeomorphisms along rays.
  `ConeExtension.lean` extends an equivariant sphere map on a neighbourhood into the
  closed ball. `CylinderDegree.lean` and `SphereJoin.lean` compute the degree of a join.
  `ManifoldBall.lean` gives a smooth regular perturbation near the zeros of an equivariant
  extension preserving prescribed nonzero data.

The audits are `Audit/KushkuleyBalanovTopology.lean` and `Audit/KushkuleyBalanovDegree.lean`.

## Equivariant CW complexes (T. tom Dieck, *Transformation Groups*, Sections II.1–II.3)

`GCW/` develops relative `G`-CW complexes for a topological group `G`, assumed locally compact
where adjunction spaces are formed. The definition in `GCW/Basic.lean` underlies the formalization
of tom Dieck's book (`books/transformation-groups`). A relative `G`-complex `RelGCWComplex G C D`
is a pair of subsets of an ambient `G`-space with skeleta `skeletonLT n = X_{n-1}` as data. For
each `n`, `IsGCellAttachment` asserts that `X_n` is obtained from `X_{n-1}` by attaching equivariant
cells `G/H × Dⁿ`. A presentation (`GCellAttachment`) gives closed isotropy groups `H_j`
and maps `φ_j : Dⁿ → X^{H_j}` adjoint to the characteristic maps. The disk is modelled by
the cube `[-1, 1]ⁿ` (`CubeDisk`) as in Mathlib's `Topology.RelCWComplex`. Closedness refers to
the ambient space.

* `Adjunction.lean`: adjunction spaces `Y ∪_f X` (`AdjunctionSpace`), the closed embedding of `Y`
  and the open embedding of `X ∖ A` (II(1.1)), the action of `G` (continuous for locally compact
  `G`), the pushout property, `G`-cofibrations (`IsGCofibration`) and their cobase change (II(1.2)).
* `CellAttachment.lean`: `GCellAttachment`, open and closed cells, the pushout topology
  (`isQuotientMap_total`), continuity of maps and homotopies out of `B` (`continuousOn_of`,
  `continuousOn_prod_of`), no cells, one fixed point, unions, smaller bases.
* `CellAttachmentHausdorff.lean`: radial thickenings and the Hausdorff property (II(1.4),
  `GCellAttachment.t2Space`). `CellAttachmentHomotopy.lean`: extension of maps and homotopies over
  the cells (`exists_extend_prod`, II(1.5) `exists_homotopy_rel`). `AttachCells.lean`: existence of
  cell attachments to a `G`-space (II(1.3), `exists_gCellAttachment_adjunction`).
* `Basic.lean`: `RelGCWComplex`, `GCWComplex`, skeleta, chosen cells. `Topology.lean`: II(1.6), the
  Hausdorff property (`t2Space`), closedness on closed cells (`isClosed_iff_closedCell`), compact
  subsets (`exists_finset_of_isCompact`).
* `Subcomplex.lean`: subcomplexes (`IsSubcomplex`, II(1.7)–(1.9)), points with isotropy in a closed
  family (II(1.12), `isSubcomplex_isotropyIn`). `Constructions.lean`: attaching cells (II(1.10),
  `attachCells`), a fixed base point as a `0`-cell (`ofPoint`). `Quotient.lean`: `X/E`
  (`Collapse`) and quotients by subcomplexes (II(1.11), `quotient`).
* `Discrete.lean`: discrete groups: CW complexes with cellular actions (`IsCellularAction`,
  II(1.15), `toGCWComplex`) and restriction to subgroups (II(1.16), `RelGCWComplex.restrict`).
* `Colimit.lean`: products with locally compact spaces (closed sets and continuity on `W × B` and
  `W × C` from the cells and the skeleta). `Induced.lean`: induced complexes `G ×_H Y` (II(1.13),
  `RelGCWComplex.induce`); `InducedPushout.lean`: induction preserves attaching spaces (Exercise
  II.1.17.6, `TwistedProduct.exists_adjunctionHomeomorph`).
* `FixedPoints.lean`: fixed points of attaching spaces (Exercise II.1.17.5,
  `AdjunctionSpace.isClosedEmbedding_fixedMap`) and of complexes, as `NH`-complexes for compact
  (Lie) groups (II(1.14), `RelGCWComplex.fixedPoints`, `fixedPointsOfLieGroup`, from Bredon's
  Corollary II.5.7); `Weyl.lean`: the `WH`-action on `X^H` and `RelGCWComplex.toWeyl`.
* `OpenCell.lean`: coordinates `G/K_j × int Dⁿ` on the open cells, deformations of one cell;
  `Compression.lean`: pushing maps of disks off open cells and compressing into skeleta, the
  `n`-connectedness of `(Y^H, Y_n^H)` (II(2.4), `isNConnectedPair_fixedPoints`,
  `IsNConnectedPair`).
* `Lifting.lean`: the disk lifting property `HasDiskLifting` (for `n`-connected maps,
  Exercise II.2.11.1, and for `n`-connected pairs) and the relative lifting problem for one disk;
  `Extension.lean`: extending homotopies and lifts over relative `G`-complexes cell by cell
  (`exists_extend_lift`); `Whitehead.lean`: `ν`-equivalences (`IsNuEquivalence`), the cellular
  dimension (`DimLE`, `DimLT`), II(2.5) and cellular approximation II(2.1)
  (`exists_cellular_homotopy`); `Cylinder.lean`: the cylinder `(C × I, C × ∂I ∪ D × I)`;
  `WhiteheadSets.lean`: `G`-homotopy sets (`GHomotopySet`), II(2.6) and the equivariant Whitehead
  theorem II(2.7) (`exists_gHomotopyEquiv`).
* `ClassicalCW.lean`: for a discrete group, a relative `G`-complex is a classical relative CW
  complex (`RelGCWComplex.toRelCWComplex`) with the ordinary cells `(j, gH_j)`, the same skeleta
  (`coe_skeletonLT_toRelCWComplex`) and translations permuting the characteristic maps
  (`GCellAttachment.smul_ordMap`); closure finiteness for ordinary cells
  (`exists_finset_ordCell_of_isCompact`).
* `CellularChains.lean`: for a discrete group, the cellular chain complex as a complex of
  representations (II(3.1), `RelGCWComplex.cellularChains`, built on TauCeti's cellular homology),
  the permutation of the cellular basis (`cellularChains_basis`), freeness over `R[G]` for free
  cells (`cellularChainsIsoFree`), equivariant cochains and cohomology (II(3.2), (3.3),
  `cellularCochains`, `cellularCohomology`), cochains as functions on cells
  (`cellularCochainsEquiv`), vanishing without cells, and functoriality for cellular `G`-maps
  (II(3.5), `cellularChainsMap`, `cellularCohomologyMap`).
* [`GCW/OrbitSpaceCW.lean`](TopComb/GCW/OrbitSpaceCW.lean) gives a relative CW
  structure on the full orbit pair when the orbit space is Hausdorff
  (`RelGCWComplex.orbitCW`, Exercise II.1.17.2).
  [`BorelCofibration.lean`](TopComb/GCW/BorelCofibration.lean)
  proves equivariant homotopy extension for the base of a relative `G`-complex
  (`RelGCWComplex.isGCofibration`, Exercise II.1.17.3).
  See [`Audit/GCWCofibration.lean`](Audit/GCWCofibration.lean).
* [`OrbitComplex.lean`](TopComb/GCW/OrbitComplex.lean) constructs the `G/N`-complex on
  `N`-orbits for an open normal subgroup `N`.
  [`OrbitDisk.lean`](TopComb/GCW/OrbitDisk.lean),
  [`OrbitChart.lean`](TopComb/GCW/OrbitChart.lean),
  [`OrbitExcision.lean`](TopComb/GCW/OrbitExcision.lean) and
  [`OrbitAttachment.lean`](TopComb/GCW/OrbitAttachment.lean) compute the relative homology
  of successive skeleta by excision and suspension.
  [`OrbitLabels.lean`](TopComb/GCW/OrbitLabels.lean) and
  [`OrbitPair.lean`](TopComb/GCW/OrbitPair.lean) identify projection on each relative
  homology group with passage to orbits on the disk labels.
* [`OrbitChains.lean`](TopComb/GCW/OrbitChains.lean),
  [`OrbitComparison.lean`](TopComb/GCW/OrbitComparison.lean) and
  [`OrbitCohomology.lean`](TopComb/GCW/OrbitCohomology.lean) show that for an open
  path-connected normal subgroup `N` with Hausdorff `X/N`, projection induces
  isomorphisms on cellular chains and equivariant cohomology (`componentChainsIso`,
  `componentCohomologyIso`). This applies to `G/G₀` for compact locally path-connected
  groups acting on Hausdorff spaces.
  [`OrbitFunctor.lean`](TopComb/GCW/OrbitFunctor.lean) gives functoriality for cellular maps.
  [`OrbitGenerators.lean`](TopComb/GCW/OrbitGenerators.lean),
  [`OrbitBasis.lean`](TopComb/GCW/OrbitBasis.lean) and
  [`OrbitFree.lean`](TopComb/GCW/OrbitFree.lean) give a basis indexed by components of
  the cell orbits. For free cells the chains are free over `R[G/N]` and cochains are
  functions on the equivariant cells (`componentCochainsEquiv`).
  See [`Audit/ComponentQuotient.lean`](Audit/ComponentQuotient.lean) for II(3.1)–(3.5).
* `Obstruction.lean`: the obstruction cochain `h_* ∂` of a `G`-map on a skeleton with values in
  `Hₙ(Y; R)` (II(3.11), `RelGCWComplex.obstructionCochain`), its cellular description, its
  vanishing for extendable maps, naturality in `Y`, and the cocycle property (II(3.12),
  `obstructionCochain_isCocycle`).
* `ObstructionExtension.lean`: naturality of the obstruction cochain in cellular `G`-maps
  (`obstructionCochain_precomp`); for `n ≥ 2`, an `(n − 1)`-connected target and free
  `(n + 1)`-cells, a `G`-map on `Xₙ` extends over `Xₙ₊₁` exactly when its obstruction cochain
  vanishes (II(3.11), `obstructionCochain_eq_zero_iff_exists_extend`), by TauCeti's null-homotopy
  criterion for spheres in highly connected spaces.
* `Suspension.lean`: for a discrete group, the suspension of cellular chains
  `Cₙ(X, A) → Cₙ₊₁(X*, A*)` into the cylinder (`RelGCWComplex.cellularSuspension`, the suspension
  of pairs of `Homology/RelativeSuspension.lean` followed by the inclusion of
  `(I × Xₙ, ∂I × Xₙ ∪ I × Xₙ₋₁)` into the skeletal pair of the cylinder), which anticommutes with
  the cellular differentials (II(3.8), `cellularSuspension_d`).
* `SuspensionIso.lean` (II(3.9)) proves that the inclusion after suspension is an excision
  isomorphism by stretching the two ends into open collars. For discrete `G`, the resulting
  equivariant chain isomorphism with sign `(−1)ⁿ` induces the shift
  `Hⁿ_G(X, A; M) ≅ Hⁿ⁺¹_G(X*, A*; M)` in cellular cohomology
  (`signedCellularSuspensionIso`, `cellularCohomologySuspensionIso`).

* `RelSubcomplex.lean`: the relative complex `(C, E)` of a subcomplex `E ⊇ D`, with skeleta
  `E ∪ X_{n-1}` (`IsSubcomplex.rel`, `GCellAttachment.relUnion`), and for a cellular action of a
  discrete group on a CW complex and an invariant Mathlib subcomplex `E`, the relative `G`-complex
  `(C, E)` (`IsCellularAction.toRelGCWComplex`).
* `FreeExtension.lean`: for a complex that is free off its base and a space with `π_k = 0` for
  `k < m`, every `G`-map on the base extends to the `m`-skeleton
  (`exists_extend_skeletonLT_of_free`), and to the whole complex if it has dimension at most `m`
  (`exists_extend_of_free`).
* `ObstructionDifference.lean`: the difference cochain of two `G`-maps on `Xₙ` that agree on
  `Xₙ₋₁` (`differenceCochain`) and the coboundary formula `c(g₀) − c(g₁) = δ d(g₀, g₁)`
  (`obstructionCochain_sub_eq`); homotopy invariance of the obstruction cochain; for free
  complexes and `(n − 1)`-connected targets, `G`-homotopies on `Xₙ₋₁`, homotopy extension, the
  independence of the obstruction class of the map on `Xₙ`
  (`obstructionCochain_sub_isCoboundary_of_free`), its vanishing when the restriction to `Xₙ₋₁`
  extends over `Xₙ₊₁`, and the absence of an extension for a nonzero class
  (`not_exists_extend_of_not_isCoboundary`), after tom Dieck II(3.13)–(3.15).
* `DifferenceTransport.lean` and `DifferenceHomotopy.lean` give the difference cochain for
  a prescribed homotopy on the lower skeleton, its coboundary, and the formulas for reversal
  and concatenation. `DifferenceSuspension.lean` identifies it with the negative pullback
  of the cylinder obstruction. `DifferenceClass.lean` descends the obstruction to the
  restriction image and proves exactness for zero cellular boundary. `DifferencePrimary.lean`
  gives extensions and primary obstruction classes for free relative complexes.
  These results of II(3.10), (3.13)–(3.15) are checked in `Audit/EquivariantDifference.lean`.
* `GCW/RealizationCells.lean`, `RealizationClass.lean`, `RealizationClassification.lean`,
  `RealizationCylinder.lean`, `RealizationDisk.lean`, `RealizationExact.lean`,
  `RealizationHurewicz.lean`, `RealizationImage.lean`, `RealizationNaturality.lean`,
  `RealizationRelative.lean`, `RealizationRestriction.lean`, and `RealizationSequence.lean`
  realize arbitrary difference cochains on free cells, prove exactness without a boundary
  assumption and classify relative homotopy classes by the difference class in II(3.10), (3.13),
  (3.16) and (3.17). See `Audit/ObstructionRealization.lean`.
* `GCW/FundamentalClass.lean` characterizes the fundamental class by its Kronecker
  evaluation, the inverse Hurewicz isomorphism.
  `FundamentalKronecker.lean`, `FundamentalComparison.lean`, `FundamentalCellular.lean`,
  `FundamentalRestriction.lean`, `FundamentalWhole.lean` and `FundamentalBijection.lean`
  compare cellular and singular cohomology on the skeleta and the whole complex, giving an
  isomorphism in the ordinary case. `FundamentalPrimary.lean`, `FundamentalIdentification.lean`,
  `FundamentalDifference.lean`, `FundamentalGamma.lean`, `FundamentalPullback.lean` and
  `FundamentalSigned.lean` express the primary obstruction and the homotopy difference by
  pullbacks of the fundamental class, with both suspension sign conventions.
  For `n ≥ 2`, `FundamentalDegree.lean` proves Hopf's degree criterion for maps from CW
  complexes of dimension at most `n` to `(n − 1)`-connected targets with infinite cyclic `πₙ`.
  See `Audit/ObstructionFundamental.lean` for II(3.18)–(3.20).

The audits are `Audit/GCW.lean`, `Audit/CellularSuspension.lean` and
`Audit/GCWObstructionClass.lean`.

## The suspension of pairs (T. tom Dieck, *Transformation Groups*, II(3.6)–(3.8))

`Homology/RelativeSuspension.lean` (1 module, about 1,050 lines): the product with the canonical
class `z ∈ H₁(I, ∂I)` in singular homology, `σ_z : Hₚ(Y, Q) → Hₚ₊₁(I × Y, ∂I × Y ∪ I × Q)`
(`RelativeSuspension.suspension`), for a space `Y`, any subset `Q` and coefficients in an abelian
category with coproducts, built from the prism operator of the homotopy `(t, y) ↦ (t, y)` (TauCeti's
relative homotopy invariance) without a cross product of pairs: the boundary formula
`∂(z × c) = i₁ c - i₀ c - z × ∂c` on chains (`chain_formula`, `liftCycles_suspension_δ`) and on
absolute classes (`singularHomologyπ_suspension_δ`), the boundary of triples
`(I × Y, ∂I × Y ∪ I × Q, ∂I × Y ∪ I × S)` (`suspension_comp_outerTriple_δ`, II(3.7)), naturality
(`suspension_naturality`), and the suspension isomorphism for every pair (`isIso_suspension`, by
the triple `(I × Y, ∂I × Y ∪ I × Q, 0 × Y ∪ I × Q)`, excision of `[0, 1/2) × Y` and a deformation).
Relative classes are handled by generalized elements (`singularHomology_hom_ext`). The audit is
`Audit/RelativeSuspension.lean`.

## External products of pairs (T. tom Dieck, *Transformation Groups*, II(3.6)–(3.7))

* [`CrossPairs.lean`](TopComb/Homology/CrossPairs.lean),
  [`CrossTriple.lean`](TopComb/Homology/CrossTriple.lean) and
  [`CrossHomology.lean`](TopComb/Homology/CrossHomology.lean) construct
  `RelativeProduct.cross` by descending the singular shuffle to two relative
  chain complexes. Multiplication by a degree-`p` class commutes with the
  connecting map of a triple up to the sign `(−1)ᵖ` and inclusion
  (`cross_boundary`). The first pair and the second triple are arbitrary.
* [`CrossTensor.lean`](TopComb/Homology/CrossTensor.lean),
  [`CrossChains.lean`](TopComb/Homology/CrossChains.lean) and
  [`CrossLifts.lean`](TopComb/Homology/CrossLifts.lean) give the signed
  boundary formula on chains and lifted relative classes. The boundary
  lands in the homology of `A × Y ∪ X × B` (`cross_lifts_boundary`).
  [`CrossRepresentatives.lean`](TopComb/Homology/CrossRepresentatives.lean),
  [`CrossFaces.lean`](TopComb/Homology/CrossFaces.lean) and
  [`CrossLeibniz.lean`](TopComb/Homology/CrossLeibniz.lean) separate the
  two face products modulo `A × B` in all bidegrees of positive total
  degree (`cross_leibniz`).
* [`CrossNaturality.lean`](TopComb/Homology/CrossNaturality.lean) proves
  naturality in maps of both pairs. [`CrossAbsolute.lean`](TopComb/Homology/CrossAbsolute.lean)
  and [`CrossOneFace.lean`](TopComb/Homology/CrossOneFace.lean) compute the
  absolute boundary when either class lifts from its ambient space.
  See [`Audit/CellularProducts.lean`](Audit/CellularProducts.lean).
* [`CrossPrismVertex.lean`](TopComb/Homology/CrossPrismVertex.lean)
  computes multiplication by a vertex after the left unitor.
  [`CrossPrismInterval.lean`](TopComb/Homology/CrossPrismInterval.lean)
  constructs the oriented interval class from the identity path and
  identifies the coefficient and pair maps.
  [`CrossPrismBoundary.lean`](TopComb/Homology/CrossPrismBoundary.lean)
  computes the boundary modulo the bottom and sides of the cylinder.
  [`CrossPrismComparison.lean`](TopComb/Homology/CrossPrismComparison.lean)
  proves that multiplication by this class agrees with the prism map on
  relative homology (`PrismProduct.intervalProduct_eq_suspension`).
  [`CrossPrismCellular.lean`](TopComb/Homology/CrossPrismCellular.lean)
  identifies the map in II(3.8) on cellular chains for discrete groups and
  proves its anticommutation with the differentials.
  See [`Audit/ProductSuspension.lean`](Audit/ProductSuspension.lean).

## Equivariant homotopy and degree theory (T. tom Dieck, *Transformation Groups*, II §§4–6)

Four modules of `EquivariantHomotopy/` for the formalization of tom Dieck's book
(`books/transformation-groups`):

* `NormMap.lean`: the norm `N f = Σ_w w f w⁻¹` from additive to `W`-equivariant maps of
  `ℤW`-modules, `N(u f v) = u N(f) v` and surjectivity for free modules (II(4.5), `normMap`,
  `normMap_comp_comp`, `normMap_surjective`).
* `CyclicSubgroupSums.lean`: `Σ_g a(g) = Σ_(C) [G : NC] a*(C)` for class functions on a finite
  group, over conjugacy classes of subgroups with `a*(C)` the sum over the generators of `C`
  (II(5.8), `sum_eq_sum_conjClasses_index_smul_genSum`); the conjugacy class of `C` has
  `[G : NC]` members (`card_orbit_conjAct`).
* `CyclotomicDegreeSums.lean`: the numbers `n(V − W, C) = Σ_{k ∈ (ℤ/c)ˣ} λ₋₁(W_C − V_C)(γ^k)`
  (`degreeSum`) are traces from `ℚ(ζ)` to `ℚ` (`degreeSum_eq_trace`), hence rational, integers
  when each `V_i` has a power among the `W_j` (`exists_int_degreeSum`), and `1` for `c = 1`
  (II(5.10)).
* `PointedCoinduction.lean`: pointed `G`-homotopy sets `PointedGHomotopySet G A a₀ B b₀`
  (`[A, B]^G_0`) and the bijection `[res_H A, C]^H_0 ≅ [A, Top_H(G, C)]^G_0` (II(6.10),
  `exists_coinducedPointedHomotopyEquiv`).

The audit is `Audit/EquivariantHomotopy.lean`.

## Exterior characters and degree congruences (T. tom Dieck, *Transformation Groups*, II §5)

* [`GroupTheory/ExteriorTrace.lean`](TopComb/GroupTheory/ExteriorTrace.lean)
  identifies traces of exterior powers with sums of principal minors over a
  commutative ring. [`ExteriorPolynomial.lean`](TopComb/GroupTheory/ExteriorPolynomial.lean)
  gives the signed exterior polynomial and the character formula
  `χ(λ₋₁ V)(g) = det(1 − ρ(g))` (`ExteriorCharacters.character_lambda`).
* [`ExteriorContinuous.lean`](TopComb/GroupTheory/ExteriorContinuous.lean)
  proves continuity of exterior powers and injectivity of the character map
  for compact groups over `ℝ` or `ℂ`. [`ExteriorMultiplicative.lean`](TopComb/GroupTheory/ExteriorMultiplicative.lean)
  proves `λ₋₁(V ⊕ W) = λ₋₁(V) λ₋₁(W)` in the continuous representation ring.
  [`ExteriorVirtual.lean`](TopComb/GroupTheory/ExteriorVirtual.lean) and
  [`ExteriorRestriction.lean`](TopComb/GroupTheory/ExteriorRestriction.lean)
  extend exterior operations to virtual classes and prove their addition and
  restriction identities (`operation_add`, `res_operation`).
* [`ExteriorMoving.lean`](TopComb/GroupTheory/ExteriorMoving.lean) and
  [`ExteriorCyclic.lean`](TopComb/GroupTheory/ExteriorCyclic.lean) split off the
  fixed subspace for the closed cyclic subgroup generated by `g`. The exterior
  character of the complement is nonzero at `g` (`value_ne_zero`).
  [`ExteriorRational.lean`](TopComb/GroupTheory/ExteriorRational.lean) and
  [`ExteriorCharacters.lean`](TopComb/GroupTheory/ExteriorCharacters.lean) prove
  rationality of the sums of character quotients over generators of finite
  cyclic groups (`generator_quotient_rat`, `number_rat`).
* [`ExteriorDivisibility.lean`](TopComb/GroupTheory/ExteriorDivisibility.lean)
  and [`ExteriorIntegral.lean`](TopComb/GroupTheory/ExteriorIntegral.lean)
  use Adams orbits to prove divisibility of exterior classes for cyclic
  groups and integrality of `n(V − W, C)` for equal fixed dimensions on
  every subgroup of `C` (`number_int`).
  [`ExteriorCongruence.lean`](TopComb/GroupTheory/ExteriorCongruence.lean)
  and [`ExteriorInvolution.lean`](TopComb/GroupTheory/ExteriorInvolution.lean)
  derive the degree congruence and the order-two example from the restriction
  identity `DegreeEquation`. See [`Audit/ExteriorCharacters.lean`](Audit/ExteriorCharacters.lean).

## Torus and homotopy representations (T. tom Dieck, *Transformation Groups*, II §§5, 10 and III §5)

* [`TorusWeights.lean`](TopComb/EquivariantHomotopy/TorusWeights.lean) decomposes the trace of a real representation of a compact abelian
  group into circle characters by simultaneous unitary diagonalization.
  [`WeightFixed.lean`](TopComb/EquivariantHomotopy/WeightFixed.lean) counts the weights trivial on each closed subgroup by Haar integration.
  [`UpperCounts.lean`](TopComb/EquivariantHomotopy/UpperCounts.lean) recovers multiplicities in finite families from their counts on
  principal upper sets of any partially ordered set.
* [`TorusKernels.lean`](TopComb/EquivariantHomotopy/TorusKernels.lean) proves that circle characters with the same kernel agree up to
  inversion for compact connected groups. [`TorusRigidity.lean`](TopComb/EquivariantHomotopy/TorusRigidity.lean) recovers the real character
  and the continuous linear isomorphism from fixed dimensions.
  [`ContinuousDimensions.lean`](TopComb/EquivariantHomotopy/ContinuousDimensions.lean) gives the additive dimension homomorphism on the real
  representation ring and proves injectivity for compact connected abelian groups.
  For a torus, [`TorusFinite.lean`](TopComb/EquivariantHomotopy/TorusFinite.lean) reduces the comparison to finite subgroups using
  density of torsion in each closed subgroup.
* [`HomotopySpheres.lean`](TopComb/EquivariantHomotopy/HomotopySpheres.lean) proves uniqueness of the index of a homotopy sphere, including
  the empty space and the zero-sphere. [`HomotopyRepresentation.lean`](TopComb/EquivariantHomotopy/HomotopyRepresentation.lean) defines the
  versions on pp. 168 and 171. [`FixedHomotopy.lean`](TopComb/EquivariantHomotopy/FixedHomotopy.lean) restricts equivariant homotopy
  equivalences to the fixed spaces and proves invariance of their dimensions.
* [`LinearDimensions.lean`](TopComb/EquivariantHomotopy/LinearDimensions.lean) describes the largest overgroup of a subgroup preserving the
  fixed dimension on a linear sphere. [`SphereIsotropy.lean`](TopComb/EquivariantHomotopy/SphereIsotropy.lean) realizes it as a stabilizer
  for nonzero fixed subspaces with finitely many stabilizers, and realizes intersections.
  [`TorusSpheres.lean`](TopComb/EquivariantHomotopy/TorusSpheres.lean) turns equivariant homotopy equivalence of linear torus spheres into
  linear isomorphism and equivariant homeomorphism.

See [`Audit/TorusRigidity.lean`](Audit/TorusRigidity.lean).

## Moduli of discontinuity and equivariant sphere maps (arXiv:2511.07636)

For Adams, Frick, Harrison, Sadovek and Superdock, *Quantifying discontinuity*
([`papers/2511.07636`](../papers/2511.07636/README.md)).

* `Discontinuity/AngularSphere.lean` (namespace `TopComb.Discontinuity`): the unit sphere of a
  real inner product space with the angle as distance and the norm sphere's uniformity
  (`AngSphere`, `AngSphere.uniformity_eq`, `dist_eq_angle`); chord–angle comparisons, the
  antipodal map as an isometry, radial normalization (`AngSphere.normalize`,
  `continuous_normalize`), maps along linear isometries, the isometry with `Rips.GeoSphere`
  (`geoSphereIsometry`) and `modDisc_comp_isometry`.
* `Discontinuity/SphericalJung.lean`: the spherical Jung bound in any finite-dimensional real
  inner product space, including subspaces with the induced inner product
  (`zero_notMem_convexHull_of_inner_finrank`, `zero_notMem_convexHull_of_dist_lt`,
  `zero_notMem_convexHull_of_dist_le`); it generalizes `Rips.zero_notMem_convexHull_of_inner`, and
  both are the unit-norm case of Jung's lemma (`Riemannian/Jung/Euclidean.lean`).
* `Discontinuity/Approximation.lean`: equivariant local convex approximation of an equivariant
  function on a metric space with an isometric action of a finite group
  (`exists_continuous_equivariant_mem_convexHull_goodBall`).
* `Discontinuity/SphereMap.lean`: an equivariant function into an angular sphere with modulus of
  discontinuity below the regular-simplex angle gives a continuous equivariant sphere map
  (`exists_continuous_equivariant_sphereMap`, `exists_continuous_odd_sphereMap`).
* `Discontinuity/Normalization.lean`: the normalization estimates for moduli of discontinuity
  (`norm_sub_normalize_mul_min_le`, `two_mul_sin_modDisc_normalize_mul_le`) and
  `modDisc_angSphere_le_pi`.
* `Tverberg/DeletedProduct.lean` (namespace `TopComb`): no equivariant map from the deleted
  product to `W_r^{⊕d} ∖ {0}` for a prime power `r`
  (`not_exists_continuousMap_X_Wne_of_isPrimePow`, through the deleted-join lift and Özaydin's
  theorem), and none from the deleted square of `sk_d Δ_{2d+2}` to `W_2^{⊕2d} ∖ {0}`
  (`not_exists_continuousMap_X_Wne_vanKampenFlores`, through Volovikov's theorem and symmetric
  chessboard connectivity).
* `MetricThickening/Barycenter.lean` (namespace `TopComb.MetricThickening`): vector-valued
  integration on metric thickenings (`linearExtVec`, `continuous_linearExtVec`) and the
  normalized barycenter of laws on an angular sphere below the regular-simplex angle
  (`normalizedBarycenter`, equivariant under linear isometries: `normalizedBarycenter_map`).
* `Rips/Critical/OddSelector.lean` and `Rips/Critical/ModulusSharp.lean` (namespace
  `TopComb.Rips`, from Theorems 7.1, 7.6 and Lemma 7.7 of arXiv:2301.00246): an equivariant
  choice of maximum-weight vertices on a free flag complex (`exists_odd_vertex_selector`) and the
  odd function it induces from an equivariant map into the realization
  (`exists_odd_modDisc_le_of_flagMap`); odd functions `Sᵏ → Sⁿ` with modulus of discontinuity at
  most `c_{n,k} + ε` (`exists_odd_modDisc_le`), so `c_{n,k}` is the infimum of these moduli
  (`odd_modDisc_iInf_eq_cnk`), and odd functions `Sⁿ⁺¹ → Sⁿ` attaining the Dubins–Schwarz bound
  (`dubinsSchwarz_attained_all`).

`Audit/Discontinuity.lean` guards these results.

## Metric thickenings, Borsuk–Ulam theorems and orbitopes (arXiv:1907.06276)

For the Borsuk–Ulam theorems of Section 3 of Adams, Bush and Frick, *Metric thickenings,
Borsuk–Ulam theorems, and orbitopes* ([`papers/1907.06276`](../papers/1907.06276/README.md)).

* `Convex/LimitCombination.lean` (namespace `TopComb`): compactness for convex combinations. For
  a continuous map `f : X → E` from a compact metric space to a finite-dimensional real normed
  space, if for every `r > r₀` some set of pairwise distances at most `r` has the origin in the
  convex hull of its image, then so does a finite set of pairwise distances at most `r₀`
  (`exists_finset_zero_mem_convexHull_of_forall_lt`, diameter form
  `exists_finset_diam_le_of_forall_lt`); the steps are Carathéodory's theorem with points of the
  source (`exists_weights_of_zero_mem_convexHull`) and compactness of tuples with convex weights
  (`exists_weights_of_forall_pos`).
* `Rips/ConvexZero.lean` (namespace `TopComb.Rips`): if the antipodal action on `VR(M; r)` has
  coindex at least `m`, every odd vertex map to `ℝᵐ` has the origin in the convex hull of its
  values on a simplex (`exists_face_zero_mem_convexHull`; for odd maps on the geodesic sphere
  `exists_finset_zero_mem_convexHull_of_coindex`); with compactness, `c_{d,m} ≤ r₀ < π` gives a
  finite set of diameter at most `r₀` (`exists_finset_diam_le_of_cnk_le`).
* `Rips/OrthogonalCircles.lean` (namespace `TopComb.Rips`): `Sᵖ` and `S^q` in orthogonal blocks
  of `S^{p+q+1}` (`embedLeft`, `embedRight`, at angle `π/2`: `θ_embedLeft_embedRight`); for
  `π/2 ≤ r < π` the union of two finite antipodal samples has coindex at least `a + b + 1` at
  scale `r` (`exists_sample_coindexGE_join`, by `coindexGE_of_joinMap`); circle samples have
  coindex `2l + 1` above `2πl/(2l+1)` (`exists_circleSample_coindexGE`); `n` orthogonal circle
  samples give coindex `2kn + 2n − 1` on `S^{2n−1}` (`exists_orthogonalSample_coindexGE`) and
  `c_{2n−1, 2kn+2n−1} ≤ 2πk/(2k+1)` (`cnk_sphere_odd_le`, `cnk_sphere_odd_le'`), the bound of
  arXiv:1907.06276 cited in Remark 4.2 of arXiv:2106.14677.

`Audit/ThickeningsBorsukUlam.lean` checks these results and guards their axioms.

For Section 5 of the same paper:

* `MetricThickening/LinearHomotopy.lean` (namespace `TopComb`): the convex combination
  `(1 − s)μ + sν` of finite probability laws (`FiniteProbability.mix`) satisfies
  `W₁((1 − s)μ + sν, (1 − s')μ' + s'ν') ≤ |s − s'| W₁(μ, ν) + W₁(μ, μ') + W₁(ν, ν')`
  (`FiniteProbability.dist_mix_le`) and is continuous (`FiniteProbability.continuous_mix`); in
  `VR^m(X; δ)` it is defined for pairs whose supports together have diameter at most `δ`
  (`MetricThickening.Compatible`, `MetricThickening.mix`) and continuous there
  (`MetricThickening.continuous_mix`, Lemma 3.9 of Adamaszek–Adams–Frick, arXiv:1706.04876);
  `MetricThickening.linearHomotopy` is the linear homotopy between two such families of laws.
  A law is joined to the Dirac mass at a point of its support by such a segment
  (`MetricThickening.mixPath`), so `VR^m(X; δ)` is path-connected when `X` is and `δ ≥ 0`
  (`MetricThickening.pathConnectedSpace`).
* `MetricThickening/FewAtoms.lean` (namespace `TopComb`): for a compact metric space `X`, a
  closed set of laws of `VR^m(X; δ)` with at most `N` atoms each is compact
  (`MetricThickening.isCompact_of_isClosed_of_card_support_le`), since the laws
  `Σ_i w_i δ_{y_i}` (`FiniteProbability.simplexLaw`) depend continuously on their compact set of
  parameters (`MetricThickening.continuous_simplexLawThick`).

`Audit/ThickeningsLinearHomotopy.lean` checks these results and guards their axioms.

For Sections 2–5 of the same paper (the orbitopes and the homotopy types of circle thickenings;
the package `papers/1907.06276` keeps its result names as aliases of these):

* `MetricThickening/Circle/` (namespace `TopComb.CircleThickening`): Theorems 1–3 (odd maps with
  zeros in convex hulls of small sets, `OddMaps.lean`); raked trigonometric polynomials and the
  Barvinok–Novik orbitopes `B_{2k}`, the determinant of Lemma 16, the sign pattern of Lemma 19, the
  faces of `B_2` and `B_4` (Theorem 11), the faces of `B_{2k}` for every `k` (Corollary 12,
  `exists_vertices_properFace`, `FaceStructure.lean`: a raked polynomial of degree at most `2k − 1`
  with positive maximum attains it at no more than `2k − 1` points, pairwise at most
  `2π(k−1)/(2k−1)` apart, with affinely independent moment points), the laws representing boundary
  points, the maps `sm_{2k}`, `p` (`radialProj`) and `ι` of Section 5, Lemma 20, Corollary 21 and
  Theorem 23 for every `k` (`CaseGeneral.lean`), Farkas' lemma (Lemma 24, `farkas_alternative`), the
  cone lemmas (Lemma 25, Theorem 26, Proposition 28, Corollary 29) and Proposition 30. The open
  Conjectures 6 and 22 are definitions (`SphereHomotopyType`, `DiameterConditionAt`,
  `DiameterCondition`, in `DiameterCondition.lean`); Theorem 23
  (`diameterCondition_imp_sphereHomotopyType`: Conjecture 22 for `k` implies Conjecture 6 for `k`)
  is proved from the conditional form `sphereHomotopyType_of_diameterCondition` (`ι` continuous and
  `sm_{2k} ∘ ι = id`), and Conjecture 22 is proved for `k = 1` (`diameterCondition_one`) and for
  `k = 2` at `r = 2π/3` (`diameterConditionAt_two_critical`).
* `MetricThickening/CircleThickening.lean` (namespace `TopComb.MetricThickening`): the homotopy
  equivalences `VR^m(S¹; r) ≃ S¹` for `0 ≤ r < 2π/3` (`nonempty_circleHomotopyEquiv`) and
  `VR^m(S¹; 2π/3) ≃ S³` (`nonempty_circleCriticalHomotopyEquiv`). The second is cited in
  Section 8 of arXiv:2106.14677; the first is the `k = 0` member of the circle family of its
  Section 2.1.

`Audit/CircleThickening.lean` checks these results and guards their axioms.

## Metric thickenings of simplicial complexes (arXiv:1706.04876)

For Adamaszek, Adams and Frick, *Metric reconstruction via optimal transport*
([`papers/1706.04876`](../papers/1706.04876/README.md)).

* `MetricThickening/SphereMean.lean` (namespace `TopComb.MetricThickening`): the spherical
  barycenter has norm at most one (`norm_barycenter_le`), and at scale `δ ≤ π/2` its
  normalization is within `δ` of every support point (`dist_normalize_barycenter_le`, the
  estimate of Proposition 5.3).
* `MetricThickening/SphereSmall.lean` (namespace `TopComb.MetricThickening`): the
  normalized-barycenter homotopy equivalence `sphereHomotopyEquiv` for `0 ≤ r ≤ π/2`, with the
  Dirac inclusion as inverse, and its geodesic-sphere form `geoSphereHomotopyEquiv`
  (Proposition 5.3 for `r ≤ π/2`; cited in Section 3 of arXiv:2106.14677). An isometric
  equivalence induces one of metric thickenings (`mapIsometryEquiv`,
  `MetricThickening/Isometry.lean`).
* `GromovHausdorff/RThickening.lean` (namespace `TopComb`): Gromov's `r`-thickenings, encoded by
  an isometric embedding `f : X → Z` with every point of `Z` within extended distance `r` of its
  range (`IsRThickening`); an `r`-thickening is within correspondence Gromov–Hausdorff distance
  `r` (`IsRThickening.correspondenceEGHDist_le`).
* `MetricThickening/Complex.lean` (namespace `TopComb`): the metric thickening `K^m` of a
  simplicial complex `K` on a metric space `X`, the laws whose support is a face, for any type of
  finite vertex sets (`ComplexThickening`); the Dirac embedding is isometric
  (`ComplexThickening.isometry_diracMap`, with `FiniteProbability.dist_dirac_right`), and `K^m` is
  an `r`-thickening of `X` when every face has diameter at most `r`
  (`ComplexThickening.isRThickening_diracMap`); push-forward along a `c`-Lipschitz map is
  `c`-Lipschitz (`FiniteProbability.lipschitzWith_map_of_lipschitzWith`,
  `ComplexThickening.lipschitzWith_map`); convex combinations that stay in `K^m` are continuous
  (`ComplexThickening.continuous_mix_of_continuous`). The Vietoris–Rips and Čech complexes
  `vietorisRipsLt`, `vietorisRipsLe`, `cechLt`, `cechLe` are defined for every real scale; the
  faces of the Čech complexes have diameter at most `2r` (`dist_le_of_mem_cechLe`),
  `VR^m_≤(X; r)` is isometric to `MetricThickening X r` (`vietorisRipsLeIsometryEquiv`),
  `VR^m_<(X; r)` is empty for `r ≤ 0` (`isEmpty_vietorisRipsLt`) and `VR^m_≤(X; 0)` is isometric
  to `X` (`vietorisRipsLeZeroIsometryEquiv`). For positive scales the four complexes are also
  Mathlib simplicial complexes containing every vertex (`vietorisRipsLtComplex`,
  `vietorisRipsLeComplex`, `cechLtComplex`, `cechLeComplex`; edges
  `exists_mem_vietorisRipsLtComplex`).
  The push-forwards of a law along two maps are within the integral of the distance of the maps
  (`FiniteProbability.dist_map_map_le`).
* `MetricThickening/Mass.lean`: a law keeps at least as many support points under small
  perturbations (`FiniteProbability.isOpen_lt_card_support`), which makes the skeleta of `K^m`
  closed (Section D of arXiv:1706.04876).
* `MetricThickening/RealizationComplex.lean` (namespace `TopComb.ComplexThickening`): the
  barycentric map from TauCeti's weak realization `|K|` to `K^m` is a continuous bijection
  (`ofRealization_bijective`, `continuous_ofRealization`), and a homeomorphism for a finite vertex
  set (`realizationHomeomorph`, `isHomeomorph_ofRealization`).
* `MetricThickening/WeightMoves.lean` (namespace `TopComb.FiniteProbability`): moving mass
  `c ≤ ν(a)` from a point `a` to a point `b` changes a finite law by at most `c · d(a, b)` in `W₁`
  (`dist_le_of_weights_eq`; used for the example for Lemma A.3 of arXiv:1706.04876).
* `GromovHausdorff/Gluing.lean` (namespace `TopComb`): the metric on `X ⊕ Y` glued along a
  nonempty relation `R` (a correspondence) of distortion at most `2ε`, `ε > 0`, with
  `d(x, y) = inf_{(x', y') ∈ R} (d(x, x') + d(y', y)) + ε` (`correspondenceGlueMetric`, through
  Mathlib's `Metric.glueMetricApprox`; Burago–Burago–Ivanov, Theorem 7.3.25); both inclusions are
  isometric (`isometry_inl_correspondenceGlue`, `isometry_inr_correspondenceGlue`) and the pairs of
  `R` are at distance `ε` (`dist_inl_inr_correspondenceGlue`). If `d_GH(X, Y) < ε`, then `X` and
  `Y` embed isometrically in a common metric space through a correspondence whose pairs are within
  `ε` (`exists_isometry_of_correspondenceEGHDist_lt`), the ambient space of Lemmas A.1 and A.3 of
  arXiv:1706.04876.
* `Spaces/QuotientJoinTopology.lean` and `Spaces/SphereJoin.lean` (namespace
  `TopComb.QuotientJoin`): maps and homeomorphisms of the factors induce maps and homeomorphisms
  of joins (`map`, `congr`, in the first module), and the join of two spheres is a sphere,
  `Sᵃ ∗ Sᵇ ≅ S^{a+b+1}` through `[(x, y, t)] ↦ (√t x, √(1 − t) y)`
  (`sphereHomeomorph`; Remark 5.5 of arXiv:1706.04876, `S¹ ∗ S¹ ≅ S³`).

`Audit/ThickeningComplex.lean`, `Audit/GromovHausdorffGluing.lean`,
`Audit/ThickeningWeightMoves.lean`, `Audit/SphereSmall.lean` and `Audit/SphereJoin.lean` check
these results and guard their axioms.

## Cubes, Hamming Vietoris–Rips complexes and index bounds (arXiv:2604.01510)

For Frick, Hosseini and Vasileuski, *A ℤ₂–Topological Framework for Sign-rank Lower Bounds*
(arXiv:2604.01510). 6 modules, about 2,000 lines.

* `Polytope/Cube.lean` (namespace `TopComb.Polytope`): the cube `cube n = [-1, 1]ⁿ` (closed unit
  ball of `Fin n → ℝ`, a polytope by `isPolytope_Icc`), its faces as sign vectors
  `CubeFace n = Fin n → SignType` (`toSet`, `free`, `dim`, the order by inclusion, `-F`), each an
  exposed face of affine dimension `dim` (`isFace_toSet`, `affineDim_toSet`) parametrized by the
  cube of `Fin F.dim → ℝ` (`param`, `coord`, `image_param_closedBall`); the cube itself as the
  largest face `⊤` (`CubeFace.dim_top`); the smallest face `ofPoint x`; the `r`-skeleton is the set of points with at most `r` coordinates of absolute
  value below `1` (`mem_skeleton_cube`, `mem_skeleton_cube_iff_exists`), invariant and free under
  `x ↦ -x` for `r < n` (`skeletonNeg`, `neg_ne_self_of_mem_skeleton_cube`). The `r`-skeleton of
  a nonempty polytope is `(r - 1)`-connected (`connGE_skeleton`); for the cubes `[-1, 1]ⁿ` and
  `[0, 1]ⁿ` this is Lemma 18 of arXiv:2604.01510 (`connGE_skeleton_cube`, `connGE_skeleton_Icc`).
  The faces are convex (`CubeFace.convex_toSet`), and every face lies in a face of each larger
  dimension `≤ n` (`CubeFace.exists_le_dim_eq`, in `Index/CubeCarrier.lean`).
* `Index/CubeCarrier.lean` (namespace `TopComb.Polytope`): the equivariant carrier extension. For a
  continuous involution `τ` of `Y` and sets `C F ⊆ Y` for the faces of the cube, monotone, with
  `τ (C F) ⊆ C (-F)` and `C F` `(dim F - 1)`-connected for `dim F ≤ t < n`, there is an
  equivariant map from the `t`-skeleton to `Y` sending each face into its carrier
  (`exists_equivariant_map_cubeSkeleton`), so `τ` has coindex at least `t`
  (`coindexGE_of_cubeCarrier`). It rests on the extension of maps from the boundary of a cube into
  an `(m - 1)`-connected set (`TopComb.exists_extension_closedBall_of_connGE`).
* `Connectivity/CliqueDegree.lean` (namespace `TopComb`): if every vertex of `W` has at most
  `Δ ≥ 1` non-neighbours in `W`, the clique complex on `W` is `(⌈|W|/(2Δ)⌉ - 2)`-connected
  (`connGE_cliqueCx_of_nonAdj_card_le`; natural form `isConnBelow_cliqueCx_of_nonAdj_card_le`), by
  deleting the non-neighbours of a vertex one at a time and gluing cones.
* `Rips/Hamming.lean` (namespace `TopComb.HammingVR`): `VR(Q_n, k)` (Definition 19 of
  arXiv:2604.01510) as `vr n k` for all `n` and `k`, a simplex for `n ≤ k` (`connGE_vr_of_le`);
  for `k < n` the flag complex `complex` of `data n k hk` (Hamming distance at most `k`, complement
  as free involution), equal to `vr n k` (`complex_eq_vr`), with its involution `action`
  (`action_apply`); the carriers `carrier hk F` of the faces of the cube (full subcomplexes on
  the `2^{dim F}` vertices of `F`, `card_vertices`), monotone and compatible with the involution
  (`carrier_mono`, `image_action_carrier`); every vertex of `F` has
  `∑_{k < i ≤ dim F} C(dim F, i)` vertices of `F` at distance more than `k`
  (`card_far_vertices`); a vertex as a face (`pointFace`) and the intersection of faces through a
  common vertex (`meetFace`, `mem_vertices_meetFace`, `dim_meetFace_le`). Theorem 21 of
  arXiv:2604.01510 (Bendersky–Grbić, here proved by the clique-complex bound): `connGE_carrier`
  for faces, `connGE_realization` (`⌈α_{n,k}⌉ - 2`) and `connGE_realization_of_le` (the printed
  form); `coindexGE_of_connGE_carrier` combines the carriers with the carrier extension.
* `Combinatorics/BinomialTail.lean` (namespace `TopComb`): the Chernoff bound
  `∑_{i ≥ a} C(m, i) ≤ 2^m exp(-2 (a - m/2)²/m)` for `m/2 ≤ a` (`sum_choose_filter_le`,
  `sum_choose_Ioc_le`), by the exponential moment method (`sum_choose_filter_le_exp_mul`).
* `Index/Subdivision.lean` (namespace `TopComb`): a free simplicial involution of a finite complex
  whose faces have at most `d + 1` vertices has index at most `d`
  (`indexLE_realizationMap_of_free`, by the moment map); the subdivision homeomorphism
  `|sd K| ≃ |K|` commutes with injective simplicial maps
  (`barycentricSubdivisionRealizationMap_realizationMap`, `indexLE_of_barycentricSubdivision`);
  order complexes of free posets are free (`indexLE_orderComplex_of_free`) and equivariant
  monotone maps induce equivariant maps of order complexes (`orderComplexMap_comp_eq_of_commute`,
  Lemma 28 of arXiv:2604.01510), hence index bounds (`indexLE_orderComplex_of_monotone`);
  `indexLE_realizationMap_of_faceMonotone` combines them.

`Audit/HammingCube.lean` checks these results and guards their axioms.

## Sign patterns of real polynomials (arXiv:2604.01510, Theorem 33)

Counting zeros of polynomial systems over `ℝ` without algebraic geometry, and Warren's count of
sign patterns, written for Theorem 33 of arXiv:2604.01510.

* `RealAlg/Bezout.lean` (namespace `TopComb.RealAlg`): a Bézout bound for triangular systems: a
  finite set of common zeros of `c_v X_v ^ D_v + R_v`, `c_v ≠ 0`, every monomial of `R_v` of
  weighted degree `< w_v D_v`, has at most `∏ D_v` points (`card_le_prod_of_lead`), by
  interpolation (`range_evalOn`) and reduction to the monomials `X^α`, `α_v < D_v`.
* `RealAlg/Nondegenerate.lean` (namespace `TopComb.RealAlg`): nondegenerate zeros persist under
  small `C¹` perturbations (`eventually_exists_zero_add_smul`), so a square polynomial system with
  `F_v` of weighted degree `< w_v D_v` has at most `∏ D_v` nondegenerate zeros
  (`card_le_prod_of_nondegenerate`).
* `RealAlg/PolyDeriv.lean` (namespace `TopComb.RealAlg`): the derivative of a polynomial function
  by formal partial derivatives (`fderiv_eval_single`), weighted degrees of monomials
  (`WeightLT`) and the degrees of partial derivatives
  (`degree_add_one_le_of_mem_support_pderiv`).
* `RealAlg/Corner.lean` (namespace `TopComb.RealAlg`): at a point where `g : E → F` has a
  surjective strict derivative, the points near it with `g x - g y` in a convex set form one
  preconnected set (`exists_corner`, a chart by the inverse function theorem), and a local
  maximum of a linear functional on such a set gives Lagrange multipliers (`exists_lagrange`).
* `RealAlg/Components.lean` (namespace `TopComb.RealAlg`): for generic shifts `δ` and a generic
  linear function (`Generic`), points of the complement of the hypersurfaces `g_j = δ_j`
  (`complementSet`) in distinct bounded components number at most
  `(2k)^m ∑_{|S| ≤ m} 4^{|S|}` (`card_le_of_generic`), by the maximum of the linear function on
  each component and the nondegenerate zeros of the Lagrange systems (`lagrange`).
* `RealAlg/Generic.lean` (namespace `TopComb.RealAlg`): almost every parameter is generic
  (`ae_generic`, by TauCeti's Morse–Sard theorem and `ae_comp_of_surjective`), so every nonempty
  open set of parameters contains generic data (`exists_generic`).
* `RealAlg/Warren.lean` (namespace `TopComb.RealAlg`): the core of Warren's bound: points with
  pairwise distinct strict sign vectors of `t` polynomials of degree `≤ k` in `m` variables
  number at most `(2k)^m ∑ 4^{|S|}` over sets `S` of at most `m` of `t + 2m` indices
  (`card_le_of_strictSigns`).

`Audit/RealAlg.lean` checks these results and guards their axioms.

## Radial contractions and cones in the plane (arXiv:2607.18447)

General tools for the contractibility of subsets of real normed spaces, written for Ilyukhin's
lemmas on intersections of balls with the complement of a large ball (Lemmas 4.3 and 4.4 of
arXiv:2607.18447, [`papers/2607.18447`](../papers/2607.18447/README.md)).

| Result | Lean name | File |
|---|---|---|
| Radial contraction: an open set `Z` whose sections by the rays from a point `c` are convex and whose cone from `c` is convex is contractible (if nonempty) | `TopComb.contractibleSpace_of_convex_radialCone` | `Convex/RadialContraction.lean` |
| The cone from `c` over a convex set is convex; a criterion for the cone over any set | `TopComb.convex_radialCone`, `TopComb.convex_radialCone_of` | `Convex/RadialContraction.lean` |
| The parameters of a ray in a convex set form a convex set | `TopComb.convex_ray_preimage` | `Convex/RadialContraction.lean` |
| In a two-dimensional space, a preconnected set closed under positive scaling, without `0` and without pairs `w, -w`, is convex | `TopComb.convex_of_isPreconnected_of_finrank_eq_two` | `Convex/RadialContraction.lean` |
| For `Y ⊆ D`, `W ⊆ T` with `D`, `T` convex and `W` star-convex about a point of `W`, `(Y × T) ∪ (D × W)` is contractible | `TopComb.contractibleSpace_prod_union` | `Convex/RadialContraction.lean` |

The radial contraction picks a point on each ray continuously with a partition of unity
(Mathlib's `exists_continuous_forall_mem_convex_of_local_const`), deforms `Z` along the rays onto
the image of this section, and contracts the convex cone.

The module depends only on Mathlib. `Audit/RadialContraction.lean` checks these results and guards
their axioms.

## Unfolding adjacent faces into the plane (arXiv:2508.19362)

The step of the unfolding of face walks of convex polyhedra (Lemma 2.2 of arXiv:2508.19362,
[`papers/2508.19362`](../papers/2508.19362/README.md)), for exposed faces of any compact convex set.

| Result | Lean name | File |
|---|---|---|
| Two maps `f : A → P`, `g : B → P` glue to a homeomorphism of `A ∪ B` onto its image | `TopComb.HingeEmbedding`, `TopComb.HingeEmbedding.symm` | `Convex/Unfolding.lean` |
| Unfolding along a common edge: for different exposed subsets `A`, `B` of a compact convex set in a real inner product space, each spanning a plane, with two common points, every isometric embedding of `A` into a two-dimensional real inner product space extends by exactly one isometric embedding of `B` to such a homeomorphism | `TopComb.existsUnique_hingeEmbedding` | `Convex/Unfolding.lean` |
| An isometric embedding of a set preserves the coordinates in the Gram–Schmidt frame of three of its points | `TopComb.Unfolding.isometry_coords`, `TopComb.Unfolding.isometry_expansion` | `Convex/Unfolding.lean` |
| An isometric embedding of a set into a strictly convex space maps points of segments in the set to the corresponding points of the image segments (Lemma 2.5 of arXiv:2508.19362) | `TopComb.isometry_lineMap` | `Convex/Unfolding.lean` |

The functional exposing `B` is not constant on `A` (otherwise `A ⊆ B` and the two planes agree),
so `A` lies on one side of the edge line in its plane and meets `B` only on that line. The unique
unfolding puts the image of `B` on the other side of the image of the edge; on the same side, two
triangles with a common base would overlap.

The module depends only on Mathlib. `Audit/Unfolding.lean` checks these results and guards their
axioms.

## Colorful Borsuk–Ulam matching and half-space masses

`Combinatorics/SignedMatching.lean` proves positive matchings for square nonnegative matrices
with row sums one and column sums at most one. Its signed version allows positive and negative
weights whose row totals are one and whose signed column sums are a common nonnegative value,
provided opposite signs in one column cannot occur in different rows. These are the matching
results used in Theorem 3.3 of arXiv:2309.14539. `Audit/SignedMatching.lean` checks their axioms.

`MassPartition/HalfSpace.lean` contains continuity of half-space masses for finite measures
vanishing on affine hyperplanes. It defines the sphere parametrization, proves the mass and
antipodal identities, and replaces a pole by an affine hyperplane outside bounded supports
(`exists_far_hyperplane`, and `exists_hyperplane_ae_eq` for every sphere parameter). Its sphere
parameters are the oriented hyperplanes of `MassPartition/TestMap.lean` (`hypNormal`,
`hypValue`), and `NullHyperplanes` is `IsMass` for finite measures; the bridges are in
`MassPartition/Masses.lean` and checked by `Audit/Masses.lean`. The module is used by
`papers/2309.14539` and `papers/2509.07247`. `Audit/HalfSpace.lean` checks these results and
their axioms.

`Covering/JoinSphere.lean` is the join sphere `(∂Δ_{p−1})^{*d}` of Section 6 of arXiv:2309.14539:
`joinSphereCx p d m`, the faces with at most `m + 1` vertices of `joinBoundaryCx (ZMod p) d`
(`Prime/TargetComplex.lean`, where `targetCx` is the same join on `Fin p`, acted on by
`finRotate p`), with the free `ℤ/p`-action by translation of the labels and its facets.
`Covering/JoinSpine.lean` proves that a continuous equivariant map from an `(n − 1)`-connected
`ℤ/p`-space to the `n`-sphere `|J|`, `n = d(p − 1) − 1`, meets every open facet
(`exists_support_eq_facet`, `exists_weights_eq_facet`), by an equivariant collapse onto the
`(n − 1)`-skeleton and the simplicial Dold theorem; `not_exists_weights` is the same Dold theorem
for an `n`-connected space, parallel to `exists_eq_zero_of_cyclic_map` (`Prime/Cyclic.lean`,
`ℤ/p` acting by cyclic shift on `W_p^{⊕D}`). `Simplicial/FineSubdivision.lean` gives fine
equivariant subdivisions of a complex with a simplicial group action by iterated barycentric
subdivision (`hasFineSubdivision`), with the barycenter estimate `norm_bary_sub_bary_le` of
`Combinatorics/Pseudomanifold/KKM.lean`. The other fine subdivisions in the library have no group
action: `TopComb.Pseudomanifold.exists_isFineSubdivision` (chain subdivisions of pseudomanifolds)
and `TopComb.FairDivision.exists_subdivision_mesh_le`, `exists_fine_triangulation` (geometric
complexes, `FairDivision/FineTriangulation.lean`), and the edgewise fine data on spheres
(`TopComb.AntipodalCoincidence.nonempty_fineColoredMap_of_chart`, with the mesh bound
`abs_sub_edgewisePoint_le`; see "The antipodal coincidence theorem and rainbow points of
coverings"). In the same module, barycenters of two faces
of one simplex differ by at most the oscillation of a coordinate on it (`abs_bary_sub_bary_le`),
and closed sets with empty intersection in a compact space embedded in `ℝⱽ` are separated in some
coordinate (`exists_sep_of_embedding`; for a finite realization `exists_sep`, uniformly for
finitely many families by `exists_pos_forall_of_antitone`). `Covering/JoinSphereHomeomorph.lean` identifies the join sphere for `p = 2`, the boundary of the
cross-polytope, with the round sphere: `realizationHomeomorphSphere d`,
`|joinSphereCx 2 (d + 1) d| ≃ₜ Sᵈ` through the deleted join `(Δ_d)^{*2}_Δ`
(`Index/CrosspolytopeHomeomorph.lean`), takes the generator of `ℤ/2` to the antipodal map
(`realizationHomeomorphSphere_smul`). The four modules are used by `papers/2309.14539`, and
`Simplicial/FineSubdivision.lean` also by `papers/2509.07247`. `Audit/JoinSphere.lean` checks
their results and their axioms.

`Simplicial/CSTriangulation.lean` is a centrally symmetric triangulation of `Sᵈ`
(`CSTriangulation`), an abstract complex with a simplicial involution that corresponds to the
antipodal map under a homeomorphism with `Sᵈ`; its vertex set is finite
(`CSTriangulation.finite_vertices`). Used by `papers/2309.14539` and `papers/2509.07247`.

`Simplicial/Staircase.lean` (namespace `TopComb.Staircase`) is the staircase triangulation of a
product of two order complexes. For weight functions `x` on a finite poset `P` and `y` on `Q`,
nonnegative with sum `1` and supported on chains (`IsChainWeight`), the lengths
`stair x y (p, q)` of the intersections of the intervals `(cum x p − x p, cum x p]` and
`(cum y q − y q, cum y q]` form such a weight function on `P × Q` (`stair_isChainWeight`), with
support in the product of the supports (`ne_zero_of_stair_ne_zero`); the map is continuous
(`continuous_stair`) and equivariant under order automorphisms of both factors (`stair_map`).
`Spaces/Staircase.lean` is the case of a power of one simplex. Used by `papers/2509.07247`.
`Audit/Staircase.lean` checks the results of the two modules and their axioms. The staircase
square `K × K` of a simplicial complex (TauCeti's `orderedProd`) with its swap involution is in
`AntipodalCoincidence/Staircase.lean` (see "The antipodal coincidence theorem and rainbow points
of coverings").

## The antipodal coincidence theorem and rainbow points of coverings (from arXiv:2509.07247)

General parts of the formalization of Corollary 3.3 of arXiv:2509.07247 as printed, for every
`d ≥ 1`. Namespace `TopComb.AntipodalCoincidence`.

* `AntipodalCoincidence/Theorem.lean`: the **antipodal coincidence theorem for maps of spheres
  into complexes** (E. V. Shchepin, Sov. Math. Dokl. 15 (1974); J. Jaworowski, Kobe J. Math. 17
  (2000); see also H. Hopf, Fund. Math. 28 (1937); the bound `2k ≤ n` is sharp: M. Izydorek,
  J. Jaworowski, Proc. AMS 123 (1995)): for a finite simplicial complex `K` whose faces have at
  most `k + 1` vertices and `n ≥ 1` with `2k ≤ n`, every continuous map `Sⁿ → |K|` identifies a
  pair of antipodal points (`exists_antipodal_coincidence`). The case `k = 0` is connectedness
  (`exists_antipodal_coincidence_of_dim_zero`); `n ≥ 2k` reduces to the sphere `S^{2⌊n/2⌋}` on the
  equator; the case `n = 2k` (`exists_antipodal_coincidence_two_mul`) reduces to the support form
  below through edgewise subdivisions, which keep the dimension
  (`card_le_of_mem_edgewiseSubdivision`) and have barycentric mesh `1 / m`
  (`abs_sub_edgewisePoint_le_of_subset`, `abs_sub_edgewisePoint_le`).
* `AntipodalCoincidence/Core.lean`: the support form for `n = 2k`, `k ≥ 1`: every map
  `f : S^{2k} → |K|` has a point `x` where the supports of `f x` and `f (-x)` meet
  (`exists_not_disjoint_support`, `exists_not_disjoint_support_of_finite`). Otherwise
  `x ↦ (f x, f (-x))` maps into the deleted product `D` inside the staircase square
  `|K × K| ≅ |K| × |K|`; the swap has an odd map `D → S^{2k}` (`exists_odd_map_deleted`, by the
  moment map), so the composite is odd and nonzero on `H_{2k}`. But `H_{2k}(D) → H_{2k}(|K × K|)`
  is injective, and in `|K × K|` the map is homotopic to one into the `k`-dimensional subcomplex
  `|K| ∨ |K|` (faces with one projection a fixed vertex), which is zero on `H_{2k}`.
* `AntipodalCoincidence/OddDegree.lean`: an odd self-map of `Sⁿ` is not null-homotopic, and for
  `n ≥ 1` it acts nontrivially on `Hₙ(-; ℤ)` (`not_nullhomotopic_of_odd`,
  `singularHomologyMap_ne_zero_of_odd`; Hopf classification of the vendored PaperLib and
  `ConnectedCover.next` with `BorsukUlam.no_odd_map`).
* `AntipodalCoincidence/SupportSubcomplex.lean`: for a condition `S` on faces closed under
  passing to nonempty subfaces, the points of `|P|` with support in `S` (`supportSet`) form a CW
  subcomplex (`supportSubcomplex`); integral `H_d` of the inclusion is injective if the faces
  outside `S` have at most `d + 1` vertices (`injective_singularHomologyMap_supportSet`), and maps
  into it are zero on `Hₙ`, `n > d`, if the faces in `S` have at most `d + 1` vertices
  (`singularHomologyMap_supportSet_eq_zero`). TauCeti's cellular dimension bounds and the long
  exact sequence of the pair.
* `AntipodalCoincidence/Staircase.lean`: the staircase square `K × K` (TauCeti's
  `orderedProd`): faces have at most `#(fst σ) + #(snd σ) - 1` vertices
  (`card_add_one_le_of_mem_orderedProd`), supports project onto the supports of the factors
  (`image_fst_support_symm`, `image_snd_support_symm`), and the swap of coordinates
  (`swapMap`, `prodHomeo_symm_swap`).
* `AntipodalCoincidence/Homotopies.lean`: the hemisphere collapse `Sⁿ → Sⁿ` (lower hemisphere to
  the south pole, homotopic to the identity: `hemiCollapse`, `hemiCollapse_homotopic_id`) and the
  vertex push of a finite realization (a self-map homotopic to the identity sending a given point
  to a vertex of its support: `vertexPush`, `vertexPush_self`, `vertexPush_homotopic_id`); lifting
  coordinate maps into a finite realization (`liftRealization`).
* `AntipodalCoincidence/Labeling.lean`: the labeling form: a labeling of the vertices of a complex
  with disjoint label sets on the supports of `c x` and `c (-x)` for a map `c : Sᵈ → |T|`,
  `d ≥ 1`, has a face with at least `⌊d/2⌋ + 2` labels
  (`exists_card_image_label_ge_of_disjoint`; symmetric form `exists_card_image_label_ge`); the
  metric criterion for disjointness (`disjoint_image_label_of_dist`); uniform separation of closed
  antipode-free sets from their antipodes (`exists_antipodal_sep`); the skeleta of simplices
  (`simplexSkeleton`).
* `AntipodalCoincidence/Reduction.lean`: reduction to antipode-free indices: closed cross-disjoint
  coverings `A_i^{(j)}` of `Sᵈ` (`A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ`) are refined, along a
  map `ρ` of indices, to coverings whose unions `⋃_j A'^{(j)}_p` are antipode-free, and `ρ` keeps
  rainbow matchings (`exists_antipodeFree_refinement`); closed antipode-free caps (`cap`).
* `AntipodalCoincidence/FineMap.lean`: fine colored data on `Sᵈ` (`FineColoredMap`: a complex, a
  map from the sphere, vertex positions and colors pairwise different on faces, at scale `δ`),
  from any finite complex of dimension `d` retracting onto `Sᵈ`: the barycentric subdivision of an
  edgewise subdivision (`nonempty_fineColoredMap_of_chart`).
* `AntipodalCoincidence/Rainbow.lean`: **rainbow points**: for `d ≥ 1`, at least `d + 1` colors
  and closed cross-disjoint coverings `A_i^{(j)}` of `Sᵈ`, there are `⌊d/2⌋ + 2` pairwise
  different indices with pairwise different colors whose sets share a point (`exists_rainbow`).
  With `d + 3` colors this is Corollary 3.3 of arXiv:2509.07247 as printed, for every `d ≥ 1`.
  With all colors equal it is the closed case of Theorem A of Chase, Chornomaz, Moran and
  Yehudayoff (arXiv:2311.01599): a closed cover of `Sᵈ` by antipode-free sets has `⌊d/2⌋ + 2`
  members with a common point (`exists_common_point_of_antipodeFree_cover`). The fine data come
  from the crosspolytope boundary (`crossRetract`, `nonempty_fineColoredMap_cross`); patterns with
  empty intersection are separated by compactness (`exists_sep_of_iInter_eq_empty`, the metric
  form of `FineSubdivision.exists_sep_of_embedding`; uniform scales by
  `FineSubdivision.exists_pos_forall_of_antitone`).

`Audit/AntipodalCoincidence.lean` checks these results and guards their axioms.

## Pairs of lines in `ℝⁿ⁺¹` (arXiv:2511.07636, Theorem 1.1)

These modules serve Theorem 1.1 of arXiv:2511.07636 (Adams, Frick, Harrison, Sadovek, Superdock,
*Quantifying discontinuity*). `ℝPⁿ` is `Examples.RP n`, the antipodal quotient of `Sⁿ`, and
`H^*(·)` is mod-2 singular cohomology (`Height.H`).

* `Cohomology/Flags/RealCut.lean`: the two-set cut lemma for classes of any degrees: if
  `X = A ∪ B` with `A`, `B` open, `a|_A = 0` and `c|_B = 0`, then `a ⌣ c = 0`
  (`Height.cup_eq_zero_of_cover`, by relative cup products; `Height.lifts_of_pull_eq_zero`).
* `Cohomology/ThomLine.lean` (namespace `TopComb.ThomLine`): **the Thom isomorphism for real line
  bundles**, the rank-one case left out by TauCeti's `IsThomClass.bijective_thomMap`, by the same
  argument: for a product line bundle the Thom map of `δ σ` (`σ` the class of the positive side of
  the zero section) is TauCeti's `prodThomPairSingularCohomologyLineEquiv` up to the sign `(-1)ᵖ`
  (`pullbackCup_prodThomPair_singularCohomologyδ`), so the Thom map of every class generating on
  the fibres is bijective (`bijective_pullbackCup_prodThomPair`); the Mayer–Vietoris induction
  over trivializing open sets gives the Thom isomorphism `a ↦ π^* a ⌣ u`,
  `Hᵖ(B; M) ≅ Hᵖ⁺¹(E, E₀; M)`, over a finitely trivialized base
  (`bijective_thomMap_of_biUnion_eq_univ`) and over a compact base (`bijective_thomMap`).
* `ProjectiveConf/Flag.lean` (namespace `TopComb.ProjectiveConf`): `ℝPⁿ` is metrizable
  (`instMetrizableSpaceRP`); the generator `rpClass n` with `aᵐ ≠ 0` for `m ≤ n`
  (`mono_rpClass_ne_zero`) and `xClass n = x₁ + x₂` on `ℝPⁿ × ℝPⁿ`, with
  `(x₁ + x₂)^{2n−1} ≠ 0` for `n = 2ᵏ` (`mono_xClass_ne_zero`, `C(2n − 1, n)` odd); the function
  `cosSq n (ℓ₁, ℓ₂) = ⟨u₁, u₂⟩²` and its zero set `Fl n`, the ordered pairs of orthogonal lines;
  the homotopy of the distinct pairs into `Fl n` (`homotopic_retract`); `x₁ + x₂` vanishes on the
  non-orthogonal pairs (`pull_xClass_eq_zero`, `⟨u₁, u₂⟩` is a sheet function); and **the cut
  lemma** `power_ne_zero_fl`: `(x₁ + x₂)^{2n−2}` restricts to a nonzero class on `Fl n` for
  `n = 2ᵏ`.
* `ProjectiveConf/CircleBundle.lean`: over `Fl n`, the line `ℓ₁ ⊗ ℓ₂` as the range of the
  rank-one projection `projFl n z` on `ℝ^{(n+1)²}`; the unit circle bundle
  `CircleBundle n = {(z, α, X) : X ∈ ℓ₁ ⊗ ℓ₂, α² + ‖X‖² = 1}` with the free involution
  `(z, α, X) ↦ (z, −α, −X)`; the projective bundle `ProjBundle n` modelled without a quotient as
  `{(z, a, Y) : Y ∈ ℓ₁ ⊗ ℓ₂, ‖Y‖² = a (1 − a)}`, and the quotient map `(z, α, X) ↦ (z, α², α X)`,
  a principal cover (`isQuotientCoveringMap_circleQuot`, by `Geometry.principal_of_involution`)
  with class `tClass n`; `t`
  vanishes on `{α ≠ 0}` and `t + π^*(x₁ + x₂)` on `{X ≠ 0}` (`pull_tClass_UQ`,
  `pull_tClass_add_VQ`, from sheet functions of the product of three covers).
* `ProjectiveConf/Height.lean`: `t^{m+1} = π^* x^m ⌣ t` (`mono_tClass_succ`); `{α ≠ 0}` retracts
  onto a section (`exists_pull_UQ`); the line bundle `ℓ₁ ⊗ ℓ₂` as `TauCeti.rangeVectorBundle`
  (`lineFiberBundle`, `lineVectorBundle`) with its map `lineToProj` to the projective bundle; and
  `cup_tClass_ne_zero`: `π^* xᵈ ⌣ t ≠ 0` whenever `xᵈ ≠ 0` on `Fl n` and `d ≥ 1`, from the Thom
  isomorphism of `ℓ₁ ⊗ ℓ₂` (the lift of `t` is `π^* c ⌣ u` for the mod-2 Thom class `u`, and the
  Euler class relation `x = c ⌣ e` gives `xᵈ ⌣ c = xᵈ`). With the cut lemma,
  `ht Ŝ ≥ 2n − 1` for `n = 2ᵏ`, `k ≥ 1` (`heightGE_circleBundle`). The eigenline map
  `toConf : Ŝ → Conf₂(ℝPⁿ)` sends `(([u], [v]), cos θ, sin θ u ⊗ v)` to
  `([cos(θ/2) u + sin(θ/2) v], [−sin(θ/2) u + cos(θ/2) v])` and takes the involution to the exchange
  (`toConf_neg`). Hence **`ht Conf₂(ℝP^{2ᵏ}) ≥ 2^{k+1} − 1`** for every `k ≥ 0`
  (`heightGE_conf₂_rp`; `k = 0` through the circle over one point) and there is no continuous
  map `Conf₂(ℝP^{2ᵏ}) → S^{2^{k+1}−2}` odd under the exchange (`not_exists_odd_conf₂_rp`), the
  topological input of Theorem 1.1 of arXiv:2511.07636 (Haefliger's form of
  `w̄_{n−1}(ℝPⁿ) ≠ 0`).

`Audit/ProjectiveConf.lean` checks these results and guards their axioms.

## Cap products and Poincaré duality (from arXiv:1706.04876)

These modules were written for the package `papers/1706.04876` (Adamaszek, Adams, Frick,
*Metric reconstruction via optimal transport*). The cohomology, group-cohomology and fibration
modules serve its Remark 5.6 computations, and the CAT(0) module serves Section 4. All are in
namespace `TopComb`.

**Cohomology: cap products and Poincaré duality.** Capping with the homological orientation
identifies compactly supported cohomology with singular homology in complementary degrees, with
arbitrary integer-module coefficients, on finite-dimensional oriented Hausdorff manifolds without
boundary; on compact manifolds this is ordinary Poincaré duality.

* `Cohomology/PoincareDuality.lean`: the duality property `HasCompactSupportDuality`, its
  stability under binary and directed unions, `hasCompactSupportDuality`,
  `bijective_dualityMap` and, for compact manifolds, `poincareDualityIso`.
* Local and inductive steps: `Cohomology/CapDualityConvexChart.lean` (vanishing outside the
  model dimension and the cap isomorphism on star-convex and convex chart domains),
  `Cohomology/CapDualityOpenCover.lean` (the binary open-cover step,
  `isIso_dualityMap_of_open_cover`),
  `Cohomology/DualityDirectedUnion.lean` (`bijective_dualityMap_of_directed_open_cover`),
  `Cohomology/DualityOpenUnion.lean` (transport along unions of open subspaces) and
  `Cohomology/MayerVietorisDirected.lean` (Mayer–Vietoris induction over finite unions of an
  intersection-closed basis, first inside a chart and then over chart domains).
* Mayer–Vietoris compatibility: `Cohomology/CapDualityMayerVietoris.lean` and
  `Cohomology/CapDualityMayerVietorisGlobal.lean` (`dualityMap_mayerVietorisδ_apply`: cap
  duality intertwines the two connecting maps of a binary open cover, with sign `−(−1)^p` in
  cohomological degree `p`), with `Cohomology/CompactSupportBoundaryExcision.lean`,
  `Cohomology/CapCoverComparison.lean`, `Cohomology/CapSingularCover.lean` and
  `Cohomology/CapSplitRepresentative.lean`.
* Cap products on simplicial pairs: `Cohomology/SimplicialRelativeCap.lean` (the relative
  Alexander–Whitney diagonal and `simplicialRelativeCap`),
  `Cohomology/SimplicialRelativeCapExcision.lean` (compatibility with the small-pair
  comparison), `Cohomology/CapDualitySupports.lean` (the duality map at a compact support
  computed on a small pair), `Cohomology/CapBoundarySupports.lean`,
  `Cohomology/CapMayerVietorisChains.lean` and `Cohomology/CapOnChainLift.lean`.
* Chain and cochain representatives: `Cohomology/DualityMayerVietorisChains.lean` (the
  Mayer–Vietoris boundary of a split cycle), `Cohomology/DualitySmallChains.lean` (relative
  cycles subordinate to a finite open cover), `Cohomology/DualityCoverRepresentative.lean`,
  `Cohomology/DualitySmallOverlap.lean`, `Cohomology/DualityOverlapChains.lean`,
  `Cohomology/DualityCochainSupports.lean` (splitting a cochain along two support conditions),
  `Cohomology/ComplementMayerVietorisCochains.lean`, `Cohomology/RelativeChainRestriction.lean`,
  `Cohomology/RelativeExcisionChains.lean`, `Cohomology/SmallPairExcision.lean`,
  `Cohomology/SingularComplementPairComparison.lean`,
  `Cohomology/SingularComplementRepresentative.lean` and
  `Cohomology/SingularComplementSplit.lean` (the singular complementary-support connecting map
  on split cochains).

`Cohomology/OpenCodimOne.lean` (namespace `TopComb.CodimOne`, written for arXiv:1502.02975): for
an open subset `U` of a simply connected oriented `n`-manifold such that every compact subset of
`U` lies in a compact `K' ⊆ U` with path-connected complement, `H_{n−1}(U; F) = 0`
(`subsingleton_singularHomology_of_isOpen`: `H_{n−1}(U) ≅ H¹_c(U)` by `bijective_dualityMap`, and
`H¹(M, M ∖ K') = 0` since the inclusion of `M ∖ K'` is `1`-connected,
`isNConnected_one_subtypeVal`, `isZero_singularCohomology_ofSubset_one`); singular homology over
a ring vanishes if it vanishes with the ring as coefficient group
(`subsingleton_singularHomology_of_restrictScalars`). Checked in
`Audit/MassPartitionSpineHomology.lean`.

**Group cohomology.** `GroupTheory/CentralExtensionCohomology.lean`
(`subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions`: second cohomology
with trivial `ZMod m` coefficients vanishes when every central extension with kernel of exponent
dividing `m` splits); `GroupTheory/DeterminantCocycle.lean` (the determinant two-cocycle of
`(ℤ/p)²`, nonzero in odd characteristic and vanishing on proper subgroups);
`GroupTheory/InflationTwo.lean` (injectivity of inflation on second cohomology when the kernel
has exponent prime to the coefficients).

**Fibrations over spheres.** `Homotopy/SphereFibrationProjection.lean`
(`isIso_singularHomologyMap_sphereFibrationProjection`: in the dimension of the base sphere, the
projection from the total space modulo a path-connected fibre to the sphere modulo the pole is an
isomorphism on relative homology).

**CAT(0) spaces.** `Convex/CATZero.lean`: the quadrilateral inequality
(`catZero_quadrilateral_inequality`), the distance bound between geodesics from a common point
(`catZero_dist_geodesicSegments_le`) and contractibility (`contractibleSpace_of_catZero`), used
for Karcher reconstruction on complete CAT(0) spaces.

The audits are `Audit/PoincareDuality.lean`, `Audit/CapDualityConvexChart.lean`,
`Audit/CapDualityOpenCover.lean`, `Audit/DualityOpenUnion.lean`,
`Audit/DualityDirectedUnion.lean`, `Audit/CapDualityMayerVietoris.lean`,
`Audit/CapCoverComparison.lean`, `Audit/CapDualitySupports.lean`, `Audit/CapOnChainLift.lean`,
`Audit/SimplicialRelativeCap.lean`, `Audit/DualityMayerVietorisChains.lean`,
`Audit/DualitySmallChains.lean`, `Audit/DualityOverlapChains.lean`,
`Audit/DualityCochainSupports.lean`, `Audit/ComplementMayerVietorisCochains.lean`,
`Audit/RelativeChainRestriction.lean`, `Audit/SingularComplementPairComparison.lean`,
`Audit/SingularComplementRepresentative.lean`, `Audit/CentralExtensionCohomology.lean`,
`Audit/DeterminantCocycle.lean` and `Audit/CATZero.lean`.

## Results from the literature

The declarations below are checked in [`Audit/Literature.lean`](Audit/Literature.lean).

| Module | Result |
| --- | --- |
| [`Adams/MatrixPencil.lean`](TopComb/Adams/MatrixPencil.lean) | Real parameter spaces of nonsingular complex matrices. The odd sphere obstruction bounds the dimension by 2v + 3 for size a > 0 with v = v₂(a), and by 2v + 2 for even dimension. |
| [`Adams/ComplexCliffordPencil.lean`](TopComb/Adams/ComplexCliffordPencil.lean) | A block construction gives 2v₂(a) + 2 real parameters at every positive size a. Sharp for even parameter dimension and for odd matrix size. |
| [`Adams/ComplexHopf.lean`](TopComb/Adams/ComplexHopf.lean) | The Hopf obstruction proves the full pencil dimension criterion when 4 does not divide a (`hasComplexPencil_iff_of_four_not_dvd`). |
| [`Adams/ProjectiveRestriction.lean`](TopComb/Adams/ProjectiveRestriction.lean) | Odd sphere maps pull back the complexified tautological class. Its reduced class on ℝP^(2k) has order 2^(k−1) or 2^k for k ≥ 1. A failure of divisibility would give a specific nonzero class killed by restriction. |
| [`Adams/ProjectiveCell.lean`](TopComb/Adams/ProjectiveCell.lean) | The hyperplane restriction kernel in complex K-theory produces a nonzero rank-zero class on the corresponding sphere. For an odd matrix family on an even sphere this reduces the divisibility obstruction to vanishing of reduced complex K on an odd sphere. |
| [`Cohomology/Grassmann/MaximalPower.lean`](TopComb/Cohomology/Grassmann/MaximalPower.lean) | The top power of the mod-two orientation class on a proper positive-rank real Grassmannian is nonzero exactly for m = 1, or m = 2 and N − 1 a power of two, where m is the smaller of rank and corank. |
| [`Cohomology/Grassmann/CategoricalCover.lean`](TopComb/Cohomology/Grassmann/CategoricalCover.lean) | The orientation height bounds cup length and normalized Lusternik–Schnirelmann category from below. In the maximal cases every categorical open cover has at least dim + 1 sets. |
| [`Convex/HellyBounded.lean`](TopComb/Convex/HellyBounded.lean) | Rademacher–Schoenberg. Helly for closed convex families with one bounded finite intersection, and polynomial transversals of vertical segments. |
| [`Convex/MinimaxDeterminant.lean`](TopComb/Convex/MinimaxDeterminant.lean) | The determinant formula for the best uniform approximation of data at n + 1 ordered points by polynomials of degree less than n. |
| [`Convex/UniformApproximation.lean`](TopComb/Convex/UniformApproximation.lean) | Rademacher–Schoenberg, Theorem 4. A bounded function on a nondegenerate closed interval admits a best polynomial approximation. Its error is the supremum of the determinant ratios over the increasing tuples. |
| [`Convex/StrictKirchberger.lean`](TopComb/Convex/StrictKirchberger.lean) | Kirchberger's strict separation criterion for two nonempty finite labeled families, tested on at most d + 2 points. |
| [`FairDivision/ConsensusHalving.lean`](TopComb/FairDivision/ConsensusHalving.lean) | Simmons–Su existence theorem with an explicit continuity hypothesis. At most n cuts bisect n valuations for a measurable height with null level sets. Includes the absolutely continuous finite measure case. |
| [`FairDivision/Multilabeled.lean`](TopComb/FairDivision/Multilabeled.lean) | Meunier–Su, Theorem 2.1. A single simplex realizes the prescribed multiplicities by labeling or by label, in two separate assertions. |
| [`Index/OrbitCoincidence.lean`](TopComb/Index/OrbitCoincidence.lean) | Cohen–Connett, Theorem 1, for cyclic groups of prime order, and its extension to every nontrivial finite group, which is proved here. Connectivity forces a pair of equal values along an orbit of a nontrivial finite group. |
| [`Index/SeparatedRanks.lean`](TopComb/Index/SeparatedRanks.lean) | A group label that is equivariant and locally constant on each invariant rank gives one open slice per rank and hence a genus bound. |
| [`MetricThickening/PowerDiameter.lean`](TopComb/MetricThickening/PowerDiameter.lean) | Finite real p ≥ 1. Two independent samples define the p-diameter of a finite probability law. Couplings control pushforward and interpolation, including collisions of atoms. |
| [`Nerve/CoverMorphism.lean`](TopComb/Nerve/CoverMorphism.lean) | A functorial consequence of Bauer–Kerber–Roll–Rolle (arXiv:2203.03571), Theorem 5.9(1a, 2a). Maps of good open covers induce homotopy equivalences on nerves exactly when the underlying maps are homotopy equivalences. Refinement choices give homotopic maps. |
| [`Nerve/FacetNerve.lean`](TopComb/Nerve/FacetNerve.lean) | Barmak–Minian, Proposition 3.4. A finite simplicial complex strongly collapses to a copy of the double nerve of its facets. |
| [`Nerve/StrongCore.lean`](TopComb/Nerve/StrongCore.lean) | Barmak–Minian, Lemma 3.6, Proposition 3.7 and Theorem 3.8. Iterating the facet nerve finds a strong core. An iterate is a point exactly in the strongly collapsible case. |
| [`BurnsideRing/Connected.lean`](TopComb/BurnsideRing/Connected.lean) | A finite group is solvable exactly when the prime spectrum of its integral Burnside ring is connected (`isSolvable_iff_connected_spectrum`), the characterization of solvability after Dress (1969). |
| [`BurnsideRing/RationalIdempotents.lean`](TopComb/BurnsideRing/RationalIdempotents.lean) | In the setting of Solomon (1967): the rational Burnside algebra is semisimple. Its primitive idempotents are the rational mark coordinates indexed by orbit type (`rational_primitive_iff`). They are orthogonal and sum to one. |
| [`BurnsideRing/MarkExpansion.lean`](TopComb/BurnsideRing/MarkExpansion.lean) | The expansion of a rational coordinate idempotent in transitive sets uses the Möbius function of the subgroup lattice and the order of the normalizer (`rational_mark_expansion`). |
| [`Cech/PeriodicHomeomorphism.lean`](TopComb/Cech/PeriodicHomeomorphism.lean) | Newman's theorem in the form of Bredon III.9.5–7. The fixed set of a nonidentity periodic homeomorphism is nowhere dense. Some orbit exceeds a uniform positive diameter bound. In Euclidean space orbit diameters are unbounded. |
| [`Cohomology/DeRham/Periods.lean`](TopComb/Cohomology/DeRham/Periods.lean) | Integration identifies de Rham cohomology with the dual of real smooth singular homology (`periods_equiv`). Arbitrary periods on basis cycles specify a unique class. A closed form is exact precisely when all its periods vanish. |
| [`Cohomology/Grassmann/HeightBounds.lean`](TopComb/Cohomology/Grassmann/HeightBounds.lean) | Heights as in Stong (1982), §1; the determinant-line pullback is proved here. The orientation class is pulled back from the determinant line. Its height is expressed in the rank and corank, with the dyadic bounds and the criterion for the last nonzero power. |
| [`Dimension/FreeSphereMaps.lean`](TopComb/Dimension/FreeSphereMaps.lean) | The Borsuk–Ulam theorem as stated in Singh (arXiv:1008.1134), where it is unnumbered; the proof here is Dold's. A map of spheres equivariant for free cyclic actions of prime order forces the source dimension to be at most the target dimension. |
| [`Manifold/CompactCircle.lean`](TopComb/Manifold/CompactCircle.lean) | After Frolík (1962). A compact connected Hausdorff space locally homeomorphic to the real line is a circle. A finite chart cover provides second countability. |
| [`Manifold/StrongWhitney/CompactWhitney.lean`](TopComb/Manifold/StrongWhitney/CompactWhitney.lean) | Compact smooth Whitney bounds. A closed embedding in dimension `2p + 1` and, for positive p, a proper self-transverse immersion in dimension `2p` with fibers of size at most two. A σ-compact smooth manifold admits a smooth proper height. |
| [`MassPartition/DihedralPowers.lean`](TopComb/MassPartition/DihedralPowers.lean) | Živaljević (arXiv:1111.1608), Theorems 2.1 and 2.3. Exact dimension `6·2^k + 2` for `4·2^k + 1` masses and two hyperplanes, and nonexistence of an equivariant map to the reduced orthant sphere. The proof is a dihedral degree argument; the `ℤ/4`-valued obstruction of the paper is not formalized. |
| [`MassPartition/ThirdBisector.lean`](TopComb/MassPartition/ThirdBisector.lean) | Vrećica–Živaljević (arXiv:1508.01552), Theorem 2. Three hyperplanes in dimension five equipartition two masses and one bisects a third (`equipart_two_bisect_third`). The degree argument in [`Index/Hyperoctahedral/ExistsZero.lean`](TopComb/Index/Hyperoctahedral/ExistsZero.lean) places the zero on the slice. |
| [`Riemannian/Jung/PlanarJung.lean`](TopComb/Riemannian/Jung/PlanarJung.lean) | Planar Jung inequality, sharp example and equality classification for positive diameter by a diametral equilateral triangle in the closure, or in the set itself for compact sets. |
| [`Convex/Expectation.lean`](TopComb/Convex/Expectation.lean) | In a finite-dimensional real space the mean of an integrable vector belongs to any convex set carrying it almost everywhere, even if the set is not closed (`average_mem_convex`). |
| [`FairDivision/WeakKKM.lean`](TopComb/FairDivision/WeakKKM.lean) | Soberón ([Theorems 4.1 and 1.3](https://arxiv.org/abs/2110.03600)). For `k ≤ r ≤ n` and `r`-hungry guests, one partition into `k` intervals works after any `⌈(r − k)/k⌉` guests are excluded (`fair_partition_after_deletions`). |
| [`Kneser/ColorfulParts.lean`](TopComb/Kneser/ColorfulParts.lean) | Meunier ([Theorem 1](https://arxiv.org/abs/1306.1112)). For prime `p`, a properly colored Kneser hypergraph contains a complete `p`-partite subhypergraph of order `cdₚ`, with part sizes differing by at most one and no repeated color within a part (`colorful_parts`). |
| [`MassPartition/OrthantMarginal.lean`](TopComb/MassPartition/OrthantMarginal.lean) | Every cutting hyperplane in a common equipartition bisects each mass (`IsEquipartitionK.isBisector`). |
| [`MassPartition/DimensionDrop.lean`](TopComb/MassPartition/DimensionDrop.lean) | Matschke ([Lemma 2.2](https://arxiv.org/abs/1001.0193)). For positive `j,k`, one has `Δ(j,k) + 1 ≤ Δ(j+1,k)` (`massDelta_add_one_le_succ`). The radial lift preserves the sign of every affine cut through the corresponding central cut. |
| [`MassPartition/Atomic.lean`](TopComb/MassPartition/Atomic.lean) | An equipartition theorem for masses gives open-orthant upper bounds for arbitrary probability measures and for finite labeled configurations (`EquipartPropK.exists_affineOrthant_le`, `MassEquipartPropK.discrete`). |
| [`MetricThickening/LipschitzBarycenter.lean`](TopComb/MetricThickening/LipschitzBarycenter.lean) | For finite probability measures on an arbitrary subset of a real normed space, the barycenter is 1-Lipschitz for the Wasserstein distance of order one (`FiniteProbability.lipschitzWith_barycenter`). |
| [`MetricThickening/Reach.lean`](TopComb/MetricThickening/Reach.lean) | A Euclidean set with unique nearest points in its open `τ`-neighborhood is closed when `τ > 0`. Its nearest-point projection is continuous there (`HasReachAtLeast.continuousOn_proj`). |
| [`MetricThickening/ReachNormal.lean`](TopComb/MetricThickening/ReachNormal.lean) | The supporting ball inequality along normal rays below the reach (`HasReachAtLeast.normal_inequality`). |
| [`MetricThickening/ReachVariance.lean`](TopComb/MetricThickening/ReachVariance.lean) | Squared distance estimates for a convex combination and its nearest point on the set, for strict and closed Rips scales (`MetricThickening.dist_reach_le`, `MetricThickening.dist_reach_lt`). |
| [`Nerve/Dowker.lean`](TopComb/Nerve/Dowker.lean) | Dowker duality for arbitrary vertex sets. The two simplicial complexes of a relation, whose faces have a common neighbor on the opposite side, have homotopy equivalent realizations (`Nerve.nonempty_homotopyEquiv_dowker`). |
| [`MetricThickening/ReachBall.lean`](TopComb/MetricThickening/ReachBall.lean) | The second moment at a ball center bounds the squared distance to the projected mean below the reach. In this range the closure of an intrinsic open ball of positive radius is the corresponding closed ball. |
