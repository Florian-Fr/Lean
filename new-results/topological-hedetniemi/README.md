# Counterexamples to the topological Hedetniemi conjecture

**Resolves the topological Hedetniemi conjecture of Wrochna, in the negative, and answers a question of
Csorba on the index of joins.**

This package contains new results. They have not been published in a journal or on the arXiv.

Let `G` be the group with two elements and `A_n` the `n`-sphere with the antipodal action. The index
`ind X` of a free `G`-space `X` is the smallest `n` for which there is an equivariant map `X → A_n`.
The projections show that `ind(X × Y) ≤ min(ind X, ind Y)` for the product with the diagonal action.
M. Wrochna conjectured that equality holds for all finite free simplicial `G`-complexes (*On inverse
powers of graphs and topological implications of Hedetniemi's conjecture*, J. Combin. Theory Ser. B
139 (2019), [arXiv:1712.03196](https://arxiv.org/abs/1712.03196), Conjecture 1.6). Wrochna and
T. Matsushita ([arXiv:1710.05290](https://arxiv.org/abs/1710.05290)) independently proved that the
conjecture would follow from Hedetniemi's conjecture on the chromatic number of the categorical
product of two graphs. Y. Shitov disproved Hedetniemi's conjecture
([arXiv:1905.02167](https://arxiv.org/abs/1905.02167)), but the topological conjecture remained open.
It was known for the target spheres `A_0` and `A_1`, and H. R. Daneshpajouh, R. Karasev and
A. Volovikov ([arXiv:1806.04963](https://arxiv.org/abs/1806.04963)) proved it if one factor is a
sphere and in several other cases.

**Theorem.** There are finite free simplicial `G`-complexes `X` and `Y` with `ind X = ind Y = M` and
`ind(X × Y) = n` in the following cases: (i) `n ≥ 11` and `M = n + 1`; (ii) `g ≥ 1`, `n ≥ 3g + 14`
and `M = n + g`; (iii) `M` sufficiently large and `n = M/2 + O(M/log M)`.

So the conjecture is false for every target sphere `A_n` with `n ≥ 11`. As a consequence, the index of
the join `X * Y` can be smaller than `ind X + ind Y + 1` by an arbitrarily large amount. This answers a
question of P. Csorba (*Non-tidy spaces and graph colorings*, Ph.D. thesis, ETH Zurich, 2005,
Section 3.7) for the group with two elements; H. R. Daneshpajouh
([arXiv:2608.24487](https://arxiv.org/abs/2608.24487)) derived the analogous answer for some other
groups. The complexes also give counterexamples to Hedetniemi's conjecture with arbitrarily large odd
girth for which the topological lower bound `χ ≥ ind B + 2` by the box complex is sharp for both
factors and for the product. For chromatic numbers alone much larger gaps are known: S. Raanes
([arXiv:2608.07818](https://arxiv.org/abs/2608.07818)) disproved the weak Hedetniemi conjecture, with
the number of colors of the product corrected from four to five by J. A. Zeiss
([arXiv:2610.41977](https://arxiv.org/abs/2610.41977), Section 3.1).

Every main result of the manuscript is formalized: Theorem 2 in all three cases, also with the
heights of the complexes, Corollaries 3 and 4, Propositions 5 and 12, Lemmas 6, 9, 11 and 14, and
Theorem 16, the case `M = 398`, `n = 395` of (ii), with the separate proof of Section 6. Lemmas 11
and 14 are proved as statements on equivariant maps, not in the stable category. Landweber's theorem
(Theorem 10) is proved for `a = 4`, for equivariant maps `S^{1+(q+4)σ} → S^{1+qσ}`, and also for all
`a ≥ 2` with `a ≡ 0, 1, 2, 6, 7 mod 8`. Theorem 2 does not use Theorem 10: Lemma 11 is proved
directly, and Theorem 10 for `a = 4` is derived from it. Every result below is proved without `sorry`
and without literature hypotheses, and depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. The Lean code is part of the library; this package collects the results. Names are in
`TopComb.Hedetniemi` unless another namespace is given. [`formalization.yaml`](formalization.yaml)
records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Theorem 2 (i): `ind X = ind Y = n + 1` and `ind(X × Y) = n` for `n ≥ 11` | `TopComb.Hedetniemi.isIndexPair_add_one` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| Theorem 2 (ii): `ind X = ind Y = n + g` and `ind(X × Y) = n` for `g ≥ 1` and `n ≥ 3g + 14` | `TopComb.Hedetniemi.isIndexPair_add` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| Theorem 2 (iii): numbers `n(M) = M/2 + O(M/log M)` with `ind X = ind Y = M` and `ind(X × Y) = n(M)` for all sufficiently large `M` | `TopComb.Hedetniemi.exists_isIndexPair_isBigO` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| Theorem 2 (iii) with explicit numbers: for `M ≥ 64` the number `n = ⌈M/2⌉ + 2^{b-1} + ⌈M/b⌉` with `b = ⌊log₂ M / 2⌋` of the proof, and `n ≤ M/2 + 16M/(3 log₄ M)` | `TopComb.Hedetniemi.isIndexPair_halfIndex`, `halfIndex_sub_half_le` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean), [`Parameters.lean`](../../lib/TopComb/Hedetniemi/Parameters.lean) |
| Theorem 2 with the heights of the remark after its proof: `ht X = M` and `ht Y = ht(X × Y) = n`, in all three cases | `TopComb.Hedetniemi.isHeightIndexPair_add_one`, `isHeightIndexPair_add`, `isHeightIndexPair_halfIndex` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| The sphere `A_n` is not multiplicative for `n ≥ 11`: neither `X` nor `Y` maps to `A_n`, but `X × Y` does | `TopComb.Hedetniemi.exists_indexLE_prod_of_not_indexLE` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| The smallest index `T(M)` of a product of two factors of index `M`: `T(M) ≤ M - 1` for `M ≥ 12`, `T(M) ≤ M - ⌊(M - 14)/4⌋` for `M ≥ 18`, and `T(M) ≤ M/2 + 16M/(3 log₄ M)` for `M ≥ 64` | `TopComb.Hedetniemi.minProductIndex_le_sub_one`, `minProductIndex_le_sub_div`, `minProductIndex_le_halfIndex` | [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| Corollary 3: `δ(X, Y) = ind X + ind Y + 1 - ind(X * Y) ≥ M - n`, and `δ` is unbounded | `TopComb.Hedetniemi.sub_le_joinDefect`, `existsJoinDefectGE` | [`Defect.lean`](../../lib/TopComb/Hedetniemi/Join/Defect.lean), [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| Corollary 4 for every pair `(M, n)` of complexes, and for the pairs of Theorem 2 | `TopComb.Hedetniemi.exists_graphs_of_isIndexPair_of_oddCycles`, `exists_graphs_add_one`, `exists_graphs_add`, `exists_graphs_halfIndex` | [`GraphPairs.lean`](../../lib/TopComb/Hedetniemi/GraphPairs.lean), [`MainTheorem.lean`](../../lib/TopComb/Hedetniemi/MainTheorem.lean) |
| Proposition 5 for all `k ≥ 3`, `b ≥ 1` and `r ≥ 0` | `TopComb.Hedetniemi.heightInput_of_squaringVanishes` | [`SignHeight.lean`](../../lib/TopComb/Hedetniemi/Height/SignHeight.lean) |
| Lemma 6: the squaring map of `Ω²S^{k+1}` is zero in mod-two cohomology of positive degree, for `k ≥ 3`, and also for `k = 2` | `TopComb.Hedetniemi.squaringVanishes`, `squaringVanishes_of_two_le` | [`Vanishing.lean`](../../lib/TopComb/Hedetniemi/Squaring/Vanishing.lean) |
| Lemma 9: `kλ` is trivial over `ℝP^{b-1}` for `k = b = 4`, and for `k = 2^{b-1}` and every `b ≥ 1` | `TopComb.Hedetniemi.trivialSignBundle_four_four`, `trivialSignBundle_two_pow` | [`Clifford.lean`](../../lib/TopComb/Hedetniemi/Clifford.lean) |
| Theorem 10 for `a = 4`, for equivariant maps `S^{1+(q+4)σ} → S^{1+qσ}`: the degree on the fixed circles is divisible by `16` | `TopComb.Hedetniemi.landweberDivisibility_four` | [`QuaternionicIndex.lean`](../../lib/TopComb/Hedetniemi/KU/QuaternionicIndex.lean) |
| Theorem 10 for `a ≥ 2` with `a ≡ 0, 1, 2, 6, 7 mod 8`, in the same form | `TopComb.Hedetniemi.landweberDivisibility_of_mod_eight` | [`CharacterDegree.lean`](../../lib/TopComb/Hedetniemi/KU/CharacterDegree.lean) |
| Lemma 11 for `a = 2r`, `r ≥ 1`, and for `r = 3`, `a = 4`, for all `K`, as a statement on maps | `TopComb.Hedetniemi.nullFamilyObstruction_two_mul`, `nullFamilyObstruction_three` | [`CharacterDegree.lean`](../../lib/TopComb/Hedetniemi/KU/CharacterDegree.lean), [`QuaternionicIndex.lean`](../../lib/TopComb/Hedetniemi/KU/QuaternionicIndex.lean) |
| Proposition 12 for all parameters with (4.1) | `TopComb.Hedetniemi.exists_cylinder` | [`Witness.lean`](../../lib/TopComb/Hedetniemi/Cylinder/Witness.lean) |
| Lemma 14 with `a = 2r + 2` for all `r` and `K`, as a statement on maps; the printed choice of `a` by the parity of `K` | `TopComb.Hedetniemi.nullFamilyObstruction_two_mul_add_two`, `no_nullFamily_of_parity` | [`NullFamily.lean`](../../lib/TopComb/Hedetniemi/KU/NullFamily.lean) |
| Equation (1.2): `ht(X × Y) = min(ht X, ht Y)` | `TopComb.Z2.ht_prod` | [`DiagonalHeight.lean`](../../lib/TopComb/Index/Products/DiagonalHeight.lean) |
| Theorem 16: finite free simplicial complexes `X`, `Y` with `ind X = ind Y = 398` and `ind(X × Y) = 395` | `TopComb.Hedetniemi.Endgame.topological_hedetniemi_counterexample` | [`Counterexample.lean`](../../lib/TopComb/Hedetniemi/Endgame/Counterexample.lean) |
| The same from an equivariant homotopy between the two attaching maps of the cylinder | `TopComb.Hedetniemi.Endgame.finite_large_counterexample_of_homotopy` | [`CanonicalY.lean`](../../lib/TopComb/Hedetniemi/Endgame/CanonicalY.lean) |
| Proposition 12 for the parameters of Theorem 16: no equivariant map `Y_0 → A_397`, and the family of homotopies that gives `X_0 × Y_0 → A_395` | `TopComb.Hedetniemi.KU.largeWitness_not_indexLE`, `TopComb.Hedetniemi.ProductWitness.cylinderFamily`, `cylinderFamily_zero`, `cylinderFamily_one`, `cylinderFamily_odd` | [`Geometry.lean`](../../lib/TopComb/Hedetniemi/KU/Geometry.lean), [`Homotopy.lean`](../../lib/TopComb/Hedetniemi/Product/Homotopy.lean) |
| The height of `P_34` is at least 399, and a finite free complex of height at least 399 maps to `P_34` | `TopComb.Hedetniemi.Endgame.largeP_height399`, `largeP_finite_height399`, `TopComb.Hedetniemi.Height.Oct.fourth_height399_exists` | [`LargeWitness.lean`](../../lib/TopComb/Hedetniemi/Endgame/LargeWitness.lean), [`OctHeight.lean`](../../lib/TopComb/Hedetniemi/Height/OctHeight.lean) |
| Lemma 15: fourth powers vanish in low degrees (for all `2^q`-th powers) | `TopComb.Hedetniemi.TruncatedPower.recursivePower_map_low` | [`TruncatedPower.lean`](../../lib/TopComb/Hedetniemi/Gysin/TruncatedPower.lean) |
| Equation (5.2): `ind(T × A_m) = min(ind T, m)` if `ind T` is finite | `TopComb.Hedetniemi.Endgame.ind_prod_sphere` | [`SphereProduct.lean`](../../lib/TopComb/Hedetniemi/Endgame/SphereProduct.lean) |
| Lemma 13: `η = [λ] - 1` has order `2^h` in `K⁰(ℝP^{2h+1})` | `TopComb.Hedetniemi.KU.eta_order` | [`Eta.lean`](../../lib/TopComb/Hedetniemi/KU/Eta.lean) |
| Lemma 14 for `K = 2κ` with `κ ≥ 1`, as a statement on equivariant homotopies (the form used for Theorem 16) | `TopComb.Hedetniemi.KU.no_rp_sphere_family` | [`Cover.lean`](../../lib/TopComb/Hedetniemi/KU/Cover.lean) |
| For `k = b = 4` and `r = 3` the height of `P_3` is at least 12 by Lemma 15 (Proposition 5 gives 15) | `TopComb.Hedetniemi.Endgame.minimalP_height12`, `TopComb.Hedetniemi.Height.Minimal.square_height12_exists` | [`MinimalWitness.lean`](../../lib/TopComb/Hedetniemi/Endgame/MinimalWitness.lean), [`QuaternionSquareConeTransfer.lean`](../../lib/TopComb/Hedetniemi/Gysin/QuaternionSquareConeTransfer.lean) |
| The example with `M = 12` and `n = 11` from a compact Hausdorff free space `Y` with `ind Y ≥ 12`, an equivariant map `A_11 → Y` and `ind(P_3 × Y) ≤ 11` | `TopComb.Hedetniemi.Endgame.finite_minimal_counterexample_of_cylinder` | [`MinimalWitness.lean`](../../lib/TopComb/Hedetniemi/Endgame/MinimalWitness.lean) |

## Idea of the proof

Let `σ` be the sign representation of `G` and `φ_r : S^1 → S^{1+kσ}` the map of degree `2^r` onto
the circle of fixed points. It has no equivariant nullhomotopy, but `G` acts freely on the space
`P_r` of all its nullhomotopies. Composition with a map of degree two gives maps `P_{j-1} → P_j`.
Each is the squaring map of a double loop space and is zero in reduced mod-two cohomology
(Lemma 6), and in equivariant cohomology it raises the height by at least `b` if `kλ` is trivial
over `ℝP^{b-1}`, where `λ` is the tautological line bundle (Proposition 5). The first factor `X` is a
finite complex of large height that maps to `P_r`. The second factor `Y` attaches a cylinder to
`A_n`, with a suspension of `φ_r` at one end and a fiberwise constant map at the other. The
nullhomotopies parametrized by `X` give an equivariant map `X × Y → A_n`. A map `Y → A_{M-1}` would
give an equivariant map from a sphere of dimension `K + a - 1` to `P_r` (Proposition 12), and
Lemma 11 excludes such maps. The manuscript proves Lemma 11 in the stable category, from Landweber's
theorem: the degree on fixed points of a stable map `S^{aσ} → S^0` is divisible by `2^{r+1}`, while
the map would have degree `2^r`.

The formal proof differs in three places. First, Lemma 6 is proved with the James construction
`J(S^k)`, a topological monoid with one cell in each dimension `kl`, in place of the Hopf algebra
structure of the homology of `Ω²S^{k+1}`. The mod-two homology of `Ω²S^{k+1}` is generated by
products of classes of degree `2^s k - 1`, and the cup squares of positive degree vanish on these
products. Second, Lemma 11 for `a = 2r` is proved by equivariant complex `K`-theory in place of
Landweber's theorem. For an equivariant map `S^{1+(q+2s)σ} → S^{1+qσ}` with `q` even, the degree in
equivariant `K`-theory is an element of the representation ring of `G` with value zero at the unit,
hence a multiple of `1 - σ`, and the degree on the fixed circles is divisible by `2^{s+1}`. Third,
for `r = 3` and `a = 4` a family of Clifford modules with a real or quaternionic structure is pulled
back along the map, and its index over the quaternionic Hopf map `ℂP^3 → S^4` is taken repeatedly.
Each step exchanges the two kinds of structure, and the final quaternionic representation has even
multiplicities, so the degree on the fixed circles is divisible by `16`. This gives Lemma 11 for
`r = 3`, `a = 4` and Theorem 10 for `a = 4`. The case `r = 3`, `a = 4` is used only for `n = 11` and
`n = 12` in (i); all other cases use `a = 2r`. In all cases the nonexistence half of Proposition 12
is proved without stable maps.

Theorem 16 has its own proof (Section 6). There complex `K`-theory of real projective spaces takes
the place of Landweber's theorem: `[λ] - 1`, for the complexified tautological line bundle `λ`, has
order `2^h` in `K⁰(ℝP^{2h+1})`. The maps `P_{j-1} → P_j` are fourth powers, which vanish in low
degrees by an elementary argument with the Künneth theorem (Lemma 15).

## Not formalized

* Theorem 10 for `a = 1` and for `a ≡ 3, 4, 5 mod 8` with `a ≠ 4`. The proofs of the manuscript do
  not use these cases.
* The stable forms of Theorem 10 and of Lemmas 11 and 14. Lean has the statements on equivariant
  maps between spheres and to `P_r` that the proofs use (see the notes).
* The proofs of the manuscript for Lemma 6, by the Hopf algebra structure of the homology of a double
  loop space, and for Lemma 11, by Theorem 10; the statements are proved by the routes above.
* Proposition 12 for the specific space `Y_0` of the manuscript, except for the parameters of
  Theorem 16; the formal statement gives some compact Hausdorff space with the same properties.
* The remark after the proof of Corollary 4 that Hedetniemi's conjecture holds if the height bound
  is sharp for both factors (Daneshpajouh, Karasev and Volovikov, Corollary 4.4), and the computer
  enumeration of the parameters in Section 8.

## Notes on the statements

* The group with two elements is `ℤˣ`. A complex is an abstract simplicial complex on a finite
  vertex type with a simplicial action of `ℤˣ`; the factors of Theorems 2 and 16 are their geometric
  realizations, and freeness means that `g • x = h • x` implies `g = h` on the realization. The
  product carries the diagonal action.
* The index of `X` is the least `d` with a continuous equivariant map from `X` to the unit sphere
  of `ℝ^{d+1}` with the antipodal action; it is `⊤` if there is none and `⊥` for the empty space.
  The statement that the height is at least `d` asks that the orbit map is a principal `ℤˣ`-cover
  and that `w₁^d ≠ 0` in the mod-two cohomology of the orbit space.
* Theorem 2 (iii) holds for all `M ≥ 64` with the explicit `n` above, which is the choice of the
  printed proof; `exists_isIndexPair_isBigO` is the asymptotic form. `T(M)` is `minProductIndex M`,
  the infimum of the indices of products of two finite free complexes of index `M`.
* Corollary 3 takes the index as an integer, with `-1` for the empty complex. The value `-1` for
  infinite index does not occur, since finite free complexes have finite index. The join is the
  simplicial join on the disjoint union of the vertex sets.
* Corollary 4: the graphs are simple graphs on `Fin a` and `Fin b`, the product is the categorical
  product, and the box complex is the one of Wrochna's convention (isolated vertices removed, two
  shores, a common neighbour for each shore). The condition holds for every `h`;
  `exists_graphs_of_isIndexPair` excludes all closed walks of odd length at most `h`.
* Lemma 6 is stated for the squaring map of `Ω²S^{k+1}`, in positive degrees, where `Ω²S^{k+1}` is
  the space of loops at the constant loop in the loop space of `S^{k+1}`. The identification of the
  maps `P_{j-1} → P_j` with it, the first part of the printed proof, is part of the proof of
  Proposition 5.
* Proposition 5 holds for all `r ≥ 0`, and Lemma 9 for `k = 2^{b-1}` holds for all `b ≥ 1`, not only
  for `b ≥ 3`. The hypothesis of Proposition 5 that `kλ` is trivial is the existence of a continuous
  map `F` from `S^{b-1}` to `O(k)` with `F(-z) = -F(z)`; `trivialSignBundle_iff` shows that this is
  equivalent to an isometric trivialization.
* Theorem 10 is the unstable form: for all `q`, an equivariant map `S^{1+(q+a)σ} → S^{1+qσ}` that
  maps the fixed circle to the fixed circle has degree on the fixed circles divisible by `2^{ν(a)}`.
  This is weaker than the printed statement on all stable maps `S^{aσ} → S^0`.
* Lemma 11 is stated for maps: for every `K` there is no equivariant map from `A_{K+a-1}` to the
  space `P_r` of nullhomotopies in `S^{1+Kσ}`. Such a map would give an equivariant nullhomotopy of
  the composition (3.1), so this is a consequence of the printed statement, and it is the form that
  Proposition 12 uses. The same holds for Lemma 14, which is proved with `a = 2r + 2` for every `K`;
  the manuscript has `a = 2r + 3` for odd `K`, which follows (`no_nullFamily_of_parity`).
* Proposition 12 gives a compact Hausdorff free space `Y` that contains an equivariant image of
  `A_n`, has an equivariant map `P_r × Y → A_n` on the whole of `P_r` rather than on `X_0`, and
  has no equivariant map to `A_{M-1}`. It needs `k ≤ n + 1`, an even `L` with (4.1), and Lemma 11.
* Equation (1.2) is proved for Hausdorff spaces with free involutions if the mod-two cohomology of
  one factor is finite dimensional in each degree, which holds for finite complexes. Equation (5.2)
  is proved for every space with an action of `ℤˣ` of finite index; the manuscript cites both from
  Daneshpajouh, Karasev and Volovikov (Corollary 2.5 and Theorem 3.4).
* In Theorem 16 the attaching map `f` of Proposition 12 is replaced by an equivariantly homotopic
  map: over `z` it is the join of the `2^r`-th power on the unit circle of the complex line spanned
  by `z` and of the identity on the unit sphere of the orthogonal complement. There Lemma 14 is
  replaced by the statement that the two attaching maps for `J = 2h + 2`, extended radially to vector
  bundles, are not homotopic through equivariant maps without zeros outside the zero section.
* Lemma 15 is proved for the recursive `2^q`-th power of a multiplication on a path-connected space,
  in degrees `0 < n < 2^q c`; left and right multiplication by the point are assumed to induce the
  identity on mod-two homology. The manuscript uses `q = 2`.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays through Lean's kernel the modules in `TopComb/Hedetniemi`,
`TopComb/LoopHomology`, `TopComb/GraphPowers`, `TopComb/KTheory/StructuredIndex` and
`TopComb/EquivariantHomotopy/DegreeCongruences`, and three modules on the index in `TopComb/Index`. The
rest of the library is replayed by `../../lib/scripts/verify.sh`. Further audit files are
[`TopologicalHedetniemi.lean`](../../lib/Audit/TopologicalHedetniemi.lean),
[`TopologicalHedetniemiFramework.lean`](../../lib/Audit/TopologicalHedetniemiFramework.lean),
[`TopologicalHedetniemiGraphs.lean`](../../lib/Audit/TopologicalHedetniemiGraphs.lean),
[`TopologicalHedetniemiJoins.lean`](../../lib/Audit/TopologicalHedetniemiJoins.lean),
[`TopologicalHedetniemiLandweber.lean`](../../lib/Audit/TopologicalHedetniemiLandweber.lean),
[`TopologicalHedetniemiObstruction.lean`](../../lib/Audit/TopologicalHedetniemiObstruction.lean),
[`TopologicalHedetniemiTheorem.lean`](../../lib/Audit/TopologicalHedetniemiTheorem.lean) and
[`LoopHomology.lean`](../../lib/Audit/LoopHomology.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
