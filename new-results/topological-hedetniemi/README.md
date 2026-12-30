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

The formalized case is Theorem 16 of the manuscript, the case `M = 398`, `n = 395` of (ii), which
disproves the conjecture. Every result below is proved without `sorry` and without literature
hypotheses, and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean
code is part of the library; this package collects the results. Names are in
`TopComb.Hedetniemi`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Theorem 16: finite free simplicial complexes `X`, `Y` with `ind X = ind Y = 398` and `ind(X × Y) = 395` | `TopComb.Hedetniemi.Endgame.topological_hedetniemi_counterexample` | [`Counterexample.lean`](../../lib/TopComb/Hedetniemi/Endgame/Counterexample.lean) |
| The same from an equivariant homotopy between the two attaching maps of the cylinder | `TopComb.Hedetniemi.Endgame.finite_large_counterexample_of_homotopy` | [`CanonicalY.lean`](../../lib/TopComb/Hedetniemi/Endgame/CanonicalY.lean) |
| Proposition 12 for these parameters: no equivariant map `Y_0 → A_397`, and the family of homotopies that gives `X_0 × Y_0 → A_395` | `TopComb.Hedetniemi.KU.largeWitness_not_indexLE`, `TopComb.Hedetniemi.ProductWitness.cylinderFamily`, `cylinderFamily_zero`, `cylinderFamily_one`, `cylinderFamily_odd` | [`Geometry.lean`](../../lib/TopComb/Hedetniemi/KU/Geometry.lean), [`Homotopy.lean`](../../lib/TopComb/Hedetniemi/Product/Homotopy.lean) |
| The height of `P_34` is at least 399, and a finite free complex of height at least 399 maps to `P_34` | `TopComb.Hedetniemi.Endgame.largeP_height399`, `largeP_finite_height399`, `TopComb.Hedetniemi.Height.Oct.fourth_height399_exists` | [`LargeWitness.lean`](../../lib/TopComb/Hedetniemi/Endgame/LargeWitness.lean), [`OctHeight.lean`](../../lib/TopComb/Hedetniemi/Height/OctHeight.lean) |
| Lemma 15: fourth powers vanish in low degrees (for all `2^q`-th powers) | `TopComb.Hedetniemi.TruncatedPower.recursivePower_map_low` | [`TruncatedPower.lean`](../../lib/TopComb/Hedetniemi/Gysin/TruncatedPower.lean) |
| Equation (5.2): `ind(T × A_m) = min(ind T, m)` if `ind T` is finite | `TopComb.Hedetniemi.Endgame.ind_prod_sphere` | [`SphereProduct.lean`](../../lib/TopComb/Hedetniemi/Endgame/SphereProduct.lean) |
| Lemma 13: `η = [λ] - 1` has order `2^h` in `K⁰(ℝP^{2h+1})` | `TopComb.Hedetniemi.KU.eta_order` | [`Eta.lean`](../../lib/TopComb/Hedetniemi/KU/Eta.lean) |
| Lemma 14 for `K = 2κ` with `κ ≥ 1`, as a statement on equivariant homotopies (another form) | `TopComb.Hedetniemi.KU.no_rp_sphere_family` | [`Cover.lean`](../../lib/TopComb/Hedetniemi/KU/Cover.lean) |
| For `k = b = 4` and `r = 3` the height of `P_3` is at least 12 (Proposition 5 gives 15) | `TopComb.Hedetniemi.Endgame.minimalP_height12`, `TopComb.Hedetniemi.Height.Minimal.square_height12_exists` | [`MinimalWitness.lean`](../../lib/TopComb/Hedetniemi/Endgame/MinimalWitness.lean), [`QuaternionSquareConeTransfer.lean`](../../lib/TopComb/Hedetniemi/Gysin/QuaternionSquareConeTransfer.lean) |
| The example with `M = 12` and `n = 11` follows from a compact Hausdorff free space `Y` with `ind Y ≥ 12`, an equivariant map `A_11 → Y` and `ind(P_3 × Y) ≤ 11` | `TopComb.Hedetniemi.Endgame.finite_minimal_counterexample_of_cylinder` | [`MinimalWitness.lean`](../../lib/TopComb/Hedetniemi/Endgame/MinimalWitness.lean) |

## Idea of the proof

Let `σ` be the sign representation of `G` and `φ_r : S^1 → S^{1+kσ}` the map of degree `2^r` onto
the circle of fixed points. It has no equivariant nullhomotopy, but `G` acts freely on the space
`P_r` of all its nullhomotopies. Composition with a map of degree two gives maps `P_{j-1} → P_j`.
Each is the squaring map of a double loop space and is zero in reduced mod-two cohomology, and in
equivariant cohomology it raises the height by at least `b` if `kλ` is trivial over `ℝP^{b-1}`, where
`λ` is the tautological line bundle. The first factor `X` is a finite complex of large height that
maps to `P_r`. The second factor `Y` attaches a cylinder to `A_n`, with a suspension of `φ_r` at one
end and a fiberwise constant map at the other. The nullhomotopies parametrized by `X` give an
equivariant map `X × Y → A_n`. A map `Y → A_{M-1}` would give a stable equivariant map
`S^{aσ} → S^0` whose degree on fixed points is `2^r`, while by Landweber's theorem this degree is
divisible by `2^{r+1}`. In the formalized example complex `K`-theory takes the place of Landweber's
theorem: `[λ] - 1`, for the complexified tautological line bundle `λ`, has order `2^h` in
`K⁰(ℝP^{2h+1})`. There the maps `P_{j-1} → P_j` are fourth powers, which vanish in low degrees by an
elementary argument with the Künneth theorem.

## Not formalized

* Theorem 2 for other values of `M` and `n`, and Propositions 5 and 12 for other parameters. In
  particular the example with `M = 12` and `n = 11` is not formalized.
* Lemma 6 on the squaring map of a double loop space, Landweber's theorem (Theorem 10) and Lemma 11.
* Lemma 14 as a statement in the stable category.
* Corollary 3 on joins and Corollary 4 on chromatic numbers, and the results on graphs used for the
  latter.

## Notes on the statements

* The group with two elements is `ℤˣ`. A complex is an abstract simplicial complex on a finite
  vertex type with a simplicial action of `ℤˣ`; the factors of Theorem 16 are their geometric
  realizations, and freeness means that `g • x = h • x` implies `g = h` on the realization. The
  product carries the diagonal action.
* The index of `X` is the least `d` with a continuous equivariant map from `X` to the unit sphere
  of `ℝ^{d+1}` with the antipodal action; it is `⊤` if there is none and `⊥` for the empty space.
  The statement that the height is at least `d` asks that the orbit map is a principal `ℤˣ`-cover
  and that `w₁^d ≠ 0` in the mod-two cohomology of the orbit space.
* In Proposition 12 the attaching map `f` is replaced by an equivariantly homotopic map: over `z` it
  is the join of the `2^r`-th power on the unit circle of the complex line spanned by `z` and of the
  identity on the unit sphere of the orthogonal complement.
* Lemma 15 is proved for the recursive `2^q`-th power of a multiplication on a path-connected space,
  in degrees `0 < n < 2^q c`; left and right multiplication by the point are assumed to induce the
  identity on mod-two homology. The manuscript uses `q = 2`.
* Equation (5.2) is proved for every space with an action of `ℤˣ` of finite index; the manuscript
  cites it for finite free complexes from Daneshpajouh, Karasev and Volovikov (Theorem 3.4).
* Lemma 14 is replaced by the statement that the two attaching maps for `J = 2h + 2`, extended
  radially to vector bundles, are not homotopic through equivariant maps without zeros outside the
  zero section.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. A further audit file is
[`TopologicalHedetniemi.lean`](../../lib/Audit/TopologicalHedetniemi.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
