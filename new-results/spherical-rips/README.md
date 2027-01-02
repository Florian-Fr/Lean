# Vietoris–Rips complexes of spheres beyond the simplex scale

**Determines where the first plateau of the Vietoris–Rips complexes of the round sphere `S^n`
ends, for every `n ≥ 2`: exactly at the diameter `r*_n = arccos(-1/(n-2+√5))` of an iterated lift
of the regular pentagon, with the endpoint included. The Lean code proves the geometric core of
this result (the pentagon threshold, the uniqueness of the critical configuration and the absence
of stationary diameters strictly between the simplex scale and `r*_n`), the gap criterion of
Mémoli and Wang for the round spheres, and hence, with no hypothesis and no cited input, both lines
of Theorem 2 (the homotopy type `S^n * SO(n+1)/A_{n+2}` on the whole plateau and the second
homotopy type `S^n * Y_d` just after it, with the inclusions), the Borsuk–Ulam coindex of the
plateau with its Gromov–Hausdorff bound, the connectivity theorem in every dimension `n ≥ 2`, and
the refutation of the monotonicity conjecture of Adams, Bush and Virk. On `S^2` it proves, with no
hypothesis, the stationary spectrum up to the nonagonal pyramid, including proofs of Katz's tiling
lemma and of his count of tight pairs, the homotopy types of `VR(S^2; r)` up to a scale beyond
`r_9`, the fact that the homotopy type changes exactly at `r_3 < r_5 < r_7 < r_9`, and the full
homology table after these scales, with the connectivities. Every headline result of the
manuscript (Theorems 2, 3 and 5, Corollaries 4 and 35) is formalized with no hypothesis and no
cited input.**

This package contains new results. They have not been published in a journal or on the arXiv.

The Vietoris–Rips complex `VR(X; r)` of a metric space `X` has as simplices the finite subsets of
diameter less than `r`. For the circle, M. Adamaszek and H. Adams
([arXiv:1503.03669](https://arxiv.org/abs/1503.03669)) showed that `VR(S^1; r)` runs through the
odd-dimensional spheres. For the round sphere `S^n` with its geodesic metric, S. Lim, F. Mémoli and
O. B. Okutan (*Vietoris–Rips persistent homology, injective metric spaces, and the filling radius*,
Algebr. Geom. Topol. 24 (2024), [arXiv:2001.07588](https://arxiv.org/abs/2001.07588)) proved
`VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n`, where `ζ_n = arccos(-1/(n+1))` is the diameter of the
inscribed regular simplex. For `n = 2` they deduced from a theorem of M. Katz (*On neighborhoods of
the Kuratowski imbedding beyond the first extremum of the diameter functional*, Fund. Math. 137
(1991), Theorem 7.1) that `VR(S^2; r) ≃ S^2 * SO(3)/A_4` on the open interval
`arccos(-1/3) < r < arccos(-1/√5)`. M. Adamaszek, H. Adams and F. Frick
([arXiv:1706.04876](https://arxiv.org/abs/1706.04876), Conjecture 5.7) conjectured that
`VR(S^n; r) ≃ S^n * SO(n+1)/A_{n+2}` just above `ζ_n`. K. Jin (*The first Vietoris–Rips homotopy
transition of round spheres*, manuscript, October 2026,
<https://clopen.solutions/submissions/aim-paper-main-47/v1/>) obtained, by a different method, this
homotopy type immediately above `ζ_n` for `n ≥ 3`. S. Lim, F. Mémoli and Q. Wang (*The first
plateau for the Vietoris–Rips coindex of spheres*, [arXiv:2612.10355](https://arxiv.org/abs/2612.10355),
formalized in this collection: [`literature/2612.10355`](../../literature/2612.10355/README.md))
determined the Borsuk–Ulam coindex of the metric thickening of `S^m` with closed diameter bound on
an interval `[ζ_m, ζ_m + ε_m]`, and the thresholds `c_{m,k}` for odd maps from spheres, with the
cutoff `q_m` of the plateau. H. Adams, J. Bush and Ž. Virk
([arXiv:2407.15818](https://arxiv.org/abs/2407.15818), Conjecture 7.1) conjectured that the
connectivity of `VR(S^n; r)` is nondecreasing in `r`. F. Mémoli and Q. Wang
([arXiv:2609.33009](https://arxiv.org/abs/2609.33009)) proved that the homotopy type can change only
at stationary diameters, the diameters of configurations carrying a nonzero equilibrium stress on
their diameter pairs. F. Frick (*Vietoris complexes and their metric thickenings are homotopy
equivalent*, [`new-results/metric-thickenings`](../metric-thickenings/README.md),
<https://topcomb.org/new-results/metric-thickenings/>) proved that the realization of `VR(X; r)`
is homotopy equivalent to its metric thickening for every metric space `X`; the Lean proof of the
first-plateau homotopy type below uses the formalization of this result in the library.

The main results of the manuscript, with `d = n + 1` and `Q_d = SO(d)/A_{d+1}`, are the following.
All complexes are strict (simplices of diameter less than `r`), with the weak topology. Numbers
refer to the current version of the manuscript.

**Theorem 2.** For every `n ≥ 2` there is `ε_n > 0` such that `VR(S^n; r) ≃ S^n * Q_d` for
`ζ_n < r ≤ r*_n`, and `VR(S^n; r) ≃ S^n * Y_d` for `r*_n < r < r*_n + ε_n`, where `Y_d` is `Q_d`
with a pentagonal disk bundle attached along an explicit map; the inclusions between scales in
either interval are homotopy equivalences. The scale `r*_n` is the diameter of the configuration
`X*_d` of `d + 3` points obtained from the regular pentagon by `n - 1` one-point lifts.

**Theorem 3.** At `r*_n` the connectivity of `VR(S^n; r)` drops from `n + 3` to `n + 2` for `n = 3`
and every `n ≥ 6`, which disproves the monotonicity conjecture of Adams, Bush and Virk. In every
dimension `n ≥ 2` the homotopy type changes at `r*_n`.

**Corollary 4.** For `m ≥ 2` the coindex of `VR(S^m; r)` equals the cutoff `q_m` of Lim, Mémoli
and Wang for every `ζ_m < r ≤ r*_m`. Consequently `c_{m,k} ≥ r*_m` and
`d_GH(S^m, S^k) ≥ r*_m/2` for every `k > q_m`.

**Theorem 5.** For `S^2` the homotopy type changes exactly at the diameters `r_3 < r_5 < r_7 < r_9`
of the regular tetrahedron and of the regular pentagonal, heptagonal and nonagonal pyramids, up to
a scale beyond `r_9`, and all reduced integral homology groups after each transition are computed.
At `r_9` a second critical configuration, a stack `Σ` of seven points, contributes a rank-three disk
bundle.

For `n = 2` the open interval `(ζ_2, r*_2)` of Theorem 2 is the case treated by Katz and by Lim,
Mémoli and Okutan; new for `n = 2` are the endpoint `r*_2 = r_5` and everything after it. The
geometric core of the first line of Theorem 2 is the following pair of theorems.

**Theorem 17 (pentagon threshold).** Let `ζ_n < r ≤ ζ_{n-1}`. Every two-cell of the zero slice
`Z_r` is a triangle, a quadrilateral or a pentagon, and pentagonal two-cells exist if and only if
`r > r*_n`. More precisely, every set of `d + 3` distinct points of `S^n` of diameter less than
`ζ_{n-1}` whose polytope of balanced probability vectors is an `m`-gon with `m ≥ 5` has `m = 5` and
diameter at least `r*_n`, with equality only for the configurations congruent to `X*_d`.

**Theorem 21 (stationary gap).** There is no stationary diameter in the open interval
`(ζ_n, r*_n)`. The stressed support of every stationary configuration of diameter `r*_n` is
congruent to `X*_d`, and `X*_d` is stationary.

With the criterion of Mémoli and Wang, Theorem 21 gives Theorem 23: for `n ≥ 2` and
`ζ_n < r ≤ r*_n`, `VR(S^n; r) ≃ S^n * Q_d`, and the inclusions between these scales are homotopy
equivalences. On `S^2` the manuscript bounds the size of diameter-critical configurations at
every pyramid scale (Theorem 37: a stressed support of diameter at most `r_p`, `p ≥ 3` odd, has at
most `p + 1` points, at most `p` below `r_p`, and `p + 1` only for the regular `p`-gon pyramid), and
determines the stationary spectrum of `S^2` on `[ζ_2, r_9]` (Theorem 44).

## What is formalized

The Lean code proves:

* with no hypothesis and no cited input (module
  [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean)): Theorem 2 in full (both lines as
  homotopy equivalences, and the inclusions between any two scales in either interval), Theorem 3
  (the connectivity and the first nonzero homology group on both sides of `r*_n`, and the change of
  homotopy type at `r*_n`) for every `n ≥ 2`, Corollary 35 for `n = 3` and every `n ≥ 6`, and the
  refutation of the conjecture of Adams, Bush and Virk (Conjecture 7.1 of arXiv:2407.15818). The
  space `Y_d = Q_d ∪_f D_*` is constructed concretely, it has the homotopy type of a CW complex,
  its frame data (Lemma 33) are constructed, and Proposition 34 holds for it: `H_1(Y_d) = 0`,
  `H_2(Y_3) ≅ ℤ` with image `3ℤ` in `H_2(Y_3, Q_3)`, and `H_2(Y_d) ≅ ℤ/2` for `d ≥ 4`;
* with no hypothesis and no cited input, `VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n` (Lim, Mémoli and
  Okutan) for every `n`, through an explicit map (the radial projection of the mean), with the
  inclusions between these scales;
* with no hypothesis, the homotopy types of `VR(S^2; r)` on all four intervals of Theorem 5
  (Theorem 50, `Marked.thm_s2types_models`): `S^2 * Q_3` on `(r_3, r_5]`, `S^2 * Y_3` on
  `(r_5, r_7]`, `S^2 * Y^(7)` on `(r_7, r_9]` and `S^2 * Y^(9)` on `(r_9, r_9 + η_9)`, with the
  inclusions, for explicit attachment models `Y^(7) = Y_3 ∪_{f_7} D_7` and
  `Y^(9) = Y^(7) ∪_{f_s} D_s ∪_{f_9} D_9` of CW homotopy type (Propositions 48 and 49,
  homotopy-type part, and the relative form of Lemma 28). As in the manuscript, where the
  attaching maps involve a homotopy inverse, `f_7`, `f_9` and `f_s` use a chosen homotopy
  equivalence, and the homotopy types do not depend on the choice;
* with no hypothesis and no cited input (module
  [`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean)), Theorem 5 in full (`theorem5`,
  `S2Hom.thm_main_s2_full`): `VR(S^2; r) ≃ S^2` on `(0, r_3]`, the four homotopy types above, the
  assertion that in the range `0 < r < r_9 + η_9` the homotopy type changes exactly at
  `r_3 < r_5 < r_7 < r_9`, each scale belonging to the interval on its left, with the inclusions
  (`S2Hom.thm_main_s2_changes_uncond`), and all four rows of the homology table (Table 2) in all
  degrees, with the connectivities `3, 4, 4, 5` (`S2Hom.thm_main_s2_table_full`); Propositions 53
  and 54 (`S2Hom.prop_stacksphere`, `S2Hom.prop_sweep`) and Proposition 55
  (`S2Hom.Y9_homology_uncond`);
* with no hypothesis, Theorem 51 in homology: `H_k(Y^(5)) ≅ H_k(W_5)`, `H_k(Y^(7)) ≅ H_k(W_7)` and
  `H_k(Y^(9)_0) ≅ H_k(W_9)` for `k ≥ 3`, for the models over the circle law spaces
  `T_p = C_p(u_p)` (`MarkLadder.s2WIdent`), with the degree `≡ 2 (mod 4)` of the triangle map
  `A → M_5` on `H_3` (`MarkLadder.s2WIdentFive`); hence Proposition 52 in full, the relative groups
  (13.1) of the stack bundle, and, with Propositions 53 and 54, Proposition 55;
* the homology of the pyramid models `W_p = M_p ∪^h_A Q_3` of Proposition 52 in degrees `≥ 3`,
  for any fibre `T_p` with the homology of `S^{p-2}`: for `W_7` and `W_9` in full in these degrees,
  and for `W_5` given the degree of the map `A → M_5` on `H_3`;
* the geometric core of the first plateau: the scale formulas, the critical configuration `X*_d`
  and its rigidity, the pentagon threshold (Theorem 17 for sets of `d + 3` points, and its form
  for the two-cells of the zero slice), the uniqueness of the critical configuration
  (Propositions 19 and 20), the stationary gap (Theorem 21) and the stationary spectrum on
  `(0, r*_n]` with its stressed supports;
* the gap criterion (MW1) of Mémoli and Wang for `S^n` (`mwCriterion`: `MWCriterion n` holds for
  every `n`), and from it, with no hypothesis, Theorem 23 in full, that is, the homotopy type
  `VR(S^n; r) ≃ S^n * SO(n+1)/A_{n+2}` for `ζ_n < r ≤ r*_n` and the inclusions (hence the first
  line of Theorem 2), and Corollary 4 (the coindex `q_m` on the whole plateau, `c_{m,k} ≥ r*_m`
  and `d_GH(S^m, S^k) ≥ r*_m/2` for `k > q_m`, and the instances `m = 2, 3, 4, 7`). The theorems
  stated with the hypothesis `MWCriterion n` are kept; their hypothesis-free forms carry the
  suffix `_uncond`;
* Lemma 5.2 of Mémoli and Wang (separation of stressed points) in every dimension, hence (MW4) on
  `S^2`, compactness of stressed sets, and the absence of stationary diameters just above `r*_n`
  (the choice of `ε_n` in Theorem 2) without the finiteness theorem (MW3);
* ingredients of the second homotopy type: Lemma 7 (the band lemma) in full, the balancing
  tilt, the labeled balanced spaces with their radial collar, the non-merging law spaces with
  their support-filtration pushout, and the descent proposition of Section 7 for them; the
  relative homology in degrees up to the fibre rank of associated disk bundles and of attachments
  `Q ∪_f D` (equation (9.1), without the Thom isomorphism); the integral homology of `A_4` in
  degrees one to four, of the inclusion `C_3 ⊂ A_4`, and of Borel constructions of induced spaces
  and orbits (inputs of the homology computation on `S^2` in Section 13);
* Lemma 38 (classification of the stationary configurations of the circle) and Lemma 40 in full,
  and the orthogonal symmetry groups of `X*_d`, of the odd pyramids and polygons and of `Σ`;
* on `S^2`: the rigidity of the regular polygons, the pyramids and the stack `Σ`, Lemma 12
  (apex projection, in every dimension), the equality case of Theorem 37 for `p = 3, 5`
  unconditionally, Proposition 41 unconditionally (the named proposition `SevenPattern` is proved
  by a kernel-checked enumeration of the triangulated two-spheres on seven vertices), the
  reduction to graphs of Appendix A (the named proposition `TightGraphCover` is proved from
  Katz's count by a kernel-checked orderly search, which replaces the nauty enumeration; the
  five interval exclusions are kernel-checked certificates), and Theorem 44 unconditionally on
  `[ζ_2, r_5]` (on `(r_5, r_9]` through Katz's tiling lemma, next item);
* on `S^2`, Katz's tiling lemma (M. Katz, *Diameter-extremal subsets of spheres*, Discrete
  Comput. Geom. 4 (1989) 117–137, Lemma 3.2; the named proposition `KatzTiling`, proved as
  `katzTiling` through Euclid XI.21, Katz's merging and "held" lemmas and a flower argument),
  hence Katz's count of `2q - 2` tight pairs, the facet structure of `conv S`, and the area clause
  of the polar tiling (by a discrete Gauss–Bonnet argument), so that the named propositions
  `HasKatzAreaTiling`, `HasPolarTiling`, `HasPolarPartition` and `TightGraphCover` hold.
  Consequently Theorem 37 for every odd `p` (the bound and the equality case), Proposition 43, and
  Theorem 44 on `(r_5, r_9]` with the classification of the stressed supports hold with no
  hypothesis (suffix `_uncond`); with Theorem 44 on `[ζ_2, r_5]` this is the stationary spectrum
  of `S^2` on `[ζ_2, r_9]` with no cited input;
* the continuous theorem of Adamaszek and Adams in homology: `H_k(VR(S^1; r); ℤ) ≅
  H_k(S^{2l+1}; ℤ)` for every `k` and `2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)`, also for the metric
  thickening, proved through evenly spaced samples and an odd moment map rather than by the
  original argument; Corollary 27 for the circle (`VR(S^1; r) ≃ S^1 * T_p` for odd `p ≥ 5` and
  `u_p < r < u_{p+2}`, `CircLaw.vr_circle_join`); and Proposition 47(3) in full (`T_p` is
  path-connected with the integral homology of `S^{p-2}`, `CircLaw.hasSphereHomology_circ`);
* Proposition 15 in the non-merging balanced law spaces, in its homotopy-equivalence form: just
  above `ζ_n` the inclusion of `Q_d` is a homotopy equivalence, compatibly with the inclusions
  for increasing levels and numbers of atoms;
* from Section 8: Lemma 29 (the colorings), the open-and-closed clause of the admissibility of
  pentagon-freeness, the recovery `R⁰` with its continuity and its `SO(d)`-equivariance on `Q_d`,
  and Proposition 30 for the non-merging balanced law spaces;
* from Section 9: the frame monodromy of `Q_d` and the frame-monodromy clause of Lemma 32 for
  `d = 3` (`H_1(Q_3) ≅ ℤ/3`), the combinatorial core of Lemma 33, the orientation character
  behind equation (9.1), and Proposition 34 for an abstract attachment of a rank-two disk bundle
  to `Q_d` (for `d = 4` and `d ≥ 7` given non-orientable fibres, for `d = 3` given the
  hypothesis `PentagonLoop`, the geometric content of Lemma 33, and orientable fibres, and for
  `d = 5, 6` given the hypothesis `ApexTorus` and non-orientable fibres); for `d = 5, 6`, a torus
  in `Q_d` with disjoint three-cycle frame monodromies generates `H_2(Q_d) ≅ ℤ/3`;
* the join decomposition of Theorem 8 for every `r > ζ_n`: `VR(S^n; r) ≃ S^n * Z_r` for the zero
  slice `Z_r` of `|VR(D; r)|` with `D ⊂ S^n` dense and in general position, natural in `r` up to
  homotopy, with `Z_r` of the homotopy type of a CW complex; the first clause of Lemma 9; and
  Lemma 10, with its law-space hypothesis stated for the merging law spaces.

No named input remains. `MWCriterion n`, `KatzTiling`, `SevenPattern`, `TightGraphCover`,
`HasPolarTiling`, `HasKatzAreaTiling` and `HasPolarPartition` are proved; so are the inputs
`S2WIdent`, `S2WIdentFive`, `StackRelFour` and `StackRelHigh` of the homology computation on `S^2`,
and `StackSphereBoundary` (Proposition 53, `StackTrans.stackSphereBoundary`) and
`RotationSweepOrderTwo` (Proposition 54, `SweepLaw.rotationSweepOrderTwo`). The hypotheses
`PentagonLoop` and `ApexTorus` of the results on an abstract attachment are discharged for `Y_d`.
Hence every headline result of the manuscript, Theorems 2, 3 and 5 and Corollaries 4 and 35, is
formalized with no hypothesis and no cited input. The identification of `Y^(p)` with the models
`W_p` (Theorem 51) is formalized in homology, in degrees `≥ 3`, which is the form used for
Theorem 5.

The results that the manuscript cites from the literature are proved here (or, for the results of
Lim, Mémoli and Wang and of Frick on metric thickenings, in the library):

* the gap criterion (MW1) of Mémoli and Wang for `S^n`, with stationarity in the stress form (MW2)
  (`mwCriterion`), and their separation lemma (Lemma 5.2), which gives (MW4) on `S^2`;
* Katz's tiling lemma (M. Katz, *Diameter-extremal subsets of spheres*, 1989, Lemma 3.2;
  `katzTiling`) and his count of `2q - 2` tight pairs (Theorem 1 there;
  `IsStressedSet.card_tightPairs_eq_uncond`);
* the theorem of Lim, Mémoli and Okutan that `VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n`
  (`Small.vr_homotopyEquiv_sphere`);
* the theorem of Adamaszek and Adams on the circle, in homology, which is the form the manuscript
  uses (`RipsCircle.vrCircle_homology`).

The Lean proofs differ from the manuscript's in the following places (the other differences are
recorded in the field `fidelity` of [`formalization.yaml`](formalization.yaml)):

* Proposition 54 is proved by an elementary sweep argument: the sweep of the section disk of
  `SO(3) → S^2`, the relative sweep `±6 [Q_3]` on `(Q_3, C_Q)`, a pole subspace of `B_8(r_7)` and
  the tetrahedron class of Theorem 51 give a nonzero sweep, instead of the Borel construction and
  the Serre spectral sequence. It is stated in the form used in the proof of Proposition 55 (the
  boundary map `H_4(Y^(9), Y^(9)_0) ≅ ℤ/6 → H_3(Y^(9)_0) ≅ ℤ/4` has image of order two); the class
  of the swept fibre is chosen by exactness, and the last step is `gcd(6, 4) = 2` instead of the
  identification of three times a generator.
* Proposition 53: the pentagonal facets are transported by radial projection from the centre of
  the balancing polygon instead of a map of barycentric subdivisions, and the class of `∂P_s` is
  identified with the sum of the facet classes through local homology at the facet centres; the
  comparison with `Y_3` is made at `r_5` itself instead of slightly above it.
* The degree `≡ 2 (mod 4)` of the triangle map `A → M_5` on `H_3` (Theorem 51 for `p = 5`) is
  obtained from a transfer for the covering of pairs `SO(3) × (P, ∂P) → SO(3) ×_{C_5} (P, ∂P)`
  instead of the Thom isomorphism with twisted coefficients.
* Lemma 29 (the colorings) is proved directly, by induction on the number of points, instead of
  transporting colors along the edges of the balancing polytope.

Every result below is proved without `sorry` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Some intermediate theorems were first stated from the named
propositions of the section [Named propositions](#named-propositions), as explicit hypotheses,
never axioms; all of these propositions are now proved, and the theorems are kept next to their
forms with no hypothesis. The Lean code is in
[`SphericalRips`](SphericalRips). Names are in the namespace `SphericalRips`, except
`C5_theta_bound` and the `d = 4` matrix facts, which are in `SphericalRipsCertificate`, and the
certificate layer `Ival.*`. [`formalization.yaml`](formalization.yaml) records the same
information in machine-readable form.

## Results

### The main theorems with no hypothesis

| Result | Lean | File |
| --- | --- | --- |
| Theorem 2, both lines: for `n = k + 1 ≥ 2` there is `ε > 0` with `VR(S^n; r) ≃ S^n * Q_d` for `ζ_n < r ≤ r*_n` and `VR(S^n; r) ≃ S^n * Y_d` for `r*_n < r < r*_n + ε`, and the inclusions between any two scales in either interval are homotopy equivalences (`theorem1` is the same statement, kept for compatibility) | `theorem2`, `theorem1` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean) |
| Theorem 2, second line (Theorem 31), with `r*_n + ε < ζ_{n-1}` | `Law.thm_second_uncond` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean) |
| Theorem 3 for every `n ≥ 2`: the connectivity is `n + 1`, `n + 2`, `n + 3` (`n = 2`; `n = 4, 5`; `n = 3` and `n ≥ 6`) on `(ζ_n, r*_n]` and `n + 2` on `(r*_n, r*_n + ε)`, where `H_i = 0` for `1 ≤ i ≤ n + 2` and `H_{n+3}` is `ℤ` (`n = 2`) or `ℤ/2` (`n ≥ 3`); no homotopy equivalence between the two intervals | `Conn.main_conn_uncond` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean) |
| Corollary 35 for `n = 3` and `n ≥ 6`: the connectivity is `n + 3` on `(ζ_n, r*_n]` and `n + 2` on `(r*_n, r*_n + ε)` | `Conn.cor_ABV_uncond` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean) |
| The conjecture of Adams, Bush and Virk (Conjecture 7.1 of arXiv:2407.15818: the connectivity of `VR(S^n; r)` is nondecreasing in `r`) is false | `Conn.not_abvConjecture_uncond`, `Conn.ABVConjecture` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean), [`RipsConnMain.lean`](SphericalRips/RipsConnMain.lean) |
| Proposition 34 for `Y_d`, every `d ≥ 3`: `Y_d` is compact, Hausdorff and path-connected, `H_1(Y_d) = 0`, `H_2(Y_3) ≅ ℤ` with image `3ℤ` in `H_2(Y_3, Q_3) ≅ ℤ`, and `H_2(Y_d) ≅ ℤ/2` for `d ≥ 4` | `Yd.prop_Yhom`, `Yd.isZero_homology_one`, `Yd.homology_two_three`, `Yd.homology_two_zmod` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean) |
| `Y_d = Q_d ∪_f D_*` has the homotopy type of a CW complex | `Attach.cwType_Yd` | [`RipsYdCW.lean`](SphericalRips/RipsYdCW.lean) |
| Lemma 33 for `Y_d` (the pentagon loop with three-cycle frame monodromy) and the apex data for `d ≥ 5`, hence the frame data of `Y_d` | `Yd.pentagonLoop_Yd`, `Yd.apexData_Yd`, `Yd.pentagonFrameData` | [`RipsYdHom.lean`](SphericalRips/RipsYdHom.lean) |
| Theorem 5 on `S^2`: `VR(S^2; r) ≃ S^2 * Y_3` just to the right of `r_5` | `Law.s2RightModel_rP_five_uncond` | [`RipsMainUncond.lean`](SphericalRips/RipsMainUncond.lean) |
| Theorem 50 (the homotopy types of Theorem 5): there is `η_9 > 0` with `r_9 + η_9 < 2π/3` and no stationary diameter in `(r_9, r_9 + η_9)` such that `VR(S^2; r)` is `≃ S^2 * Q_3` on `(r_3, r_5]`, `≃ S^2 * Y_3` on `(r_5, r_7]`, `≃ S^2 * Y^(7)` on `(r_7, r_9]` and `≃ S^2 * Y^(9)` on `(r_9, r_9 + η_9)`, and the inclusions between scales in each interval are homotopy equivalences | `Marked.thm_s2types_models` | [`RipsMarkedCW.lean`](SphericalRips/RipsMarkedCW.lean) |
| The models `Y^(7) = Y_3 ∪_{f_7} D_7`, `Y^(9)_0 = Y^(7) ∪_{f_9} D_9` and `Y^(9) = Y^(9)_0 ∪_{f_s} D_s` have the homotopy type of CW complexes | `Marked.cwType_Y7`, `Marked.cwType_Y9zero`, `Marked.cwType_Y9` | [`RipsMarkedCW.lean`](SphericalRips/RipsMarkedCW.lean) |
| Propositions 48 and 49, homotopy-type part: `B_8(r_7) ≃ Y^(7)`, `B'_10(r_9) ≃ Y^(9)_0` and `B_10(r_9) ≃ Y^(9)`; the attaching maps `f_7`, `f_9`, `f_s` are the boundary law maps followed by a chosen homotopy equivalence, and these homotopy types do not depend on the choice | `Marked.exists_hequiv_Y7`, `Marked.exists_hequiv_Y9zero`, `Marked.exists_hequiv_Y9` | [`RipsMarkedSeven.lean`](SphericalRips/RipsMarkedSeven.lean), [`RipsMarkedNine.lean`](SphericalRips/RipsMarkedNine.lean) |
| Lemma 28, last assertion, relative to an ambient condition: the pushout along the boundary of the split-weight disk bundle | `Attach.isPushout_attachRel` | [`RipsMarkedAttach.lean`](SphericalRips/RipsMarkedAttach.lean) |
| `VR(S^n; r) ≃ S^n` for `0 < r ≤ ζ_n` and every `n` (Lim, Mémoli and Okutan), through the radial projection of the mean; the inclusions between these scales are homotopy equivalences; `VR(S^2; r) ≃ S^2` for `0 < r ≤ r_3` | `Small.vr_homotopyEquiv_sphere`, `Small.baryMap_homotopyEquiv`, `Small.vrIncl_homotopyEquiv_of_le_zeta`, `Small.sphereTypeUpTo_r3` | [`RipsSmallType.lean`](SphericalRips/RipsSmallType.lean) |
| Theorem 5 in full: there is `η_9 > 0` with `r_9 + η_9 < 2π/3` and no stationary diameter in `(r_9, r_9 + η_9)` such that `VR(S^2; r) ≃ S^2` on `(0, r_3]`, `≃ S^2 * Q_3` on `(r_3, r_5]`, `≃ S^2 * Y_3` on `(r_5, r_7]`, `≃ S^2 * Y^(7)` on `(r_7, r_9]` and `≃ S^2 * Y^(9)` on `(r_9, r_9 + η_9)`; for `0 < r ≤ s < r_9 + η_9` `VR(S^2; r) ≃ VR(S^2; s)` if and only if no `r_p`, `p ∈ {3, 5, 7, 9}`, satisfies `r ≤ r_p < s` (and then the inclusion is a homotopy equivalence); and rows 1 to 4 of Table 2 hold on `(r_3, r_5]`, `(r_5, r_7]`, `(r_7, r_9]` and `(r_9, r_9 + η_9)` | `theorem5`, `S2Hom.thm_main_s2_full` | [`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean) |
| Table 2 in full: rows 1 to 4, with the connectivities `3, 4, 4, 5` and all nonzero reduced integral homology groups (`H_4 ≅ ℤ/3`, `H_6 ≅ ℤ`; `H_5 ≅ ℤ`, `H_6 ≅ ℤ ⊕ ℤ/2`, `H_8 ≅ ℤ`; `H_5 ≅ ℤ`, `H_6 ≅ ℤ/4`, `H_8 ≅ H_10 ≅ ℤ`; `H_6 ≅ ℤ/2`, `H_7 ≅ ℤ/3`, `H_9 ≅ H_10 ≅ H_12 ≅ ℤ`) | `S2Hom.thm_main_s2_table_full` | [`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean) |
| Proposition 53: the class of `∂P_s` generates `H_2(B^(9)_10(r_9)) ≅ H_2(Y^(7))` and its image generates `H_2(Y^(9)_0) ≅ ℤ`; the boundary map `H_3(Y^(9), Y^(9)_0) → H_2(Y^(9)_0)` is bijective | `S2Hom.prop_stacksphere`, `StackTrans.stackSphere_generator`, `StackTrans.stackSphereBoundary` | [`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean), [`RipsStackTransHom.lean`](SphericalRips/RipsStackTransHom.lean) |
| Proposition 54, in the form used for Proposition 55: the boundary map `H_4(Y^(9), Y^(9)_0) ≅ ℤ/6 → H_3(Y^(9)_0) ≅ ℤ/4` has image of order two; the rotation sweep of `B_8(r_7)` takes the value `2 j_*[Q_3] ≠ 0` | `S2Hom.prop_sweep`, `SweepLaw.rotationSweepOrderTwo`, `SweepLaw.sweep_seven_eq_two` | [`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean), [`RipsSweepLawMain.lean`](SphericalRips/RipsSweepLawMain.lean), [`RipsSweepLawSeven.lean`](SphericalRips/RipsSweepLawSeven.lean) |
| Proposition 55: `H_1(Y^(9)) = H_2 = 0`, `H_3 ≅ ℤ/2`, `H_4 ≅ ℤ/3`, `H_5 = 0`, `H_6 ≅ H_7 ≅ ℤ`, `H_8 = 0`, `H_9 ≅ ℤ`, `H_k = 0` for `k ≥ 10` | `S2Hom.Y9_homology_uncond` | [`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean) |
| Theorem 5: there is `η_9 > 0` with `r_9 + η_9 < 2π/3` and no stationary diameter in `(r_9, r_9 + η_9)` such that `VR(S^2; r) ≃ S^2` on `(0, r_3]`, the homotopy types of Theorem 50 hold on the four intervals after `r_3, r_5, r_7, r_9`, for `0 < r ≤ s < r_9 + η_9` `VR(S^2; r) ≃ VR(S^2; s)` if and only if no `r_p`, `p ∈ {3, 5, 7, 9}`, satisfies `r ≤ r_p < s` (and then the inclusion is a homotopy equivalence), rows 1 to 3 of Table 2 hold on `(r_3, r_5]`, `(r_5, r_7]`, `(r_7, r_9]`, and row 4 holds on `(r_9, r_9 + η_9)` in degrees `≥ 8`; row 4 in full given `StackSphereBoundary` and `RotationSweepOrderTwo` (both proved; the form with no hypothesis is `S2Hom.thm_main_s2_full`) | `S2Hom.thm_main_s2` | [`RipsS2Final.lean`](SphericalRips/RipsS2Final.lean) |
| Theorem 5, the homotopy type changes exactly at `r_3 < r_5 < r_7 < r_9` (the clause above, with the inclusions) | `S2Hom.thm_main_s2_changes_uncond` | [`RipsS2Final.lean`](SphericalRips/RipsS2Final.lean) |
| Table 2: rows 1 to 3 (connectivity `3, 4, 4` and all reduced integral homology groups), connectivity `4` on `(r_5, r_9]`, and row 4 in degrees `≥ 8` (`H_9 ≅ H_10 ≅ H_12 ≅ ℤ`, all other groups in these degrees zero); row 4 in full (connectivity `5`, `H_6 ≅ ℤ/2`, `H_7 ≅ ℤ/3`) given `StackSphereBoundary` and `RotationSweepOrderTwo` (both proved; the form with no hypothesis is `S2Hom.thm_main_s2_table_full`) | `S2Hom.thm_main_s2_table_uncond`, `S2Hom.RowOne`, `S2Hom.RowTwo`, `S2Hom.RowThree`, `S2Hom.RowFour`, `S2Hom.RowFourHigh` | [`RipsS2Final.lean`](SphericalRips/RipsS2Final.lean), [`RipsS2HomTable.lean`](SphericalRips/RipsS2HomTable.lean) |
| Theorem 51 in homology: `H_k(Y^(5)) ≅ H_k(W_5)`, `H_k(Y^(7)) ≅ H_k(W_7)` and `H_k(Y^(9)_0) ≅ H_k(W_9)` for `k ≥ 3`, with the circle law spaces `T_p = C_p(u_p)` as fibres; for `p = 5` with the triangle map `A → M_5` of degree `≡ 2 (mod 4)` on `H_3`; the regular-tetrahedron class generates `H_3(B_8(r_7)) ≅ ℤ/4` | `MarkLadder.s2WIdent`, `MarkLadder.s2WIdentFive`, `MarkLadder.tetraGeneratesSeven` | [`RipsMarkLadderTetGeo.lean`](SphericalRips/RipsMarkLadderTetGeo.lean) |
| Proposition 52: `H_1 = 0` and `H_2 ≅ ℤ` for `Y^(5)`, `Y^(7)` and `Y^(9)_0`; `H_3 ≅ ℤ ⊕ ℤ/2` and `H_5 ≅ ℤ` for `Y^(5)`; `H_3 ≅ ℤ/4` and `H_5 ≅ H_7 ≅ ℤ` for `Y^(7)`; `H_3 ≅ ℤ/4` and `H_7 ≅ H_9 ≅ ℤ` for `Y^(9)_0`; all other reduced groups vanish | `S2Hom.Y5_homology_uncond`, `S2Hom.Y5_homology_three_uncond`, `S2Hom.Y7_homology_uncond`, `S2Hom.Y9zero_homology_uncond` | [`RipsS2Final.lean`](SphericalRips/RipsS2Final.lean) |
| (13.1): `H_j(Y^(9), Y^(9)_0) ≅ H_{j-3}(SO(3)/C_3)`, which is `ℤ/6`, `0`, `ℤ` for `j = 4, 5, 6` and `0` for `j ≥ 7` | `StackRel.stackRelShiftIso`, `StackRel.stackRelFour`, `StackRel.stackRelHigh` | [`RipsStackRelMain.lean`](SphericalRips/RipsStackRelMain.lean) |
| Proposition 55 in degrees `≥ 5`: `H_5(Y^(9)) = 0`, `H_6 ≅ H_7 ≅ H_9 ≅ ℤ`, `H_8 = 0`, `H_k = 0` for `k ≥ 10`; Proposition 55 in full (`H_1 = H_2 = 0`, `H_3 ≅ ℤ/2`, `H_4 ≅ ℤ/3`) given `StackSphereBoundary` and `RotationSweepOrderTwo` (both proved; the form with no hypothesis is `S2Hom.Y9_homology_uncond`) | `S2Hom.Y9_homology_high_uncond`, `S2Hom.Y9_homology_of_sweep` | [`RipsS2Final.lean`](SphericalRips/RipsS2Final.lean) |

### The first plateau in every dimension

| Result | Lean | File |
| --- | --- | --- |
| `ζ_n < r*_n < ζ_{n-1}` for `n ≥ 2` | `zeta_lt_rStar_lt_zeta_pred` | [`RipsScales.lean`](SphericalRips/RipsScales.lean) |
| `r_3 = ζ_2`, `r_5 = r*_2`, `r_3 < r_5 < r_7 < r_9 < 2π/3` | `rP_three`, `rP_five`, `r3_lt_r5_lt_r7_lt_r9`, `rP_lt_two_pi_div_three` | [`RipsScales.lean`](SphericalRips/RipsScales.lean) |
| (10.2): `a_9` is the unique root of `3a³ + 9a² - 3a - 1` in `(1/3, 1/2)`, `12/25 < a_9 < 49/100` | `aP_nine_cubic`, `eq_aP_nine_of_cubic`, `twelve_div_lt_aP_nine` | [`RipsScales.lean`](SphericalRips/RipsScales.lean) |
| Section 3.2: `X*_d` has `d + 3` distinct points, diameter exactly `r*_n`, and is stationary | `crit_card_unit_injective`, `crit_closed_diameter`, `stationary_rStar` | [`RipsCritical.lean`](SphericalRips/RipsCritical.lean), [`RipsStationary.lean`](SphericalRips/RipsStationary.lean) |
| Section 3.2: the balancing polytope of `X*_d` is a pentagon with five explicit vertices | `balanced_crit_pentagon_iff`, `fiveVertices_crit`, `crit_balancing_ncard` | [`RipsPentagon.lean`](SphericalRips/RipsPentagon.lean), [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| `X*_d` is a simplex of `VR(S^n; r)` exactly when `r > r*_n`; no further point is within `r*_n` of all its points | `critSet_mem_vietorisRips_iff`, `critSet_maximal` | [`RipsVR.lean`](SphericalRips/RipsVR.lean) |
| Theorem 17 for sets of `d + 3` points, `n ≥ 2` | `pent_threshold`, `pent_threshold_arccos`, `no_pentagon_of_le_rStar` | [`RipsThresholdMain.lean`](SphericalRips/RipsThresholdMain.lean) |
| Theorem 17: at most four positive bases below `r*_n`; congruence to `X*_d` at `r*_n` | `pentagonBound`, `pentagonEquality` | [`RipsThresholdBridge.lean`](SphericalRips/RipsThresholdBridge.lean) |
| Lemma 18 (rigidity of `X*_d`) and rigidity of lifts | `crit_rigid`, `lift_rigid` | [`RipsCritical.lean`](SphericalRips/RipsCritical.lean), [`RipsLift.lean`](SphericalRips/RipsLift.lean) |
| Proposition 19 (uniqueness of the critical configuration), with `X*_d` satisfying its hypotheses | `pentstress_uniqueness`, `crit_posStressSupport` | [`RipsUniqueBridge.lean`](SphericalRips/RipsUniqueBridge.lean), [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| Proposition 20, second assertion | `stressedSet_eq_crit`, `stressedSupport_eq_crit` | [`RipsUniqueBridge.lean`](SphericalRips/RipsUniqueBridge.lean) |
| Theorem 21 (stationary gap), `n ≥ 2` | `gap_theorem`, `stationary_gap`, `IsStressedSet.congr_crit_of_rStar`, `stressedSupport_congr_crit_of_rStar` | [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| Corollary 22 | `alpha_eq_of_pentFree` | [`RipsGap.lean`](SphericalRips/RipsGap.lean) |
| No stationary diameter in `(0, ζ_n)`; stationary spectrum on `(0, r*_n]` with its stressed supports | `not_stationaryDiam_of_lt_zeta`, `stationary_spectrum`, `stationary_spectrum_supports` | [`RipsGapSpectrum.lean`](SphericalRips/RipsGapSpectrum.lean), [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| Theorem 23, inclusions, given `MWCriterion n` | `first_plateau_inclusion` | [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| Theorem 23, inclusions, with no hypothesis | `first_plateau_inclusion_uncond`, `firstPlateau_inclusion_uncond` | [`RipsMWGapPlateau.lean`](SphericalRips/RipsMWGapPlateau.lean) |

### The first-plateau homotopy type and the two-cells of `Z_r`

| Result | Lean | File |
| --- | --- | --- |
| Theorem 23 (and the first line of Theorem 2), homotopy type, given `MWCriterion n`: for `n ≥ 2` and `ζ_n < r ≤ r*_n`, a homotopy equivalence from the realization of `VR(S^n; r)` to the join `S^n * SO(n+1)/A_{n+2}`, and to the join `S^n * F_n` with the space `F_n` of inscribed regular simplices | `first_plateau_homotopyEquiv`, `first_plateau_homotopyEquiv_simplexJoin` | [`RipsJoinPlateau.lean`](SphericalRips/RipsJoinPlateau.lean) |
| Theorem 23 (and the first line of Theorem 2), homotopy type, with no hypothesis | `first_plateau_homotopyEquiv_uncond`, `first_plateau_homotopyEquiv_simplexJoin_uncond` | [`RipsMWGapPlateau.lean`](SphericalRips/RipsMWGapPlateau.lean) |
| Unconditionally, for `n ≥ 1` and every `c > ζ_n`: some `b ∈ (ζ_n, c)` and maps `f` from the join `S^n * F_n` to the metric thickening of `VR(S^n; b)` and `g` back, with `g ∘ f ≃ id` and `i ∘ f ∘ g ≃ i` for the inclusion `i` into the thickening at `c` | `JoinPlateau.exists_plateau_sandwich` | [`RipsJoinPlateau.lean`](SphericalRips/RipsJoinPlateau.lean) |
| The realization of `VR(S^n; r)` is homotopy equivalent to its metric thickening, compatibly with the natural map | `vrRealization_homotopyEquiv` | [`RipsJoinPlateau.lean`](SphericalRips/RipsJoinPlateau.lean) |
| Theorem 17, two-cells of `Z_r`: the cell of the zero slice on a face `σ` is in bijection with the balancing polytope `P(σ)`; for faces with `n + 4` points, `P(σ)` has at most five vertices for `r ≤ ζ_{n-1}` and at most four for `r ≤ r*_n`; for every `r > 0` a face with `n + 4` points and a pentagonal `P(σ)` exists exactly when `r > r*_n` | `zeroCellEquiv`, `face_balancing_ncard_le_five`, `face_balancing_ncard_le_four`, `exists_pentagonal_face_iff` | [`RipsJoinPent.lean`](SphericalRips/RipsJoinPent.lean) |

### Corollary 4: the coindex of the plateau

| Result | Lean | File |
| --- | --- | --- |
| The antipodal action on the realization of `VR(S^m; r)` is free for `0 < r ≤ π` | `isFreeAction_vietorisRips`, `neg_not_mem_of_mem_vietorisRips` | [`RipsCoindexAction.lean`](SphericalRips/RipsCoindexAction.lean) |
| Given `MWCriterion m`, `m ≥ 2`: the inclusions `VR(S^m; a) ↪ VR(S^m; b)`, `ζ_m < a ≤ b ≤ r*_m`, are `ℤ/2`-equivariant homotopy equivalences | `exists_equivariantHomotopyEquiv_inclusion` | [`RipsCoindexAction.lean`](SphericalRips/RipsCoindexAction.lean) |
| Lower bound, unconditional: `coind VR(S^m; r) ≥ q_m` for `ζ_m < r ≤ π`, `m ≥ 1` | `coindexGE_cutoff` | [`RipsCoindex.lean`](SphericalRips/RipsCoindex.lean) |
| Corollary 4, given `MWCriterion m`, `m ≥ 2`: `coind VR(S^m; r) = q_m` for `ζ_m < r ≤ r*_m`; `c_{m,k} ≥ r*_m` (for the threshold of Adams et al. and for the thickening threshold of Lim, Mémoli and Wang) and `d_GH(S^m, S^k) ≥ r*_m/2` for `k > q_m` | `coind_vietorisRips_eq_cutoff`, `coindexGE_vietorisRips_iff`, `rStar_le_cnk`, `rStar_le_threshold`, `rStar_div_two_le_ghDist`, `coindex_corollary` | [`RipsCoindex.lean`](SphericalRips/RipsCoindex.lean) |
| The instances `m = 2, 3, 4, 7` (`q_m = 6, 7, 8, 15`), `r*_3 = 3π/5`, and `d_GH(S^3, S^k) ≥ 3π/10` for `k ≥ 8`, given `MWCriterion m` | `plateauInstance_two`, `plateauInstance_three`, `plateauInstance_four`, `plateauInstance_seven`, `rStar_three`, `coindex_three` | [`RipsCoindex.lean`](SphericalRips/RipsCoindex.lean) |
| Corollary 4 with no hypothesis, `m ≥ 2`: the equivariant inclusions, `coind VR(S^m; r) = q_m` for `ζ_m < r ≤ r*_m`, `c_{m,k} ≥ r*_m` and `d_GH(S^m, S^k) ≥ r*_m/2` for `k > q_m`, and the instances `m = 2, 3, 4, 7` | `exists_equivariantHomotopyEquiv_inclusion_uncond`, `not_coindexGE_succ_cutoff_uncond`, `coindexGE_vietorisRips_iff_uncond`, `coind_vietorisRips_eq_cutoff_uncond`, `rStar_le_cnk_uncond`, `rStar_le_threshold_uncond`, `rStar_div_two_le_ghDist_uncond`, `coindex_corollary_uncond`, `plateauInstance_uncond`, `plateauInstance_two_uncond`, `plateauInstance_three_uncond`, `plateauInstance_four_uncond`, `plateauInstance_seven_uncond`, `coindex_three_uncond` | [`RipsMWGapCoindex.lean`](SphericalRips/RipsMWGapCoindex.lean) |

### The gap criterion of Mémoli and Wang, and the first plateau with no hypothesis

| Result | Lean | File |
| --- | --- | --- |
| The gap criterion (MW1) for `S^n`, with stationarity in the stress form (MW2): `MWCriterion n` holds for every `n` | `mwCriterion` | [`RipsMWGapMain.lean`](SphericalRips/RipsMWGapMain.lean) |
| Fixed-label discrete descent: Gordan's alternative in stress form, closedness of the `N`-label stationary diameters, an equivariant Lipschitz ascent field, and the descent deformation of the closed diameter sublevels (a homotopy equivalence with equivariant inverse) | `gordan_alternative`, `exists_ascent_of_not_stressed`, `isClosed_stationaryN_Icc`, `exists_ascentField`, `exists_descentDeformation`, `diamLe_homotopyEquiv` | [`RipsMWGordan.lean`](SphericalRips/RipsMWGordan.lean), [`RipsMWField.lean`](SphericalRips/RipsMWField.lean), [`RipsMWStep.lean`](SphericalRips/RipsMWStep.lean), [`RipsMWDescent.lean`](SphericalRips/RipsMWDescent.lean) |
| Labeled non-merging law spaces at two levels with no stationary value between them are homotopy equivalent; weak homotopy equivalences from compact lifts; the inclusion of realizations is a weak homotopy equivalence | `exists_homotopyEquiv_lab`, `isWeakHomotopyEquivalence_of_compactLifts`, `isWeakHomotopyEquivalence_vrIncl` | [`RipsMWGapGlue.lean`](SphericalRips/RipsMWGapGlue.lean), [`RipsMWGapWeq.lean`](SphericalRips/RipsMWGapWeq.lean), [`RipsMWGapMain.lean`](SphericalRips/RipsMWGapMain.lean) |

### The two-sphere

| Result | Lean | File |
| --- | --- | --- |
| Lemmas 38 and 39: rigidity of the regular `p`-gon and of the `p`-gon pyramid, stationarity at `r_p` | `poly_rigid`, `pyramid_rigid`, `pyramid_posStressed`, `stationary_rP` | [`RipsPolygon.lean`](SphericalRips/RipsPolygon.lean), [`RipsCritical.lean`](SphericalRips/RipsCritical.lean), [`RipsStationary.lean`](SphericalRips/RipsStationary.lean) |
| Lemma 40: the listed tight pairs of `Σ`, the pair bound, stationarity and rigidity | `stack_tight_uu`, `stack_tight_uv`, `stack_pairBound`, `stationary_rP_nine_stack`, `stack_rigid` | [`RipsStack.lean`](SphericalRips/RipsStack.lean), [`RipsCardinalEqStack.lean`](SphericalRips/RipsCardinalEqStack.lean) |
| Lemma 12 (apex projection), in every dimension | `apex_lemma` | [`RipsSpecApex.lean`](SphericalRips/RipsSpecApex.lean) |
| Theorem 37, bound, given `HasPolarPartition` (implied by `HasPolarTiling`) | `card_le_of_stressedSet`, `hasPolarPartition_of_tiling` | [`RipsCardinalEq.lean`](SphericalRips/RipsCardinalEq.lean), [`RipsSpecPolar.lean`](SphericalRips/RipsSpecPolar.lean) |
| Theorem 37 for every odd `p`, given only `KatzTiling`: the bound, the equality case, and the theorem for the stressed support of a stationary configuration of diameter in `(0, r_p]` | `card_le_of_katzTiling`, `cardinal_eq_pyramid_of_katzTiling`, `thm_cardinal` | [`RipsAreaCardinal.lean`](SphericalRips/RipsAreaCardinal.lean) |
| Theorem 37 for every odd `p`, with no hypothesis: the bound, the equality case, and the theorem for stationary configurations | `card_le_uncond`, `cardinal_eq_pyramid_uncond`, `thm_cardinal_uncond` | [`RipsKatzProofUncond.lean`](SphericalRips/RipsKatzProofUncond.lean) |
| Theorem 37, first step of the equality case, given `HasPolarPartition` | `cardinal_eq_partition` | [`RipsCardinalEq.lean`](SphericalRips/RipsCardinalEq.lean) |
| Theorem 37, equality case for `p = 3` and `p = 5`, and its converse | `cardinal_eq_three`, `cardinal_eq_five_s2`, `pyramid_isStressedSet` | [`RipsCardinalEq.lean`](SphericalRips/RipsCardinalEq.lean), [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| Theorem 37, equality case for every odd `p ≥ 7` (and `p ≥ 3`), given `HasPolarTiling`: `p + 1` points at `1/3 ≤ a ≤ a_p` force `a = a_p` and congruence to the `p`-gon pyramid; for stationary configurations, `D = r_p` | `cardinal_eq_of_tiling`, `cardinal_eq_pyramid`, `stressedSupport_congr_pyramid` | [`RipsSpecCardinal.lean`](SphericalRips/RipsSpecCardinal.lean) |
| The apex angles: polar representations exist, their gaps sum to `2π` and are at most `π` | `exists_polarRep`, `PolarRep.gap_sum`, `PolarRep.gap_le_pi` | [`RipsSpecPolar.lean`](SphericalRips/RipsSpecPolar.lean) |
| Proposition 41, at most six points (unconditional) | `stressedSet_six_s2` | [`RipsUniqueBridge.lean`](SphericalRips/RipsUniqueBridge.lean) |
| Proposition 41, seven points: the tight pattern of `Σ` forces `a = a_9` and congruence to `Σ` (unconditional); the proposition given `SevenPattern` | `stack_of_pattern`, `prop_seven` | [`RipsSpecSeven.lean`](SphericalRips/RipsSpecSeven.lean) |
| `SevenPattern` holds (kernel-checked search over the sets of triangles on seven vertices forming a closed pseudomanifold with vertex degrees at most five), hence Proposition 41 unconditionally | `sevenPattern`, `SevenComb.concl_of_hyp`, `prop_seven_uncond` | [`RipsSevenPattern.lean`](SphericalRips/RipsSevenPattern.lean), [`RipsSevenCheck.lean`](SphericalRips/RipsSevenCheck.lean) |
| Appendix A: the five interval exclusions for `a ∈ [0.4734, 0.4845] ⊇ [a_7, a_9]` and the two hand cases (`K_4`; the seven-cycle with a universal vertex forces `a = a_7`) | `no_config_prog0`, …, `no_config_prog4`, `k4_impossible`, `heptagon_of_graphA`, `aP_seven_ge`, `aP_nine_le` | [`RipsSpecSpectrum.lean`](SphericalRips/RipsSpecSpectrum.lean) |
| Proposition 43, given `HasPolarTiling` and `TightGraphCover` | `prop_cert` | [`RipsSpecSpectrum.lean`](SphericalRips/RipsSpecSpectrum.lean) |
| `TightGraphCover` holds given Katz's count (kernel-checked orderly search, with `K_{3,3}`-minor certificates for the non-planar double covers), hence given `KatzTiling` or `HasPolarTiling` | `tightGraphCover_of_count`, `tightGraphCover_of_katzTiling`, `tightGraphCover_of_polarTiling` | [`RipsTightCover.lean`](SphericalRips/RipsTightCover.lean) |
| Theorem 44 on `[ζ_2, r_5]` (unconditional) | `s2_spectrum_upto_r5` | [`RipsFinal.lean`](SphericalRips/RipsFinal.lean) |
| Theorem 44 on `(r_5, r_9]`, given `HasPolarTiling`, `SevenPattern`, `TightGraphCover`: `r_7` and `r_9` are the only stationary diameters there; the stressed supports are the heptagonal pyramid at `r_7`, and `Σ` or the nonagonal pyramid at `r_9` | `s2_spectrum_r5_r9`, `s2_classify` | [`RipsSpecSpectrum.lean`](SphericalRips/RipsSpecSpectrum.lean) |
| Proposition 43, Theorem 44 on `(r_5, r_9]` and the classification of the stressed supports, given only `HasPolarTiling` | `prop_cert_of_polarTiling`, `s2_spectrum_r5_r9_of_polarTiling`, `s2_classify_of_polarTiling` | [`RipsTightCover.lean`](SphericalRips/RipsTightCover.lean) |
| Proposition 43, Theorem 44 on `(r_5, r_9]` and the classification of the stressed supports, given only `KatzTiling` | `prop_cert_of_katzTiling`, `s2_spectrum_r5_r9_of_katzTiling`, `s2_classify_of_katzTiling` | [`RipsTightCover.lean`](SphericalRips/RipsTightCover.lean) |
| `TightGraphCover`, Proposition 43, Theorem 44 on `(r_5, r_9]` and the classification of the stressed supports, with no hypothesis (with `s2_spectrum_upto_r5`, Theorem 44 on `[ζ_2, r_9]`) | `tightGraphCover_uncond`, `prop_cert_uncond`, `s2_spectrum_r5_r9_uncond`, `s2_classify_uncond` | [`RipsSpecUncond.lean`](SphericalRips/RipsSpecUncond.lean) |
| Proposition 52 in degrees `≥ 3`, for the pyramid models `W(T) = M ∪^h_A Q_3` (`M = SO(3) ×_K T`, `A = SO(3)/C_3`) with a fibre `T` having the homology of `S^{p-2}`: `H_3 ≅ ℤ/4`, `H_4 = 0`, `H_5 ≅ H_7 ≅ ℤ` for `W_7`; `H_3 ≅ ℤ/4`, `H_7 ≅ H_9 ≅ ℤ` for `W_9`; and `H_3 ≅ ℤ ⊕ ℤ/2`, `H_4 = 0`, `H_5 ≅ ℤ` for `W_5` given that `A → M_5` has degree `≡ 2 (mod 4)` on `H_3`; all other groups in these degrees vanish | `ModelHom.Wpmodels_seven`, `ModelHom.Wpmodels_nine`, `ModelHom.Wpmodels_five` | [`RipsModelHomW.lean`](SphericalRips/RipsModelHomW.lean) |

The Lean certificate of Appendix A covers the box `a ∈ [0.4734, 0.4845]` (outward dyadic
endpoints), slightly larger than the box `[0.4739, 0.4845]` of the Python program, because
`0.4734 ≤ a_7` follows from `cos x ≥ 1 - x²/2`. The bisection trees were regenerated in Lean and
have 4, 11, 24 and 18 leaves for the first four graphs and 1128, 581, 716 and 1135 for the last
graph with `(σ, ε) = (1, 1), (1, -1), (-1, 1), (-1, -1)` (3617 leaves in all; the Python
certificate has 4, 10, 24, 18 and 1133, 581, 720, 1152). Every leaf is checked by
`decide +kernel` against verified interval arithmetic (`Ival.safe_of_checkC`), and an arbitrary
configuration is brought into the normal form of the parametrization by a linear isometry
(`Ival.no_config`, `Ival.exists_normConfig`).

### Separation, isolation and the circle

| Result | Lean | File |
| --- | --- | --- |
| Lemma 5.2 of Mémoli and Wang in every dimension: stressed points have `D > π/2`, are separated by an explicit angle, and their number is bounded | `IsStressedSet.alpha_pos`, `IsStressedSet.separation`, `IsStressedSet.separation_angle`, `exists_card_le`, `stressedSupport_separation` | [`RipsSepBound.lean`](SphericalRips/RipsSepBound.lean) |
| (MW4) on `S^2`, hence the second clause of `HasPolarTiling`; `HasPolarTiling ↔ HasKatzAreaTiling` | `IsStressedSet.mw4`, `stressedSupport_mw4`, `hasPolarTiling_clause_mw4`, `hasPolarTiling_iff_katzArea` | [`RipsSepMW4.lean`](SphericalRips/RipsSepMW4.lean) |
| Compactness of stressed sets and isolation to the right of a rigid level; no stationary diameter in `(r*_n, r*_n + ε)` for some `ε > 0` with `r*_n + ε < ζ_{n-1}`, without (MW3) | `exists_stressedSet_limit`, `isolation_right`, `no_stationary_right_of_rigid`, `no_stationary_right_rStar` | [`RipsSepLimit.lean`](SphericalRips/RipsSepLimit.lean), [`RipsSepIsol.lean`](SphericalRips/RipsSepIsol.lean), [`RipsSepRStar.lean`](SphericalRips/RipsSepRStar.lean) |
| Lemma 38 (classification): the stressed support of a stationary configuration on `S^1` is a regular `p`-gon, `p` odd, at diameter `π(1 - 1/p)`; the stationary diameters of `S^1` | `lem_circle`, `IsStressedSet.circle`, `stationaryDiam_one_iff` | [`RipsSymCircle.lean`](SphericalRips/RipsSymCircle.lean) |
| Lemma 40 in full: the tight pairs of `Σ` are exactly the listed ones, the others are strictly shorter, and the symmetry group of `Σ` is `D_3` (orientation-preserving part `C_3`) | `lem_stack`, `stack_tight_iff`, `stackSymmEquiv`, `stackSymmPlusEquiv` | [`RipsSymStack.lean`](SphericalRips/RipsSymStack.lean) |
| The continuous theorem of Adamaszek and Adams in homology: for `2πl/(2l+1) < r ≤ 2π(l+1)/(2l+3)`, `H_k(VR(S^1; r); ℤ) ≅ H_k(S^{2l+1}; ℤ)` for every `k` (geodesic circle of circumference `2π`), also in the scales `u_p < r ≤ u_{p+2}` and for the metric thickening | `RipsCircle.vrCircle_homology`, `RipsCircle.vrCircle_homology_odd`, `RipsCircle.vrCircleThick_homology` | [`RipsCircleAA.lean`](SphericalRips/RipsCircleAA.lean), [`RipsCircleThick.lean`](SphericalRips/RipsCircleThick.lean) |
| Proposition 47(3), last step: if `VR(S^1; r) ≃ S^1 * T` for a compact Hausdorff path-connected `T` (Corollary 27), then `T` has the integral homology of `S^{p-2}` | `RipsCircle.fibre_homology_of_join`, `RipsCircle.fibre_homology_of_thick_join` | [`RipsCircleAA.lean`](SphericalRips/RipsCircleAA.lean), [`RipsCircleThick.lean`](SphericalRips/RipsCircleThick.lean) |
| Corollary 27 for the circle: for odd `p ≥ 5`, `N ≥ p` and `u_p < r < u_{p+2}`, `VR(S^1; r) ≃ S^1 * C_N(u_p)`, and the inclusions between these scales are homotopy equivalences | `CircLaw.vr_circle_join`, `CircLaw.vr_circle_incl` | [`RipsCircRight.lean`](SphericalRips/RipsCircRight.lean) |
| Proposition 47(3) in full: for odd `p ≥ 5` and `N ≥ p`, the circle law space `T_p = C_N(u_p)` is path-connected and has the integral homology of `S^{p-2}` | `CircLaw.hasSphereHomology_circ` | [`RipsCircRight.lean`](SphericalRips/RipsCircRight.lean) |
| Orthogonal symmetry groups and their orientation-preserving parts: `D_5 × S_{d-2}` for `X*_d`, `D_p` and `C_p` for the regular odd polygons and pyramids | `critSymmEquiv`, `polySymmEquiv`, `polySymmPlusEquiv`, `pyramidSymmEquiv`, `pyramidSymmPlusEquiv` | [`RipsSymCrit.lean`](SphericalRips/RipsSymCrit.lean), [`RipsSymPolygon.lean`](SphericalRips/RipsSymPolygon.lean), [`RipsSymPyramid.lean`](SphericalRips/RipsSymPyramid.lean) |

### Law spaces, descent and attachments (ingredients of the second homotopy type)

| Result | Lean | File |
| --- | --- | --- |
| Lemma 7 (the band lemma) in full (dimension, vertices, simplicity, edges and facets of the balancing polytopes) | `Law.finrank_depSub`, `Law.vertSupps_eq_pair`, `Law.exists_facet` | [`RipsLawBand.lean`](SphericalRips/RipsLawBand.lean) |
| The balancing tilt: existence, uniqueness, continuity and equivariance | `Law.exists_balancing`, `Law.continuousOn_balTilt`, `Law.balTilt_comp_equiv` | [`RipsLawTilt.lean`](SphericalRips/RipsLawTilt.lean) |
| Non-merging balanced law spaces `B'^C_N` and their support-filtration pushout | `Law.isPushout_bLaw` | [`RipsLawQuot.lean`](SphericalRips/RipsLawQuot.lean), [`RipsLawPush.lean`](SphericalRips/RipsLawPush.lean) |
| The descent proposition of Section 7 for `B'^C_N`: without stationary configurations with property `C` in `[a, b]`, the inclusions `B'^C_N(a) ↪ B'^C_N(b)` are homotopy equivalences | `Law.bLaw_descent`, `Law.bLaw_descent_all`, `Law.bLaw_descent_true` | [`RipsLawDesc.lean`](SphericalRips/RipsLawDesc.lean) |
| Equation (9.1) without the Thom isomorphism: for an associated disk bundle `(D, S)` with fibre of rank `r`, `H_j(D, S) = 0` for `j < r` and `H_r(D, S)` is `ℤ` or `ℤ/2` according to orientability; excision for an attachment `Q ∪_f D` | `AttHom.isZero_attPair`, `AttHom.attTopEquivInt`, `AttHom.attTopEquivZModTwo`, `AttHom.isIso_singularHomologyMap_attach` | [`RipsAttHomBundle.lean`](SphericalRips/RipsAttHomBundle.lean), [`RipsAttHomAttach.lean`](SphericalRips/RipsAttHomAttach.lean) |
| Integral homology of `A_4` in degrees one to four (`ℤ/3`, `ℤ/2`, `ℤ/6`, `0`); `H_3(C_3) → H_3(A_4)` is injective with cokernel of order two; Borel constructions of induced spaces and of orbits | `GrpHom.groupHomologyThreeA4`, `GrpHom.nat_card_groupHomologyThree_quotient_range`, `GrpHom.borelInducedHomotopyEquiv`, `GrpHom.borelOrbitHomologyEquiv` | [`RipsGrpHomA4.lean`](SphericalRips/RipsGrpHomA4.lean), [`RipsGrpHomC3.lean`](SphericalRips/RipsGrpHomC3.lean), [`RipsGrpHomBorel.lean`](SphericalRips/RipsGrpHomBorel.lean) |
| Proposition 15 in the non-merging balanced law spaces, homotopy-equivalence form: there is `ε > 0` such that for `ζ_n ≤ b ≤ ζ_n + ε` and `N ≥ d + 1` the inclusion `Q_d ↪ B'_N(b)` of the uniform laws on inscribed regular simplices is a homotopy equivalence, compatibly with the levels and the number of atoms; a retraction of it is a homotopy inverse | `Law.bLaw_initial`, `Law.mono_comp_simplexIncl`, `Law.pad_comp_simplexIncl`, `Law.bLaw_initial_retract` | [`RipsLawInit.lean`](SphericalRips/RipsLawInit.lean), [`RipsLawInitConc.lean`](SphericalRips/RipsLawInitConc.lean) |

### Pentagon-free laws and the recovery `R⁰` (ingredients of the second homotopy type)

| Result | Lean | File |
| --- | --- | --- |
| Lemma 29: labels in the no-small-circuit band with a positive dependence and no two-face of five or more vertices have a coloring by `d + 1` colors whose transversals are exactly the positive bases; it uses every color, is unique up to a permutation of the colors, and restricts to subsets | `Law.exists_isColoring`, `Law.IsColoring.eq_iff`, `Law.IsColoring.exists_perm`, `Law.IsColoring.restrict` | [`RipsPentColor.lean`](SphericalRips/RipsPentColor.lean) |
| Pentagon-freeness is admissible (Sections 7 and 8), open-and-closed clause only: on the tuples of the band it is the absence of pentagonal two-faces, it is open and closed among the tuples with full positive span, and it passes to subsets. The semialgebraic clause of admissibility is not formalized | `Law.pentFree_iff_fewVerts_of_mem`, `Law.cAdm_pentFree`, `Law.hereditary_pentFree` | [`RipsPentAdm.lean`](SphericalRips/RipsPentAdm.lean) |
| The recovery `R⁰ : B'⁰_N(t) → Q_d` on the non-merging pentagon-free law spaces (the orthogonal polar factor of the centred conditional means of the color classes): an inscribed regular simplex, independent of the coloring, continuous, compatible with the inclusions in the level and in `N`, and the identity on the uniform laws on inscribed regular simplices. The manuscript's identification `R⁰ = R` with the recovery of Proposition 15 is not formalized (it is not needed for Proposition 30) | `Law.inner_frameRegU`, `Law.recZero`, `Law.recF_eq`, `Law.continuous_recF`, `Law.recZero_mono`, `Law.recZero_pad`, `Law.recF_simplexTup` | [`RipsPentFrame.lean`](SphericalRips/RipsPentFrame.lean), [`RipsPentRec.lean`](SphericalRips/RipsPentRec.lean), [`RipsPentNoPent.lean`](SphericalRips/RipsPentNoPent.lean) |
| Proposition 30 for the non-merging balanced law spaces `B'⁰_N` (not the merging spaces `B⁰_N` of the manuscript): for `n ≥ 2`, `ζ_n < a ≤ b < ζ_{n-1}` and `N ≥ d + 1`, the inclusion `B'⁰_N(a) ↪ B'⁰_N(b)` and `R⁰ : B'⁰_N(b) → Q_d` are homotopy equivalences | `Law.pentFree_descent`, `Law.recZero_homotopyEquiv`, `Law.nopent` | [`RipsPentAdm.lean`](SphericalRips/RipsPentAdm.lean), [`RipsPentNoPent.lean`](SphericalRips/RipsPentNoPent.lean) |
| Equivariance of `R⁰`: on `Q_d` for rotations `g ∈ SO(d)`, `R⁰(g · μ) = g · R⁰(μ)`; for every orthogonal map only in the labelled forms (the recovered labelled simplex moves with the map) | `Law.recZero_rotate`, `Law.recF_iso`, `Law.recVec_iso` | [`RipsPentRot.lean`](SphericalRips/RipsPentRot.lean) |

### Frame monodromy and the homology of an attachment to `Q_d` (ingredients of Section 9)

| Result | Lean | File |
| --- | --- | --- |
| Frame monodromy: the monodromy of the covering `SO(d) → Q_d` is computed by any frame lift of a loop, and the induced map `H_1(Q_d) → (A_{d+1})_ab` sends the class of a loop to the class of its frame monodromy | `Mono.frameMonodromy_mk`, `Mono.frameHom_loopClass` | [`RipsMonoFrame.lean`](SphericalRips/RipsMonoFrame.lean) |
| Lemma 32 for `d = 3`, frame-monodromy clause: `H_1(Q_3) ≅ (A_4)_ab ≅ ℤ/3` through the frame monodromy, and a loop whose frame monodromy is a three-cycle generates `H_1(Q_3)` | `Mono.frameHom_bijective_two`, `Mono.loopClass_ne_zero_of_isThreeCycle`, `Mono.exists_zsmul_eq_of_isThreeCycle` | [`RipsMonoFrame.lean`](SphericalRips/RipsMonoFrame.lean) |
| Lemma 33, combinatorial core only: the label transport around the boundary of the balancing pentagon `P_*` is the three-cycle `(0 2 3)`, and an explicit loop runs once along the five edges of `P_*` in the boundary circle of the fibre. The geometric content (the attaching map on a fibre boundary has three-cycle frame monodromy) is the hypothesis `PentagonLoop` below for an abstract attachment, proved for `Y_d` (`Yd.pentagonLoop_Yd`) | `Mono.pentagon_transport`, `Mono.pentLoop`, `Mono.edgePath_coe` | [`RipsMonoFrame.lean`](SphericalRips/RipsMonoFrame.lean), [`RipsMonoLoop.lean`](SphericalRips/RipsMonoLoop.lean) |
| The orientation character behind equation (9.1): a symmetry `(g, π)` of `X*_d` acts on the plane of `P_*` with determinant `sign g`; `G⁺` preserves the orientation of `P_*` for `d = 3`, and some element of `G⁺` reverses it for every `d ≥ 4`. Combined with the relative homology of attachments for `Y_d` in Proposition 34 | `Mono.det_pentPerm_critSymmEquiv`, `Mono.det_pentPlus_pos`, `Mono.exists_pentPlus_det_neg` | [`RipsMonoOrient.lean`](SphericalRips/RipsMonoOrient.lean) |
| Proposition 34 for an abstract attachment `Y` of a rank-two disk bundle `G ×_H P` to a closed subspace `Q ≅ Q_d` (for `Y_d` itself see the table of main theorems): `Y` is path-connected; for `d ≥ 4`, `H_1(Y) = 0`; for `d = 4` and `d ≥ 7`, given non-orientable fibres, `H_2(Y) ≅ ℤ/2`. The cases `d = 5, 6` are in the `RipsTorus*` rows below | `Mono.pathConnectedSpace_attach`, `Mono.isZero_attach_one_of_four_le`, `Mono.attachHTwoEquivZModTwo` | [`RipsMonoYhom.lean`](SphericalRips/RipsMonoYhom.lean) |
| Proposition 34 for `d = 3` for such an abstract attachment, given the hypothesis `PentagonLoop` (a loop in the boundary circle of a fibre carried by the attaching map to a loop in `Q_3` with three-cycle frame monodromy): `H_1(Y) = 0`, and, given orientable fibres, `H_2(Y) ≅ ℤ` with image `3ℤ` in `H_2(Y, Q) ≅ ℤ` | `Mono.isZero_attach_one_of_pentagonLoop`, `Mono.attach_range_three`, `Mono.exists_attachHTwoEquivInt` | [`RipsMonoYhom.lean`](SphericalRips/RipsMonoYhom.lean) |
| Proposition 34 for `d = 5, 6`, torus step: a torus in `Q_d` whose frame monodromies along the two directions are disjoint three-cycles is nonzero in, hence generates, `H_2(Q_d) ≅ ℤ/3`. The lifts of the two three-cycles to the binary simplex group have a nonzero commutator class in its second homology, and the comparison `H_j(B) ≅ H_j(G)` for quotient coverings is natural | `Torus.commClass_spinSimplex_ne_zero`, `Torus.coverHomologyIso_naturality`, `Torus.hmap_torusClass_ne_zero_of_frame` | [`RipsTorusGrp.lean`](SphericalRips/RipsTorusGrp.lean), [`RipsTorusCov.lean`](SphericalRips/RipsTorusCov.lean), [`RipsTorusMap.lean`](SphericalRips/RipsTorusMap.lean) |
| Proposition 34 for `d = 5, 6` for such an abstract attachment, given the hypothesis `ApexTorus` (a rotation of the fibre group fixing the fibre pointwise, a path of rotations to it, orthogonal equivariance of the attaching map, and a frame lift of the boundary circle of a fibre whose three-cycle frame monodromy is disjoint from the three-cycle relabelling by the rotation; built from `PentagonLoop` and these apex data by `Torus.ApexTorus.ofPentagonLoop`): the apex torus generates `H_2(Q) ≅ ℤ/3`, `H_2(Q) → H_2(Y)` is zero, `H_3(Y, Q) → H_2(Q)` is onto, and, given non-orientable fibres, `H_2(Y) ≅ ℤ/2` | `Torus.ApexTorus.exists_zsmul_torusMap`, `Torus.subMap_eq_zero_of_apexTorus`, `Torus.exists_δ_eq_of_apexTorus`, `Torus.attachHTwoEquivZModTwoOfApexTorus`, `Torus.attachHTwoEquivZModTwoOfPentagonLoop` | [`RipsTorusAtt.lean`](SphericalRips/RipsTorusAtt.lean), [`RipsTorusLoop.lean`](SphericalRips/RipsTorusLoop.lean) |

### The join decomposition

| Result | Lean | File |
| --- | --- | --- |
| Dense sets in general position exist | `JoinDec.exists_isGenPos` | [`RipsJoinDecGP.lean`](SphericalRips/RipsJoinDecGP.lean) |
| Theorem 8: for a dense `D ⊂ S^n` in general position and every `r > ζ_n`, `VR(S^n; r) ≃ S^n * Z_r` with `Z_r` the zero slice of `|VR(D; r)|`, natural up to homotopy in `r`; `Z_r` has the homotopy type of a CW complex | `JoinDec.thm_join`, `JoinDec.joinEquiv_natural`, `JoinDec.cwType_zSlice` | [`RipsJoinDecThm.lean`](SphericalRips/RipsJoinDecThm.lean), [`RipsJoinDecCW.lean`](SphericalRips/RipsJoinDecCW.lean) |
| Lemma 9, first clause: a compact family of balanced laws of diameter less than `s` is transferred to `Z_r` with image in a finite subcomplex and supports moved by less than `2ε` | `JoinDec.lem_approx` | [`RipsJoinDecApprox.lean`](SphericalRips/RipsJoinDecApprox.lean) |
| Lemma 10, with the law-space hypothesis stated for the merging law spaces `B_N(b)`, and the naturality of the maps `J` | `JoinDec.lem_compare`, `JoinDec.lem_compare_natural` | [`RipsJoinDecCompare.lean`](SphericalRips/RipsJoinDecCompare.lean) |

### Katz's count of tight pairs on `S^2`

| Result | Lean | File |
| --- | --- | --- |
| Unconditional: every face `F_x` is a facet of `conv S`, and there are at most `2q - 2` tight pairs | `IsStressedSet.isFacet_tightFace`, `IsStressedSet.sum_card_tightNbrs_add_four_le` | [`RipsKatzCount.lean`](SphericalRips/RipsKatzCount.lean) |
| Given `KatzTiling`: the polar-body identity, the facets of `conv S` are the `F_x`, Katz's count of `2q - 2` tight pairs, and `HasKatzAreaTiling` reduces to its area clause | `polarBody_eq_convexHull`, `exists_eq_tightFace_of_isFacet`, `IsStressedSet.sum_card_tightNbrs_eq`, `IsStressedSet.card_tightPairs_eq`, `hasKatzAreaTiling_iff` | [`RipsKatzCount.lean`](SphericalRips/RipsKatzCount.lean) |
| Reductions of Appendix A: at most two common neighbours, minimum degree three and the planarity of the vertex–facet incidence double cover unconditionally; its connectivity and that of the tight graph given `KatzTiling` | `card_inter_tightNbrs_le_two`, `IsStressedSet.three_le_card_tightNbrs`, `IsStressedSet.isPlanarGraph_tightCover`, `IsStressedSet.connected_tightCover`, `IsStressedSet.connected_tightGraph`, `IsStressedSet.tightGraph_reduction` | [`RipsKatzFace.lean`](SphericalRips/RipsKatzFace.lean), [`RipsKatzPlanar.lean`](SphericalRips/RipsKatzPlanar.lean), [`RipsKatzConnect.lean`](SphericalRips/RipsKatzConnect.lean) |
| Given `KatzTiling`: the area clause (the polar triangles tile `S^2`, by discrete Gauss–Bonnet), hence `HasKatzAreaTiling`, `HasPolarTiling` and `HasPolarPartition` | `katzArea_clause`, `hasKatzAreaTiling_of_katzTiling`, `hasPolarTiling_of_katzTiling`, `hasPolarPartition_of_katzTiling` | [`RipsAreaTiling.lean`](SphericalRips/RipsAreaTiling.lean) |
| Euclid XI.21 for a strictly convex polygon of rays in an open half-space (the angles sum to at most `2π`) | `sum_angle_le_two_pi`, `polygon_angle_sum` | [`RipsKatzProofXI21.lean`](SphericalRips/RipsKatzProofXI21.lean) |
| Katz's "held" (Remark 3.1) and merging lemmas, the cosector inequalities, and the maximal convex gap region bounded by facets of `conv S` | `IsStressedSet.exists_inner_neg`, `convex_union`, `avoids_coneOf_normal`, `cosector`, `IsStressedSet.exists_gapBoundary` | [`RipsKatzProofLocal.lean`](SphericalRips/RipsKatzProofLocal.lean), [`RipsKatzProofGap.lean`](SphericalRips/RipsKatzProofGap.lean) |
| Katz's tiling lemma (Katz 1989, Lemma 3.2): `KatzTiling` holds | `katzTiling` | [`RipsKatzProofFlower.lean`](SphericalRips/RipsKatzProofFlower.lean) |
| With no hypothesis: Katz's count of `2q - 2` tight pairs, the polar-body identity, the facets of `conv S`, the connectivity of the tight graph and its double cover, the area clause, and `HasKatzAreaTiling`, `HasPolarTiling`, `HasPolarPartition` | `IsStressedSet.sum_card_tightNbrs_eq_uncond`, `IsStressedSet.card_tightPairs_eq_uncond`, `polarBody_eq_convexHull_uncond`, `exists_eq_tightFace_of_isFacet_uncond`, `IsStressedSet.connected_tightGraph_uncond`, `IsStressedSet.tightGraph_reduction_uncond`, `katzArea_clause_uncond`, `hasKatzAreaTiling_uncond`, `hasPolarTiling_uncond`, `hasPolarPartition_uncond` | [`RipsKatzProofUncond.lean`](SphericalRips/RipsKatzProofUncond.lean) |

[`Audit.lean`](Audit.lean) restates most of these statements (the others are displayed by
`#check` or have only their axioms guarded), pins the named propositions and the graph data by
`rfl`, and guards the axioms. The formal-verification section (Appendix B) of the
manuscript lists further proved statements: Lemma 6 and parts of Lemmas 7, 11, 13 and 14, the
lift constructions of Section 3.2, Proposition 19 in its original form
(`PosStressSupport.pentstress`, `PosStressSupport.not_six`), the case `m = 5` of (5.1)
(`C5_theta_bound`), the bounds (10.1) and the area inequality of Section 10, and the matrix facts
about the Gram matrix of `X*_4` used in Lemma 33. The module
[`RipsFinalAudit.lean`](SphericalRips/RipsFinalAudit.lean) restates the statements of the
formal-verification section except the matrix facts, and checks their axioms.

The definitions in the statements are `Eu`, `IsUnit`, `PairBound`, `Rigid`, `IsStress`,
`PosStressed`, `Balanced` and `lift` in [`RipsLift.lean`](SphericalRips/RipsLift.lean); `zeta`,
`alphaStar`, `rStar`, `aP` and `rP` in [`RipsScales.lean`](SphericalRips/RipsScales.lean);
`StationaryDiam` in [`RipsStationary.lean`](SphericalRips/RipsStationary.lean); `poly` in
[`RipsPolygon.lean`](SphericalRips/RipsPolygon.lean); `pyramid`, `Idx`, `crit` and `critWeights` in
[`RipsCritical.lean`](SphericalRips/RipsCritical.lean); `pentWeights` and `PentRegion` in
[`RipsPentagon.lean`](SphericalRips/RipsPentagon.lean); `stack` and `StackIdx` in
[`RipsStack.lean`](SphericalRips/RipsStack.lean); `IsVertex` in
[`RipsThresholdBand.lean`](SphericalRips/RipsThresholdBand.lean); `PosStressSupport` and
`FiveVertices` in [`RipsThresholdGraph.lean`](SphericalRips/RipsThresholdGraph.lean); `posBases`,
`PentFreePts`, `PentagonBound`, `PentagonEquality`, `stressedSupport` and `IsStressedSet` in
[`RipsGap.lean`](SphericalRips/RipsGap.lean); `triArea` and `PolarAreaPartition` in
[`RipsArea.lean`](SphericalRips/RipsArea.lean); `pyramidPts` and `HasPolarPartition` in
[`RipsCardinalEq.lean`](SphericalRips/RipsCardinalEq.lean); `critSet`, `pyramidSet` and
`MWCriterion` in [`RipsVR.lean`](SphericalRips/RipsVR.lean); `facePts`, `zeroSlice`, `zeroCell` in
[`RipsJoinPent.lean`](SphericalRips/RipsJoinPent.lean); `inclusionEquivariant` and the antipodal
actions in [`RipsCoindexAction.lean`](SphericalRips/RipsCoindexAction.lean); `PlateauInstance` in
[`RipsCoindex.lean`](SphericalRips/RipsCoindex.lean); `PolarRep`, `tightNbrs` and
`HasPolarTiling` in [`RipsSpecPolar.lean`](SphericalRips/RipsSpecPolar.lean); `apexProj` in
[`RipsSpecApex.lean`](SphericalRips/RipsSpecApex.lean); `StackPattern` and `SevenPattern` in
[`RipsSpecSeven.lean`](SphericalRips/RipsSpecSeven.lean); `GraphConfig` in
[`RipsSpecCertGeom.lean`](SphericalRips/RipsSpecCertGeom.lean); `sevenGraphs` and
`TightGraphCover` in [`RipsSpecSpectrum.lean`](SphericalRips/RipsSpecSpectrum.lean);
`HasKatzAreaTiling` in [`RipsSepMW4.lean`](SphericalRips/RipsSepMW4.lean); `tightFace` in
[`RipsKatzFace.lean`](SphericalRips/RipsKatzFace.lean); `KatzTiling` in
[`RipsKatzCount.lean`](SphericalRips/RipsKatzCount.lean); `Hz` (integral singular homology) in
[`RipsCircleHom.lean`](SphericalRips/RipsCircleHom.lean) and `vrc` (the complexes of the circle)
in [`RipsCircleMoment.lean`](SphericalRips/RipsCircleMoment.lean); `BLaw` (the non-merging
balanced law spaces) in [`RipsLawQuot.lean`](SphericalRips/RipsLawQuot.lean) and `simplexIncl` in
[`RipsLawInitConc.lean`](SphericalRips/RipsLawInitConc.lean); `IsGenPos` and `zSlice` in
[`RipsJoinDecGP.lean`](SphericalRips/RipsJoinDecGP.lean) and `lawSpace` (the merging law spaces)
in [`RipsJoinDecLaws.lean`](SphericalRips/RipsJoinDecLaws.lean); `SphereTypeUpTo` in
[`RipsSmallType.lean`](SphericalRips/RipsSmallType.lean); `S2InclHE` in
[`RipsS2TypesThm.lean`](SphericalRips/RipsS2TypesThm.lean); `Y7`, `Y9zero` and `Y9` in
[`RipsMarkedSeven.lean`](SphericalRips/RipsMarkedSeven.lean) and
[`RipsMarkedNine.lean`](SphericalRips/RipsMarkedNine.lean); `RowOne`, `RowTwo`, `RowThree`,
`RowFour` and `RowFourHigh` in [`RipsS2HomTable.lean`](SphericalRips/RipsS2HomTable.lean);
`stackRel`, `StackSphereBoundary` and `RotationSweepOrderTwo` in
[`RipsS2HomNine.lean`](SphericalRips/RipsS2HomNine.lean). From the
library they use `TopComb.Rips.GeoSphere` in
[`GeoSphere.lean`](../../lib/TopComb/Rips/Critical/GeoSphere.lean),
`AbstractSimplicialComplex.vietorisRipsComplex` in
[`MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean),
the geometric realization `AbstractSimplicialComplex.Realization` of Tau Ceti with
`AbstractSimplicialComplex.realizationMap`, `TopComb.QuotientJoin` (the join as a quotient of
`X × Y × [0, 1]`), `TopComb.Examples.Sphere`,
`TopComb.CriticalSphere.RegularFrame.SimplexRotationQuotient n` (`SO(n+1)` modulo the image of the
alternating group `A_{n+2}` of the vertices of a regular simplex, with the quotient topology), the
coindex `TopComb.Z2.coind`, and the definitions `TopComb.Rips.cnk` (the threshold of Adams et al.,
Definition 1.1 of [arXiv:2301.00246](https://arxiv.org/abs/2301.00246)),
`TopComb.Rips.Plateau.threshold`, `TopComb.Rips.Plateau.cutoff` and
`TopComb.Rips.Plateau.SimplexJoin` of the formalization of Lim, Mémoli and Wang.

## Library inputs

The Lean proofs use the following theorems of the library [`lib/`](../../lib/README.md), all
proved there without `sorry`:

* the results of Lim, Mémoli and Wang, [arXiv:2612.10355](https://arxiv.org/abs/2612.10355)
  ([`literature/2612.10355`](../../literature/2612.10355/README.md), modules
  `TopComb.Rips.Plateau.*`): the join law and the third-moment recovery of a regular simplex, which
  build the maps of `exists_plateau_sandwich`; the cutoff `q_m`, the equality of the two thresholds
  (their Equation (4)), their Theorem 2.9 (`first_plateau_complex`) and the values
  `q_2, q_3, q_4, q_7 = 6, 7, 8, 15`, which give Corollary 4;
* the homotopy equivalence between the realization of the strict Vietoris–Rips complex and its
  metric thickening, from [`new-results/metric-thickenings`](../metric-thickenings/README.md)
  (`exists_homotopyEquiv_vietorisRipsLtComplex`, modules `TopComb.MetricThickening.*`);
* the Main Theorem `2 d_GH(S^m, S^k) ≥ c_{m,k}` of Adams et al.
  ([arXiv:2301.00246](https://arxiv.org/abs/2301.00246), `cnk_le_two_mul_ghDist`);
* Lemma 32 (the low-degree integral homology of `Q_d = SO(d)/A_{d+1}`: `H_1(Q_3) ≅ ℤ/3`,
  `H_1(Q_d) = 0` for `d ≥ 4`, `H_2(Q_d) ≅ ℤ/3` for `d = 5, 6` and `H_2(Q_d) = 0` otherwise; Lemma
  4.2 of Lim, Mémoli and Wang), used for instance for Theorem 3 and Corollary 35
  (`tetrahedralRotationQuotientFirstHomologyAddEquiv`, `isZero_rotationQuotientFirstHomology`,
  `isZero_rotationQuotientSecondHomology`, `nonempty_rotationQuotientSecondHomology_addEquiv`,
  modules `TopComb.MetricThickening.CriticalSphere.*`); the library proves it through central
  extensions of binary covers of the alternating groups, not through Schur's computation of their
  Schur multipliers;
* the equivariant Whitehead theorem for free `G`-CW complexes
  (`RelGCWComplex.exists_equivariantHomotopyEquiv_of_free`) and the free `ℤ/2`-CW structure on the
  realization of a simplicial complex with a free simplicial involution
  (`nonempty_gCWComplex_realization_of_free`). The Lean proof of Corollary 4 uses these in place
  of the manuscript's argument through universal double covers.
* for the gap criterion: Whitehead's theorem and the CW structure on geometric realizations of
  Tau Ceti, and the library's metric thickenings of Vietoris–Rips complexes with finitely many
  atoms;
* for the other new modules: Euler's relation for three-polytopes and planar graphs (Katz's
  count), singular homology with excision, relative and coinvariant chains of Tau Ceti (the
  attachment homology), Borel constructions with Milnor's join (the group homology inputs), the
  product Thom isomorphism of Tau Ceti (the relative groups (13.1)) and the Hurewicz theorem;
* for the circle: Adamaszek's theorem on the clique complexes of evenly spaced points of the
  circle ([arXiv:1410.4336](https://arxiv.org/abs/1410.4336), Theorem 8.2, `TopComb.Nerve.Circular`),
  Borsuk's theorem on odd maps, compact supports of singular homology in Tau Ceti, and the
  homology of joins with spheres.

## Named propositions

Some intermediate theorems were first stated from named propositions, as explicit hypotheses,
never axioms. Every named proposition is now proved. All seven named propositions in the first
table below are theorems: `MWCriterion n` (`mwCriterion`), `KatzTiling` (`katzTiling`),
`SevenPattern` (`sevenPattern`), `TightGraphCover` (`tightGraphCover_uncond`), `HasKatzAreaTiling`
(`hasKatzAreaTiling_uncond`), `HasPolarTiling` (`hasPolarTiling_uncond`) and `HasPolarPartition`
(`hasPolarPartition_uncond`). These propositions remain named only because the theorems first
stated with them as hypotheses are kept alongside the reduced forms (suffixes `_uncond`,
`_of_polarTiling` and `_of_katzTiling`). All seven are pinned by `rfl` in
[`Audit.lean`](Audit.lean).

The results of [`RipsMonoYhom.lean`](SphericalRips/RipsMonoYhom.lean) and of the modules
`RipsTorusAtt` and `RipsTorusLoop` on an abstract attachment take further explicit hypotheses: the
attachment `IsAttachment`, a homeomorphism `Q ≃ₜ Q_d`, the orientation hypotheses on the fibre
representation, for `d = 3` the structure `PentagonLoop` (the geometric content of Lemma 33), and
for `d = 5, 6` the structure `ApexTorus` (or `PentagonLoop` with the apex data). They concern an
arbitrary attachment; for `Y_d` they are discharged (`Yd.pentagonFrameData`, and the results for
`Y_d` in the table of main theorems). The
fields of `PentagonLoop` and `ApexTorus` and the definition of frame lifts are pinned in
[`Audit.lean`](Audit.lean).

| Proposition | Precise statement | Covers | Provenance | Used by |
| --- | --- | --- | --- | --- |
| `MWCriterion n` ([`RipsVR.lean`](SphericalRips/RipsVR.lean)) | For all `0 < r ≤ s ≤ π` such that no `D` with `r ≤ D < s` satisfies `StationaryDiam n D`, there is a homotopy equivalence between the realizations of the strict complexes `VR(S^n; r)` and `VR(S^n; s)` of `GeoSphere n` whose underlying map is the realization of the inclusion. | The gap criterion (MW1) for `S^n`, with stationarity in the stress form (MW2). | Mémoli and Wang, [arXiv:2609.33009](https://arxiv.org/abs/2609.33009), Corollary 3.19(i) with Proposition 4.2. Proved for every `n` (`mwCriterion`, [`RipsMWGapMain.lean`](SphericalRips/RipsMWGapMain.lean)). | `first_plateau_inclusion`, `first_plateau_homotopyEquiv(_simplexJoin)`, `exists_equivariantHomotopyEquiv_inclusion` and all of Corollary 4 except the lower bound `coindexGE_cutoff`. Used only through the inclusions `ζ_n < r ≤ s ≤ r*_n`. Each of these has a hypothesis-free form with suffix `_uncond`. |
| `HasPolarTiling` ([`RipsSpecPolar.lean`](SphericalRips/RipsSpecPolar.lean)) | For every `a` with `1/3 ≤ a < 1/2` and every finite `S ⊂ S^2` with `IsStressedSet S a` and `q` points: (i) the numbers of tight neighbours sum to `4q - 4`; (ii) distinct points have inner product at most `4a²/(1 - a) - 1`; (iii) for every choice of polar representations (the azimuths of the tight neighbours around each point), the areas `triArea a Δ` of all cyclic gaps `Δ` at all points sum to `4π`. | The area bound of Section 10 for the actual apex angles. | (i) External: Katz's count of `2q - 2` tight pairs (*Diameter-extremal subsets of spheres*, Discrete Comput. Geom. 4 (1989)). (ii) External: (MW4), Mémoli and Wang, Lemma 5.2. (iii) This paper's own step: the faces `F_x` are the facets of `conv S` (Euler's formula), their polar triangles tile `S^2`, and the solid angle formula. All three clauses follow from `KatzTiling` (`hasPolarTiling_of_katzTiling`, proved), hence hold with no hypothesis (`hasPolarTiling_uncond`). | `hasPolarPartition_of_tiling`, hence the bound of Theorem 37; `cardinal_eq_of_tiling`, `cardinal_eq_pyramid`, `stressedSupport_congr_pyramid` (`p ≥ 7`); `prop_cert` ((MW4) and the case of the heptagonal pyramid); `s2_classify`, `s2_spectrum_r5_r9`; `tightGraphCover_of_polarTiling` and the theorems with suffix `_of_polarTiling`. |
| `HasPolarPartition` ([`RipsCardinalEq.lean`](SphericalRips/RipsCardinalEq.lean)) | For every such `a` and `S`, there are angles `Δ_1, …, Δ_{4q-4} ∈ [0, π]` with `-a ≤ a² + (1 - a²) cos Δ_k ≤ 4a²/(1 - a) - 1` and `∑_k triArea a Δ_k = 4π`, where `triArea a Δ = 2 arctan(ρ sin Δ / (1 + ρ cos Δ))`, `ρ = (1 - a)/(1 + a)` (`PolarAreaPartition`). | The same area bound with the angles not attached to points. | Implied by `HasPolarTiling` (`hasPolarPartition_of_tiling`, proved), so it is no longer an independent hypothesis; it follows from `KatzTiling` (`hasPolarPartition_of_katzTiling`, proved), hence holds with no hypothesis (`hasPolarPartition_uncond`). | `card_le_of_stressedSet`, `cardinal_eq_partition`. |
| `HasKatzAreaTiling` ([`RipsSepMW4.lean`](SphericalRips/RipsSepMW4.lean)) | Clauses (i) and (iii) of `HasPolarTiling`: for every `a` with `1/3 ≤ a < 1/2` and every finite `S ⊂ S^2` with `IsStressedSet S a` and `q` points, the numbers of tight neighbours sum to `4q - 4`, and for every choice of polar representations the areas `triArea a Δ` of all cyclic gaps sum to `4π`. | `HasPolarTiling` without its (MW4) clause. | Equivalent to `HasPolarTiling` (`hasPolarTiling_iff_katzArea`, proved); given `KatzTiling` it reduces to its area clause (`hasKatzAreaTiling_iff`, proved). The area clause follows from `KatzTiling` by discrete Gauss–Bonnet (`katzArea_clause`), so `HasKatzAreaTiling` follows from `KatzTiling` (`hasKatzAreaTiling_of_katzTiling`, proved), hence holds with no hypothesis (`hasKatzAreaTiling_uncond`). | `hasPolarTiling_of_katzArea`, `hasPolarPartition_of_katzArea`. |
| `KatzTiling` ([`RipsKatzCount.lean`](SphericalRips/RipsKatzCount.lean)) | For every `a < 1/2`, every finite `S ⊂ S^2` with `IsStressedSet S a` and every vector `c`, there are `x ∈ S`, `t ≥ 0` and a point `f` of the face `F_x = conv T(x)` of the tight neighbours of `x` with `c = t f`. | Katz's polygons `H_x` (the radial projections of the `F_x`) cover `S^2`. | External: M. Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom. 4 (1989) 117–137, Lemma 3.2. Proved (`katzTiling`, [`RipsKatzProofFlower.lean`](SphericalRips/RipsKatzProofFlower.lean)); the results that used it have hypothesis-free forms with suffix `_uncond` ([`RipsKatzProofUncond.lean`](SphericalRips/RipsKatzProofUncond.lean), [`RipsSpecUncond.lean`](SphericalRips/RipsSpecUncond.lean)). | `polarBody_eq_convexHull`, `exists_eq_tightFace_of_isFacet`, `IsStressedSet.sum_card_tightNbrs_eq`, `IsStressedSet.card_tightPairs_eq`, `hasKatzAreaTiling_iff`, `IsStressedSet.connected_tightCover`, `IsStressedSet.connected_tightGraph`, `IsStressedSet.tightGraph_reduction`, `hasKatzAreaTiling_of_katzTiling`, `hasPolarTiling_of_katzTiling`, `hasPolarPartition_of_katzTiling`, `thm_cardinal`, `tightGraphCover_of_katzTiling` and the theorems with suffix `_of_katzTiling`. |
| `SevenPattern` ([`RipsSpecSeven.lean`](SphericalRips/RipsSpecSeven.lean)) | For every `a` with `1/3 < a < 1/2` and every `S ⊂ S^2` of seven points with `IsStressedSet S a`, there is a bijection `e : StackIdx ≃ S` such that the labelled points satisfy `StackPattern`: `⟨z, v_i⟩ = ⟨u_i, u_j⟩ = ⟨v_i, u_j⟩ = -a` for `i ≠ j`. | The combinatorial half of the seven-point case of Proposition 41 (the algebraic half is `stack_of_pattern`, proved). | This paper's own step: the balancing polytope is a simple three-polytope with two-faces of at most five vertices (Theorem 17), Lemma 14, and a hand enumeration of the triangulated two-spheres with at most seven vertices. Proved (`sevenPattern`, [`RipsSevenPattern.lean`](SphericalRips/RipsSevenPattern.lean)), with the enumeration done by a kernel-checked search. | `prop_seven`, `s2_classify`, `s2_spectrum_r5_r9`. |
| `TightGraphCover` ([`RipsSpecSpectrum.lean`](SphericalRips/RipsSpecSpectrum.lean)) | For every `a ∈ [a_7, a_9]` and every `S ⊂ S^2` with `IsStressedSet S a` and 8 or 9 points, there is a graph `G` in `sevenGraphs` with `|S|` vertices and an injective labelling of `|G|` points of `S` by `0, …, |G| - 1` under which every edge of `G` is a tight pair (inner product `-a`). `sevenGraphs` are the graph6 codes `` GCp`f{ ``, `GCrbds`, `GEhvAw`, `` H?`vAqz ``, `` H?q`v`] ``, `` HCp`fa] ``, `` HCrb`qi `` of Appendix A, as explicit edge lists. | The reduction to graphs of Appendix A. | Katz's count (external) together with this paper's own reductions (2) to (4) of Appendix A (minimum degree three, at most two common neighbours, connected planar incidence double cover) and the nauty enumeration `enumerate_graphs.py` (cross-checked by `enum_indep.py`). Proved from Katz's count (`tightGraphCover_of_count`, hence `tightGraphCover_of_katzTiling`, [`RipsTightCover.lean`](SphericalRips/RipsTightCover.lean)), with a kernel-checked orderly search in place of the nauty enumeration; with `katzTiling` it holds with no hypothesis (`tightGraphCover_uncond`, [`RipsSpecUncond.lean`](SphericalRips/RipsSpecUncond.lean)). | `prop_cert`, `s2_classify`, `s2_spectrum_r5_r9`. |

No other hypothesis enters the first plateau or the stationary spectrum: `PentagonBound n` and
`PentagonEquality k`, the two halves of
Theorem 17, are proved (`pentagonBound`, `pentagonEquality`), and the headline theorems in
[`RipsFinal.lean`](SphericalRips/RipsFinal.lean) are stated with them discharged. The manuscript
also derives the first plateau without (MW1) (Remark 24); that argument is not formalized.

The homology computation on `S^2` (Section 13) was first stated from named inputs in
[`RipsS2HomModels.lean`](SphericalRips/RipsS2HomModels.lean) and
[`RipsS2HomNine.lean`](SphericalRips/RipsS2HomNine.lean): `S2WIdent` and `S2WIdentFive` (Theorem 51
in homology) and `StackRelFour` and `StackRelHigh` (the relative groups (13.1)). These four are
proved (`MarkLadder.s2WIdent`, `MarkLadder.s2WIdentFive`, `StackRel.stackRelFour`,
`StackRel.stackRelHigh`), and the reduced forms are in
[`RipsS2Final.lean`](SphericalRips/RipsS2Final.lean). The two further named propositions of this
computation, hypotheses of Proposition 55 in degrees `2` to `4` (`S2Hom.Y9_homology_of_sweep`) and
of row 4 of Table 2 in degrees 1 to 7 and its connectivity, are proved as well, and the forms of
Proposition 55, Table 2 and Theorem 5 with no hypothesis are in
[`RipsMainS2.lean`](SphericalRips/RipsMainS2.lean):

| Proposition | Precise statement | Covers | Provenance | Used by |
| --- | --- | --- | --- | --- |
| `StackSphereBoundary` ([`RipsS2HomNine.lean`](SphericalRips/RipsS2HomNine.lean)) | The boundary homomorphism `H_3(Y^(9), Y^(9)_0) → H_2(Y^(9)_0)` of the pair is bijective. | Proposition 53. | This paper's own step. Proved (`StackTrans.stackSphereBoundary`, [`RipsStackTransHom.lean`](SphericalRips/RipsStackTransHom.lean)), by radial transport of the pentagonal facets and local homology at their centres. | `S2Hom.Y9_homology_of_sweep`, the last clause of `S2Hom.thm_main_s2` and of `S2Hom.thm_main_s2_table_uncond`; discharged in `S2Hom.Y9_homology_uncond`, `S2Hom.thm_main_s2_table_full` and `S2Hom.thm_main_s2_full`. |
| `RotationSweepOrderTwo` ([`RipsS2HomNine.lean`](SphericalRips/RipsS2HomNine.lean)) | The image of the boundary homomorphism `H_4(Y^(9), Y^(9)_0) → H_3(Y^(9)_0)` has two elements. | Proposition 54, as used in the proof of Proposition 55. | This paper's own step. Proved (`SweepLaw.rotationSweepOrderTwo`, [`RipsSweepLawMain.lean`](SphericalRips/RipsSweepLawMain.lean)), by an elementary sweep argument, not the manuscript's Borel construction and Serre spectral sequence. | The same. |

## Not formalized

Nothing below is used by the Lean proofs of the headline results. The following auxiliary clauses
of the manuscript are not formalized:

* the semialgebraic clause of the admissibility of pentagon-freeness (Section 8; its
  open-and-closed clause is formalized);
* the interpolation and `k`-atom clauses of Lemma 9 (its first clause is formalized);
* the path-connectedness of `Z_r` in Theorem 8 (its CW clause is formalized as CW homotopy type);
* the clause of Proposition 15 for the strict metric laws;
* the identification `R⁰ = R` of the recoveries in Section 8.

Also not formalized:

* the homotopy equivalences `Y^(p) ≃ W_p` of Theorem 51 (formalized in homology, in degrees
  `≥ 3`, which is the form Theorem 5 uses);
* Proposition 30 for the merging law spaces, and the `O(d)`-equivariance of `R⁰` on `Q_d`;
* the discharge of the law-space hypothesis of Lemma 10 (stated for the merging law spaces, while
  Proposition 15 is formalized for the non-merging ones); Proposition 15 beyond its
  homotopy-equivalence form (the deformation retraction and the compatibility of the recovery);
  and the equivalence `Z_r ≃ Q_d` of Theorem 16 as a statement about `Z_r` (the first-plateau
  homotopy type is obtained directly, through the metric thickenings);
* the retraction of Lemma 11, the finiteness statement of (MW3) (the separation of Lemma 5.2 of
  Mémoli and Wang and an isolation lemma replace it in the choice of `ε_n`), and Remark 24;
* the homotopy-type form of the theorem of Adamaszek and Adams on the circle (its homology form is
  proved), and Schur's group homology computations themselves (Lemma 32, which the manuscript
  derives from them, is proved in the library by another argument, through central extensions).

## Notes on the statements

* A point of `S^n` is a unit vector of `Eu (n + 1) = EuclideanSpace ℝ (Fin (n + 1))`, and a
  configuration is a map `x : ι → Eu m` from a finite index type, so repeated labels are allowed.
  For `α = -cos D` a configuration has diameter at most `D` when all inner products of distinct
  labels are at least `-α` (`PairBound x α`). Most statements use inner products; `arccos`
  versions are given where the manuscript speaks of distances (`pent_threshold_arccos`,
  `crit_closed_diameter`).
* Stationarity is the stress form (MW2) of Mémoli and Wang: `StationaryDiam n D` holds when
  `0 < D < π` and some configuration on `S^n` of diameter at most `D` carries a nonzero equilibrium
  stress at `α = -cos D` (`IsStress`: symmetric, nonnegative, supported on distinct labels at inner
  product `-α`, with the balance equations). The stressed support is `stressedSupport`, and a set of
  distinct points with a stress of positive degree at every point is `IsStressedSet`.
* A balanced vector is a probability vector `p` with `∑ p_i x_i = 0` (`Balanced`). "The balancing
  polytope is an `m`-gon" is expressed by the number of extreme points of `{p | Balanced x p}`, or by
  the number of positive bases among the points (`posBases`). `X*_d` with `d = k + 2` is `crit k`,
  the regular `p`-gon pyramid is `pyramid p`, the stack `Σ` is `stack`; `ζ_n`, `α*_n`, `r*_n`,
  `a_p`, `r_p` are `zeta n`, `alphaStar n`, `rStar n`, `aP p`, `rP p`. The statements for `X*_d` are
  indexed by `k` with `n = k + 1`, so `1 ≤ k` is the condition `n ≥ 2`.
* The complexes are `vietorisRipsComplex (GeoSphere n) r hr`, the strict Vietoris–Rips complexes of
  the sphere with the angular metric; `Realization` is the geometric realization of Tau Ceti with
  the weak topology, and `ContinuousMap.HomotopyEquiv` is that of Mathlib. The join of Theorem 2
  is `TopComb.QuotientJoin (Sphere n) (SimplexRotationQuotient n)`; the library identifies
  `SimplexRotationQuotient n` with the space `F_n` of inscribed regular simplices
  (`simplexModuliHomeomorph`).
* In Corollary 4, `q_m` is `TopComb.Rips.Plateau.cutoff m`, the supremum of the `k ≥ m + 1` whose
  thickening threshold equals `ζ_m`; `c_{m,k}` is `TopComb.Rips.cnk m k`; the coindex is that of
  the realization with the antipodal action of `ℤˣ`; `d_GH` is Mathlib's Gromov–Hausdorff distance
  of the geodesic spheres.
* Congruence is stated with a linear isometry `Eu m ≃ₗᵢ[ℝ] Eu m` and a bijection of labels.

## Verification

`scripts/verify.sh` builds the package with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the 306 modules (94479 lines) of
[`SphericalRips`](SphericalRips) through Lean's kernel. The modules `SphericalRips/*Audit.lean`
are part of the build and check the statements and axioms of intermediate results. The package
requires the library [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there; the library is
checked by `../../lib/scripts/verify.sh`. The computation of Appendix A is described in the [manuscript](https://topcomb.org/new-results/spherical-rips/);
the five interval exclusions are also kernel-checked in the package.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
