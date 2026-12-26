# Unit sphere fibrations in Euclidean space

> D. Asimov, F. Frick, M. Harrison, W. Pegden, *Unit sphere fibrations in Euclidean space*,
> Proc. Edinb. Math. Soc. 67 (2024), 287–298, [arXiv:2210.13981](https://arxiv.org/abs/2210.13981).

This package formalizes the results of the paper: Theorem 1.2 (an open set of `ℝ^d` fibered by
unit `n`-spheres has `d ≥ 2n + 1`, and `d = 2n + 1` forces `n ∈ {0, 1, 3, 7}`), Lemma 2.1 (the
linking criterion), Lemma 2.2 (the bound and, for `d = 2n + 1`, pairwise linked fibers), Lemma 2.3
(`n ∈ {1, 3, 7}` for linked fibers, and the reduction to skew planes its proof gives), the example
of Section 3 with Lemma 3.2 for every Hurwitz–Radon family (in particular for `n = 1, 3, 7`), the
stacking claim of Section 1, the statement there that `ℝ^d` has no global fibration by unit spheres,
and Remark 1.4 (skew fibrations of `ℝ^{2n+1}` by `n`-planes exist iff
`n + 1 = ρ(n + 1)`, iff `n ∈ {0, 1, 3, 7}`).

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`UnitSphereFib`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.2, the bound `d ≥ 2n + 1` | `theorem_1_2` | [`Lemma22.lean`](UnitSphereFib/Lemma22.lean) |
| Theorem 1.2, the case `d = 2n + 1` | `theorem_1_2_eq` | [`Theorem12.lean`](UnitSphereFib/Theorem12.lean) |
| Section 1, stacking | `fibration_prod` | [`Stacking.lean`](UnitSphereFib/Stacking.lean) |
| Section 1, no global fibration of `ℝ^d` by unit spheres | `not_isFibration_univ` | [`NoGlobalFibration.lean`](UnitSphereFib/NoGlobalFibration.lean) |
| Remark 1.4, arithmetic part | `remark_1_4` | [`Instances.lean`](UnitSphereFib/Instances.lean) |
| Remark 1.4, skew fibrations | `remark_1_4_skew`, `remark_1_4_skew_iff` | [`SkewFibration.lean`](UnitSphereFib/SkewFibration.lean) |
| Remark 1.4, existence: the planes are the fibers of a trivial bundle | `SkewEx.exists_trivialization` | [`SkewFibration.lean`](UnitSphereFib/SkewFibration.lean) |
| Lemma 2.1 | `lemma_2_1`, `lemma_2_1_dim`, `eq_of_linked` | [`Lemma21.lean`](UnitSphereFib/Lemma21.lean) |
| Lemma 2.2, the bound `d ≥ 2n + 1` | `lemma_2_2` | [`Lemma22.lean`](UnitSphereFib/Lemma22.lean) |
| Lemma 2.2, the case `d = 2n + 1` | `lemma_2_2_linked` | [`Lemma22Linked.lean`](UnitSphereFib/Lemma22Linked.lean) |
| Lemma 2.3 | `lemma_2_3`, `lemma_2_3_of_linked` | [`Adams.lean`](UnitSphereFib/Adams.lean) |
| Lemma 2.3, the skew planes | `lemma_2_3_skew`, `lemma_2_3_continuous`, `lemma_2_3_open`, `lemma_2_3_reduction` | [`Lemma23.lean`](UnitSphereFib/Lemma23.lean), [`SkewCover.lean`](UnitSphereFib/SkewCover.lean) |
| Example 3.1 | `example_3_1`, `disjoint_S` | [`Example31.lean`](UnitSphereFib/Example31.lean) |
| Example 3.1 for `n = 1, 3, 7` | `example_3_1_n137` | [`Instances.lean`](UnitSphereFib/Instances.lean) |
| Lemma 3.2 | `lemma_3_2_a`, `lemma_3_2_b`, `lemma_3_2_c` | [`Lemma32.lean`](UnitSphereFib/Lemma32.lean) |

**Not formalized:** Remarks 1.1 and 2.4 (descriptive), Question 1.3 (open), the description of
Figure 1 by Villarceau circles, and the theorem of Ovsienko and Tabachnikov on skew fibrations of `ℝ^d` for
general `d`, quoted in Section 1 (its necessity for general `d` is Adams' theorem on vector fields
on spheres, and its existence part needs Hurwitz–Radon families of every size; neither is
formalized).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `ℝ^d` | `Euc d` | [`Defs.lean`](UnitSphereFib/Defs.lean) |
| a unit `n`-sphere in `ℝ^d`, its points, its affine `(n + 1)`-plane `P` | `UnitSphere d n`, `UnitSphere.carrier`, `UnitSphere.affinePlane` | [`Defs.lean`](UnitSphereFib/Defs.lean) |
| a fibration of `E` by unit `n`-spheres | `IsFibration E n F` | [`Defs.lean`](UnitSphereFib/Defs.lean) |
| `S₁` is linked with `S₂` | `Linked S₁ S₂`, `UnitSphere.param`, `NullhomotopicIn` | [`Defs.lean`](UnitSphereFib/Defs.lean) |
| `S₂` meets `P₁` exactly once in each component of `P₁ − S₁` | `IsInterlaced S₁ S₂` | [`Defs.lean`](UnitSphereFib/Defs.lean) |
| the `n`-plane `Q` through the center of a sphere, orthogonal to `P`; skew affine planes | `UnitSphere.skewPlane`, `AreSkew` | [`Lemma23.lean`](UnitSphereFib/Lemma23.lean) |
| `ℝ^{2n+1} = ℝ^{n+1} × ℝ^n` | `Ex31.pt a b` | [`Construction.lean`](UnitSphereFib/Construction.lean) |
| `P_y`, `Q_y`, `S_y` of Example 3.1 | `Ex31.P J y`, `Ex31.Q J y`, `Ex31.S J y` | [`Construction.lean`](UnitSphereFib/Construction.lean) |
| the union `E` of the `S_y`, `|y| < 1` | `Ex31.E J` | [`Example31.lean`](UnitSphereFib/Example31.lean) |
| `v`, `c_y`, `d_y`, `r_y`; `c_z`, `r_z`; `d = |c_y − c_z|` | `Ex31.v J y z`, `Ex31.c J y z`, `Ex31.dY J y z`, `Ex31.r J y z`; `Ex31.c J z y`, `Ex31.r J z y`; `dist (Ex31.c J y z) (Ex31.c J z y)` | [`Chord.lean`](UnitSphereFib/Chord.lean) |
| a skew fibration of `ℝ^d` by affine `n`-planes | `IsSkewFibration d n Q` | [`SkewFibration.lean`](UnitSphereFib/SkewFibration.lean) |
| `E × ℝ ⊆ ℝ^{d+1}` | `prodSet E`, `UnitSphere.stack` | [`Stacking.lean`](UnitSphereFib/Stacking.lean) |
| Hurwitz–Radon families, `ρ` | `TauCeti.IsHurwitzRadonFamily`, `TauCeti.radonHurwitz` | [`RadonHurwitz.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/Sphere/RadonHurwitz.lean) |

**Unit spheres and fibrations.** `Euc d` is `EuclideanSpace ℝ (Fin d)`. A unit `n`-sphere is given
by its center `c` and the `(n + 1)`-dimensional linear subspace `W` with `P = c + W`; its points are
the `x ∈ P` with `‖x − c‖ = 1`. A fibration of `E` by unit `n`-spheres is a map `F` assigning to
`p ∈ E` the sphere through `p`, such that the spheres partition `E` (`p ∈ F p`, `F p ⊆ E`, and
`F q = F p` for `q ∈ F p`) and the center of `F p` and the orthogonal projection onto its subspace
are continuous on `E`; this encodes "the sphere centers and their normal spaces vary continuously".
This encoding is confirmed by the author.

**Linking.** `Linked S₁ S₂` says that the spheres are disjoint and that some parametrization
`x ↦ c₁ + e x` of `S₁` by the unit sphere of `ℝ^{n+1}`, with `e` a linear isometry onto `W₁`, is not
null-homotopic in `ℝ^d ∖ S₂`: there is no homotopy in `ℝ^d ∖ S₂` from it to a constant map. This
reads "linked" (for `n ≥ 1`, nontriviality in `π_n(ℝ^d − S₂)`) as "not freely null-homotopic". This
reading is confirmed by the author. By `linked_iff_forall` the choice of the parametrization does
not matter. The two components of `P₁ − S₁` are the points of `P₁` at distance less than `1` and
greater than `1` from `c₁`.

**The example.** `ℝ^{2n+1}` is `ℝ^{n+1} × ℝ^n` (`Ex31.pt a b` has the first `n + 1` coordinates
`a` and the last `n` coordinates `b`). For a Hurwitz–Radon family `J_1, …, J_n` on `ℝ^{n+1}`,
`P_y` is spanned by the vectors `(J_m y, e_m)`, `Q_y = P_y^⊥`, and `S_y` is the unit sphere with
center `(y, 0)` and subspace `Q_y`. The paper's `i, j, k` (for `n = 3`) are the family
`TauCeti.quaternionHurwitzRadonFamily`; for `n = 1` and `n = 7` the families are
`TauCeti.complexHurwitzRadonFamily` and `TauCeti.octonionHurwitzRadonFamily`. In Lemma 3.2, `c_z`
and `r_z` are `Ex31.c J z y` and `Ex31.r J z y`, defined from the direction `v(z, y) = −v(y, z)`
of the same line, and `d` is `dist (Ex31.c J y z) (Ex31.c J z y)`, equal to `|y − z|²/|v|`
(`Ex31.dist_c`).

**Skew fibrations.** The paper defines a skew fibration as a vector bundle with total space `ℝ^d`
whose fibers are pairwise skew affine `n`-planes. `IsSkewFibration d n Q` assigns to each point `x`
an affine `n`-plane `Q x` through `x` such that the planes partition `ℝ^d`, distinct planes are skew
(disjoint, with directions meeting only in `0`), and the orthogonal projection onto the direction
of `Q x` depends continuously on `x`; local triviality is not required. This encoding is confirmed
by the author.

**Stacking.** `ℝ^{d+1}` is `ℝ^d × ℝ` with the last coordinate as the factor `ℝ`, and `E × ℝ` is
`prodSet E`, the points whose first `d` coordinates lie in `E`. `fibration_prod` gives the
fibration of `E × ℝ` whose fiber through `(x, t)` is the fiber of `E` through `x`, at height `t`.

## Differences from the paper

**Section 1, global fibrations.** `not_isFibration_univ` is stated for all `d` and `n`. In place of
the long exact sequence of homotopy groups of a fibration, the proof uses the reflection
`x ↦ 2c(x) − x` of each fiber in its center. This is a continuous involution of `ℝ^d` without fixed
points, and by the Borsuk–Ulam theorem every continuous involution of `ℝ^d` has a fixed point.

**Theorem 1.2 and Lemma 2.2.** `theorem_1_2`, `theorem_1_2_eq` and `lemma_2_2` assume that `E` is
nonempty, as the paper implicitly does. This convention is confirmed by the author. For the bound
`d ≥ 2n + 1`, the proof applies the Borsuk–Ulam theorem to the map that sends a point `x` of a
sphere concentric with a fiber `C` to the point where the fiber through `x` meets a small disk
through `p ∈ C` orthogonal to `C`, in place of the map to `∂D` and the topological sphere `S′`;
this different argument is confirmed by the author.

**Lemma 2.2, the case `d = 2n + 1`.** `lemma_2_2_linked` assumes that `E` is connected, as
Lemma 2.3 does; fibers of two far apart fibered balls are unlinked. This version is confirmed by
the author. `theorem_1_2_eq` does not need this hypothesis: it restricts the fibration to a
connected component of `E`. The proof uses a different argument, without the topological sphere
`S′`: a Borsuk–Ulam theorem on a cylinder over the fiber (`exists_zero_of_odd_cylinder`) gives a
nearby interlaced fiber, and interlacing is locally constant on the connected set `E ∖ C` by the
parity of a sphere degree. This different argument is confirmed by the author.

**Lemma 2.3.** `lemma_2_3` has the printed hypotheses: `E` open and connected, with pairwise
linked fibers; `lemma_2_3_of_linked` is the case `n ≥ 1` without connectedness. The printed proof
treats `n > 0`; the formal proof supplies `n = 0` by connectedness (a connected `E ⊆ ℝ` has no
fibration by pairs `{c − 1, c + 1}`, `not_isFibration_zero`). This convention is confirmed by the
author. In place of the theorem of Ovsienko and Tabachnikov and the parallelizability of `Sⁿ`, the
proof obtains an odd continuous family `Sⁿ → GL_{n+1}(ℝ)` from the pairwise skew planes `Q` of the
fibers through a transverse disk (`eq_zero_or_one_or_three_or_seven_of_skew`), which exists only
for `n + 1 ∈ {1, 2, 4, 8}` by `TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL`. This
different argument is confirmed by the author.

**Example 3.1.** The paper constructs the example for `n = 3` with the quaternions and states that
the same construction works for `n = 1` and `n = 7`. `example_3_1` is stated for every
Hurwitz–Radon family of `n` operators on `ℝ^{n+1}`, with `E` the union of the spheres `S_y`,
`|y| < 1`, the range for which the paper shows that the spheres are disjoint (the introduction of
Section 3 speaks of a fibration of `ℝ^{2n+1}`): `E` is open, the spheres are pairwise disjoint,
and they form a fibration of `E`. `example_3_1_n137` instantiates it for `n = 1, 3, 7` and
states that `E` is nonempty. This form is confirmed by the author.

**The direction `v` of Example 3.1.** The printed direction reads
`v = (y − z, −⟨iy, z⟩, −⟨jy, z⟩, −⟨ky, z⟩)`; the formalization uses the intended
`v = (y − z, ⟨iy, z⟩, ⟨jy, z⟩, ⟨ky, z⟩)`, in general `(y − z, (⟨J_m y, z⟩)_m)` (`Ex31.v`), which is
orthogonal to `P_y` and `P_z`. Both have the same norm, so `c_y`, `d_y`, `r_y` and `d` are
unchanged. This reading is confirmed by the author.

**Remark 1.4.** The paper defines a skew fibration as a vector bundle with total space `ℝ^d` whose
fibers are pairwise skew affine `n`-planes. `IsSkewFibration` requires that the planes partition
`ℝ^d`, are pairwise skew and have continuously varying directions, but not that they are locally
trivial. The fibers of such a vector bundle satisfy these conditions, so the necessity part of
`remark_1_4_skew` holds under this weaker hypothesis. For existence, the planes `(y, 0) + P_y`,
`y ∈ ℝ^{n+1}`, of a Hurwitz–Radon family are the fibers of a trivial bundle: the homeomorphism
`(y, ξ) ↦ ((1 + Σ ξ_m J_m) y, ξ)` from `ℝ^{n+1} × ℝⁿ` onto `ℝ^{2n+1}` maps `{y} × ℝⁿ` onto
`(y, 0) + P_y` (`SkewEx.exists_trivialization`).

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| The spheres of Example 3.1 are pairwise interlaced | `example_3_1_interlaced` | [`Example31.lean`](UnitSphereFib/Example31.lean) |
| The spheres of Example 3.1 are pairwise linked, for `n ≥ 1` | `example_3_1_linked` | [`ExampleLinked.lean`](UnitSphereFib/ExampleLinked.lean) |
| Linking does not depend on the parametrization | `linked_iff_forall` | [`Lemma21.lean`](UnitSphereFib/Lemma21.lean) |
| Pairwise skew `n`-planes in `ℝ^{2n+1}`, continuous on an `(n + 1)`-disk, force `n ∈ {0, 1, 3, 7}` | `eq_zero_or_one_or_three_or_seven_of_skew` | [`SkewFamily.lean`](UnitSphereFib/SkewFamily.lean) |
| Interlaced unit spheres have disjoint planes `Q` | `UnitSphere.disjoint_skewPlane_of_isInterlaced` | [`Lemma23.lean`](UnitSphereFib/Lemma23.lean) |
| An odd map on the cylinder `Sⁿ × [−1, 1]` to `ℝ × V`, `dim V ≤ n`, positive in the first coordinate on `Sⁿ × {1}`, has a zero | `exists_zero_of_odd_cylinder` | [`CylinderBU.lean`](UnitSphereFib/CylinderBU.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from the vendored PaperLib (see
  [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE)): Hurwitz–Radon families,
  the Radon–Hurwitz function `ρ` and `ρ(m) = m` iff `m ∈ {1, 2, 4, 8}`
  (`PaperLib/AlgebraicTopology/Sphere/RadonHurwitz.lean`), and the Brouwer degree and the degree
  of maps of spheres (`PaperLib/Analysis/BrouwerDegree/Sphere.lean` and its imports);
* the Borsuk–Ulam theorem for maps from the unit sphere `TopComb.Examples.Sphere n` of `ℝ^{n+1}`
  to a space of dimension at most `n` (`TopComb.BorsukUlam.exists_antipodal_eq_finrank` and
  `TopComb.BorsukUlam.exists_zero_of_odd_finrank` in `TopComb/BorsukUlam.lean`);
* odd continuous families `S^{q−1} → GL_q(ℝ)` exist only for `q ∈ {1, 2, 4, 8}`
  (`TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL` in `TopComb/Adams/OddGL.lean`, from the
  complex K-theory of real projective spaces in `TopComb/KTheory`);
* the parity of a Brouwer degree from its zeros (`TopComb.odd_brouwerDegree_iff` in
  `TopComb/Obstruction/DegreeCalculus.lean`);
* invariance of domain from TauCeti (`AlgebraicTopology/Singular/InvarianceOfDomain.lean`), and
  the implicit and inverse function theorems from Mathlib.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. [`verification.log`](verification.log)
is the output of a run.

## Layout

```
UnitSphereFib.lean                  root module; imports the files below
UnitSphereFib/Defs.lean             unit spheres, fibrations, linking, interlacing
UnitSphereFib/SphereGeometry.lean   a unit sphere and an affine plane
UnitSphereFib/Unlinked.lean         null-homotopies of a unit sphere in the complement of another
UnitSphereFib/LinkingDegree.lean    interlaced unit spheres are linked (degree argument)
UnitSphereFib/InterlaceDegree.lean  interlacing by the parity of a degree; locally constant
UnitSphereFib/Punctured.lean        a fibered region minus a fiber is connected
UnitSphereFib/Lemma21.lean          Lemma 2.1
UnitSphereFib/Transversal.lean      fibers near a given fiber and a transverse disk
UnitSphereFib/Lemma22.lean          Lemma 2.2 and Theorem 1.2, the bound d ≥ 2n + 1
UnitSphereFib/CylinderBU.lean       the Borsuk–Ulam theorem on a cylinder
UnitSphereFib/NearbyInterlaced.lean a fiber near a given fiber is interlaced with it
UnitSphereFib/Lemma22Linked.lean    Lemma 2.2, the case d = 2n + 1
UnitSphereFib/Theorem12.lean        Theorem 1.2, the case d = 2n + 1
UnitSphereFib/Lemma23.lean          the planes Q and skew planes
UnitSphereFib/SkewCover.lean        the planes Q of a fibration cover an open set
UnitSphereFib/SkewFamily.lean       pairwise skew planes give an odd family of matrices
UnitSphereFib/Adams.lean            Lemma 2.3
UnitSphereFib/SkewFibration.lean    Remark 1.4, skew fibrations; the trivial bundle of the example
UnitSphereFib/Construction.lean     ℝ^{2n+1} = ℝ^{n+1} × ℝ^n, the planes P_y, Q_y, the spheres S_y
UnitSphereFib/Chord.lean            the line Q_y ∩ Q_z, the points c_y, the radii r_y
UnitSphereFib/Lemma32.lean          Lemma 3.2
UnitSphereFib/Example31.lean        Example 3.1
UnitSphereFib/ExampleLinked.lean    the spheres of Example 3.1 are linked
UnitSphereFib/Instances.lean        Example 3.1 for n = 1, 3, 7; Remark 1.4
UnitSphereFib/Stacking.lean         stacking a fibration of E to one of E × ℝ
UnitSphereFib/NoGlobalFibration.lean ℝ^d has no fibration by unit spheres
Audit.lean                          statements and axiom checks
scripts/verify.sh                   verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
