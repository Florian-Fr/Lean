# What can you draw?

> F. Frick, F. Peng, *What can you draw?*,
> [arXiv:2004.01049](https://arxiv.org/abs/2004.01049).

This package formalizes all numbered results of the paper: Theorems 1.1, 1.2 and 1.3, the
convexity and cardinality results of Section 2, the stationary-number and trapezoid results of
Section 3, and Lemma 4.1, Theorems 4.2 and 4.6 and Remarks 4.3 and 4.7 of Section 4. Theorem 1.2
is formalized for the paper's snake, a `C¹` loop of arcs and segments (see "Differences from the
paper"). The snake is constructed as printed and shown to be a Jordan loop, totally 12-dissected
and locally drawable. The package also includes the closed-disk form of the dissection obstruction,
an explicit fine checkerboard and the open chessboard of Figure 1. The discussions listed under
"Not formalized" state no result.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`Drawable`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | [`Chessboard.lean`](Drawable/Chessboard.lean) |
| Theorem 1.2 | `theorem_1_2` | [`Theorem12.lean`](Drawable/Theorem12.lean) |
| Theorem 1.3 | `theorem_1_3` | [`Theorem13.lean`](Drawable/Theorem13.lean) |
| Section 1, drawability implies local drawability | `DrawableWith.locally` | [`Defs.lean`](Drawable/Defs.lean) |
| Theorem 2.1 | `theorem_2_1` | [`Convex.lean`](Drawable/Convex.lean) |
| Theorem 2.2 | `theorem_2_2` | [`Convex.lean`](Drawable/Convex.lean) |
| Corollary 2.3 | `corollary_2_3`, `cardinal_convex` | [`Cardinality.lean`](Drawable/Cardinality.lean) |
| Theorem 2.4 | `theorem_2_4` | [`Convex.lean`](Drawable/Convex.lean) |
| Section 2, closed-disk measurability (Balcerzak–Kharazishvili, cited) | `nullMeasurableSet_Nle`, `DrawableLe.nullMeasurableSet` | [`Lebesgue.lean`](Drawable/Lebesgue.lean) |
| Section 2, fine checkerboard | `measurableSet_fineCheckerboard`, `not_drawableLe_fineCheckerboard` | [`Counterexample.lean`](Drawable/Counterexample.lean) |
| Section 2, monochromatic final disk | `DrawableLe.monochromatic_disk` | [`Counterexample.lean`](Drawable/Counterexample.lean) |
| Lemma 3.3 | `lemma_3_3`, `lemma_3_3_le` | [`Stationary.lean`](Drawable/Stationary.lean) |
| Lemma 3.4 | `lemma_3_4` | [`Trapezoid.lean`](Drawable/Trapezoid.lean) |
| Lemma 4.1 | `lemma_4_1` | [`RollingDisk.lean`](Drawable/RollingDisk.lean) |
| Theorem 4.2 | `theorem_4_2` | [`Theorem42.lean`](Drawable/Theorem42.lean) |
| Section 4, the snake | `snake`, `snake_isJordanLoop` | [`SnakeDefs.lean`](Drawable/SnakeDefs.lean), [`SnakeJordan.lean`](Drawable/SnakeJordan.lean) |
| Section 4, kite and arcs of the snake | `angle_snakePointA_B_C`, `angle_snakePointC_B_D`, `angle_snakePointE_O_F`, `dist_snakePointB_snakePointD`, `dist_snakePointC_snakePointD`, `dist_snake_snakePointB`, `dist_snake_snakePointD`, `dist_snake_snakePointC` | [`SnakeLengths.lean`](Drawable/SnakeLengths.lean) |
| Remark 4.3 | `snake_isPiecewiseArcsAndSegments`, `remark_4_3` | [`SnakeCurve.lean`](Drawable/SnakeCurve.lean), [`Theorem12.lean`](Drawable/Theorem12.lean) |
| Theorem 4.6 | `theorem_4_6`, `theorem_4_6_le` | [`Dissection.lean`](Drawable/Dissection.lean) |
| Remark 4.7 | `remark_4_7` | [`Chessboard.lean`](Drawable/Chessboard.lean) |
| Proof of Theorem 1.2, printed lengths | `dist_snakePointB_snakePointC`, `dist_snakePointA_snakePointE`, `norm_snakePointE`, `norm_snakePointE'`, `snake_printed_bounds`, `cot_pi_div_twelve` | [`SnakeLengths.lean`](Drawable/SnakeLengths.lean) |
| Proof of Theorem 1.2, total 12-dissection | `totallyDissected_snake`, `snake_lt_cot` | [`Theorem12.lean`](Drawable/Theorem12.lean) |

**Not formalized:** The smooth-snake discussion in Remark 4.3, which specifies no smoothing
construction. The sharpness illustration after Theorem 4.6, which specifies no family of sets.
The introduction's Dynkin-system discussion, cited background that no proof here uses.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Euclidean plane | `P`, `pt` | [`Defs.lean`](Drawable/Defs.lean) |
| Open and closed unit neighborhoods | `N`, `Nle` | [`Defs.lean`](Drawable/Defs.lean) |
| Finite alternating drawing sequences | `stage`, `stageLe`, `Drawable`, `DrawableLe` | [`Defs.lean`](Drawable/Defs.lean) |
| Local drawability | `LocallyDrawable`, `LocallyDrawableLe` | [`Defs.lean`](Drawable/Defs.lean) |
| Definition 3.1, stationary number | `SN`, `SNLe` | [`Stationary.lean`](Drawable/Stationary.lean) |
| Definition 3.2, encircling | `Encircles`, `EncirclesLe` | [`Defs.lean`](Drawable/Defs.lean) |
| Lemma 3.4, trapezoid vertices | `trapezoidVertices` | [`Trapezoid.lean`](Drawable/Trapezoid.lean) |
| Definition 4.4, ray dissection | `Dissected`, `positiveRectangle`, `negativeRectangle` | [`GeometryDefs.lean`](Drawable/GeometryDefs.lean) |
| Definition 4.5, total dissection | `TotalDissection`, `TotallyDissected` | [`GeometryDefs.lean`](Drawable/GeometryDefs.lean) |
| Theorem 1.1, closed and open chessboards | `chessboard`, `scaledChessboard`, `openChessboard`, `scaledOpenChessboard` | [`Chessboard.lean`](Drawable/Chessboard.lean) |
| Section 2, fine checkerboard | `fineCheckerboard` | [`Counterexample.lean`](Drawable/Counterexample.lean) |
| Section 4, unit normal and signed curvature | `nrm`, `curv` | [`Curve.lean`](Drawable/Curve.lean) |
| Jordan loop and its interior region | `IsJordanLoop`, `interiorRegion` | [`Curve.lean`](Drawable/Curve.lean) |
| Lemma 4.1, rolling disks | `HasRollingDisks` | [`Curve.lean`](Drawable/Curve.lean) |
| Theorem 1.2, curves of arcs and segments | `IsPiecewiseArcsAndSegments` | [`Curve.lean`](Drawable/Curve.lean) |
| Section 4, the snake and its points | `snake`, `snakeRadius`, `snakePeriod`, `snakePointA`, …, `snakePointT` | [`SnakeDefs.lean`](Drawable/SnakeDefs.lean), [`SnakeLengths.lean`](Drawable/SnakeLengths.lean) |

**Drawing sequences.** The plane is `EuclideanSpace ℝ (Fin 2)`. A witness is an arbitrary
sequence of center sets `w : ℕ → Set P`; stroke `w k` is the paper's stroke numbered `k + 1`.
The initial stage is empty, and successive stages alternate union and difference with the unit
neighborhood of the center set. The witness uses a positive finite number of strokes.

**Stationary numbers.** `SNWith` records the first covering stroke, and replaces it precisely
when a subsequent stroke changes the point's color. Thus an erasing stroke covering a white point
for the first time receives its positive even index. Repeated coverage of the same color leaves
that index unchanged. This recursion gives the minimum in Definition 3.1.

**Trapezoids.** The coordinate model has vertices `(±a/2, h)` and `(±b/2, 0)`, with
`0 ≤ a < b` and `0 < h`. The leg length is `√((b-a)^2/4+h^2)`. `lemma_3_4` supplies an explicit
circumcenter and the distance from it to each vertex.

**Dissections.** `TotalDissection` records an arbitrary center, unit directions indexed by
`Fin n`, rotation by `2π/n` at each cyclic successor, and alternating colors on the two sides.
It includes `0 ≤ a`, `a < b` and `0 < d`, which express radial distance and positive rectangle
width. `TotallyDissected` also requires `n` to be positive and even, as in Definition 4.5.
`totallyDissected_of_angles` constructs this data from the paper's rays at angles
`φ + 2πk/n`, for arbitrary initial angle `φ`.

**Curves.** A curve is a map `γ : ℝ → P`. Its unit normal `nrm γ s` is `deriv γ s` rotated by
`π/2`, and its signed curvature is `curv γ s = ⟪γ'' s, nrm γ s⟫`. A Jordan loop is a
continuous periodic curve that is injective on one period. Its interior region `interiorRegion γ`
is the set of points off the trace whose component in the complement of the trace is bounded;
by the vendored Jordan curve theorem this is the bounded component, its frontier is the trace,
and its closure is the closed region bounded by `γ` (`IsJordanLoop.closure_interiorRegion`).
`HasRollingDisks γ` is the conclusion of Lemma 4.1 for all parameters, with strict inequality:
for `0 < |t − s| < ε`, the point `γ t` lies outside both closed unit disks centered at
`γ s ± nrm γ s`. `IsPiecewiseArcsAndSegments γ r` says that off a set of junction parameters
with finitely many points in each bounded interval, `γ` is `C²` near each parameter, with locally
constant `curv γ` of absolute value at most `1/r`; for a curve parametrized by arc length, `curv γ`
is the curvature and `γ` is a concatenation of segments and circular arcs of radius at least `r`.

**The snake.** `snake` is `r • γ₁ (t / r)` with `r = snakeRadius = 1.001`, where `γ₁` is the
unit-speed curve whose heading is continuous and piecewise affine. The pieces are the paper's
segments along the rays `ℓ₁, …, ℓ₁₂` and the arcs `a₁, …, a₈`, in the printed order from `S` to
`T`, followed by their rotation by `180°` about `O = 0`. The rays point in the directions
`120° − 30°(k − 1)`, and the arcs `a₁`, `a₂`, `a₃` are centered at `B`, `D`, `C`
(`dist_snake_snakePointB` and its companions). The total dissection uses the rays from `O` in
the directions `kπ/6`, `k = 0, …, 11`, at `(2.964, 3.735)` with thickness `0.793`, as printed.

**Lebesgue sets.** `NullMeasurableSet D volume` means measurability for the completion of
planar Borel measure. The fine checkerboard consists of the half-open squares of side `1/2`
for which the sum of the two integer cell indices is even.

## Differences from the paper

**Definition 3.1.** The printed minimum does not assign a value to a point that no stroke
covers. `SN` and `SNLe` assign such a point the value `0`;
`stationary_zero_iff_untouched` characterizes precisely this case. This convention is confirmed
by the author.

**Lemma 3.3.** `lemma_3_3` and `lemma_3_3_le` use finite nonempty collections `S` and `T`, as
the paper implicitly does (the maxima must exist), and express their maxima with `Finset.sup`. This
convention is confirmed by the author.

**Lemma 4.1 and Theorem 4.2.** The curves are `C²` instead of smooth, which is the regularity
that the proofs use; this is confirmed by the author. In `lemma_4_1` the curve is `C²` on all of
`ℝ`, and the arc-length and curvature hypotheses are imposed on the compact interval `[a, b]`; a
`C²` curve on `[a, b]` extends to a `C²` curve on `ℝ` by its second-order Taylor polynomials at
the endpoints. This version is confirmed by the author.

**Theorem 1.2.** The snake is a `C¹` loop of circular arcs and segments, so its curvature is
`0` or of absolute value at most `1/1.001` off the junctions and is not defined at them, as
Remark 4.3 describes. `theorem_1_2` states this regularity with `IsPiecewiseArcsAndSegments`.
This formulation is confirmed by the author. The statement includes the closed region as well as
the open one. The decimals printed in the proof of Theorem 1.2 are stated as interval bounds
(`snake_printed_bounds`) next to the exact closed forms. In the proof, the printed formula reads
`|BC| = 2r tan 30° = 2√3 r`; `dist_snakePointB_snakePointC` states the intended value
`|BC| = 2√3 r`, which the kite gives as `2|BD| cos 30°`. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Distance-one level sets have measure zero | `volume_distance_level_one` | [`Lebesgue.lean`](Drawable/Lebesgue.lean) |
| Dissection obstruction for arbitrary disk boundaries | `not_drawableWith_of_totalDissection` | [`Dissection.lean`](Drawable/Dissection.lean) |
| Open chessboard of Figure 1: Remark 4.7, Theorem 1.1 | `remark_4_7_open`, `theorem_1_1_open` | [`Chessboard.lean`](Drawable/Chessboard.lean) |
| Theorem 4.2 for the open region | `theorem_4_2_open` | [`Theorem42.lean`](Drawable/Theorem42.lean) |
| Rolling disks for periodic `C²` curves and for curves of arcs and segments | `hasRollingDisks_of_contDiff`, `hasRollingDisks_of_piecewise` | [`RollingDisk.lean`](Drawable/RollingDisk.lean) |
| Local drawability of Jordan loops with rolling disks | `locallyDrawable_of_hasRollingDisks`, `exists_side` | [`Curvature.lean`](Drawable/Curvature.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by
path, with Lean `v4.36.0`, Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) at
the revisions pinned there. It uses:

* Mathlib's Hahn–Banach separation, finite-dimensional affine spaces and inner-product duality
  for complementary disks of convex sets;
* Mathlib's strictly convex Euclidean balls, cardinal arithmetic and cardinality of Borel sets;
* Mathlib's Besicovitch density theorem and planar ball volumes for Lebesgue measurability;
* Mathlib's Euclidean coordinates, trigonometric identities and compactness of finite-dimensional
  closed balls for encircling configurations;
* Mathlib's fundamental theorem of calculus and mean value theorems for the snake and the
  rolling disks;
* the Jordan curve theorem of PaperLib (`jordan_plane`), vendored unmodified in
  [`lib/Vendor/PaperLib`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. The replay uses
[`KernelReplay.lean`](KernelReplay.lean), which calls the `replayFromImports` routine of the
installed `leanchecker` directly, one module per process; the kernel check is the same. It also
replays the vendored PaperLib modules of the Jordan curve theorem.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
Drawable/Defs.lean            drawing sequences, neighborhoods and encircling
Drawable/Stationary.lean      stationary numbers and finite descent
Drawable/GeometryDefs.lean    planar frames and ray dissections
Drawable/Encircle.lean        tangent disks and finite encircling clouds
Drawable/Dissection.lean      total-dissection obstruction
Drawable/Chessboard.lean      scaled chessboards and Theorem 1.1
Drawable/Trapezoid.lean       circumradius formula
Drawable/Convex.lean          convex and Borel drawability
Drawable/Cardinality.lean     cardinalities of drawable families
Drawable/Lebesgue.lean        measurability of closed-disk neighborhoods
Drawable/Counterexample.lean  fine checkerboard obstruction
Drawable/Theorem13.lean       Theorem 1.3
Drawable/Curve.lean           unit normals, curvature, Jordan loops, rolling disks
Drawable/RollingDisk.lean     Lemma 4.1 and rolling disks
Drawable/Curvature.lean       sides of a Jordan loop and local drawability
Drawable/Theorem42.lean       Theorem 4.2
Drawable/SnakeDefs.lean       the snake and its pieces
Drawable/SnakeCurve.lean      arcs and segments of the snake, closed trace
Drawable/SnakeLengths.lean    kite, named points and printed lengths
Drawable/SnakeArcs.lean       cosine bounds at multiples of π/12
Drawable/SnakeBounds.lean     separating lines for pairs of pieces
Drawable/SnakeJordan.lean     the snake is a Jordan loop
Drawable/SnakeDissection.lean total 12-dissection of the snake
Drawable/Theorem12.lean       Theorem 1.2 and Remark 4.3
Drawable.lean                 package entry point
Audit.lean                    statements and axiom checks
KernelReplay.lean             kernel replay driver used by scripts/verify.sh
scripts/verify.sh             verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The vendored Jordan curve theorem
keeps its own notice ([`NOTICE`](../../lib/Vendor/PaperLib/NOTICE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
