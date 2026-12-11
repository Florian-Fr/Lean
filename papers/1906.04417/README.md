# A nonlinear Lazarev–Lieb theorem: L²-orthogonality via motion planning

> F. Frick, M. Superdock, *A nonlinear Lazarev–Lieb theorem: L²-orthogonality via motion
> planning*, [arXiv:1906.04417](https://arxiv.org/abs/1906.04417).

The formalization follows version 2 of the paper
([arXiv:1906.04417v2](https://arxiv.org/abs/1906.04417v2)). It covers Theorems 1.1 (Hobby–Rice),
1.2, 1.3, 3.5, 5.1, 6.1 and 6.2, Corollaries 1.4 and 3.6, and Definitions 3.2–3.4, with the
supporting constructions used in their proofs. Propositions 2.1–2.4, Definition 3.1 and the
closing homotopy-type problem, an open question, are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`NonlinearLL`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 (Hobby–Rice, cited) | `theorem_1_1`, `TopComb.hobby_rice_sign` | [`HobbyRice.lean`](NonlinearLL/HobbyRice.lean), [`HobbyRice/Theorem.lean`](../../lib/TopComb/HobbyRice/Theorem.lean) |
| Theorem 1.2 (Lazarev–Lieb, cited), existence | `lazarev_lieb_unbounded` | [`Main.lean`](NonlinearLL/Main.lean) |
| Theorem 1.3, zero with norm `≤ 1 + πn` | `exists_zero_w11_le` | [`Main.lean`](NonlinearLL/Main.lean) |
| Corollary 1.4, complex L¹ constraints, norm `≤ 1 + 2πn` | `lazarev_lieb` | [`Main.lean`](NonlinearLL/Main.lean) |
| Theorem 3.5, abstract lifted motion planning | `TopComb.MotionPlanning.exists_equivariant_sphere_map` | [`MotionPlanning/Theorem.lean`](../../lib/TopComb/MotionPlanning/Theorem.lean) |
| Corollary 3.6, full lifted planners | `TopComb.MotionPlanning.exists_equivariant_sphere_map_of_full` | [`MotionPlanning/Theorem.lean`](../../lib/TopComb/MotionPlanning/Theorem.lean) |
| Theorem 5.1, real L¹ constraints, norm `< 1 + π(2n−1) + ε` | `real_lazarev_lieb` | [`RealImprovement.lean`](NonlinearLL/RealImprovement.lean) |
| Theorem 6.1, family forcing norm `> 1 + πn` | `exists_forcing_family` | [`Forcing.lean`](NonlinearLL/Forcing.lean) |
| Theorem 6.2, `n ≤ coind Yₙ ≤ 2n−1` | `coindex_Yn` | [`Coindex.lean`](NonlinearLL/Coindex.lean) |

**Not formalized:** Propositions 2.1–2.4, the paper's own auxiliary results on the topologies and
measures of Section 2 (L^p topologies, the metric d_{0,∞}, absolutely continuous measures): the
Lean proof of Corollary 1.4 avoids them, since it needs only that `h ↦ ∫ f h` is continuous for
the L¹ pseudometric, which is proved directly (`uniformContinuous_pairing`). Definition 3.1, the
motion planning algorithm, is motivation only; the theorems use the lifted version, Definition 3.2.
The closing homotopy-type problem is an open question, not a claimed theorem.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| C^∞([0,1]; S¹) | `SmoothCircleMap` | [`Spaces.lean`](NonlinearLL/Spaces.lean) |
| W^{1,1} norm | `w11` | [`Spaces.lean`](NonlinearLL/Spaces.lean) |
| coindex | `TopComb.CoindexGE` | [`Index/Sphere.lean`](../../lib/TopComb/Index/Sphere.lean) |
| Definition 3.2, lifted motion planning algorithm | `TopComb.MotionPlanning.LiftedMPA` | [`MotionPlanning/Basic.lean`](../../lib/TopComb/MotionPlanning/Basic.lean) |
| Definition 3.3, full lifted planner | `TopComb.MotionPlanning.LiftedMPA` | [`MotionPlanning/Basic.lean`](../../lib/TopComb/MotionPlanning/Basic.lean) |
| Definition 3.4, positive points of a sphere | `TopComb.MotionPlanning.IsPositive` | [`MotionPlanning/Geometry.lean`](../../lib/TopComb/MotionPlanning/Geometry.lean) |
| at most `n` sign changes | `TopComb.AtMostSignChanges` | [`HobbyRice/SignChanges.lean`](../../lib/TopComb/HobbyRice/SignChanges.lean) |

**C^∞([0,1]; S¹).** It is `SmoothCircleMap`: representatives `h : ℝ → ℂ` with
`ContDiffOn ℝ ∞ h (Set.Icc 0 1)` and unit modulus on the interval. Its pseudometric is exactly
`dist h k = ∫ x in (0 : ℝ)..1, ‖h x - k x‖`, the paper's L¹ topology. Values outside `[0,1]` are
invisible to this topology. Representatives agreeing on the interval need not be equal as
functions, which is why the structure is a pseudometric space. No uniform or smooth-function
topology is substituted for the paper's L¹ topology. `∞` is smoothness, not analyticity.

**W^{1,1} norm.** `w11 h` is the sum of the integrals of `‖h‖` and
`‖derivWithin h (Set.Icc 0 1)‖` on `[0,1]`. L¹ data are `IntervalIntegrable` functions on `[0,1]`.

**Coindex.** The coindex is encoded by sphere maps: the library's `TopComb.CoindexGE σ d` is the
existence of a continuous equivariant map from the Euclidean `d`-sphere, and Theorem 6.2 is
`CoindexGE (negYn n) n ∧ ¬ CoindexGE (negYn n) (2*n)`, not an extended-integer supremum.

**Lifted planners.** Lifted planners are uncurried (`LiftedMPA`): continuity on
`(0,1] × {(y₀,y₁) related} × [0,1]`. A full planner (Definition 3.3) is a `LiftedMPA` for the
trivial relation `fun _ _ => True`, as in
`TopComb.MotionPlanning.exists_equivariant_sphere_map_of_full`.

**Sign changes.** "At most `n` sign changes" in Theorem 1.1 is `TopComb.AtMostSignChanges h n`. It
quantifies over all increasing finite sequences of points in `[0,1]`: if adjacent values of `h`
differ, the number of such alternations is at most `n`.

## Differences from the paper

**Theorem 3.5 and Corollary 3.6.** The statements assume `Y` nonempty, as the paper implicitly
does: `TopComb.MotionPlanning.exists_equivariant_sphere_map` and
`TopComb.MotionPlanning.exists_equivariant_sphere_map_of_full` take an initial point `y₀ : Y`. For
`Y` and `Z` empty all hypotheses hold, and there is no map `Sⁿ → Z`. This convention is confirmed
by the author.

**Theorems 5.1 and 6.1.** The statements assume `n ≥ 1`, as the paper implicitly does for the
functions `f₁, …, fₙ` (`real_lazarev_lieb`, `exists_forcing_family`). For `n = 0` the bounds do
not hold: every `h` has `‖h‖_{W^{1,1}} ≥ ∫ |h| = 1`, which exceeds the bound `1 + π(2n−1) + ε` of
Theorem 5.1 for small `ε`; and a constant `h` has norm exactly `1 = 1 + π·0`, which the strict
bound of Theorem 6.1 excludes. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 1.3 for finite-dimensional targets of dimension `≤ n` | `exists_zero_w11_le_finrank` | [`Main.lean`](NonlinearLL/Main.lean) |
| Monotone-counter form of Hobby–Rice | `TopComb.hobby_rice`, `TopComb.hobby_rice_counter` | [`HobbyRice/Theorem.lean`](../../lib/TopComb/HobbyRice/Theorem.lean) |
| Signed-partition theorem behind Hobby–Rice | `TopComb.exists_signed_integral_partition` | [`HobbyRice/Cuts.lean`](../../lib/TopComb/HobbyRice/Cuts.lean) |
| Theorem 3.5 with forward order preservation only | `TopComb.MotionPlanning.LiftedSystem.exists_equivariant_sphere_map` | [`MotionPlanning/Extension.lean`](../../lib/TopComb/MotionPlanning/Extension.lean) |

The monotone-counter form of Hobby–Rice says: for any `n` real integrable functions there is a
nondecreasing natural-valued function `g` on `[0,1]`, bounded by `n`, such that all integrals
against `(-1)^g` vanish. The unbundled Theorem 3.5 assumes that `ρ` preserves and reflects `r`;
the bundled `LiftedSystem` version proves the slightly stronger result requiring only forward
order preservation by `ρ`.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `lib/TopComb/MotionPlanning/`: the abstract lifted motion-planning theorem and sphere geometry;
  `TopComb/MotionPlanning/BorsukUlam.lean` supplies the Euclidean-sphere and
  finite-dimensional-target interfaces of Borsuk–Ulam;
* `lib/TopComb/HobbyRice/`: the Hobby–Rice theorem (`Theorem.lean`, `Cuts.lean`,
  `SignPrefix.lean`, `SignChanges.lean`, `StepIntegral.lean`);
* `lib/TopComb/Index/`: the spheres (`TopComb.Examples.Sphere`), the radial projection from the
  cube (`TopComb.CubeBoundary.radial`) and the coindex (`TopComb.CoindexGE`), which use TauCeti;
* vendored code: Borsuk–Ulam from `PaperLib.Combinatorics.Configuration.BorsukUlam` in
  `lib/Vendor/` ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library's
[`Audit/MotionPlanning.lean`](../../lib/Audit/MotionPlanning.lean) and
[`Audit/HobbyRice.lean`](../../lib/Audit/HobbyRice.lean), and replays the library's
motion-planning and Hobby–Rice modules. [`verification.txt`](verification.txt) is the output of a
run. Do not run `lake update`.

## Layout

```
NonlinearLL/Spaces.lean, Phase.lean       function spaces, the W^{1,1} norm, monotone phases
NonlinearLL/Splice.lean, Planner.lean, LiftedPlanner.lean
                                          the smooth splice and the lifted planner
NonlinearLL/Integrals.lean                integral test maps
NonlinearLL/Angle.lean, LowerBound.lean, Forcing.lean
                                          angle lifting and the forcing family (Theorem 6.1)
NonlinearLL/Coindex.lean                  Theorem 6.2
NonlinearLL/InitialCircle.lean, Quantitative.lean, WeightedWindow.lean, RealImprovement.lean
                                          the modified circle base and Theorem 5.1
NonlinearLL/HobbyRice.lean                Theorem 1.1
NonlinearLL/Main.lean                     Theorems 1.2 and 1.3, Corollary 1.4
Audit.lean                                statements and axiom checks
scripts/verify.sh                         verification of this package
verification.txt                          output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). For the provenance of the vendored
Borsuk–Ulam module see [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).
The Lean code was written by AI coding agents under the direction of Florian Frick. Its
correctness is checked by machine (build, axiom audit, kernel replay); the correspondence of the
Lean statements with the paper is described above.
