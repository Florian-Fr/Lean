# Verification record — arXiv:1510.07984

The mathematical sources verified here are those in implementation commit
`4e49c2b89a354f9989a2ab63258a6a6722b265f2`, based on `main` at
`4a2fa7e82bc32f2c8f3f2f5ec581a0e2e1ee717f`.
`verification.json` records the checks, elapsed times, dependency revisions, and source hashes.

## Compilation

All ten new mathematical modules and their root import module compiled with
`autoImplicit=false` and `warningAsError=true`. The 350-module repository dependency closure
for the counterexample package built successfully. The new package's Lake configuration and
path dependencies resolved successfully.

* Lean: `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
* Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
* TauCeti: `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.

The checked Mathlib and TauCeti source checkouts were clean at their pinned revisions.
The mathematical modules contain no `sorry`, `admit`, new `axiom`, unsafe declaration,
or `native_decide` call.

## Axiom audits

Both commands passed in the actual Lake package environment:

```bash
lake env lean -DwarningAsError=true ../../lib/Audit/TverbergNumbers.lean
lake env lean -DwarningAsError=true Audit.lean
```

The shared audit has 18 guards and the paper audit has 26. All 44 guards establish that the
corresponding result depends only on `propext`, `Classical.choice`, and `Quot.sound`.
The audit also prints the public statements for checking their hypotheses and dimensions.

## Kernel replay

All ten new mathematical modules passed the installed `leanchecker` implementation's
`replayFromImports` check. `KernelReplay.lean` calls that exact routine directly, avoiding the
CLI's recursive module-discovery scan. The routine reads the module's exported, server, and
private proof data and replays its declarations through Lean's kernel against its imported
environment. Checks ran in separate processes, sequentially.

| Module | Result | Seconds |
| --- | --- | ---: |
| `TopComb.Tverberg.NumberBasic` | Passed | 51.79 |
| `TopComb.Tverberg.Number` | Passed | 72.83 |
| `TopComb.Tverberg.NumberLower` | Passed | 104.85 |
| `TopComb.Tverberg.VanKampenFlores` | Passed | 99.82 |
| `TopComb.Tverberg.Constraints.RainbowComplex` | Passed | 62.6 |
| `TopComb.NumberTheory.BertrandSharp` | Passed | 16.45 |
| `TverbergViaConstraints.Results` | Passed | 74.26 |
| `TverbergViaConstraints.Section5` | Passed | 77.59 |
| `TverbergViaConstraints.PrimeBounds` | Passed | 82.19 |
| `TverbergViaConstraints.Examples` | Passed | 91.18 |

The verification driver is an IO program using the checker API; no mathematical module imports it.
`scripts/verify.sh` reproduces the package build, both axiom audits, and these kernel replays.

## Statement review and scope

The new statements were independently reviewed against the paper and plan, with particular
attention to simplex dimensions, nonempty disjoint faces, actual common image points,
attainment of the minimum defining the Tverberg number, natural-number subtraction at join
dimensions, and integer subtraction in `beta`.

Coverage is Sections 3–5, including the optional colored counterexamples, affine lower bound,
and exact prime-power values. General-complex results use finite complexes `Cx N`.
Theorem 2.1 remains outside the plan's scope. Conjecture 5.5 is a proposition definition only.
No unproved literature-input assumption was introduced.

## After the merge into main

After the merge into `main` (on top of the optimal colored Tverberg theorem), the paper audit
gained a guard for `counterexample_six_nineteen_least`. `scripts/verify.sh` passed on the merged
tree at the default memory-map limit: the package build, the paper audit (27 guards), the shared
audit (18 guards) and the kernel replay of all ten new modules. `lake env leanchecker` also passed
on each of the ten modules. The records above and `verification.json` describe the implementation
commit.
