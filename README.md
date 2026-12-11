# Lean formalizations in topological combinatorics

Lean 4 / Mathlib formalizations of papers by Florian Frick and coauthors, and `TopComb`, a shared
library of the methods, results and definitions they have in common.

Every result is proved without `sorry` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`: each package has an audit that prints its main statements
and checks their axioms, and its `scripts/verify.sh` replays every module through Lean's kernel.

## Papers

Each paper is a Lake package in `papers/<arXiv id>/`; its `README.md` maps the paper's results to
Lean declarations and explains where the formal statements differ from the printed ones, and its
`formalization.yaml` records the same in machine-readable form.

| Folder | Paper | Lake package | Requires |
| --- | --- | --- | --- |
| [`papers/2612.02152`](papers/2612.02152/) | Blagojević, Frick, Sadovek, *The admissible-prescribable conjecture*, [arXiv:2612.02152](https://arxiv.org/abs/2612.02152) | `admissiblePrescribable` | `lib/` |
| [`papers/2609.10402`](papers/2609.10402/) | Frick et al., *A Topological Figiel–Lindenstrauss–Milman Theorem and its Applications*, [arXiv:2609.10402](https://arxiv.org/abs/2609.10402) | `topologicalFLM` | `lib/` |
| [`papers/1702.05466`](papers/1702.05466/) | Frick, *On affine Tverberg-type results without continuous generalization*, [arXiv:1702.05466](https://arxiv.org/abs/1702.05466) | `affineTverbergType` | `papers/2612.02152/` |
| [`papers/1502.00947`](papers/1502.00947/) | Frick, *Counterexamples to the topological Tverberg conjecture*, [arXiv:1502.00947](https://arxiv.org/abs/1502.00947) | `tverbergCounterexamples` | `papers/2612.02152/` |
| [`papers/1607.07814`](papers/1607.07814/) | Frick, Sanyal, *Minkowski complexes and convex threshold dimension*, [arXiv:1607.07814](https://arxiv.org/abs/1607.07814) | `minkowskiComplexes` | Mathlib only |
| [`papers/2109.04855`](papers/2109.04855/) | Frick, Hu, Scheel, Simon, *Embedding dimensions of simplicial complexes on few vertices*, [arXiv:2109.04855](https://arxiv.org/abs/2109.04855) | `embeddingFewVertices` | `lib/` |
| [`papers/2512.14934`](papers/2512.14934/) | Adams, Frick, *An optimal Brouwer's fixed point theorem for discontinuous functions*, [arXiv:2512.14934](https://arxiv.org/abs/2512.14934) | `optimalBrouwer` | `lib/` |
| [`papers/2109.05985`](papers/2109.05985/) | Frick, Harrison, *On inscribed trapezoids and affinely 3-regular maps*, [arXiv:2109.05985](https://arxiv.org/abs/2109.05985) | `inscribedTrapezoids` | `lib/` |
| [`papers/2301.00246`](papers/2301.00246/) | Adams et al., *Gromov–Hausdorff distances, Borsuk–Ulam theorems, and Vietoris–Rips complexes*, [arXiv:2301.00246](https://arxiv.org/abs/2301.00246) | `ghSpheres` | `lib/` |
| [`papers/1702.07325`](papers/1702.07325/) | Frick, Houston-Edwards, Meunier, *Achieving rental harmony with a secretive roommate*, [arXiv:1702.07325](https://arxiv.org/abs/1702.07325) | `secretPreferences` | `lib/` |
| [`papers/1701.04955`](papers/1701.04955/) | Asada et al., *Fair division and generalizations of Sperner- and KKM-type results*, [arXiv:1701.04955](https://arxiv.org/abs/1701.04955) | `fairDivisionKKM` | `papers/1702.07325/` |
| [`papers/1906.04417`](papers/1906.04417/) | Frick, Superdock, *A nonlinear Lazarev-Lieb theorem: L2-orthogonality via motion planning*, [arXiv:1906.04417](https://arxiv.org/abs/1906.04417) | `nonlinearLL` | `lib/` |
| [`papers/1401.0690`](papers/1401.0690/) | Blagojević, Frick, Ziegler, *Tverberg plus constraints*, [arXiv:1401.0690](https://arxiv.org/abs/1401.0690) | `tverbergConstraints` | `lib/` |

## The library

[`lib/`](lib/README.md) is the Lake package `topcomb` (library `TopComb`, namespace `TopComb`):
everything that is not specific to one paper, such as equivariant topology and Tverberg-type
theory, PL topology and PL manifolds, obstruction theory, convex geometry, simplicial complexes,
the Z/2-index, singular and mod-2 cohomology, and Skopenkov's theorem on the removal of `r`-fold
intersections. This release contains the part of the library that the papers above use, and all of `TopComb.ColoredTverberg`:
1,092 modules, about 233,000 lines, plus 63 modules vendored
from the PaperLib library of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
(`lib/Vendor/PaperLib`). Its `Audit/` files check the axioms of its main results.

## Layout

```
README.md, LICENSE
scripts/         fetch-cache.sh: prebuilt Mathlib and TauCeti oleans; lake-cache.toml: the
                 TauCeti cache service; verify-all.sh: verifies every package
lib/             the library TopComb (Lake package `topcomb`); lib/scripts/verify.sh
papers/<id>/     one Lake package per paper; papers/<id>/scripts/verify.sh
.github/         the continuous-integration workflow (build, audits)
```

All packages use Lean `v4.36.0`, Mathlib `fc4f59e5` and [TauCeti](https://github.com/TauCetiProject/TauCeti)
`d91980bd` (the revisions used by google-deepmind/formal-papers), pinned in `lib/lakefile.toml`,
and share one package directory, `.lake/packages` at the repository root (each `lakefile.toml`
sets `packagesDir`). Do not run `lake update`: it would move the pins.

## Building and verifying

With [elan](https://lean-lang.org/install/) installed, from the repository root:

```bash
scripts/fetch-cache.sh                # once: prebuilt Mathlib and TauCeti oleans
lib/scripts/verify.sh                 # the library: build, axiom audit, kernel replay
papers/2612.02152/scripts/verify.sh   # one paper: the same for the paper's own modules
scripts/verify-all.sh                 # everything
```

Each `verify.sh` builds its package with warnings as errors, runs its audit (`Audit.lean`, for the
library the files `lib/Audit/*.lean`) and replays its own modules through Lean's kernel with
`leanchecker`, one process per module (`REPLAY_JOBS` sets the number of parallel processes).
Without the caches, Lake compiles the needed part of TauCeti (about 700 modules) from source,
which takes hours; building the library itself also takes a while.

The largest import closures need almost all of the 65,530 memory maps that Linux allows a process
by default (`vm.max_map_count`). If Lean or `leanchecker` fails to map a file, raise the limit,
for example with `sudo sysctl -w vm.max_map_count=262144`.

## License

Apache License 2.0 ([`LICENSE`](LICENSE)), except:

* `lib/Vendor/PaperLib`: copied unmodified from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), Apache License
  2.0 (see its `LICENSE` and `NOTICE`);
* `lib/TopComb/Homotopy/Backport`: files backported from
  [TauCeti](https://github.com/TauCetiProject/TauCeti), Apache License 2.0 (see its `NOTICE`).

`papers/2609.10402/NOTICE` lists the files of that formalization that adapt code from PaperLib and
TauCeti.

## How it was made

The Lean code was written by AI coding agents under the direction of Florian Frick, an author of
every paper here. Formal statements that differ from the printed ones were adopted only with the
author's approval. Each paper's `README.md` and `formalization.yaml` give the details.
