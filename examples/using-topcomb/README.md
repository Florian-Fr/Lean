# Using TopComb in your own project

A small Lake project that requires the library [`lib/`](../../lib/) (package `topcomb`) and applies
some of its theorems. Copy it as a starting point.

| File | Theorem | Example |
| --- | --- | --- |
| [`BorsukUlam`](UsingTopComb/BorsukUlam.lean) | Borsuk–Ulam, Lyusternik–Shnirel'man | two antipodal places on earth with equal temperature and pressure; `Sⁿ` does not embed in `ℝⁿ` |
| [`Index`](UsingTopComb/Index.lean) | index, coindex and height of a space with an involution | no odd map `Sᵐ → Sⁿ` for `n < m`; the index of `Sᵐ × Sⁿ` with the involution `(x, y) ↦ (-x, -y)` |
| [`Dold`](UsingTopComb/Dold.lean) | Dold's theorem | `ℤ/3`-maps from a simply connected space to `ℂ` have a zero |
| [`Tverberg`](UsingTopComb/Tverberg.lean) | topological Tverberg, van Kampen–Flores | continuous maps `Δ₃ → ℝ²` and `Δ₉ → ℝ²`; `K₅` is not planar |
| [`ColoredTverberg`](UsingTopComb/ColoredTverberg.lean) | optimal colored Tverberg | seven colored points in the plane, divided into three sets of points of different colors whose convex hulls have a common point |
| [`FairDivision`](UsingTopComb/FairDivision.lean) | colorful KKM | three people divide the rent of three rooms |
| [`HamSandwich`](UsingTopComb/HamSandwich.lean) | ham sandwich | one plane bisects three masses in `ℝ³` |
| [`Necklace`](UsingTopComb/Necklace.lean) | necklace splitting, Hobby–Rice | an interval that contains one half of each of two measures on `[0, 1]`; three thieves and two kinds of pearls |
| [`Kneser`](UsingTopComb/Kneser.lean) | Lovász, Alon–Frankl–Lovász | the Petersen graph has chromatic number three; colorings of the pairs in a set with seven elements without three disjoint pairs of one color |
| [`Nerve`](UsingTopComb/Nerve.lean) | nerve lemma | the union of two contractible complexes with contractible intersection is contractible |
| [`Joins`](UsingTopComb/Joins.lean) | connectivity of joins | `S¹ ∗ S¹` is simply connected with trivial second homotopy group; the join of three nonempty spaces is simply connected |
| [`GCWComplexes`](UsingTopComb/GCWComplexes.lean) | equivariant cellular approximation, equivariant Whitehead theorem | deforming `G`-maps into a subspace; extending `G`-maps to a space with contractible fixed point sets |
| [`SliceTheorem`](UsingTopComb/SliceTheorem.lean) | slice theorem for compact Lie groups | near a point with trivial isotropy group an action of the circle is a product |
| [`SmithTheory`](UsingTopComb/SmithTheory.lean) | Smith theory for `p`-groups | `p`-groups acting on homology spheres of even dimension (`p` odd) and on acyclic complexes fix a vertex |
| [`BurnsideRing`](UsingTopComb/BurnsideRing.lean) | Burnside ring, Dress's congruences | the numbers of points and of fixed points of `G`-sets for a group `G` of prime order |

The examples use the *entry modules* of the library, listed in [`lib/README.md`](../../lib/README.md).
Their names stay; [`StableNames`](UsingTopComb/StableNames.lean) checks that all of them exist.
`scripts/verify.sh` builds all files.

## Outside this repository

In this folder the library is required by a path. In your own project, require it from GitHub, with
the commit you want to use as `rev`:

```toml
[[require]]
name = "topcomb"
git = "https://github.com/Florian-Fr/Lean"
rev = "<commit>"
subDir = "lib"
```

1. Use the same Lean version as the library: copy its [`lean-toolchain`](../../lib/lean-toolchain).
   Do not require Mathlib yourself, or require the commit in
   [`lib/lakefile.toml`](../../lib/lakefile.toml); the library brings Mathlib and TauCeti with it.
2. `lake update` downloads the packages and Mathlib's prebuilt files.
3. `lake build`. The modules of the library that you import are compiled on your computer. Import
   only the modules you need, not all of `TopComb`: `TopComb.BorsukUlam`, for example, needs 8 other
   modules, the whole library many thousands.

Some modules use parts of TauCeti, for which prebuilt files exist as well; to get them, copy
[`scripts/lake-cache.toml`](../../scripts/lake-cache.toml) next to your `lakefile.toml` and run, after
`lake update`,

```sh
export LAKE_CONFIG="$PWD/lake-cache.toml"
lake cache get --service tauceti-public --repo TauCetiProject/TauCeti --package TauCeti \
  --mappings-only
```

in the shell in which you run `lake build`.

## Notes

* Names in the library are in the namespace `TopComb`, often with one more level, such as
  `TopComb.BorsukUlam` or `TopComb.FairDivision`.
* The sphere `Sⁿ` is `TopComb.Examples.Sphere n`, the unit sphere of
  `EuclideanSpace ℝ (Fin (n + 1))`. The simplex `Δ_N` is `TopComb.Simplex N`, a set of points of
  `Fin (N + 1) → ℝ`, and `TopComb.simplex K` the same set in `K → ℝ` for any finite type `K`.
  `TopComb.simplexEquivStdSimplex` compares it with Mathlib's type `Convexity.StdSimplex ℝ K`.
* Involutions are actions of the group `ℤˣ = {1, -1}`, and `EquivariantMap G X Y` is the type of
  continuous `G`-maps.
* `TopologicalSpace.IsNConnected n X` says that `X` is nonempty with trivial homotopy groups in the
  degrees `0, …, n`, and `TopologicalSpace.IsConnBelow n X` the same for the degrees below `n`.
* Some theorems, among them those on Dold's theorem, the height and joins, ask for spaces in `Type`
  and not in `Type*`.
