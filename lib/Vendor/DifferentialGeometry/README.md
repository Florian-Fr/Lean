# DifferentialGeometry: the Poincaré, Schoenflies and h-cobordism theorems

Selected source from
[DifferentialGeometry v1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f),
revision `260d78bde1734eea2c25ed8b015c254d680f481f`, under the Apache License 2.0.
`LICENSE` and `NOTICE` are copies of the upstream files.

## Contents

The 799 modules are the import closure, beyond Mathlib, of three modules. Of these, 797 are upstream
modules, and two belong to the generalization described under *Changes*:

* `DifferentialGeometry.Topology.HighDimensional.PoincareHighDim`: a Hausdorff topological manifold
  of dimension `n ≥ 5` without boundary that is homotopy equivalent to `Sⁿ` is homeomorphic to `Sⁿ`
  (`DifferentialGeometry.Topology.poincare_high_dim_topological`). The proof uses engulfing.
* `DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies`: M. Brown's theorem on bicollared
  spheres (`DifferentialGeometry.Topology.exists_side_disks_of_height_collar`).
* `DifferentialGeometry.Topology.Cobordism.HCobordism`: the smooth h-cobordism theorem for strips
  (`DifferentialGeometry.Topology.hcobordism_strip`). Let `M` be a smooth `n`-manifold without
  boundary, `n ≥ 6`, and `f : M → ℝ` smooth with `f⁻¹[a, b]` compact and no critical points on the
  levels `a` and `b`. If the strip and both levels are simply connected and the integral homology of
  `(f⁻¹[a, b], f⁻¹(a))` is zero, then a diffeomorphism of `M` carries `f⁻¹(-∞, a]` onto
  `f⁻¹(-∞, b]` and `f⁻¹(a)` onto `f⁻¹(b)`. The proof cancels critical points of Morse functions.
  `DifferentialGeometry.Topology.hcobordism_strip_of_tame` is the generalization to strips that
  need not be compact, but have a product structure off a compact set.

They form the Lean library `DifferentialGeometry` of this package, with the upstream options.
`Vendor/TopCombDG` holds adapted excerpts of the same source in a namespace of its own.

## Changes

Of the 797 upstream files, 750 are copied byte for byte, and 47 differ from upstream.

The h-cobordism theorem is generalized from compact strips to tame strips. This changes 38 files and
adds two. `MODIFICATIONS.md` lists them with the reasons. The statements of the upstream theorems
named above are unchanged.

In five further files, Newman's engulfing theorem, which is used in the proof of the topological
Poincaré theorem, is generalized from connected spaces to connected pairs. `MODIFICATIONS.md` lists
them as well. No statement named above is changed.

In four further files, declarations whose names also occur in TauCeti are renamed, so that both
libraries can be imported together. No statement and no other part of a proof is changed there.

Each of the changed and added files begins with a comment that says so.

| File | Upstream name | Name here |
|---|---|---|
| `Topology/Simplex/Coordinates.lean` | `Convexity.StdSimplex.contractibleSpace` | `Convexity.StdSimplex.contractibleSpace_of_finite` |
| `Topology/Simplex/Coordinates.lean` | `Convexity.StdSimplex.locallyPathConnectedSpace` | `Convexity.StdSimplex.locallyPathConnectedSpace_of_finite` |
| `Topology/Manifold/PartialDiffeomorphTrans.lean` | `PartialDiffeomorph.trans_source` | `PartialDiffeomorph.source_trans` |
| `Topology/Manifold/PartialDiffeomorphTrans.lean` | `PartialDiffeomorph.trans_target` | `PartialDiffeomorph.target_trans` |
| `Topology/Homology/Naturality.lean` | `ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace` | `ZerothHomotopy.injective_mk_of_totallyDisconnectedSpace` |

`Topology/Manifold/PartialDiffeomorph/Chart.lean` uses the first of the two names on partial
diffeomorphisms.

## Source records

The folders `External/CanonicalTopology` and `External/ClassificationOfSurfaces` contain code that
upstream took from other projects; see `NOTICE` and the `LICENSE`, `MODIFICATIONS.md` and
`provenance` files there, which are copies of the upstream files. These name further records that
are in the upstream repository only.

From the repository root, check the digests of the vendored files with:

```bash
sha256sum -c lib/Vendor/DifferentialGeometry/SHA256SUMS
```
