# TopCombDG: finite polyhedral geometry from DifferentialGeometry

Selected source from [DifferentialGeometry v1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f),
revision `260d78bde1734eea2c25ed8b015c254d680f481f`, under the Apache License 2.0.
`LICENSE` and `NOTICE` are copies of the upstream files.

## Contents

`FinitePL.lean` contains the finite polyhedral constructions used for relative triangulations
invariant under affine involutions: open simplices, barycentric coordinates, convex polytopes,
polyhedra, subdivisions, hyperplane cells, triangulations, and mesh estimates. The upstream module
root and namespace prefix `DifferentialGeometry` are renamed to `TopCombDG`: the Lean module is
`TopCombDG.FinitePL`, in the Lake library `TopCombDG`, and its declarations use the namespace
`TopCombDG`. The upstream copyright and attribution header is kept.

## Source records

`PROVENANCE.json` records the upstream revision, source paths, Git blob identifiers, SHA-256
digests, inclusive extraction ranges, namespace and helper renamings, imports, and output digests.
The ranges select 11 source files for `FinitePL.lean` and two further files for the arrangement
and involution arguments. Source sections in `FinitePL.lean` identify their upstream paths.

The imported source has a common module header and reduced imports. Truncated sections and
namespaces have their closing commands. Long lines are wrapped without changing Lean tokens.

From the repository root, check the digests of the vendored files with:

```bash
sha256sum -c lib/Vendor/TopCombDG/SHA256SUMS
```
