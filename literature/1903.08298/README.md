# Local Versus Global Distances for Zigzag Persistence Modules

Ellen Gasparovic, Maria Gommel, Emilie Purvine, Radmila Sazdanovic, Bei Wang, Yusu Wang, Lori
Ziegelmeier, *Local Versus Global Distances for Zigzag Persistence Modules*, arXiv (2019).

Source: arXiv:1903.08298 — https://arxiv.org/abs/1903.08298

Formalized in this collection; the authors of the paper were not involved.

For two zigzag persistence modules, the bottleneck distance between the diagrams restricted to an
interval of parameters is at most the bottleneck distance between the full diagrams. Consequences
concern level set zigzag persistence of real functions, local diagrams of distance functions on
metric graphs, a local persistence distortion distance, and the matching distance of multiparameter
persistence modules restricted to a box. Theorem 2, Lemma 3, Corollaries 4 to 7, Definition 1 and
equations (1) and (2), and, at sampled parameters, the identification of the level set zigzag
diagram of a distance function on a metric graph with the extended persistence diagrams in degrees 0
and 1 stated in Section 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.ZigzagDistance.zigzag_distance` | proved | For two finite zigzag modules over a field with finite-dimensional vector spaces and arrows in any directions, the bottleneck distance between the diagrams clipped to a window [r₁, r₂] is at most the bottleneck distance between the full diagrams. |
| Theorem 2, given decompositions | `TopComb.ZigzagDistance.restrict_diagrams` | proved | For any interval decompositions of two zigzag modules, the clipped bars give interval decompositions of the restricted modules, and the inequality holds without finiteness conditions. |
| Theorem 2, spaces | `TopComb.ZigzagDistance.topological_distance` | proved | The same inequality for the zigzags of singular homology groups, with coefficients in a field, of two zigzags of spaces and continuous maps with finite-dimensional homology. |
| Theorem 2, spaces with given decompositions | `TopComb.ZigzagDistance.topological_restriction` | proved | For given interval decompositions of the homology zigzags, the clipped bars decompose the homology of the restricted zigzags of spaces, and the inequality holds. |
| Theorem 2, barcodes | `TopComb.ZigzagDistance.bottleneck_cut` | proved | For two families of real intervals, with open, closed or unbounded ends, the intersection of all intervals with a common interval does not increase the bottleneck distance. |
| Theorem 2, endpoint coordinates | `TopComb.ZigzagDistance.distance_project` | proved | The projection of Definition 1 applied to all points of two diagrams does not increase their bottleneck distance. |
| Section 2, decomposition | `TopComb.ZigzagDistance.Axis.decomposition` | proved | A finite zigzag of finite-dimensional vector spaces, with arrows in any directions, is a direct sum of interval modules. |
| Section 2, diagrams | `TopComb.ZigzagDistance.Axis.exists_barcode` | proved | Such a zigzag has a finite diagram whose points are the time stamps of the first and last vertex of each summand. |
| Equation (1) | `TopComb.ZigzagDistance.restricted` | proved | An interval decomposition of a zigzag module restricts to an interval decomposition of the module on the vertices in a window, with the clipped bars. |
| Definition 1 | `TopComb.ZigzagDistance.Point.bar_project` | proved | The projection of Definition 1 clips a bar: the half-open interval of the projected point is the intersection of the interval of the point with the window. |
| Lemma 3 | `TopComb.ZigzagDistance.Point.project_cost` | proved | The projection of Definition 1 does not increase the max-norm distance of two points. |
| Lemma 3, matchings | `TopComb.ZigzagDistance.matching_cut` | proved | A δ-matching of two barcodes gives a δ-matching of the clipped barcodes, including the cost of unmatched bars. |
| Corollary 4 | `TopComb.ZigzagDistance.level_distance` | proved | For real functions on two spaces and any sweeps of their level sets and interlevel sets with finite-dimensional homology, the bottleneck distance between the clipped level set zigzag diagrams is at most the distance between the full diagrams. |
| Corollary 4, metric graphs | `TopComb.GraphDiagrams.Network.sweep_distance` | proved | The same for the distance functions from points of finite connected metric graphs, where the finiteness of the homology is proved. |
| Corollary 5 | `TopComb.GraphDiagrams.Network.basepoints` | proved | For two points u and v of a finite connected metric graph and every window, the clipped diagrams of the distance functions from u and from v are at bottleneck distance at most d(u, v), in degree 0 and in degree 1. |
| Corollary 5, bounded metric spaces | `TopComb.ZigzagDistance.canonical_distance` | proved | The same bound in degrees 0 and 1 for the distance functions on any metric space with distances bounded by R whose extended homology is finite-dimensional. |
| Section 4, finiteness | `TopComb.GraphDiagrams.Network.radial_finite` | proved | The extended homology of the distance function from any point of a finite connected metric graph is finite-dimensional at every parameter. |
| Section 3, Morse type | `TopComb.GraphDiagrams.Network.morse` | proved | The distance function from any point of a finite connected metric graph is of Morse type, with finitely many exceptional values and product charts on each interval of regular values. |
| Section 4, level set and extended diagrams | `TopComb.Pyramid.Graph.metric_graph` | proved | For every point of a finite connected metric graph there are cuts at regular values such that, over every field, the level set zigzag of the distance function has labels only in degree 0, and these labels correspond, with multiplicity, to the intervals of the extended persistence modules in degrees 0 and 1 sampled at the cuts, with the same endpoint indices after folding. |
| Section 4, any sweep with one exceptional value per band | `TopComb.Pyramid.Graph.graph_diagrams` | proved | The same correspondence for every choice of regular cuts with at most one exceptional value between consecutive cuts and every choice of interval decompositions of the level set zigzag. |
| Section 3, Mayer–Vietoris pyramid | `TopComb.Pyramid.sampled_pyramid` | proved | For a continuous function, cuts at regular values with empty outer levels, and finite-dimensional homology of the sweep, the extended persistence module sampled at the cuts decomposes in each degree into intervals indexed by the labels of the level set zigzag diagrams, with the degree shift and endpoints of Carlsson, de Silva and Morozov. |
| Section 3, Mayer–Vietoris diamonds | `TopComb.BandDiamonds.diamond` | proved | For heights a < b ≤ c < d with a local product structure of the function at b and at c, the Mayer–Vietoris sequence of the preimages of [a, c] and [b, d] is exact. |
| Section 4, thin bands | `TopComb.ThinBands.radial_vanish` | proved | For the distance function from a point of a finite connected metric graph, the preimage of a closed interval containing at most one exceptional value has zero homology in all positive degrees. |
| Corollary 6 | `TopComb.GraphDiagrams.Network.local_mono` | proved | For two finite connected metric graphs, the local persistence distortion distance with the window [0, r] is monotone in r. |
| Corollary 6, bounded metric spaces | `TopComb.ZigzagDistance.canonical_distortion` | proved | The same for two metric spaces with bounded distances and finite-dimensional extended homology of all distance functions. |
| Corollary 6, families of diagrams | `TopComb.ZigzagDistance.distortion_mono` | proved | The Hausdorff distance between two families of diagrams, matched in each degree, does not decrease when the window [0, r] grows. |
| Equation (2) | `TopComb.ZigzagDistance.Slice.line_distance` | proved | For a line with positive slopes, the bottleneck distance between the restrictions of two modules to the part of the line in a box is at most the distance between the restrictions to the line. |
| Corollary 7 | `TopComb.ZigzagDistance.localMatching_le` | proved | For pointwise finite-dimensional d-parameter modules and a box of intervals, the matching distance of the restricted modules is at most the matching distance, over any set of lines with positive slopes. |
| Corollary 7, given diagrams | `TopComb.ZigzagDistance.localMatching_given` | proved | The same for any given interval decompositions of the restrictions to the lines, with no finiteness condition. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ZigzagDistance.zigzag_distance` | [Lean file](../../lib/TopComb/ZigzagDistance/Window.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.restrict_diagrams` | [Lean file](../../lib/TopComb/ZigzagDistance/Window.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.topological_distance` | [Lean file](../../lib/TopComb/ZigzagDistance/LevelSets.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.topological_restriction` | [Lean file](../../lib/TopComb/ZigzagDistance/LevelSets.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.bottleneck_cut` | [Lean file](../../lib/TopComb/ZigzagDistance/Restriction.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.distance_project` | [Lean file](../../lib/TopComb/ZigzagDistance/Endpoints.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.Axis.decomposition` | [Lean file](../../lib/TopComb/ZigzagDistance/Decomposition.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.Axis.exists_barcode` | [Lean file](../../lib/TopComb/ZigzagDistance/Decomposition.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.restricted` | [Lean file](../../lib/TopComb/ZigzagDistance/Window.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.Point.bar_project` | [Lean file](../../lib/TopComb/ZigzagDistance/Endpoints.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.Point.project_cost` | [Lean file](../../lib/TopComb/ZigzagDistance/Endpoints.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.matching_cut` | [Lean file](../../lib/TopComb/ZigzagDistance/Restriction.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.level_distance` | [Lean file](../../lib/TopComb/ZigzagDistance/LevelSets.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.GraphDiagrams.Network.sweep_distance` | [Lean file](../../lib/TopComb/GraphDiagrams/Theorems.lean) | [Audit](../../lib/Audit/GraphDiagrams.lean) |
| `TopComb.GraphDiagrams.Network.basepoints` | [Lean file](../../lib/TopComb/GraphDiagrams/Theorems.lean) | [Audit](../../lib/Audit/GraphDiagrams.lean) |
| `TopComb.ZigzagDistance.canonical_distance` | [Lean file](../../lib/TopComb/ZigzagDistance/Canonical.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.GraphDiagrams.Network.radial_finite` | [Lean file](../../lib/TopComb/GraphDiagrams/Theorems.lean) | [Audit](../../lib/Audit/GraphDiagrams.lean) |
| `TopComb.GraphDiagrams.Network.morse` | [Lean file](../../lib/TopComb/GraphDiagrams/Morse.lean) | [Audit](../../lib/Audit/MetricMorse.lean) |
| `TopComb.Pyramid.Graph.metric_graph` | [Lean file](../../lib/TopComb/Pyramid/Graphs.lean) | [Audit](../../lib/Audit/Pyramid.lean) |
| `TopComb.Pyramid.Graph.graph_diagrams` | [Lean file](../../lib/TopComb/Pyramid/Graphs.lean) | [Audit](../../lib/Audit/Pyramid.lean) |
| `TopComb.Pyramid.sampled_pyramid` | [Lean file](../../lib/TopComb/Pyramid/Correspondence.lean) | [Audit](../../lib/Audit/Pyramid.lean) |
| `TopComb.BandDiamonds.diamond` | [Lean file](../../lib/TopComb/BandDiamonds/Sequence.lean) | [Audit](../../lib/Audit/BandDiamonds.lean) |
| `TopComb.ThinBands.radial_vanish` | [Lean file](../../lib/TopComb/ThinBands/Network.lean) | [Audit](../../lib/Audit/ThinBands.lean) |
| `TopComb.GraphDiagrams.Network.local_mono` | [Lean file](../../lib/TopComb/GraphDiagrams/Theorems.lean) | [Audit](../../lib/Audit/GraphDiagrams.lean) |
| `TopComb.ZigzagDistance.canonical_distortion` | [Lean file](../../lib/TopComb/ZigzagDistance/Canonical.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.distortion_mono` | [Lean file](../../lib/TopComb/ZigzagDistance/Distortion.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.Slice.line_distance` | [Lean file](../../lib/TopComb/ZigzagDistance/Slices.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.localMatching_le` | [Lean file](../../lib/TopComb/ZigzagDistance/Slices.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |
| `TopComb.ZigzagDistance.localMatching_given` | [Lean file](../../lib/TopComb/ZigzagDistance/Slices.lean) | [Audit](../../lib/Audit/ZigzagDistance.lean) |

## Differences from the paper

Theorem 2 is proved for finite zigzag modules over a field with arbitrary orientations of the
arrows, including consecutive arrows in the same direction, and with real time stamps on the
vertices. The two zigzags may have different lengths. For given interval decompositions there is no
finiteness condition; the existence of diagrams uses finite-dimensional vector spaces, and for
spaces finite-dimensional homology.

A point (b, d) of a diagram is encoded by the half-open interval [b, d) in the bottleneck distance
of the library. For points of positive length the cost of a matched pair is the max-norm distance,
and an unmatched point costs half its length. Points of length zero cost nothing.

The proof of Theorem 2 treats every matching and does not use a matching that attains the bottleneck
distance. Matched pairs in which one bar misses the window are dropped.

Corollary 4 holds for every sweep of level sets and interlevel sets at chosen values whose homology
groups are finite-dimensional, with arbitrary increasing time stamps for the positions of the sweep.
Morse type is not needed. For metric graphs the finiteness is proved, as well as Morse type.

In Corollaries 5 and 6 the diagram of a distance function f is given by extended persistence in
degrees 0 and 1: the pairs consisting of the sublevel set {f ≤ t} relative to {2R − f ≤ t} for a
bound R, with the endpoints folded back to values of f. The paper states that the union of these
diagrams is equivalent to the level set zigzag diagram. The bottleneck distance is taken in each
degree separately, and the bound is proved for the extended diagrams at all real parameters, not
transported to the level set zigzag diagram.

The Mayer–Vietoris pyramid is proved at sampled parameters: for cuts at regular values, in the sense
of local product charts, with empty outer levels, the labels of the level set zigzag correspond to
the intervals of the extended persistence module restricted to the cuts, with the endpoints given by
indices of the cuts. For distance functions on metric graphs all labels have degree 0 and split into
the extended diagrams of degrees 0 and 1. The decoration of the endpoints at parameters between the
cuts is not determined.

The proof of Corollary 5 uses an interleaving of the pairs and the algebraic stability theorem of
the library in place of the stability theorem for level set zigzags of Carlsson, de Silva and
Morozov. It applies to every metric space with bounded distances and finite-dimensional extended
homology.

Metric graphs are finite connected multigraphs with edge lengths in [0, ∞). Loops, parallel edges
and edges of length zero are allowed, and base points may lie inside edges.

The local persistence distortion distance of Corollary 6 restricts the diagram at each base point to
the window [0, r], as in the proof of the paper. In Corollary 7 the matching distance is a supremum
over any set of lines with positive slopes, with the weight min_i m_i.


## Not formalized

- The identification of the extended persistence diagrams at all real parameters with the level set
  zigzag diagram in the coordinates of the critical values, which would carry Corollaries 5 and 6
  over to the level set zigzag diagrams; only the form at sampled parameters is proved.
- The stability theorem for level set zigzags, which the formal proof of Corollary 5 does not use.
- The discussion of applications in Section 1 and of generalized persistence in Section 5.

## Sources consulted

- arXiv:1903.08298v1 (full text)
