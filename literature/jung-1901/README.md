# Ueber die kleinste Kugel, die eine räumliche Figur einschliesst.

H. W. E. Jung, *Ueber die kleinste Kugel, die eine räumliche Figur einschliesst.*, Journal für die
reine und angewandte Mathematik 123, 241–257 (1901).

Source: doi:10.1515/CRLL.1901.123.241 — https://doi.org/10.1515/CRLL.1901.123.241

Formalized in this collection; the authors of the paper were not involved.

Jung determines the least radius that suffices to enclose every set of diameter one in dimension n.
The upper bound in the concluding Satz on p. 257, for compact sets.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Unnumbered Satz, p. 257, upper bound | `TopComb.Jung.euclidean_jung` | proved-weaker | For compact A in a real inner product space of finite dimension n, Lean proves 2(n + 1)R(A)² ≤ n diam(A)². |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Jung.euclidean_jung` | [Lean file](../../lib/TopComb/Riemannian/Jung/Euclidean.lean) | [Audit](../../lib/Audit/Riemannian.lean) |

## Differences from the paper

The proof on pp. 255–257 extends the bound to arbitrary point systems with pairwise distances at
most one by finite approximation. The final statement normalizes the diameter to one. It gives the
optimal universal radius √(n/(2(n + 1))) and identifies it with the circumradius of n + 1
equidistant points.

The Lean statement assumes compactness. Taking the closure of a bounded set preserves its diameter
and circumradius in finite dimension. Scaling gives the displayed inequality, which also covers zero
diameter and dimension zero.

Pages 253–255 analyze contact points in the finite calculation and give a regular simplex attaining
the bound. The final Satz does not state a characterization of every extremal bounded set.


## Not formalized

- The regular simplex construction in general dimension, the dimension-independent limiting constant
  and the construction in the first problem on finding the smallest enclosing ball. The planar case
  is compared separately under Jung (1910).

## Sources consulted

- https://gdz.sub.uni-goettingen.de/de/id/PPN243919689_0123?tify=%7B%22pages%22%3A%5B260%2C261%5D%7D
  (journal scan, pp. 241, 252–257, concluding unnumbered Satz on p. 257)
