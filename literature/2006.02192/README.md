# A cap covering theorem

Alexandr Polyanskii, *A cap covering theorem*, Combinatorica 41 (2021), 695–702.

Source: arXiv:2006.02192 — https://arxiv.org/abs/2006.02192

Formalized in this collection; the authors of the paper were not involved.

A family of spherical caps is non-separable if no great sphere that avoids all caps has caps on both
sides. The paper shows that a finite non-separable family of caps with angular radii of sum less
than π/2 is covered by one cap whose radius is this sum. This is the spherical analog of a theorem
of Goodman and Goodman on disks. A dual statement on zones around great spheres is proved as well.
Theorems 2 and 5, Lemma 6, and the estimate of Lemma 4 for caps.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.CapCovering.cover` | proved | A finite non-separable family of closed spherical caps with angular radii of sum less than π/2 is covered by one cap whose radius is the sum. |
| Theorem 5 | `TopComb.CapCovering.zones` | proved | Let the half-widths of finitely many zones have a sum less than π/2. If the complement of the zones has at most one pair of antipodal components, then the zones lie in one zone whose width is the sum of the widths. |
| Section 2, duality of caps and zones | `TopComb.CapCovering.zone_iff` | proved | On a sphere of dimension at least one the points orthogonal to some point of a cap form the zone around the dual great sphere whose half-width is the radius of the cap. |
| Lemma 4, for one cap | `TopComb.CapCovering.angle_of_large_sum` | proved | If w has norm at least sin b and w − (sin a)c has norm at most sin(b − a) for a unit vector c, then the angle between w and c is at most b − a. |
| Lemma 6 (Bang) | `TopComb.CapCovering.margin` | proved | If a point has the largest norm among its translates by the differences of signed sums, then it lies on the required side of each plank. |
| Section 2, equations (3) and (4) | `TopComb.CapCovering.farthest` | proved | If only the vectors w and −w of a finite set can give the largest translate inside the unit ball, then the translate by w is the largest one on the segment of the ball cut off by w. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CapCovering.cover` | [Lean file](../../lib/TopComb/CapCovering/Cover.lean) | [Audit](../../lib/Audit/CapCovering.lean) |
| `TopComb.CapCovering.zones` | [Lean file](../../lib/TopComb/CapCovering/Zones.lean) | [Audit](../../lib/Audit/CapCovering.lean) |
| `TopComb.CapCovering.zone_iff` | [Lean file](../../lib/TopComb/CapCovering/Zones.lean) | [Audit](../../lib/Audit/CapCovering.lean) |
| `TopComb.CapCovering.angle_of_large_sum` | [Lean file](../../lib/TopComb/CapCovering/Geometry.lean) | [Audit](../../lib/Audit/CapCovering.lean) |
| `TopComb.CapCovering.margin` | [Lean file](../../lib/TopComb/CapCovering/Signed.lean) | [Audit](../../lib/Audit/CapCovering.lean) |
| `TopComb.CapCovering.farthest` | [Lean file](../../lib/TopComb/CapCovering/Farthest.lean) | [Audit](../../lib/Audit/CapCovering.lean) |

## Differences from the paper

Theorem 2 is proved directly for caps, and Theorem 5 is deduced from it. The paper proves Theorem 5
first and deduces Theorem 2. It remarks that Theorem 2 also implies Theorem 5.

Radii equal to zero and the empty family are allowed. The case of zero radii follows from the case
of positive radii by compactness.

Lemma 4 is formalized as an estimate for the angle between the sum and the center of one cap, for a
total radius less than π/2. The paper states it for zones and a total of at most π/2. For the total
π/2 the covering zone is the whole sphere.

Theorem 5 is stated for spheres of dimension at least one. The condition on the components says that
any two points of the complement lie in the same component, up to a change of one point to its
antipode.

The existence of a point outside the zones in Theorem 5 comes from the theorem of Jiang and
Polyanskii (Theorem 3), which is a theorem of the library.


## Not formalized

- Theorem 1 on disks in the plane, which the paper cites as background.
- The remark on multiplanks and Conjectures 7 and 8 in Section 3.

## Sources consulted

- arXiv:2006.02192v2 (full text)
