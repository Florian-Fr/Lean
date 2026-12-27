# Strong invariants and Tverberg numbers in convexity spaces

Minho Cho, Andreas F. Holmsen, Attila Jung, Hong Liu, *Strong invariants and Tverberg numbers in
convexity spaces*, preprint (2026).

Source: arXiv:2607.29403 — https://arxiv.org/abs/2607.29403

Formalized in this collection; the authors of the paper were not involved.

The strong versions of the Helly, Carathéodory and Radon numbers of a convexity space agree with the
VC dimension of the convex sets, up to a shift by one for the Radon number. For separable spaces the
Tverberg numbers are bounded linearly in the number of parts. The main theorems of Sections 1, 3, 4
and 5.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.4 | `TopComb.AbstractConvexity.strongInvariants_tfae` | proved | Ten equivalent conditions, among them the bound d for the VC dimension of the convex sets, for the strong Helly number and for the strong Carathéodory number, and the bound d + 1 for the strong Radon number. |
| Theorem 1.1 | `TopComb.AbstractConvexity.strongInvariants_eq` | proved | The strong Helly number, the strong Carathéodory number, the comatching number and the strong Radon number minus one are equal to the VC dimension of the convex sets. |
| Theorem 3.7 | `TopComb.AbstractConvexity.VCDimLE.partitionBound` | proved | The bound of Jamison: if the convex sets have VC dimension at most d, any d(t - 1) + 1 points have a Tverberg partition into t parts. |
| Theorem 3.10 | `TopComb.AbstractConvexity.breadth_eq_max` | proved | The breadth is the maximum of 1 and the comatching number with intersection. |
| Theorem 3.11 | `TopComb.AbstractConvexity.helly_parameters_le` | proved | Inequalities between the Helly number, its colorful, strong and strong colorful versions, and the breadth. |
| Theorem 3.12 | `TopComb.AbstractConvexity.helly_parameters_eq` | proved | If the breadth is smaller than the strong Helly number, the four Helly numbers are equal. |
| Theorem 3.13 | `TopComb.AbstractConvexity.VCDimLE.exists_transversal_iInter_hull_subset` | proved | A strong colorful Carathéodory theorem: the hull of some transversal of d + 1 sets contains the intersection of their hulls. |
| Theorem 1.2 = Theorem 3.14 | `TopComb.AbstractConvexity.VCDimLE.exists_disjoint_transversals` | proved | A colorful Tverberg theorem: d + 1 disjoint sets of at least d(t - 1) + 1 points have t disjoint transversals whose hulls have a common point. |
| Theorem 3.15 | `TopComb.AbstractConvexity.exists_transversal_iInter_hull_subset_of_hull_eq_univ` | proved | The strong colorful Carathéodory theorem for d sets, if any d points in convex position have the hull X. |
| Theorem 3.16 | `TopComb.AbstractConvexity.exists_disjoint_transversals_of_hull_eq_univ` | proved | The colorful Tverberg theorem for d ≥ 2 sets of at least (d - 1)(r - 1) + 1 points, under the same condition. |
| Lemma 5.1 | `TopComb.AbstractConvexity.HellyBound.exists_centerpoint` | proved | For Helly number at most h and n points there is a point such that every halfspace that contains it contains at least n/h of the points. |
| Lemma 5.2 | `TopComb.Piercing.exists_pairwise_disjoint_epsNets` | proved | A large set with a set system of VC dimension at most d contains many pairwise disjoint ε-nets. |
| Theorem 1.3 = Theorem 5.3 | `TopComb.AbstractConvexity.IsSeparable.partitionBound` | proved | For Helly number at most h and halfspaces of VC dimension at most d, any 2⌈32 d h log₂(2h)⌉ t points of a separable space have a Tverberg partition into t parts. |
| Corollary 5.4 | `TopComb.AbstractConvexity.IsSeparable.partitionBound_of_radonNumber_le` | proved | For Radon number at most r, any 2⌈32 (r - 1)² log₂(2(r - 1))⌉ t points of a separable space have a Tverberg partition into t parts. |
| Section 1, box convexity | `TopComb.AbstractConvexity.partitionNumber_boxConvexity_le` | proved | The Tverberg numbers of axis-parallel boxes are at most 256 r t in every dimension, where r is the Radon number. |
| Section 4 | `TopComb.AbstractConvexity.exists_radonNumber_eq_four` | proved | For every t ≥ 3 there is a convexity space with at most 11 t⁴ points, Radon number 4 and t-th Tverberg number at least 3t - 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AbstractConvexity.strongInvariants_tfae` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongHelly.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.strongInvariants_eq` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongHelly.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.VCDimLE.partitionBound` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongHelly.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.breadth_eq_max` | [Lean file](../../lib/TopComb/AbstractConvexity/Breadth.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.helly_parameters_le` | [Lean file](../../lib/TopComb/AbstractConvexity/Breadth.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.helly_parameters_eq` | [Lean file](../../lib/TopComb/AbstractConvexity/Breadth.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.VCDimLE.exists_transversal_iInter_hull_subset` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongColorful.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.VCDimLE.exists_disjoint_transversals` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongColorful.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.exists_transversal_iInter_hull_subset_of_hull_eq_univ` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongColorful.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.exists_disjoint_transversals_of_hull_eq_univ` | [Lean file](../../lib/TopComb/AbstractConvexity/StrongColorful.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.HellyBound.exists_centerpoint` | [Lean file](../../lib/TopComb/AbstractConvexity/SeparableTverberg.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.Piercing.exists_pairwise_disjoint_epsNets` | [Lean file](../../lib/TopComb/Piercing/ManyNets.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.IsSeparable.partitionBound` | [Lean file](../../lib/TopComb/AbstractConvexity/SeparableTverberg.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.IsSeparable.partitionBound_of_radonNumber_le` | [Lean file](../../lib/TopComb/AbstractConvexity/SeparableTverberg.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.partitionNumber_boxConvexity_le` | [Lean file](../../lib/TopComb/AbstractConvexity/BoxTverberg.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |
| `TopComb.AbstractConvexity.exists_radonNumber_eq_four` | [Lean file](../../lib/TopComb/AbstractConvexity/TverbergCounterexampleRadon.lean) | [Audit](../../lib/Audit/StrongInvariants.lean) |

## Differences from the paper

Theorem 5.3 has log(2h) in place of log h, which covers the case h = 1.

Theorem 3.10 has the maximum with 1, for the space whose only convex sets are ∅ and X.

Theorem 3.16 has the assumption d ≥ 2.

The constants are explicit, and points may coincide in the bounds for Tverberg numbers.


## Not formalized

- The duality of finite convexity spaces: Claims 2.1–2.6 and Theorem 3.6.
- Claims 3.19 and 3.20 on other versions of the Radon number.
- Appendix A on selection lemmas, weak ε-nets and a (p, q)-theorem for separable spaces.
- The examples in Sections 1 and 3, apart from box convexity.

## Sources consulted

- arXiv:2607.29403v1 (full text)
