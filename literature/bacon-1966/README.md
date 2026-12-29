# Equivalent formulations of the Borsuk–Ulam theorem

Philip Bacon, *Equivalent formulations of the Borsuk–Ulam theorem*, Canad. J. Math. 18 (1966),
492–502.

Source: doi:10.4153/CJM-1966-049-9 — https://doi.org/10.4153/CJM-1966-049-9

Formalized in this collection; the authors of the paper were not involved.

For a normal space with a continuous involution, fifteen properties are equivalent. They generalize
the theorems of Borsuk and Ulam and of Lusternik and Schnirelmann, and related theorems on coverings
and maps of spheres. The main theorem (2.23) with all fifteen properties, and the implications
(2.1)–(2.22) as separate theorems with their own hypotheses.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| (2.23) | `TopComb.InvolutionCovers.tfae` | proved | For a normal space X with a continuous involution, which may have fixed points, and for n ≥ 0 the fifteen properties Cₙ, Oₙ, Yₙ, Aₙ, Lₙ, Fₙ, Pₙ, Rₙ, Vₙ, Tₙ, Hₙ, Jₙ, Zₙ, Eₙ, Bₙ of the paper are equivalent. |
| (2.1) | `TopComb.InvolutionCovers.ClosedSeveredBound.openSeveredBound` | proved | Cₙ implies Oₙ for a normal space X. |
| (2.2) | `TopComb.InvolutionCovers.HasHalvings.of_succ` | proved | Yₙ₊₁ implies Yₙ, stated for closed invariant subsets of X. |
| (2.3) | `TopComb.InvolutionCovers.OpenSeveredBound.hasHalvings` | proved | Oₙ implies Yₙ for a normal space X. |
| (2.4) | `TopComb.InvolutionCovers.HasHalvings.complementaryPoint` | proved | Yₙ implies Aₙ for every space X with a continuous involution. |
| (2.5) | `TopComb.InvolutionCovers.ComplementaryPoint.noSmallCover` | proved | Aₙ implies Lₙ for every space X with a continuous involution. |
| (2.6) | `TopComb.InvolutionCovers.NoSmallCover.closedSeveredBound` | proved | Lₙ implies Cₙ for a normal space X. |
| (2.7) | `TopComb.InvolutionCovers.HasHalvings.alternatingCover` | proved | Yₙ implies Fₙ for every space X with a continuous involution. |
| (2.8) | `TopComb.InvolutionCovers.AlternatingCover.noSmallCover` | proved | Fₙ implies Lₙ for every space X with a continuous involution. |
| (2.9) | `TopComb.InvolutionCovers.HasHalvings.alternatingHalfCover` | proved | Yₙ implies Pₙ for every space X with a continuous involution. The printed statement of (2.9) names Fₙ as its conclusion. The printed proof is for Pₙ, and Fₙ is (2.7). |
| (2.10) | `TopComb.InvolutionCovers.AlternatingHalfCover.alternatingPairs` | proved | Pₙ implies Rₙ for every space X with a continuous involution. |
| (2.11) | `TopComb.InvolutionCovers.AlternatingPairs.alternatingHalfCover` | proved | Rₙ implies Pₙ for every space X with a continuous involution. |
| (2.12) | `TopComb.InvolutionCovers.AlternatingHalfCover.halfCoverPoint` | proved | Pₙ implies Vₙ for every space X with a continuous involution. |
| (2.13) | `TopComb.InvolutionCovers.HalfCoverPoint.signedCoverPoint` | proved | Vₙ implies Tₙ for every space X with a continuous involution. |
| (2.14) | `TopComb.InvolutionCovers.SignedCoverPoint.halfCoverPoint` | proved | Tₙ implies Vₙ for every space X with a continuous involution. |
| (2.15) | `TopComb.InvolutionCovers.HalfCoverPoint.closedSeveredBound` | proved | Vₙ implies Cₙ for every space X with a continuous involution. |
| (2.16) | `TopComb.InvolutionCovers.AlternatingHalfCover.closedSeveredIntersection` | proved | Pₙ implies Hₙ for every space X with a continuous involution. |
| (2.17) | `TopComb.InvolutionCovers.ClosedSeveredIntersection.openSeveredIntersection` | proved | Hₙ implies Jₙ for a normal space X. |
| (2.18) | `TopComb.InvolutionCovers.OpenSeveredIntersection.openSeveredBound` | proved | Jₙ implies Oₙ for every space X with a continuous involution. |
| (2.19) | `TopComb.InvolutionCovers.OpenSeveredBound.noMapToSphere` | proved | Oₙ implies Zₙ for every space X with a continuous involution. |
| (2.20) | `TopComb.InvolutionCovers.NoMapToSphere.oddMapsVanish` | proved | Zₙ implies Eₙ for every space X with a continuous involution. |
| (2.21) | `TopComb.InvolutionCovers.OddMapsVanish.antipodesIdentified` | proved | Eₙ implies Bₙ for every space X with a continuous involution. |
| (2.22) | `TopComb.InvolutionCovers.AntipodesIdentified.closedSeveredBound` | proved | Bₙ implies Cₙ for a normal space X. |
| Yₙ for subspaces | `TopComb.InvolutionCovers.hasHalvings_image_iff` | proved | The formal property Yₙ is defined for subsets of X. For a closed invariant subset it agrees with the property Yₙ of the subspace, which the paper uses in the recursive definition. |
| Borsuk–Ulam theorem as Bₙ | `TopComb.InvolutionCovers.antipodesIdentified_of_map` | proved | If there is an equivariant map from the sphere Sⁿ to X, then Bₙ holds for X. For X = Sⁿ this is the theorem of Borsuk and Ulam. |
| Cₙ for the sphere | `TopComb.InvolutionCovers.closedSeveredBound_sphere` | proved | The sphere Sⁿ is not covered by fewer than n + 1 closed severed sets. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.InvolutionCovers.tfae` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.ClosedSeveredBound.openSeveredBound` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.HasHalvings.of_succ` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.OpenSeveredBound.hasHalvings` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.HasHalvings.complementaryPoint` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.ComplementaryPoint.noSmallCover` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.NoSmallCover.closedSeveredBound` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.HasHalvings.alternatingCover` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.AlternatingCover.noSmallCover` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.HasHalvings.alternatingHalfCover` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.AlternatingHalfCover.alternatingPairs` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.AlternatingPairs.alternatingHalfCover` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.AlternatingHalfCover.halfCoverPoint` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.HalfCoverPoint.signedCoverPoint` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.SignedCoverPoint.halfCoverPoint` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.HalfCoverPoint.closedSeveredBound` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.AlternatingHalfCover.closedSeveredIntersection` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.ClosedSeveredIntersection.openSeveredIntersection` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.OpenSeveredIntersection.openSeveredBound` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.OpenSeveredBound.noMapToSphere` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.NoMapToSphere.oddMapsVanish` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.OddMapsVanish.antipodesIdentified` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.AntipodesIdentified.closedSeveredBound` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.hasHalvings_image_iff` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Defs.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.antipodesIdentified_of_map` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |
| `TopComb.InvolutionCovers.closedSeveredBound_sphere` | [Lean file](../../lib/TopComb/Index/InvolutionCovers/Equivalences.lean) | [Audit](../../lib/Audit/InvolutionCovers.lean) |

## Differences from the paper

Normality is assumed only for (2.1), (2.3), (2.6), (2.17), (2.22) and (2.23), as in the paper.

The indices start at 0, and the image of a set under the involution is written as its preimage. The
property Yₙ is defined for subsets of the space instead of subspaces.

The finite covers in Hₙ and Jₙ are finite sets of sets. In the other properties they are finite
families, in which sets can be repeated.

The paper proves some of the implications by induction over all spaces with an involution. The Lean
proofs use induction over closed invariant subsets of one space.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Printed paper (full text, pp. 492–502)
