# Consensus-halving via theorems of Borsuk-Ulam and Tucker

F. W. Simmons, F. E. Su, *Consensus-halving via theorems of Borsuk-Ulam and Tucker*, Mathematical
Social Sciences 45, 15–25 (2003).

Source: doi:10.1016/S0165-4896(02)00087-2 — https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Consensus-halving-via-theorems.pdf

Formalized in this collection; the authors of the paper were not involved.

At most n parallel cuts suffice to divide an object into two portions that n people value equally.
The exact existence part of Theorem 1, with a precise continuity convention.

Formalization: TopComb, fair division library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 17, valuation form | `TopComb.FairDivision.consensus_halving` | proved | For n real-valued set functions that are continuous in the sense below, at most n cuts along a measurable height with null levels give two portions with equal values for every participant. |
| Theorem 1, finite positive measures | `TopComb.FairDivision.consensus_halving_measures` | proved | Finite measures absolutely continuous with respect to the reference measure have the required continuity. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FairDivision.consensus_halving` | [Lean file](../../lib/TopComb/FairDivision/ConsensusHalving.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.consensus_halving_measures` | [Lean file](../../lib/TopComb/FairDivision/ConsensusHalving.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Pages 16–17 allow signed values on a bounded measurable object in the plane or in three-space, use
absolute continuity with respect to Lebesgue measure, and explicitly dispense with additivity. In
Lean an affine height recovers the parallel cuts. The null-level condition accounts for the cutting
planes.

For a nonadditive valuation Lean requires convergence of values under almost-everywhere convergence
of indicators of measurable sets. On a finite reference space continuity in symmetric-difference
measure suffices. The article gives no such sequential definition. Vanishing on null sets alone
would not justify this inference for arbitrary set functions.


## Not formalized

- The constructive approximation algorithm and its analysis.

## Sources consulted

- https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Consensus-halving-via-theorems.pdf
  (§3, pp. 16–17, Theorem 1 and discussion of additivity)
