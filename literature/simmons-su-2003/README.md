# Consensus-halving via theorems of Borsuk-Ulam and Tucker

F. W. Simmons, F. E. Su, *Consensus-halving via theorems of Borsuk-Ulam and Tucker*, Mathematical
Social Sciences 45, 15–25 (2003).

Source: doi:10.1016/S0165-4896(02)00087-2 — https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Consensus-halving-via-theorems.pdf

Formalized in this collection; the authors of the paper were not involved.

An object can be divided by at most n parallel cuts into two portions that n people value equally,
and n cuts are necessary in general; 2n explorers of n types can be split into two teams that both
prefer their part of a territory. Theorem 1 with signed measures, valuations that are not additive
and the necessity of n cuts; Theorem 2; approximate halving from a Tucker-type lemma on a finite
grid.

Formalization: TopComb, fair division library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, p. 17, valuations that need not be additive | `TopComb.FairDivision.consensus_halving` | proved | For n real-valued set functions that are continuous in the sense below, at most n cuts along a measurable height with null levels give two portions with equal values for every participant. |
| Theorem 1, finite positive measures | `TopComb.FairDivision.consensus_halving_measures` | proved | Finite measures absolutely continuous with respect to the reference measure have the required continuity. |
| Tucker’s lemma, p. 18, on the grid of the crosspolytope | `TopComb.FairDivision.exists_complementary_crossGrid` | proved | If the integer points z ∈ ℤ^{n+1} with ∑ \|z i\| = M ≥ 1 have antipodal labels ±1, …, ±n, then two of them with opposite labels differ by at most one in every coordinate. |
| Approximate consensus halving, general valuations | `TopComb.FairDivision.exists_crossGrid_forall_abs_le` | proved | If each participant’s excess of one portion over the other is odd and changes by at most 2 ε between neighboring grid points, then at some grid point all excesses are at most ε. |
| Approximate consensus halving on [0, 1] | `TopComb.FairDivision.exists_approx_halving` | proved | For n functions that change by at most ε/(n + 1) on intervals of length (n + 1)/M there is a halving up to ε with n cuts at multiples of 1/M. |
| Theorem 1, p. 17, signed measures (p. 16) | `TopComb.FairDivision.consensus_halving_signedMeasures` | proved | For n finite signed measures that are absolutely continuous with respect to a measure with null level sets of a height, at most n level cuts give two portions of equal value for every measure. |
| Theorem 1, the number of cuts is best possible | `TopComb.FairDivision.exists_measures_card_le_of_halving` | proved | For the uniform distributions on n disjoint intervals of the line, every division for which both portions have a positive share of each measure has at least n cuts. |
| Theorem 2 (Team-Splitting), p. 23 | `TopComb.FairDivision.team_splitting` | proved | For 2n people, two of each of n types, there are at most n level cuts into two portions and an assignment of one person of each type to each portion, such that everybody values the assigned portion at least as much as the other. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FairDivision.consensus_halving` | [Lean file](../../lib/TopComb/FairDivision/ConsensusHalving.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.consensus_halving_measures` | [Lean file](../../lib/TopComb/FairDivision/ConsensusHalving.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.exists_complementary_crossGrid` | [Lean file](../../lib/TopComb/FairDivision/HalvingSearch.lean) | [Audit](../../lib/Audit/HalvingSearch.lean) |
| `TopComb.FairDivision.exists_crossGrid_forall_abs_le` | [Lean file](../../lib/TopComb/FairDivision/HalvingSearch.lean) | [Audit](../../lib/Audit/HalvingSearch.lean) |
| `TopComb.FairDivision.exists_approx_halving` | [Lean file](../../lib/TopComb/FairDivision/HalvingSearch.lean) | [Audit](../../lib/Audit/HalvingSearch.lean) |
| `TopComb.FairDivision.consensus_halving_signedMeasures` | [Lean file](../../lib/TopComb/FairDivision/TeamSplitting.lean) | [Audit](../../lib/Audit/TeamSplitting.lean) |
| `TopComb.FairDivision.exists_measures_card_le_of_halving` | [Lean file](../../lib/TopComb/FairDivision/TeamSplitting.lean) | [Audit](../../lib/Audit/TeamSplitting.lean) |
| `TopComb.FairDivision.team_splitting` | [Lean file](../../lib/TopComb/FairDivision/TeamSplitting.lean) | [Audit](../../lib/Audit/TeamSplitting.lean) |

## Differences from the paper

The object is a measurable space with a real-valued height, and the parallel cuts are level sets of
the height; the level sets are null sets.

The paper notes on p. 17 that additivity of the valuations is not needed. For a valuation that is
not additive, Lean requires convergence of the values under almost-everywhere convergence of
indicators of measurable sets; finite signed measures with the absolute continuity of the paper
satisfy this.

The approximate statements use the integer points of a crosspolytope in place of a symmetric
triangulation, and the lemma on labels is proved with the Borsuk–Ulam theorem. They state the
existence of an approximate halving among finitely many divisions.


## Not formalized

- The path-following algorithm of pp. 19–21 as a procedure. The paper also describes the search
  through all divisions of a fine grid (pp. 17–18), whose success is the approximate statement
  above.

## Sources consulted

- https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Consensus-halving-via-theorems.pdf
  (article, pp. 15–25)
