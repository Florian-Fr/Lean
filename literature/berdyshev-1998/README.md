# The relative Jung constant in the space ℓ_∞ⁿ

S. V. Berdyshev, *The relative Jung constant in the space ℓ_∞ⁿ*, Trudy Instituta Matematiki i
Mekhaniki (Ekaterinburg) 5, 97–103 (1998).

Source: https://www.mathnet.ru/eng/timm469 — https://www.mathnet.ru/eng/timm469

Formalized in this collection; the authors of the paper were not involved.

The relative Jung constant of ℝⁿ with the maximum norm is (n−1)/n for n ≥ 2, with a description of
the extremal sets. The complete Theorem, with the value of the constant and the description of the
extremal sets, the Corollary, and Lemma 1.

Formalization: TopComb; paper package 2607.18447.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, first part | `NormedGH.isGreatest_relChebyshevRadius_div_diam` | proved | For n ≥ 2 the largest value of the ratio of the relative Chebyshev radius to the diameter, over the closed bounded convex sets in ℓ_∞ⁿ with more than one point, is (n−1)/n. In particular the supremum is attained. |
| Theorem, second part | `NormedGH.relChebyshevRadius_div_diam_eq_iff` | proved | For n ≥ 3, a closed bounded convex set M with more than one point, relative Chebyshev radius 1 and relative Chebyshev center 0 has the ratio (n−1)/n if and only if, for some signs, it contains the simplex with the vertices y₁, …, yₙ and lies in the simplex with the vertices y, y₁, …, yₙ of the paper. |
| Corollary | `NormedGH.isGreatest_relChebyshevRadius_div_chebyshevRadius` | proved | For n ≥ 2 the largest value of the ratio of the relative Chebyshev radius to the Chebyshev radius, over the same sets, is 2(n−1)/n. |
| Lemma 1 | `NormedGH.toReal_chebyshevRadius_pi` | proved | The Chebyshev radius of a bounded set in ℓ_∞ⁿ is half its diameter. |
| Theorem, second part, in terms of balls | `TopComb.diam_eq_iff_exists_simplices` | proved | The same description for closed convex sets M in the unit ball that contain 0 and lie in no smaller ball with center in M: the diameter is n/(n−1) if and only if M lies between two such simplices. |
| The larger simplex by inequalities | `TopComb.JungExtremal.mem_convexHull_insert_iff` | proved | The simplex with the vertices y, y₁, …, yₙ for the signs ε consists of the points x with εⱼxⱼ ≥ −1/(n−1) for all j and ∑ εⱼxⱼ ≤ 0. |
| Theorem, value of the constant | `NormedGH.relJungConst_pi` | proved-weaker | The relative Jung constant of ℓ_∞ⁿ, defined by sets of diameter one and centers in the convex hull, is (n−1)/n for n ≥ 2. |
| Theorem, upper bound | `TopComb.exists_mem_closure_convexHull_forall_dist_le` | proved-weaker | A nonempty set with pairwise distances at most D lies in a ball of radius (n−1)/n · D with center in the closed convex hull. |
| Theorem, lower bound | `TopComb.exists_single_dist_ge` | proved-weaker | Every point of the convex hull of the standard basis has distance at least (n−1)/n from one of the basis vectors. |
| The constant for convex sets | `NormedGH.relJungConst_eq_sSup_convex` | proved | The supremum over all sets, with centers in the convex hull, agrees with the supremum over convex sets that the paper uses. |
| Lemma 1, the Jung constant | `NormedGH.jungConst_pi` | proved-weaker | The Jung constant of ℓ_∞ⁿ is 1/2, a consequence of Lemma 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NormedGH.isGreatest_relChebyshevRadius_div_diam` | [Lean file](../../papers/2607.18447/NormedGH/JungExtremal.lean) | [Audit](../../papers/2607.18447/AuditJungExtremal.lean) |
| `NormedGH.relChebyshevRadius_div_diam_eq_iff` | [Lean file](../../papers/2607.18447/NormedGH/JungExtremal.lean) | [Audit](../../papers/2607.18447/AuditJungExtremal.lean) |
| `NormedGH.isGreatest_relChebyshevRadius_div_chebyshevRadius` | [Lean file](../../papers/2607.18447/NormedGH/JungExtremal.lean) | [Audit](../../papers/2607.18447/AuditJungExtremal.lean) |
| `NormedGH.toReal_chebyshevRadius_pi` | [Lean file](../../papers/2607.18447/NormedGH/JungExtremal.lean) | [Audit](../../papers/2607.18447/AuditJungExtremal.lean) |
| `TopComb.diam_eq_iff_exists_simplices` | [Lean file](../../lib/TopComb/Convex/EnclosingBallSupExtremal.lean) | [Audit](../../lib/Audit/EnclosingBallSupExtremal.lean) |
| `TopComb.JungExtremal.mem_convexHull_insert_iff` | [Lean file](../../lib/TopComb/Convex/EnclosingBallSupExtremal.lean) | [Audit](../../lib/Audit/EnclosingBallSupExtremal.lean) |
| `NormedGH.relJungConst_pi` | [Lean file](../../papers/2607.18447/NormedGH/JungValues.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `TopComb.exists_mem_closure_convexHull_forall_dist_le` | [Lean file](../../lib/TopComb/Convex/EnclosingBallSup.lean) | [Audit](../../lib/Audit/EnclosingBallSup.lean) |
| `TopComb.exists_single_dist_ge` | [Lean file](../../lib/TopComb/Convex/EnclosingBallSup.lean) | [Audit](../../lib/Audit/EnclosingBallSup.lean) |
| `NormedGH.relJungConst_eq_sSup_convex` | [Lean file](../../papers/2607.18447/NormedGH/Jung.lean) | [Audit](../../papers/2607.18447/Audit.lean) |
| `NormedGH.jungConst_pi` | [Lean file](../../papers/2607.18447/NormedGH/Jung.lean) | [Audit](../../papers/2607.18447/Audit.lean) |

## Differences from the paper

The Theorem is not numbered in the paper.

The library theorems on enclosing balls and the paper package 2607.18447 use all bounded sets, with
centers in the convex hull; the statements for this paper use closed bounded convex sets with more
than one point, as printed.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Trudy Instituta Matematiki i Mekhaniki UrO RAN 5 (1998), 97–103 (Russian original, complete)
