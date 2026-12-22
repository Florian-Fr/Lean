# Permutable Periodic Transformations

P. A. Smith, *Permutable Periodic Transformations*, Proceedings of the National Academy of Sciences
30(5), 105–108 (1944).

Source: doi:10.1073/pnas.30.5.105 — https://doi.org/10.1073/pnas.30.5.105

Formalized in this collection; the authors of the paper were not involved.

Smith shows that the group ℤ_p ⊕ ℤ_p cannot act freely on a mod-p homology sphere. The first
corollary on p. 107 for rank two, in simplicial homology and Čech cohomology, and a consequence for
finite abelian subgroups.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| First corollary, p. 107 (rank two, Čech version) | `TopComb.Cech.not_free_of_card_eq_prime_sq` | proved | Noncyclic group of order p² cannot act freely on a mod-p Čech cohomology sphere that is finitistic, paracompact and Hausdorff. |
| Consequence for abelian subgroups (Bredon III.8.2) | `TopComb.Cech.isCyclic_of_free` | proved | For a space which is a mod-p cohomology sphere at every prime, abelian subgroups of a freely acting finite group are cyclic. |
| First corollary, p. 107 (rank two, simplicial version) | `TopComb.Smith.not_free_of_card_eq_prime_sq` | proved | A noncyclic group of order p² acting regularly on a finite-dimensional simplicial complex that is a mod-p homology n-sphere does not act freely on its vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Cech.not_free_of_card_eq_prime_sq` | [Lean file](../../lib/TopComb/Cech/FreeActions.lean) | [Audit](../../lib/Audit/CechFreeActions.lean) |
| `TopComb.Cech.isCyclic_of_free` | [Lean file](../../lib/TopComb/Cech/FreeActions.lean) | [Audit](../../lib/Audit/CechFreeActions.lean) |
| `TopComb.Smith.not_free_of_card_eq_prime_sq` | [Lean file](../../lib/TopComb/Smith/FreeActions.lean) | [Audit](../../lib/Audit/SmithFree.lean) |

## Differences from the paper

Smith assumes a mod-p homology sphere with local hypotheses ensuring dimension drop for fixed sets,
for instance a locally Euclidean space. His first corollary rules out free elementary abelian
actions of rank greater than one. Any such group contains a rank-two subgroup. The two Lean
arguments use their own space and action hypotheses.

ℤ_p ⊕ ℤ_p is read as a noncyclic group of order p². A mod-p Čech cohomology n-sphere has Ȟⁱ(X;𝔽_p)
of rank 1 for i = 0 and i = n (rank 2 in degree 0 if n = 0) and zero otherwise; the conclusion is
that some g ≠ 1 fixes a point.


## Not formalized

- The theorem asserting that two commuting prime-period transformations with the same fixed set are
  powers of one another, the second corollary and the general local setting of p. 106.

## Sources consulted

- https://www.pnas.org/doi/pdf/10.1073/pnas.30.5.105 (pp. 106–107, Application, Theorem and first
  Corollary)
