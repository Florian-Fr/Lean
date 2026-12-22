# The Burnside algebra of a finite group

L. Solomon, *The Burnside algebra of a finite group*, Journal of Combinatorial Theory 2, 603–615
(1967).

Source: https://www.sciencedirect.com/science/article/pii/S0021980067800644 — https://www.sciencedirect.com/science/article/pii/S0021980067800644

Formalized in this collection; the authors of the paper were not involved.

The rational Burnside algebra is semisimple, with primitive idempotents indexed by conjugacy classes
of subgroups. Rational case of the corollary to Theorem 2, the indexing used in §4 and the cyclic
case of the expansion.

Formalization: TopComb, Burnside ring library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary to Theorem 2, p. 610 | `TopComb.BurnsideRing.isSemisimpleRing_rationalBurnside` | proved-weaker | For finite G the ring ℚ ⊗ A(G) is semisimple. |
| §4, p. 611 and Theorem 3, pp. 612–613, indexing only | `TopComb.BurnsideRing.rational_primitive_iff` | proved | The indecomposable idempotents correspond bijectively to conjugacy classes of subgroups, encoded by OrbitType. |
| Theorem 4, p. 613, restricted to cyclic H | `TopComb.BurnsideRing.rational_mark_expansion` | proved | Specialize the subgroup-lattice formula to cyclic H. For each divisor of its order there is exactly one subgroup of that order, so the interval of classes agrees with the divisor lattice. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BurnsideRing.isSemisimpleRing_rationalBurnside` | [Lean file](../../lib/TopComb/BurnsideRing/RationalIdempotents.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.BurnsideRing.rational_primitive_iff` | [Lean file](../../lib/TopComb/BurnsideRing/RationalIdempotents.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.BurnsideRing.rational_mark_expansion` | [Lean file](../../lib/TopComb/BurnsideRing/MarkExpansion.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Solomon’s Theorem 2 identifies a Möbius algebra over every field of characteristic zero or coprime
to the group order. The first two entries record rational consequences. Theorem 3 also describes a
character map.

Theorem 4 assumes that H is cyclic. Only in this case do we credit the explicit formula to this
paper. The Lean sum over all K ≤ H has coefficients |K| μ(K,H) / |N_G(H)| and is proved for
arbitrary H. This general form is due to Gluck (1981) and Yoshida (1983). The earlier change of
basis by Möbius inversion on conjugacy classes is a different formula.


## Not formalized

- The general coefficient field, the full Möbius algebra construction and the applications to
  rational characters.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/S0021980067800644 (§3, Theorem 2 and Corollary,
  pp. 609–610, §4, pp. 611–614, Theorems 3–4)
