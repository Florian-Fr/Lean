# Simplifying inclusion-exclusion formulas

Xavier Goaoc, Jiří Matoušek, Pavel Paták, Zuzana Safernová, Martin Tancer, *Simplifying
inclusion-exclusion formulas*, arXiv (2012).

Source: arXiv:1207.2591 — https://arxiv.org/abs/1207.2591

Formalized in this collection; the authors of the paper were not involved.

For n sets whose Venn diagram has m nonempty regions there is an inclusion-exclusion formula with
coefficients 1 and −1 and with m^(O(ln² n)) terms. In the other direction, for every ε > 0 there are
families with arbitrarily large m for which the absolute values of the coefficients of every
inclusion-exclusion formula have a sum of at least m^(2 − ε). Theorem 1.1 with its bounds for the
number of terms and for the number of operations, Theorem 1.2 and Lemma 2.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.ShortIE.short_formula` | proved | For n measurable sets with m ≥ 2 nonempty regions the constructed coefficients give an inclusion-exclusion formula for all finite measures. The nonzero coefficients are 1 or −1, and their number is at most the sum of the binomial coefficients of n over 1, …, D, which is at most m^(160 ln² n). |
| Theorem 1.1, one region | `TopComb.ShortIE.single_region` | proved | If only one region is nonempty, a single term with coefficient 1 is enough. |
| Theorem 1.1, the formula | `TopComb.ShortIE.coeff_valid` | proved | The constructed coefficients satisfy the linear equations of the Venn diagram. |
| Theorem 1.1, size of the intersections | `TopComb.ShortIE.best_bound` | proved | The construction uses intersections of at most D sets. |
| Theorem 1.1, number of terms | `TopComb.ShortIE.output_bound` | proved | The number of terms is at most the sum of the binomial coefficients of n over 1, …, D. |
| Theorem 1.1, computation | `TopComb.ShortIE.compute_eq` | proved | The deterministic procedure, applied to the list of the nonempty regions, returns the index sets with nonzero coefficients. |
| Theorem 1.1, number of operations | `TopComb.ShortIE.computation_bound` | proved | The number of operations that is charged in this procedure is at most 16384 · m^(1120 ln² n). |
| Lemma 2.1 | `TopComb.ShortIE.formula_iff` | proved | A vector of coefficients gives a formula for all finite measures if and only if, for every nonempty region, the coefficients of the index sets contained in the index set of this region have the sum 1. |
| Theorem 1.2 | `TopComb.ShortIE.large_norm` | proved | For every ε > 0 and every M there is a finite family of different sets with m ≥ M nonempty regions such that the absolute values of the coefficients of every inclusion-exclusion formula have a sum of at least m^(2 − ε). |
| Theorem 1.2, lattices | `TopComb.ShortIE.lattice_bound` | proved | For the principal filters of the elements different from 0 in a finite lattice, every formula has a sum of absolute values of at least \|μ(0, 1)\|, where μ is the Möbius function. |
| Theorem 1.2, number of subspaces | `TopComb.ShortIE.count_upper` | proved | A vector space of dimension 2k over the field with two elements has at most 2^(k² + 2k) subspaces. |
| Theorem 1.2, number of regions | `TopComb.ShortIE.regions_bounds` | proved | The family of the principal filters in this subspace lattice has at least k and at most 2^(k² + 2k) nonempty regions. |
| Theorem 1.2, sum of the coefficients | `TopComb.ShortIE.forced` | proved | For k ≥ 1 the absolute values of the coefficients of every formula for this family have a sum of at least 2^(k(2k − 1)). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ShortIE.short_formula` | [Lean file](../../lib/TopComb/ShortIE/Upper.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.single_region` | [Lean file](../../lib/TopComb/ShortIE/Upper.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.coeff_valid` | [Lean file](../../lib/TopComb/ShortIE/Coefficients.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.best_bound` | [Lean file](../../lib/TopComb/ShortIE/Best.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.output_bound` | [Lean file](../../lib/TopComb/ShortIE/Support.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.compute_eq` | [Lean file](../../lib/TopComb/ShortIE/Cost.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.computation_bound` | [Lean file](../../lib/TopComb/ShortIE/Upper.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.formula_iff` | [Lean file](../../lib/TopComb/ShortIE/Measures.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.large_norm` | [Lean file](../../lib/TopComb/ShortIE/Lower.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.lattice_bound` | [Lean file](../../lib/TopComb/ShortIE/Lattice.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.count_upper` | [Lean file](../../lib/TopComb/ShortIE/Subspaces.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.regions_bounds` | [Lean file](../../lib/TopComb/ShortIE/Lower.lean) | [Audit](../../lib/Audit/ShortIE.lean) |
| `TopComb.ShortIE.forced` | [Lean file](../../lib/TopComb/ShortIE/Lower.lean) | [Audit](../../lib/Audit/ShortIE.lean) |

## Differences from the paper

Theorem 1.1 is stated for m ≥ 2, as in the proof in the paper. The expression D contains n / ln m
and is not defined for m = 1. This case is a separate statement.

The formula in Theorem 1.1 comes from another construction. The formal proof chooses blocks of
indices one after the other. Each block meets every remaining large region in at least one and at
most ⌈2e ln m⌉ indices, and the largest size of a remaining region decreases by a factor of at least
e. The paper takes the smallest elements of the regions in a random linear order and uses abstract
tubes.

The choice of the blocks is deterministic, with a potential function in place of a random choice.
The paper has a randomized algorithm and a bound for its expected running time.

The number of operations is counted by charges that are written into the procedure, with arithmetic
operations on rational numbers and scans of bit vectors at unit cost. It is not derived from a
machine model.

In Theorem 1.2 the field has two elements and the dimension grows. The paper fixes the dimension and
lets the size of the field grow.

In the examples for Theorem 1.2 the sets are indexed by all nonzero subspaces. The paper uses the
subspaces of dimension one. Only the sum of the coefficients of the intersections that consist of
the whole space is estimated, by Möbius inversion.


## Not formalized

- Corollary 2.4: for every finite family there is a unique vector of coefficients that is supported
  on the index sets of the nonempty regions, and its entries are integers.
- Proposition 2.9 and Lemma 3.1 on abstract tubes, and Lemmas 3.2 to 3.4 on random linear orders.
- Lemma 4.1, that the vector supported on the index sets of the nonempty regions has the least sum
  of absolute values for the families from atomistic lattices, and the exact coefficients in Lemma
  4.4.
- The examples with exponentially large coefficients and with a unique formula.
- The running time of the randomized algorithm in the paper.

## Sources consulted

- arXiv:1207.2591v2 (full text)
