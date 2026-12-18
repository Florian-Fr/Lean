# Stability of the fixed-point property

Victor Klee, *Stability of the fixed-point property*, Colloquium Mathematicum 8(1), 43–46 (1961).

Source: doi:10.4064/cm-8-1-43-46 — https://doi.org/10.4064/cm-8-1-43-46

Formalized in this collection; the authors of the paper were not involved.

Klee shows that the fixed-point property of compact absolute retracts is stable: a nearly continuous
self-map has a nearly invariant point. Theorem 3, for ε-continuous self-maps of compact convex
subsets of real normed spaces, also with the endpoint bound ε′ = ε.

Formalization: Paper package 2512.14934.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `OptimalBrouwer.klee_theorem` | proved | Printed (p. 44): C a compact convex subset of a normed linear space, φ an ε-continuous mapping of C into C, ε′ > ε; then some point of C is ε′-invariant. Lean: nonempty compact convex C in a real normed space, f : C → C with every point having a neighbourhood whose image has diameter ≤ ε (ε ≥ 0), gives x with ‖x − f(x)‖ ≤ ε′. |
| Theorem 3 (stronger bound) | `OptimalBrouwer.klee_theorem_le` | proved | The conclusion also holds for ε′=ε. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `OptimalBrouwer.klee_theorem` | [Lean file](../../papers/2512.14934/OptimalBrouwer/Klee.lean) | [Audit](../../papers/2512.14934/Audit.lean) |
| `OptimalBrouwer.klee_theorem_le` | [Lean file](../../papers/2512.14934/OptimalBrouwer/Klee.lean) | [Audit](../../papers/2512.14934/Audit.lean) |

## Differences from the paper

Lean explicitly assumes nonemptiness and real scalars, ε≥0; source permits ε>0. Exact endpoint is a
strengthening.

The proof applies Schauder’s fixed point theorem to a continuous approximation of f, where the paper
uses Brouwer’s theorem on a polyhedron (Propositions 1 and 2).


## Not formalized

- Propositions 1, 2, 4 and 5, Theorem 6 (compact metric absolute retracts have the proximate
  fixed-point property), the plane continuum with the fixed-point property but without the proximate
  fixed-point property, and Theorem 7 are not mapped.

## Sources consulted

- https://geodesic.mathdoc.fr/articles/10.4064/cm-8-1-43-46/
- https://bibliotekanauki.pl/articles/967759.pdf (scan of pp. 43–46: definitions, Propositions 1–2,
  Theorem 3 on p. 44, Propositions 4–5 and Theorem 6 on p. 45)
- https://arxiv.org/pdf/2512.14934 (Introduction, statement of Klee Theorem 3)
