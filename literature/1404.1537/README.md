# A Rainbow Ramsey Analogue of Rado's Theorem

Jesús A. De Loera, Reuben N. La Haye, Amanda Montejano, Deborah Oliveros, Edgardo Roldán-Pensado, *A
Rainbow Ramsey Analogue of Rado's Theorem*, arXiv (2014).

Source: arXiv:1404.1537 — https://arxiv.org/abs/1404.1537

Formalized in this collection; the authors of the paper were not involved.

A rational matrix is rainbow regular if for all large k every coloring of [kn] with k color classes
of n elements has a vector in the kernel whose entries have pairwise different colors. The paper
characterizes these matrices by the rank after the deletion of two columns and by the coordinates of
the kernel vectors. Two conjectures from the literature do not hold. Applications concern flows on
graphs and Fibonacci sequences. Theorems 1.5 and 3.1, Corollaries 1.6 and 1.7, the counterexamples
to Conjectures 1.2 and 1.3, and the regularity of the Fibonacci matrices in Section 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.RainbowRado.classification` | proved | For a rational matrix the following are equivalent: it is rainbow regular; it is robustly rainbow regular; the kernel has a vector with positive integer entries and the deletion of any two columns does not change the rank; the kernel has such a vector and, for any two indices, two vectors whose coordinates at these indices are linearly independent. |
| Conjectures 1.2 and 1.3 | `TopComb.RainbowRado.counterexamples` | proved | The integer matrix with the row (1, -2, 0) is not rainbow regular. Its row is linearly independent, and its kernel has two linearly independent vectors, each with distinct positive integer entries. |
| Corollary 1.6 | `TopComb.RainbowRado.density` | proved | For a rainbow regular matrix there is C > 0 such that every coloring of the positive integers with k colors, in which each color class has upper density less than C/√k, has a rainbow vector in the kernel. |
| Corollary 1.7 | `TopComb.RainbowRado.rainbow_flow` | proved | The connected components of a finite graph are 3-edge-connected if and only if the incidence matrix of some orientation is robustly rainbow regular. |
| Corollary 1.7, flows | `TopComb.RainbowRado.kirchhoff` | proved | The positive integer vectors in the kernel of the incidence matrix are the positive integer flows. |
| Section 3, Fibonacci matrices | `TopComb.RainbowRado.fibonacci_regular` | proved | The matrices of the Fibonacci sequences with d terms are rainbow regular and robustly rainbow regular. |
| Theorem 3.1 | `TopComb.RainbowRado.fibonacci_bounds` | proved | For d > 3 the rainbow number of the Fibonacci matrix exists, and it lies between F_{d+1} and (d² - d + 1)F_{d-1}F_{d-2}. |
| Theorem 3.1, lower bound | `TopComb.RainbowRado.fib_lower` | proved | If the Fibonacci matrix with d > 3 columns is rainbow partition k-regular, then k ≥ F_{d+1}. |
| Theorem 3.1, upper bound | `TopComb.RainbowRado.fib_upper` | proved | For d > 3 the Fibonacci matrix is rainbow partition k-regular for k = (d² - d + 1)F_{d-1}F_{d-2}. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RainbowRado.classification` | [Lean file](../../lib/TopComb/RainbowRado/Classification.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.counterexamples` | [Lean file](../../lib/TopComb/RainbowRado/Counterexample.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.density` | [Lean file](../../lib/TopComb/RainbowRado/Classification.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.rainbow_flow` | [Lean file](../../lib/TopComb/RainbowRado/Flow.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.kirchhoff` | [Lean file](../../lib/TopComb/RainbowRado/Flow.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.fibonacci_regular` | [Lean file](../../lib/TopComb/RainbowRado/FibRegular.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.fibonacci_bounds` | [Lean file](../../lib/TopComb/RainbowRado/FibBounds.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.fib_lower` | [Lean file](../../lib/TopComb/RainbowRado/FibLower.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |
| `TopComb.RainbowRado.fib_upper` | [Lean file](../../lib/TopComb/RainbowRado/FibBounds.lean) | [Audit](../../lib/Audit/RainbowRado.lean) |

## Differences from the paper

In the definition of robust rainbow regularity the constant is positive, and the bound for k does
not depend on N. With a bound that may depend on N every matrix would have the property, since a
coloring of [N] has at most N nonempty color classes.

Graphs are finite and may have multiple edges and loops. That the components are 3-edge-connected
means that every nonempty edge cut has at least three edges.

In Theorem 1.5 the vectors in the kernel are counted on a two-dimensional grid of integer
combinations of two positive vectors. The paper counts lattice points of a polytope with a theorem
of Ehrhart.

For the graphs in Corollary 1.7 a nowhere-zero rational flow comes from linear algebra. The paper
cites the theorem on 6-flows.

The lower bound in Theorem 3.1 is proved with color classes of two elements. The paper uses classes
of one element and the inequality x_d ≥ F_{d+1} for rainbow solutions. The solution (2, 1, 3, 4) for
d = 4 has distinct entries and x_4 = 4 < F_5.

In the upper bound of Theorem 3.1 color classes with one element are treated separately. For d = 4
the last strict inequality in the paper is an equality in this case.


## Not formalized

- Lemma 2.1 on matrices with one row and two columns as a separate statement. It is a special case
  of Theorem 1.5.
- The second counterexample in Section 1, with three rows and five columns.
- The rainbow numbers of the equations for arithmetic progressions, the Sidon equation and the
  equation of Schur, which the paper quotes from the literature.
- The two claims in Section 3 on the vertices and the lattice points of the polytope.

## Sources consulted

- arXiv:1404.1537v2 (full text)
