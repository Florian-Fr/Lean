# An extremal problem for polynomials

A. G. Babenko, *An extremal problem for polynomials*, Mathematical Notes 35(3), 181–186; Russian
original Matematicheskie Zametki 35(3), 349–356 (1984).

Source: doi:10.1007/BF01139914 — https://doi.org/10.1007/BF01139914

Formalized in this collection; the authors of the paper were not involved.

Extremal properties of periodic Chebyshev systems invariant under a cyclic translation, in
particular zero-mean trigonometric polynomials. A consequence of the main theorem: zero-mean
trigonometric polynomials of degree at most d have a root on every closed arc of normalized length
d/(d+1).

Formalization: papers/2503.19729.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Unnumbered Theorem, equation (15) (trigonometric zero-arc consequence) | `ZeroMeanRoots.theorem_2_1` | proved | Spectrum contained in {1,...,d} (hence zero mean) on circumference-one circle; root in every closed arc of length d/(d+1). Original infimum formula for measure of nonnegative set is 2π/(d+1) over zero-mean polynomials for translation-invariant Chebyshev systems. A root-free closed arc forces one sign on an open neighborhood, contradicting the lower bound applied to the opposite sign. |
| Unnumbered Theorem, zero-arc consequence (spectrum form) | `ZeroMeanRoots.trigPoly_exists_zero_arc` | proved-weaker | A stronger form of the trigonometric consequence: the frequencies may be any set S of positive integers with \|S\| ≤ d, and every such polynomial has a zero on every closed arc of length d/(d+1) of S¹ = ℝ/ℤ. Like theorem_2_1 it does not give the measure formula (15). |
| Zero-arc form for Chebyshev spaces (Theorem 4.2 of arXiv:2503.19729, attributed there to the paper) | `ZeroMeanRoots.babenko_chebyshev_volume` | proved-weaker | A (2d+1)-dimensional space W of continuous functions on S¹ containing the constants, in which every nonconstant function takes each value at most 2d times, has a closed arc of length d/(d+1) on which every f ∈ W of mean zero (arc-length measure) has a zero. Translation invariance is not assumed, and only one arc is asserted; for a translation-invariant W this gives a zero on every such arc. The printed theorem concerns the infimum of the measure of nonnegative sets for cyclically invariant Chebyshev systems, which is not stated. |
| Zero-arc form for Chebyshev spaces, any probability measure | `ZeroMeanRoots.babenko_chebyshev` | proved-weaker | The same conclusion with the mean taken for an arbitrary probability measure μ on S¹. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.theorem_2_1` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/Babenko.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.trigPoly_exists_zero_arc` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/Babenko.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.babenko_chebyshev_volume` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/Chebyshev.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.babenko_chebyshev` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/Chebyshev.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

The original theorem determines an infimum of Lebesgue measures of nonnegative sets, also for
general cyclically invariant Chebyshev systems, and an extremal functional constant e(Φ_n)=n+1
(equation (16)). The Lean result only establishes the zero-arc consequence for trigonometric
polynomials.

In ZeroMeanRoots.theorem_2_1 the circle is S¹ = ℝ/ℤ, the arcs are the images of [a, a + d/(d+1)],
and a trigonometric polynomial of degree at most d and mean zero is ∑_{k=1}^{d} (a_k sin 2πkt + b_k
cos 2πkt). All the Lean statements are proved by the topological argument of arXiv:2503.19729, not
by Babenko's method.


## Not formalized

- The measure formula (15), extremizers and sharpness, general Chebyshev systems, functional
  constant (16) and quadrature lemma are not captured by this declaration.

## Sources consulted

- https://www.mathnet.ru/eng/mzm5699 (metadata)
- https://www.mathnet.ru/links/22986daa7800e3725aba57641e0ae9b9/mzm5699.pdf (Russian original,
  unnumbered Theorem, equations (15)–(16))
- https://d-nb.info/1391003756/34 (Cantor–D'Amico–Frick–Myzelev, Theorem 2.1 and ref. 6, exact
  citation)
- https://arxiv.org/abs/2503.19729 (Introduction, Theorems 2.1 and 4.2, restatements attributed to
  the paper; reference list for title, venue, volume and pages)
