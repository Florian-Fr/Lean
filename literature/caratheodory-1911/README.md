# Über den Variabilitätsbereich der Fourier’schen Konstanten von positiven harmonischen Funktionen

C. Carathéodory, *Über den Variabilitätsbereich der Fourier’schen Konstanten von positiven
harmonischen Funktionen*, Rendiconti del Circolo Matematico di Palermo 32, 193–217 (1911).

Source: doi:10.1007/BF03014795 — https://zenodo.org/records/1428450

Formalized in this collection; the authors of the paper were not involved.

The boundary of the trigonometric moment body consists precisely of the barycenters of at most n
points of the curve. §12(b)–(d) on boundary points and uniqueness for finitely supported
probabilities.

Formalization: ZeroMeanRoots, paper package 2503.19729.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| §12(b)–(c), p. 203 | `ZeroMeanRoots.mem_frontier_trigMomentBody_iff` | proved | For d ≥ 1 a point lies on the boundary exactly when it has a probability representation on at most d points. |
| §12(d), pp. 203–204 | `ZeroMeanRoots.boundary_exists_unique` | proved-weaker | The boundary representation is unique among all finitely supported probability weights, without a bound on the size of the competing support. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ZeroMeanRoots.mem_frontier_trigMomentBody_iff` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/TrigMoments.lean) | [Audit](../../papers/2503.19729/Audit.lean) |
| `ZeroMeanRoots.boundary_exists_unique` | [Lean file](../../papers/2503.19729/ZeroMeanRoots/TrigMoments.lean) | [Audit](../../papers/2503.19729/Audit.lean) |

## Differences from the paper

Put θ = 2πt in (8). In (1) the constant term is 1/2. The coordinates in §13 are the averages of
cos(jθ) and sin(jθ) with positive weights summing to one. Thus no factor of 2 or π is needed in the
Lean moments. Lean orders the coordinates by frequency.

In §12(d) the competing mass distribution of total mass one is arbitrary. The proof discusses point
masses, and §12(e) explicitly discusses continuous distributions. Lean quantifies over finitely
supported weights with no cardinality restriction on the competitor.

The separate declaration trig_quadrature gives d + 1 nodes throughout the body. For an interior
point extend the segment from a point of the curve through the interior point to the boundary and
apply (c). This is a consequence, not one of the assertions (b)–(d).


## Not formalized

- General distributions, the analytic Fourier characterization and the other sections.

## Sources consulted

- https://zenodo.org/records/1428450 (German scan, p. 193, (1), pp. 202–204, (8), §12(b)–(e) and
  §13)
- https://denisevellachemla.eu/ref-Caratheodory-1911-en-anglais.pdf (N. J. Williams translation, pp.
  1 and 9–11, original pagination 193, 202–204, equations (1), (8) and §12(b)–(d))
