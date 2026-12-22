# Über den kleinsten Kreis, der eine ebene Figur einschließt

H. W. E. Jung, *Über den kleinsten Kreis, der eine ebene Figur einschließt*, Journal für die reine
und angewandte Mathematik 137, 310–313 (1910).

Source: doi:10.1515/crll.1910.137.310 — https://gdz.sub.uni-goettingen.de/de/id/PPN243919689_0137?tify=%7B%22pages%22%3A%5B316%2C317%5D%7D

Formalized in this collection; the authors of the paper were not involved.

The least radius sufficient for every planar set of diameter one is 1/√3. Uniqueness in I, the
optimal bound and example in II, and an additional equality criterion.

Formalization: TopComb, Jung library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| I, p. 311, uniqueness | `TopComb.Jung.isCircumcenter_unique` | proved | Circumcenters of a bounded nonempty set in Euclidean space are unique when they exist. |
| II, pp. 312–313 | `TopComb.Jung.exists_enclosing_disk` | proved | A nonempty bounded planar set of diameter D lies in a closed disk of radius D/√3. |
| II, p. 313, sharpness | `TopComb.Jung.equilateral_sharp` | proved | The equilateral example has side √3 and circumradius 1 in Lean, a rescaling of Jung’s unit-side triangle. |
| Further consequence of the extremal argument | `TopComb.Jung.planar_jung_eq_iff` | proved | For D > 0 equality holds precisely if the closure contains an equilateral triple of side D. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Jung.isCircumcenter_unique` | [Lean file](../../lib/TopComb/Riemannian/Jung/Euclidean.lean) | [Audit](../../lib/Audit/Riemannian.lean) |
| `TopComb.Jung.exists_enclosing_disk` | [Lean file](../../lib/TopComb/Riemannian/Jung/PlanarJung.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Jung.equilateral_sharp` | [Lean file](../../lib/TopComb/Riemannian/Jung/PlanarJung.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.Jung.planar_jung_eq_iff` | [Lean file](../../lib/TopComb/Riemannian/Jung/PlanarJung.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

Problem I treats the finite minimum enclosing circle. Jung counts the circumference as part of the
disk, but excludes the degenerate circle in the singleton case. Lean permits radius zero.

In II Jung first takes a finite point system and ends on p. 313 by indicating the extension to
infinitely many bounded points. Page 312 bounds the radius by a/(2 sin α) for a longest side a ≤ 1
and opposite angle 60° ≤ α < 90° in the acute case. Equality forces a = 1 and α = 60°. Page 313
gives the equilateral example. The equivalence involving the closure is a strengthening in Lean.

The general bound in Jung (1901) already implies the planar upper bound. This record concerns the
separate planar argument and attainer, and does not credit Jung twice for the same Lean declaration.


## Not formalized

- The explicit finite construction in I by examining all triples.

## Sources consulted

- https://gdz.sub.uni-goettingen.de/de/id/PPN243919689_0137?tify=%7B%22pages%22%3A%5B316%2C317%5D%7D
  (journal scan, problem I, pp. 310–311, problem II and final statement, pp. 312–313)
