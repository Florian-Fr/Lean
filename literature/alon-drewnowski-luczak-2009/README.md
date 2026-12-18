# Stable Kneser hypergraphs and ideals in ℕ with the Nikodým property

Noga Alon, Lech Drewnowski, Tomasz Łuczak, *Stable Kneser hypergraphs and ideals in ℕ with the
Nikodým property*, Proceedings of the American Mathematical Society 137(2), 467–471 (2009).

Source: doi:10.1090/S0002-9939-08-09588-9 — https://doi.org/10.1090/S0002-9939-08-09588-9

Formalized in this collection; the authors of the paper were not involved.

Stable Kneser conjecture is multiplicative and holds for powers of 2; these facts are applied to
ideals with the Nikodým property. Section 3's stable Kneser hypergraph results, not the main
application to ideals.

Formalization: TopComb; AI coding agents under the direction of Florian Frick..

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 3.3 | `TopComb.stableKneserConjecture_mul` | proved | For p,q≥2, if the conjecture holds for each uniformity over all finite ground sets and positive subset sizes, it holds for p*q. |
| Corollary 3.4 | `TopComb.stableKneserConjecture_two_pow` | proved | For a≥1, the conjectured chromatic-number equality on cyclically 2^a-stable sets holds at uniformity 2^a for all positive set sizes and n≥2^a k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.stableKneserConjecture_mul` | [Lean file](../../lib/TopComb/Kneser/StableConjecture.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.stableKneserConjecture_two_pow` | [Lean file](../../lib/TopComb/Kneser/StableConjecture.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

The printed k-sparse family uses cyclic order; Lean models this by IsStable r on Fin n and encodes
the conjectured formula using natural division.

TopComb.StableKneserConjecture r states that for all k ≥ 1 and n ≥ rk the r-stable k-subsets of ℤ/n
(any two elements at cyclic distance at least r) have r-uniform Kneser chromatic number (n − r(k−1)
+ r − 2)/(r−1) = ⌈(n − r(k−1))/(r−1)⌉; the chromatic number is that of TopComb.familyChromatic r (no
r pairwise disjoint members of one color).

Corollary 3.4 is derived from the case r = 2 (Schrijver's theorem,
TopComb.stableKneserConjecture_two) and Lemma 3.3.


## Not formalized

- Theorem 2.3 (existence of a non-nonatomic ideal having the Nikodým property), explicitly the
  paper's main goal, not identified as formalized. Other statements about ideals are outside the
  surveyed library.

## Sources consulted

- https://kam.mff.cuni.cz/~matousek/cla/alon-drewnowski-luczak.pdf (Theorem 2.3, Lemma 3.3,
  Corollary 3.4)
- https://collaborate.princeton.edu/en/publications/stable-kneser-hypergraphs-and-ideals-in-%E2%84%95-with-the-nikod%C3%BDm-proper/
- https://arxiv.org/abs/1607.01003 (§6, restated results)
- https://arxiv.org/abs/0912.4748 (Meunier, §1, the conjecture)
