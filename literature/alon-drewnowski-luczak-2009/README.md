# Stable Kneser hypergraphs and ideals in ℕ with the Nikodým property

Noga Alon, Lech Drewnowski, Tomasz Łuczak, *Stable Kneser hypergraphs and ideals in ℕ with the
Nikodým property*, Proceedings of the American Mathematical Society 137(2), 467–471 (2009).

Source: doi:10.1090/S0002-9939-08-09588-9 — https://doi.org/10.1090/S0002-9939-08-09588-9

Formalized in this collection; the authors of the paper were not involved.

Stable Kneser conjecture is multiplicative and holds for powers of 2; these facts are applied to
ideals with the Nikodým property. Theorem 2.3, Lemmas 3.1 and 3.3 and Corollary 3.4.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 3.3 | `TopComb.stableKneserConjecture_mul` | proved | For p,q≥2, if the conjecture holds for each uniformity over all finite ground sets and positive subset sizes, it holds for p*q. |
| Corollary 3.4 | `TopComb.stableKneserConjecture_two_pow` | proved | For a≥1, the conjectured chromatic-number equality on cyclically 2^a-stable sets holds at uniformity 2^a for all positive set sizes and n≥2^a k. |
| Theorem 2.3 | `TopComb.exists_not_isNonatomicIdeal_hasNikodymProperty` | proved | There is an ideal of subsets of ℕ that is not nonatomic and has the Nikodým property, for finitely additive measures with real and with complex values; it also has the positive summability property. |
| Lemma 3.1 | `TopComb.StableIdeal.exists_window` | proved | The consequence of the bound for stable sets that the construction uses, for uniformities 2^{k+1}. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.stableKneserConjecture_mul` | [Lean file](../../lib/TopComb/Kneser/StableConjecture.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.stableKneserConjecture_two_pow` | [Lean file](../../lib/TopComb/Kneser/StableConjecture.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.exists_not_isNonatomicIdeal_hasNikodymProperty` | [Lean file](../../lib/TopComb/Kneser/StableIdeal.lean) | [Audit](../../lib/Audit/NikodymIdeal.lean) |
| `TopComb.StableIdeal.exists_window` | [Lean file](../../lib/TopComb/Kneser/StableIdeal.lean) | [Audit](../../lib/Audit/NikodymIdeal.lean) |

## Differences from the paper

The printed k-sparse family uses cyclic order; Lean models this by IsStable r on Fin n and encodes
the conjectured formula using natural division.

TopComb.StableKneserConjecture r states that for all k ≥ 1 and n ≥ rk the r-stable k-subsets of ℤ/n
(any two elements at cyclic distance at least r) have r-uniform Kneser chromatic number (n − r(k−1)
+ r − 2)/(r−1) = ⌈(n − r(k−1))/(r−1)⌉; the chromatic number is that of TopComb.familyChromatic r (no
r pairwise disjoint members of one color).

Corollary 3.4 is derived from the case r = 2 (Schrijver's theorem,
TopComb.stableKneserConjecture_two) and Lemma 3.3.

The criterion quoted as Lemma 2.2 (Drewnowski and Paúl) is replaced by a direct argument: an ideal
given by densities on finite hypergraphs whose members of large density are sparse has the Nikodým
property (TopComb.hasNikodymProperty_densityIdeal). The boundedness theorem of Nikodým for the power
set is proved in the same file.


## Not formalized

- Theorem 2.1 and the converse direction of Lemma 2.2, which the paper quotes from other sources,
  are not formalized.

## Sources consulted

- https://web.math.princeton.edu/~nalon/PDFS/adl1.pdf (Theorem 2.3, Lemmas 2.2, 3.1, 3.3, Corollary
  3.4)
- https://kam.mff.cuni.cz/~matousek/cla/alon-drewnowski-luczak.pdf (Theorem 2.3, Lemma 3.3,
  Corollary 3.4)
- https://collaborate.princeton.edu/en/publications/stable-kneser-hypergraphs-and-ideals-in-%E2%84%95-with-the-nikod%C3%BDm-proper/
- https://arxiv.org/abs/1607.01003 (§6, restated results)
- https://arxiv.org/abs/0912.4748 (Meunier, §1, the conjecture)
