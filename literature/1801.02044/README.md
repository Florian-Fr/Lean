# Multilabeled versions of Sperner's and Fan's lemmas and applications

Frédéric Meunier, Francis Edward Su, *Multilabeled versions of Sperner's and Fan's lemmas and
applications*, SIAM Journal on Applied Algebra and Geometry 3, 391–411 (2019).

Source: arXiv:1801.02044 — https://arxiv.org/abs/1801.02044

Formalized in this collection; the authors of the paper were not involved.

Sperner's and Fan's lemmas for several labelings of one triangulation, with applications to fair
division. Theorem 2.1(1) and (2), the multilabeled Sperner lemma.

Formalization: TopComb library (lib/TopComb/FairDivision/Multilabeled.lean).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1(1) | `TopComb.FairDivision.multilabeled_sperner_rows` | proved | For m > 0 Sperner labelings of a finite triangulation of the standard d-simplex and positive k_i with Σ k_i = m + d, some face carries at least k_i distinct labels of labeling i for every i, and every label occurs on it (the remark after the theorem). |
| Theorem 2.1(2) | `TopComb.FairDivision.multilabeled_sperner_columns` | proved | For positive ℓ_j with Σ ℓ_j = m + d, some face on which label j is used by at least ℓ_j labelings, for every j. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FairDivision.multilabeled_sperner_rows` | [Lean file](../../lib/TopComb/FairDivision/Multilabeled.lean) | [Audit](../../lib/Audit/Literature.lean) |
| `TopComb.FairDivision.multilabeled_sperner_columns` | [Lean file](../../lib/TopComb/FairDivision/Multilabeled.lean) | [Audit](../../lib/Audit/Literature.lean) |

## Differences from the paper

With n = d + 1 the sums agree (m + d = m + n − 1). The two parts give separate faces, as printed.


## Not formalized

- The multilabeled Fan lemmas and the applications of the later sections are not formalized here;
  the record bapat-1989 uses §4 of this paper as a secondary source.

## Sources consulted

- https://arxiv.org/abs/1801.02044v1 (TeX of v1: Theorem 2.1(1)–(2) and the remark after it; read on
  2026-12-21)
- Bibliography of arXiv:2509.07247 (journal reference)
