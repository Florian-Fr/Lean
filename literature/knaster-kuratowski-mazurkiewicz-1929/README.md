# Ein Beweis des Fixpunktsatzes für n-dimensionale Simplexe

B. Knaster, K. Kuratowski, S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für n-dimensionale
Simplexe*, Fundamenta Mathematicae 14, 132–137 (1929).

Source: doi:10.4064/fm-14-1-132-137 — https://doi.org/10.4064/fm-14-1-132-137

Formalized in this collection; the authors of the paper were not involved.

A combinatorial proof of Brouwer's fixed-point theorem, yielding the KKM covering lemma. The
Hilfssatz of § 1 (Sperner's lemma with an odd number of fully labelled simplices) and the Satz of §
2 (the KKM covering theorem), for closed and, additionally, open sets.

Formalization: papers/1701.04955 and papers/2309.14539.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Hilfssatz (§ 1) | `FairDivisionKKM.lemma_3_1` | proved | A Sperner colouring of a finite triangulation of the standard simplex in ℝ^{n+1} has a top-dimensional simplex carrying all n + 1 labels, and the number of such simplices is odd, as printed. Stated as Lemma 3.1 of arXiv:1701.04955. |
| Satz (§ 2), the KKM theorem | `FairDivisionKKM.theorem_3_2` | proved | The sets A₀, …, A_n are closed subsets of ℝ^{n+1} and every face of the standard simplex S spanned by {pᵢ : i ∈ I} lies in ⋃_{i ∈ I} Aᵢ; the conclusion gives a point of S in all Aᵢ, slightly more than the printed A₀ ∩ ⋯ ∩ A_n ≠ ∅. Stated as Theorem 3.2 of arXiv:1701.04955. |
| Satz (§ 2), open sets (Theorem 4.2 of arXiv:2309.14539) | `ColorfulBU.theorem_4_2` | proved | The same conclusion for sets of points of S that are open in S, a variant that the paper does not consider. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FairDivisionKKM.lemma_3_1` | [Lean file](../../papers/1701.04955/FairDivisionKKM/Sperner.lean) | [Audit](../../papers/1701.04955/Audit.lean) |
| `FairDivisionKKM.theorem_3_2` | [Lean file](../../papers/1701.04955/FairDivisionKKM/Sperner.lean) | [Audit](../../papers/1701.04955/Audit.lean) |
| `ColorfulBU.theorem_4_2` | [Lean file](../../papers/2309.14539/ColorfulBU/OpenKKM.lean) | [Audit](../../papers/2309.14539/Audit.lean) |

## Differences from the paper

Sets in the closed form can be ambient closed sets instead of subsets of the simplex (intersection
with closed simplex gives the relative formulation); the open version is additional.

In the Hilfssatz the simplex S is the standard simplex in ℝ^{n+1}, with vertex pᵢ the i-th unit
vector. The simplicial subdivision (footnote 2: finitely many simplices of the same dimension, any
two meeting in a common face or not at all) is a finite geometric simplicial complex whose
underlying space is S. Condition (1) on the labels ν(e) is a Sperner colouring: a vertex in the face
spanned by {pᵢ : i ∈ I} gets a label in I; the colouring is a function on all of ℝ^{n+1}, of which
only the values at vertices matter.

In the Satz the conclusion is a point of S lying in every Aᵢ, slightly more than the printed A₀ ∩ ⋯
∩ A_n ≠ ∅.


## Not formalized

- The fixed point theorem of § 3 (Brouwer's theorem for the simplex, which the formalization takes
  from the TauCeti dependency) and its sharper form are not mapped.
- The Korollar and the cube version in § 4 (Bemerkungen 1 and 2) are not mapped.

## Sources consulted

- https://impan.pl/pl/wydawnictwa/czasopisma-i-serie-wydawnicze/fundamenta-mathematicae/all/14/0/92767/ein-beweis-des-fixpunktsatzes-fur-n-dimensionale-simplexe
  (bibliography; PDF access failed)
- https://www.mat.univie.ac.at/~schmitt/pic/Band.pdf#page=9 (reproduced introduction)
- https://math.hse.ru/data/2020/11/13/1363253859/Gale_Th_proof.pdf#page=2 (secondary KKM statement)
- Biblioteka Nauki scan of Fund. Math. 14 (1929), 132–137 (Hilfssatz § 1, footnote 2, Satz § 2, §§
  3–4 read; statements compared; bibliographic data from its record)
