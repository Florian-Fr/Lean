# A combinatorial problem on abelian groups

M. Hall, Jr., *A combinatorial problem on abelian groups*, Proceedings of the American Mathematical
Society 3(4), 584–587 (1952).

Source: doi:10.1090/S0002-9939-1952-0050579-7 — https://doi.org/10.1090/S0002-9939-1952-0050579-7

Formalized in this collection; the authors of the paper were not involved.

A criterion for a prescribed multiset of group differences to arise from permutations of a finite
abelian group. Zero-sum permutation-difference criterion.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (unnumbered, §2) | `TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub` | proved | For any finite index type of the same cardinality as the finite abelian group, a family summing to zero is the pointwise difference of two bijections, and conversely. Reindexing Hall's multiset of differences gives precisely this statement. |
| Theorem (unnumbered, §2), forward direction | `TopComb.HallZeroSum.exists_equiv_sub_of_sum_eq_zero` | proved | For a finite index type ι with \|ι\| = \|G\| and a family a : ι → G summing to zero, there are bijections b, c : ι ≃ G with a i = b i − c i for all i. This is Hall's theorem after reindexing the sequence; it is proved by Hall's exchange argument. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HallZeroSum.sum_eq_zero_iff_exists_equiv_sub` | [Lean file](../../lib/TopComb/Combinatorics/HallZeroSum.lean) | [Audit](../../lib/Audit/ZeroSum.lean) |
| `TopComb.HallZeroSum.exists_equiv_sub_of_sum_eq_zero` | [Lean file](../../lib/TopComb/Combinatorics/HallZeroSum.lean) | [Audit](../../lib/Audit/ZeroSum.lean) |

## Differences from the paper

Lean makes the converse explicit and uses bijections from an arbitrary finite type, not a numbered
listing.

The group is any finite additive commutative group (AddCommGroup, Fintype); the sequence a₁, …, a_n
is a family indexed by a finite type of the same cardinality, and the two enumerations of G are
bijections from that type.


## Not formalized

- §3 Latin-square applications are not mapped.

## Sources consulted

- https://cir.nii.ac.jp/crid/1360574095810784256 (bibliography)
- https://www.scribd.com/document/723373614/hall1952 (scan transcription, §2)
- https://scispace.com/pdf/an-enumeration-problem-for-a-congruence-equation-2yjlugabb6.pdf
  (Brualdi–Newman, 1970, statement and attribution)
- https://arxiv.org/abs/2605.16478 (M. Aliabadi, A nonabelian twist on differences of bijections,
  abstract, restatement)
- https://arxiv.org/abs/2310.17065 (Theorem 1.4, cyclic case; reference list for the venue)
