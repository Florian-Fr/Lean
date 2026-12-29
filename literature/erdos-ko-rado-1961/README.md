# Intersection theorems for systems of finite sets

P. Erdős, Chao Ko, R. Rado, *Intersection theorems for systems of finite sets*, Quarterly Journal of
Mathematics, Oxford Series (2) 12(1), 313–320 (1961).

Source: doi:10.1093/qmath/12.1.313 — https://doi.org/10.1093/qmath/12.1.313

Formalized in this collection; the authors of the paper were not involved.

Bounds for families of subsets of a finite set such that no member contains another and any two
members have at least k common elements. Pairwise intersecting families of sets with at most l ≤ m/2
elements have at most C(m − 1, l − 1) members; for large m, families with at least k common elements
have at most C(m − k, l − k) members. Theorems 1 and 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.card_le_choose_of_intersecting_antichain` | proved | A family of nonempty, pairwise intersecting subsets with at most l elements of a set with m ≥ 2l elements, l ≥ 1, in which no member contains another, has at most C(m − 1, l − 1) members. |
| Theorem 1, strict inequality | `TopComb.card_lt_choose_of_intersecting_antichain` | proved | The inequality is strict if some member has fewer than l elements. |
| Theorem 2 (a), members of equal size | `TopComb.tIntersecting_alternative_of_sized` | proved | Let all members have l elements and any two at least k ≥ 1 common elements. Either all members have k common elements and there are at most C(m − k, l − k), or k < l < m and there are at most C(l, k)³ C(m − k − 1, l − k − 1). The condition 2l ≤ k + m of the paper is not needed. |
| Theorem 2 (a), members of at most l elements | `TopComb.tIntersecting_alternative_of_antichain` | proved | The same alternative for families of sets with at most l elements in which no member contains another, if 2l ≤ 1 + k + m. The paper assumes 2l ≤ 1 + m. |
| Theorem 2 (b), members of equal size | `TopComb.card_le_choose_of_tIntersecting_sized` | proved | At most C(m − k, l − k) members if m ≥ k + (l − k) C(l, k)³. |
| Theorem 2 (b), members of at most l elements | `TopComb.card_le_choose_of_tIntersecting_antichain` | proved | The same bound for families of sets with at most l elements in which no member contains another, if 2l ≤ 1 + k + m. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.card_le_choose_of_intersecting_antichain` | [Lean file](../../lib/TopComb/Combinatorics/ErdosKoRado.lean) | [Audit](../../lib/Audit/ErdosKoRado.lean) |
| `TopComb.card_lt_choose_of_intersecting_antichain` | [Lean file](../../lib/TopComb/Combinatorics/ErdosKoRado.lean) | [Audit](../../lib/Audit/ErdosKoRado.lean) |
| `TopComb.tIntersecting_alternative_of_sized` | [Lean file](../../lib/TopComb/Combinatorics/ErdosKoRado.lean) | [Audit](../../lib/Audit/ErdosKoRado.lean) |
| `TopComb.tIntersecting_alternative_of_antichain` | [Lean file](../../lib/TopComb/Combinatorics/ErdosKoRado.lean) | [Audit](../../lib/Audit/ErdosKoRado.lean) |
| `TopComb.card_le_choose_of_tIntersecting_sized` | [Lean file](../../lib/TopComb/Combinatorics/ErdosKoRado.lean) | [Audit](../../lib/Audit/ErdosKoRado.lean) |
| `TopComb.card_le_choose_of_tIntersecting_antichain` | [Lean file](../../lib/TopComb/Combinatorics/ErdosKoRado.lean) | [Audit](../../lib/Audit/ErdosKoRado.lean) |

## Differences from the paper

The members are nonempty in Lean. In the paper this follows from the intersection condition for
families with at least two members. For l = 1 the family whose only member is the empty set has C(m
− 1, 0) = 1 member, so the strict inequality of Theorem 1 needs this condition.

Theorem 2 of the paper assumes at least two members. Lean states the alternative for nonempty
families.

The size conditions of Theorem 2 are weaker in Lean than in the paper: none for sets of equal size,
and 2l ≤ 1 + k + m in place of 2l ≤ 1 + m for sets of at most l elements.

For sets of equal size the bound C(m − 1, l − 1) is also Finset.erdos_ko_rado in Mathlib.

The statement of Section 7 that a family of pairwise intersecting subsets of an m-set has at most
2^(m − 1) members and is contained in one with exactly this number is Set.Intersecting.card_le and
Set.Intersecting.exists_card_eq in Mathlib.


## Not formalized

- The remark that the bounds are attained by the family of all l-element sets that contain k fixed
  elements.
- The remarks and problems of Section 7, among them the bound 2^(m − 1) for families in which any
  three members have a common element, with a common element of all members in the case of equality.
- The lemma of Section 4 on the number of (l − 1)-element subsets of the members of a family is used
  in the proof and is not a separate declaration.

## Sources consulted

- Quart. J. Math. Oxford (2) 12 (1961), 313–320 (the printed paper, received August 13, 1961; read
  in full)
