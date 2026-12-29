# A short proof of the Hilton-Milner Theorem

Denys Bulavka, Russ Woodroofe, *A short proof of the Hilton-Milner Theorem*, Canad. Math. Bull. 69
(2026), no. 2, 603–608.

Source: arXiv:2411.02513 — https://arxiv.org/abs/2411.02513

Formalized in this collection; the authors of the paper were not involved.

The theorem of Hilton and Milner from 1967 gives the maximum size of a family of k-element subsets
of an n-element set that meet in pairs and have no common element, for k ≤ n/2. The paper gives a
new short proof. It uses a bound for two cross-intersecting families, which is proved by shifting
and induction on n. The same method gives the uniqueness of the largest family for 4 ≤ k < n/2. The
formal proof follows this new proof. Theorems 1, 2 and 5 with the proofs of the paper, the strict
variant of Theorem 2, the examples of equality, and the form of Lemmas 3 and 6 that the proofs need.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.HiltonMilner.hilton_milner` | proved | A family of k-element subsets of an n-element set, k ≤ n/2, whose members meet in pairs and have no common element has at most C(n−1, k−1) − C(n−1−k, k−1) + 1 members. |
| Theorem 2 | `TopComb.HiltonMilner.cross_shadow` | proved | The bound C(n, k−1) − C(n−k, k−1) + 1 for \|A\| + \|B\|, where A and B are cross-intersecting families of (k−1)-element and k-element sets, B is nonempty, the shadow of B lies in A, and 2k − 1 ≤ n. |
| Theorem 5 | `TopComb.HiltonMilner.unique_hilton_milner` | proved | For 4 ≤ k < n/2 a family of maximum size consists of one k-element set B and all k-element sets that contain a fixed element outside B and meet B. |
| Proof of Theorem 5, strict variant of Theorem 2 | `TopComb.HiltonMilner.cross_shadow_strict` | proved | The inequality of Theorem 2 is strict if k ≥ 4, n ≥ 2k and B has at least two members. |
| Lemmas 3 and 6 | `TopComb.HiltonMilner.reduce_family` | proved-weaker | A family in which every element is missed by at least one (or two) members can be replaced by a family that is at least as large, keeps this property for one element i, and is closed under all shifts towards i or has exactly one (or two) members without i. |
| Equality in Theorem 2 | `TopComb.HiltonMilner.cross_shadow_sharp` | proved | The bound of Theorem 2 is attained for all k ≥ 2 and n ≥ 2k − 1. |
| Equality in Theorem 1 | `TopComb.HiltonMilner.hilton_milner_sharp` | proved | The bound of Theorem 1 is attained for all k ≥ 2 and n ≥ 2k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HiltonMilner.hilton_milner` | [Lean file](../../lib/TopComb/HiltonMilner/Bound.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |
| `TopComb.HiltonMilner.cross_shadow` | [Lean file](../../lib/TopComb/HiltonMilner/Cross.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |
| `TopComb.HiltonMilner.unique_hilton_milner` | [Lean file](../../lib/TopComb/HiltonMilner/Uniqueness.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |
| `TopComb.HiltonMilner.cross_shadow_strict` | [Lean file](../../lib/TopComb/HiltonMilner/Cross.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |
| `TopComb.HiltonMilner.reduce_family` | [Lean file](../../lib/TopComb/HiltonMilner/Reduction.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |
| `TopComb.HiltonMilner.cross_shadow_sharp` | [Lean file](../../lib/TopComb/HiltonMilner/Sharpness.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |
| `TopComb.HiltonMilner.hilton_milner_sharp` | [Lean file](../../lib/TopComb/HiltonMilner/Sharpness.lean) | [Audit](../../lib/Audit/HiltonMilner.lean) |

## Differences from the paper

The formal proof uses families that are closed under the shifts that involve one chosen element. The
paper uses families that are closed under all shifts.

If exactly one member of the family, or two members in the proof of Theorem 5, do not contain some
element, then the bound is proved by a direct count. In the proof of Lemma 6 the paper uses a
standard family at this place.

Lemmas 3 and 6 are treated with one argument. As in the paper, all sets through a distinguished pair
of elements that meet the exceptional sets are added, and boundaries of simplices are preserved
under the further shifts.

The strict variant of Theorem 2 is stated for n ≥ 2k. For n = 2k − 1 equality also holds for
families B with two members, for example for two sets with k − 1 common elements. The proof of
Theorem 5 uses only n ≥ 2k.

The statements on equality are for k ≥ 2.


## Not formalized

- Lemmas 3 and 6 with a family that is closed under all shifts.
- The proof of the theorem of Erdős, Ko and Rado that is outlined in the discussion.

## Sources consulted

- arXiv:2411.02513v4 (full text)
