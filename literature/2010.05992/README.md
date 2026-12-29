# Near-sunflowers and focal families

Noga Alon, Ron Holzman, *Near-sunflowers and focal families*, arXiv (2020).

Source: arXiv:2010.05992 — https://arxiv.org/abs/2010.05992

Formalized in this collection; the authors of the paper were not involved.

A family of r sets is a near-sunflower if every point lies in 0, 1, r - 1 or r of them. The paper
bounds the size of families without near-sunflowers and of families of vectors without focal
subfamilies, and improves a bound of Alon, Körner and Monti on binary vectors of which every four
are split into two pairs by some coordinate. Theorems 1.3, 3.1, 4.1, 5.2 and 6.2, Proposition 3.2,
Corollaries 4.2 and 5.3, and the bound of McEliece, Rodemich, Rumsey and Welch for binary codes that
the paper cites.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 (a) | `TopComb.nearSunflower_focal_upper_bound` | proved | For r ≥ 3 the largest families of subsets of an n-element set without near-sunflowers of size r, and of binary vectors of length n without focal families of size r, satisfy g_ns(n) ≤ g_ff(n) ≤ (r - 1) 2^⌈(r - 2)n/(r - 1)⌉. |
| Theorem 1.3 (b) | `TopComb.nearSunflower_focal_lower_bound` | proved | For r ≥ 3 there are positive constants c and c' with g_ns(n) ≥ c (2/(r + 1)^(1/(r - 1)))^n and g_ff(n) ≥ c' (2/r^(1/(r - 1)))^n for all n. |
| Theorem 3.1 | `TopComb.focal_bounds` | proved | For q ≥ 2 and r ≥ 3 the largest family of vectors of length n over q letters without focal families of size r has at least c (q/((q - 1)(r - 1) + 1)^(1/(r - 1)))^n and at most (r - 1) q^⌈(r - 2)n/(r - 1)⌉ members, with a positive constant c. |
| Proposition 3.2 | `TopComb.pow_ceil_le_maxFocalFree` | proved | For a prime power q ≥ n there is a family of q^⌈(r - 2)n/(r - 1)⌉ vectors of length n over q letters without focal families of size r. |
| Theorem 4.1 | `TopComb.exists_forall_disjoint_symmDiff` | proved | For large n every family of at least 2^(0.44n) subsets of an n-element set has three pairs of different members with pairwise disjoint symmetric differences. |
| Corollary 4.2 | `TopComb.exists_forall_isFocal_of_le_finrank` | proved | For large n every linear subspace of dimension at least 0.44n of the binary vectors of length n contains a focal family of size 4. |
| Section 4, the bound of McEliece, Rodemich, Rumsey and Welch | `TopComb.exists_forall_card_hammingCode_le_two_pow` | proved | For 0 < δ < 1/2, ε > 0 and large n, a set of binary words of length n with pairwise Hamming distances at least δn has at most 2^((h(1/2 - √(δ(1 - δ))) + ε)n) elements, where h is the binary entropy function. |
| Section 5, the two letters | `TopComb.maxOneSidedFocalFree_zero_eq_one` | proved | The extremal functions for 0-focal and for 1-focal families agree. |
| Section 5, the two letters for vectors with k ones | `TopComb.maxUniformOneSidedFocalFree_zero_eq_one` | proved | The extremal function for 0-focal families and vectors with k ones is the one for 1-focal families and vectors with n - k ones. |
| Theorem 5.2 | `TopComb.maxUniformOneSidedFocalFree_one_le` | proved | A family of binary vectors of length n with k ones that contains no 1-focal family of size r has at most (r - 1) C(n, t)/C(k, t) members, where t = ⌈(r - 2)k/(r - 1)⌉. |
| Corollary 5.3, the sum | `TopComb.maxOneSidedFocalFree_le_sum` | proved | For b = 0, 1 a family of binary vectors of length n without b-focal families of size r has at most (r - 1) ∑ C(n, t_k)/C(k, t_k) members, with the sum over 0 ≤ k ≤ n and t_k = ⌈(r - 2)k/(r - 1)⌉. |
| Corollary 5.3, the growth rate of the sum | `TopComb.tendsto_mul_sum_choose_div_choose_rpow` | proved | For r ≥ 3 the n-th root of this bound tends to 1 + (r - 2)/(r - 1)^((r - 1)/(r - 2)). |
| Corollary 5.3, the growth rate of the families | `TopComb.eventually_maxOneSidedFocalFree_le` | proved | For r ≥ 3, ε > 0 and large n a family without b-focal families of size r has at most (1 + (r - 2)/(r - 1)^((r - 1)/(r - 2)) + ε)^n members. |
| Theorem 6.2 | `TopComb.exists_forall_ncard_le_pow` | proved | For large k a family of k-element sets such that (A Δ B) ∩ (C Δ D) is nonempty for any four different members has at most 2.148^k members. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.nearSunflower_focal_upper_bound` | [Lean file](../../lib/TopComb/Combinatorics/FocalFamiliesLowerBounds.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.nearSunflower_focal_lower_bound` | [Lean file](../../lib/TopComb/Combinatorics/FocalFamiliesLowerBounds.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.focal_bounds` | [Lean file](../../lib/TopComb/Combinatorics/FocalFamiliesLowerBounds.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.pow_ceil_le_maxFocalFree` | [Lean file](../../lib/TopComb/Combinatorics/FocalFamilies.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.exists_forall_disjoint_symmDiff` | [Lean file](../../lib/TopComb/Combinatorics/DisjointDifferences.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.exists_forall_isFocal_of_le_finrank` | [Lean file](../../lib/TopComb/Combinatorics/DisjointDifferences.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.exists_forall_card_hammingCode_le_two_pow` | [Lean file](../../lib/TopComb/Combinatorics/BinaryCodesEntropyBound.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.maxOneSidedFocalFree_zero_eq_one` | [Lean file](../../lib/TopComb/Combinatorics/OneSidedFocalFamilies.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.maxUniformOneSidedFocalFree_zero_eq_one` | [Lean file](../../lib/TopComb/Combinatorics/OneSidedFocalFamilies.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.maxUniformOneSidedFocalFree_one_le` | [Lean file](../../lib/TopComb/Combinatorics/OneSidedFocalFamilies.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.maxOneSidedFocalFree_le_sum` | [Lean file](../../lib/TopComb/Combinatorics/OneSidedFocalFamilies.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.tendsto_mul_sum_choose_div_choose_rpow` | [Lean file](../../lib/TopComb/Combinatorics/OneSidedFocalAsymptotics.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.eventually_maxOneSidedFocalFree_le` | [Lean file](../../lib/TopComb/Combinatorics/OneSidedFocalAsymptotics.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |
| `TopComb.exists_forall_ncard_le_pow` | [Lean file](../../lib/TopComb/Combinatorics/IntersectingDifferences.lean) | [Audit](../../lib/Audit/FocalFamilies.lean) |

## Differences from the paper

The upper bounds, Proposition 3.2, Theorem 5.2 and the bound in summation form are stated for r ≥ 2.

Statements with o(1) in the exponent are given with ε and for large n, and the asymptotic form of
the sum in Corollary 5.3 as a limit of n-th roots.

The bound of McEliece, Rodemich, Rumsey and Welch is stated for distances at least δn with 0 < δ <
1/2. The paper cites it; here it is proved with test functions on layers of the cube, as in the work
of Navon and Samorodnitsky.

The proof of the lower bounds estimates the numbers of near-sunflowers and focal families without
the factors 1/r! and 1/(r - 1)!; the constant is 1/4 for all r.

The proof of Theorem 5.2 replaces the random choice in two steps by an average over permutations. In
Corollary 5.3 the largest term of a binomial expansion takes the place of the formula of Stirling.

In Theorem 6.2 the sum of binomial coefficients is estimated by (1 + z)^n/z^d with z = 0.4656 in
place of the entropy function.


## Not formalized

- Conjecture 6.1, which is open.
- Remarks that the paper states without proof: lower bounds for one-sided focal families in Section
  5, a lower bound of about 1.25^k in Section 6, and the linear case for values of r other than 4.
- The comparison with earlier bounds for r = 3 and r = 4.

## Sources consulted

- arXiv:2010.05992v1 (full text)
