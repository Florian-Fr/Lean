# Equivariant maps for the symmetric group

M. Özaydin, *Equivariant maps for the symmetric group*, Unpublished preprint, University of
Wisconsin–Madison, 17 pp. (1987).

Source: https://minds.wisc.edu/items/9e53388e-9f4e-418c-a692-c88886a0bf53 — https://minds.wisc.edu/items/9e53388e-9f4e-418c-a692-c88886a0bf53

Formalized in this collection; the authors of the paper were not involved.

Equivariant-map existence for non-prime-power multiplicities and obstruction results for prime
powers. Deleted-join versions of the obstruction and cyclic map, and finite simplicial versions of
the existence argument.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 3.4, p. 10, and Theorem 4.2, p. 14, obstruction | `TopComb.not_exists_srMap_of_isPrimePow` | proved | No symmetric-group map of the r-fold deleted join of Δ_{(r−1)(D+1)} to S(W_r^{⊕(D+1)}), if r is a prime power. Uses regular elementary abelian subgroup. |
| Theorem 4.2, p. 14, finite simplicial version | `TopComb.AKS.exists_srMap_Wne_of_card_le` | proved-weaker | For r≥2 non-prime-power, d≥1, free finite simplicial S_r-complex with no simplex transporting a distinct vertex into itself and dimension ≤(r−1)d, exists equivariant map into punctured representation, hence sphere after normalization. |
| Sylow-fixed-vector existence criterion (modern form of the argument of Lemma 4.1 and Theorem 4.2) | `TopComb.TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed` | proved | Finite G, finite free simplicial G-complex, no simplex vertex transported to another in simplex, dimension ≤dim V, dim V≥2, a nonzero vector fixed by a subgroup of index prime to each corresponding prime; then equivariant map into V∖{0}. Not Lemma 4.1 itself; Skopenkov's formulation, arXiv:1605.05141, Theorem 3.3. |
| Corollary 3.4, p. 10, catalogue version | `TopBounds.DeletedJoin.not_exists_srMap` | proved-weaker | The catalogue form of TopComb.not_exists_srMap_of_isPrimePow: for r a prime power and any D ≥ 0, no 𝔖_r-map (Δ_{(r−1)(D+1)})^{*r}_Δ → S(W_r^{⊕(D+1)}). |
| Theorem 4.2, p. 14, application to deleted products | `TopComb.AKS.exists_srMap_X_SW_of_not_isPrimePow_of_one_le` | proved-weaker | For r ≥ 2 not a prime power, d ≥ 1 and N ≤ (r−1)(d+1), an 𝔖_r-map from the deleted product of Δ_N (of any skeleton) to S(W_r^{⊕d}); a special case of the existence theorem, through a free subdivision of the deleted product. |
| Theorem 4.2, p. 14, cyclic part for d ≥ 3 | `TopComb.exists_cyclic_equivariant_map_of_not_prime` | proved-weaker | For composite r ≥ 4, d ≥ 3 and n ≤ (r − 1)d the deleted join Jₙ admits a cyclic map to the representation sphere. The Lean proof builds the map explicitly. |
| Theorem 4.2, cyclic part, catalogue version | `TopBounds.DeletedJoin.exists_cyclic_map` | proved-weaker | The catalogue form of the cyclic statement: same hypotheses r ≥ 4 not a prime, d ≥ 3, n ≤ (r−1)d. |
| Lemma 2.1, p. 5, fixed point consequence | `TopComb.exists_fixed_mem_SW_of_isPGroup` | proved-weaker | An intransitive subgroup fixes a point off the diagonal. For r not a prime power all p-subgroups are intransitive, yielding the formalized implication on the representation sphere. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_exists_srMap_of_isPrimePow` | [Lean file](../../lib/TopComb/Volovikov/Ozaydin.lean) | [Audit](../../lib/Audit/Equivariant.lean) |
| `TopComb.AKS.exists_srMap_Wne_of_card_le` | [Lean file](../../lib/TopComb/AKS/Ozaydin.lean) | [Audit](../../lib/Audit/AKSDeletedProduct.lean) |
| `TopComb.TopObstruction.exists_equivariant_ne_zero_of_sylow_fixed` | [Lean file](../../lib/TopComb/TopObstruction/Ozaydin.lean) | [Audit](../../lib/Audit/TopObstruction.lean) |
| `TopBounds.DeletedJoin.not_exists_srMap` | [Lean file](../../catalogue/TopBounds/DeletedJoin.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.AKS.exists_srMap_X_SW_of_not_isPrimePow_of_one_le` | [Lean file](../../lib/TopComb/AKS/Ozaydin.lean) | [Audit](../../lib/Audit/AKSDeletedProduct.lean) |
| `TopComb.exists_cyclic_equivariant_map_of_not_prime` | [Lean file](../../lib/TopComb/Cyclic/Map.lean) | [Audit](../../lib/Audit/Equivariant.lean) |
| `TopBounds.DeletedJoin.exists_cyclic_map` | [Lean file](../../catalogue/TopBounds/DeletedJoin.lean) | [Audit](../../catalogue/Audit.lean) |
| `TopComb.exists_fixed_mem_SW_of_isPGroup` | [Lean file](../../lib/TopComb/Basic/PGroupFixed.lean) | [Audit](../../lib/Audit/Equivariant.lean) |

## Differences from the paper

The preprint uses the (m(n − 1))-skeleton of a free contractible G-complex and the complement of the
diagonal in (ℝᵐ)ⁿ. Subtracting the mean and normalizing identifies the target up to equivariant
homotopy with the reduced permutation sphere. Lean uses r for n and d or D + 1 for m.

Corollary 3.4 treats both the elementary abelian regular subgroup and the symmetric group at prime
powers. The deleted join is free for the regular subgroup, but need not be free for the symmetric
group. The obstruction in Lean follows by restriction and Volovikov’s lemma.

For non-prime-powers the existence map uses finite free simplicial complexes of dimension at most (r
− 1)d. Lean also requires each face to contain at most one vertex per orbit. This triangulation
hypothesis is absent from Theorem 4.2. The linear criterion uses a fixed vector for a subgroup of
index prime to p for each p. Lemma 4.1 in the paper instead concerns restriction of maps to Sylow
subgroups for a simple, highly connected target.

Lean constructs the cyclic maps of Theorem 4.2 explicitly, for every composite r ≥ 4 (prime powers
included) and d ≥ 3.


## Not formalized

- The full free-complex formulation, the cyclic statement in low target multiplicities, the converse
  of the fixed-point criterion and the obstruction-class calculations.

## Sources consulted

- https://minds.wisc.edu/bitstreams/0d30eb17-ac42-4cec-be5a-9edc79f23831/download (UW–Madison scan,
  pp. 2–3, 5, 10, 13–15, Lemma 2.1, Corollary 3.4, Lemma 4.1 and Theorem 4.2)
