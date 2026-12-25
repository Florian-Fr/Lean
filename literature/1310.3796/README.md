# A no-go theorem for one-layer feedforward networks

Chad Giusti, Vladimir Itskov, *A no-go theorem for one-layer feedforward networks*, Neural
Computation 26(11), 2527–2540 (2014).

Source: arXiv:1310.3796 — https://arxiv.org/abs/1310.3796

Formalized in this collection; the authors of the paper were not involved.

Codes of one-layer feedforward networks have contractible links at the words that are missing, so
some codes are not realized by such networks; every antichain of maximal words is realized. Theorems
1, 2 and 5, Corollary 3 and Proposition 4; Theorems 1 and 5 for codes of convex sets that are open
in the ambient convex set.

Formalization: Paper package 1803.11516 (NeuralCodes) and TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (convex codes) | `NeuralCodes.not_isRelOpenConvex_of_restrict` | proved | A code with the three listed properties is not the code of convex sets that are open in X. |
| Theorem 1 (networks) | `NeuralCodes.feedforwardCode_ne_of_restrict` | proved | A code with the three listed properties is not the code of a one-layer feedforward network. |
| Example (openness) | `NeuralCodes.exists_restrict_isConvexRealizable` | proved | The code {2, 3, 12, 13} has the three properties and is the code of three convex sets in the plane, one of them not open. |
| Theorem 2 | `NeuralCodes.exists_feedforwardCode_maximalWords_eq` | proved | Every nonempty antichain is the set of maximal words of a feedforward code. |
| Hypotheses of Theorem 2 | `NeuralCodes.maximalWords_nonempty_and_isAntichain` | proved | The maximal words of a feedforward code form a nonempty antichain. |
| Corollary 3 | `NeuralCodes.exists_homotopyEquiv_orthant_diff` | proved | Every finite simplicial complex is homotopy equivalent to the complement, in an orthant, of a polyhedron given by the inequalities of a network. |
| Proposition 4 | `NeuralCodes.existsUnique_maximal_feedforwardCode` | proved | If every input neuron is purely excitatory or purely inhibitory, the code has exactly one maximal word, which contains every word. |
| Theorem 5 | `NeuralCodes.Realization.isContractible_link_of_notMem` | proved | For convex sets open in X the link of a missing word that lies in a codeword is contractible. |
| Nerve theorem for open convex sets | `TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex` | proved | A union of convex sets that are open in the union is homotopy equivalent to the nerve. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NeuralCodes.not_isRelOpenConvex_of_restrict` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.feedforwardCode_ne_of_restrict` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_restrict_isConvexRealizable` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_feedforwardCode_maximalWords_eq` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.maximalWords_nonempty_and_isAntichain` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_homotopyEquiv_orthant_diff` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.existsUnique_maximal_feedforwardCode` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.Realization.isContractible_link_of_notMem` | [Lean file](../../papers/1803.11516/NeuralCodes/Feedforward.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex` | [Lean file](../../lib/TopComb/Nerve/OpenConvexNerve.lean) | [Audit](../../lib/Audit/OpenConvexNerve.lean) |

## Differences from the paper

The printed definition of a convex code asks only for convex subsets V_i of a convex set X. Lean
proves Theorems 1 and 5 for V_i that are open in X. The example shows that openness is needed. The
codes of networks have this property, so the conclusions on networks are as printed.

Theorem 5 with ν = ∅ uses that X is convex.

In Theorem 2 the set of maximal words is nonempty, which is necessary.


## Not formalized

- The numerical part of the discussion.

## Sources consulted

- https://arxiv.org/abs/1310.3796v1 (TeX: Theorem 1, Theorem 2, Corollary 3, Proposition 4, Theorem
  5)
