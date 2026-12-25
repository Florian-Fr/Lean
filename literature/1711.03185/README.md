# Every binary code can be realized by convex sets

Megan Franke, Samuel Muthiah, *Every binary code can be realized by convex sets*, Advances in
Applied Mathematics 99, 83–93 (2018).

Source: arXiv:1711.03185 — https://arxiv.org/abs/1711.03185

Formalized in this collection; the authors of the paper were not involved.

Every binary code with k nonempty words is the code of convex sets in dimension k − 1; the dimension
is sharp. Theorems 1 and 2 and Corollary 1.

Formalization: Paper package 1803.11516 (NeuralCodes).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `NeuralCodes.isConvexRealizable_card_sub_one` | proved | A code with k nonempty words is the code of convex subsets of a set in ℝ^(k−1). |
| Theorem 1 (some dimension) | `NeuralCodes.exists_isConvexRealizable` | proved | Every code is the code of convex sets in some ℝ^d. |
| Dimension zero | `NeuralCodes.Code.IsConvexRealizable.card_le_one` | proved | In ℝ^0 only codes with at most one word are realized. |
| Theorem 2 | `NeuralCodes.isLeast_codimOneCode` | proved | The sharpness example with n neurons has least dimension n − 1. |
| Corollary 1 | `NeuralCodes.exists_not_isConvexRealizable` | proved | For every d some code has no realization by convex sets in ℝ^d. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `NeuralCodes.isConvexRealizable_card_sub_one` | [Lean file](../../papers/1803.11516/NeuralCodes/ConvexSets.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_isConvexRealizable` | [Lean file](../../papers/1803.11516/NeuralCodes/ConvexSets.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.Code.IsConvexRealizable.card_le_one` | [Lean file](../../papers/1803.11516/NeuralCodes/ConvexSets.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.isLeast_codimOneCode` | [Lean file](../../papers/1803.11516/NeuralCodes/ConvexSets.lean) | [Audit](../../papers/1803.11516/Audit.lean) |
| `NeuralCodes.exists_not_isConvexRealizable` | [Lean file](../../papers/1803.11516/NeuralCodes/ConvexSets.lean) | [Audit](../../papers/1803.11516/Audit.lean) |

## Differences from the paper

A code that consists of ∅ and one nonempty word needs dimension one, while k − 1 = 0; Lean excludes
this case by a hypothesis on codes that contain ∅.

The pieces of the construction are taken from an orthant, not from a simplex.


## Not formalized

- Remarks and pictures.

## Sources consulted

- https://arxiv.org/abs/1711.03185v2 (TeX of v2: Theorem 1, Theorem 2, Corollary 1)
