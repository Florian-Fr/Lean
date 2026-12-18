# Equivariant Embeddings in Euclidean Space

G. D. Mostow, *Equivariant Embeddings in Euclidean Space*, Annals of Mathematics (2) 65(3), 432–446
(1957).

Source: doi:10.2307/1970055 — https://doi.org/10.2307/1970055

Formalized in this collection; the authors of the paper were not involved.

Embeds compact Lie transformation groups with finitely many orbit types equivariantly in a
finite-dimensional linear representation. Embedding theorem in Bredon’s form; closed embedding for a
locally compact space.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 6.1 / 6.1′ (embedding assertion) | `TopComb.exists_isEmbedding_orthogonal_of_lieGroup` | proved | The formalized embedding takes a separable metrizable finite-covering-dimensional G-space of finitely many orbit types to a real orthogonal representation; it does not require faithfulness of the original action. |
| Closed embedding (Bredon Corollary II.10.2) | `TopComb.exists_isClosedEmbedding_orthogonal_of_lieGroup` | proved | Locally compact spaces have a closed equivariant embedding in a real orthogonal representation. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_isEmbedding_orthogonal_of_lieGroup` | [Lean file](../../lib/TopComb/TransformationGroups/Mostow.lean) | [Audit](../../lib/Audit/Mostow.lean) |
| `TopComb.exists_isClosedEmbedding_orthogonal_of_lieGroup` | [Lean file](../../lib/TopComb/TransformationGroups/Mostow.lean) | [Audit](../../lib/Audit/Mostow.lean) |

## Differences from the paper

The printed Theorem 6.1 requires a faithful action and asserts a faithful unitary representation;
the formalized embedding uses an orthogonal representation and permits a nonfaithful action.
Faithfulness follows for a faithful action by equivariance and injectivity, but is not a separate
conclusion.

G is a compact Lie group (a compact group with a smooth Lie group structure over a model with
corners); separable metric is metrizable with a countable dense subset; finite-dimensional is
HasCoveringDimLE X d for some d; finitely many orbit types is finiteness of the set of orbitTypeOf G
x. The representation is a continuous homomorphism ρ : G →* O(m) acting on EuclideanSpace ℝ (Fin m),
and the embedding is a topological embedding f with f(g•x) = ρ(g)(f x); the closed form adds
IsClosedEmbedding f for locally compact X.


## Not formalized

- The no-nonzero-fixed-vector refinement of Theorem 6.1 and 6.1′ is not stated by these
  declarations. The original Theorems 2.1, 4.2 and 7.1 need independent mapping.

## Sources consulted

- https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mostow.pdf (Theorems 2.1, 4.2, 6.1, 6.1′, 7.1)
- https://www.jstor.org/stable/i307285
- G. E. Bredon, Introduction to Compact Transformation Groups (Academic Press, 1972), Theorem
  II.10.1 and Corollary II.10.2 (statement forms used by the library; book package theorem_II_10_1
  and corollary_II_10_2)
