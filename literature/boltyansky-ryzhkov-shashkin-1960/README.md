# On k-regular embeddings and their application to the theory of approximation of functions

V. G. Boltyansky, S. S. Ryzhkov, Yu. A. Shashkin, *On k-regular embeddings and their application to
the theory of approximation of functions*, Uspekhi Matematicheskikh Nauk 15, no. 6 (96), 125–132 (in
Russian) (1960).

Source: https://www.mathnet.ru/eng/rm6785 — https://www.mathnet.ru/eng/rm6785

Formalized in this collection; the authors of the paper were not involved.

Lower bounds for the dimension of a Euclidean space into which an n-dimensional polyhedron embeds
k-regularly, that is, with any k + 1 points in affinely independent position, and their use for the
Chebyshev rank of systems of functions. The bound of the Corollary to Theorem 1 for maps of the
whole space ℝⁿ. Theorems 1 to 4 are not formalized.

Formalization: TopComb; paper package 2109.05985.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary to Theorem 1, for ℝⁿ | `TopComb.RegularMaps.not_isRegular_half` | proved-weaker | A continuous map of ℝᵈ to ℝᴺ that sends any K points to linearly independent vectors has N ≥ (d − 1)⌊K/2⌋ + K. With K = k + 1 and N one more than the dimension of the affine target this is the bound n⌊(k+1)/2⌋ + ⌊k/2⌋ of the Corollary, for ℝⁿ in place of a polyhedron. |
| Corollary to Theorem 1, odd k, for ℝⁿ | `Trapezoid.boltyansky_ryzhkov_shashkin` | proved-weaker | The least dimension of the target of a map of ℝᵈ, d ≥ 1, that sends any 2k points to linearly independent vectors is at least (d+1)k. This is the bound of the Corollary for odd k in the notation of the paper. |
| Corollary to Theorem 1, odd k, for a given map | `Trapezoid.IsKRegular.even_dim_bound` | proved-weaker | The same bound for a given continuous map. |
| Theorem 1, the injective map in the proof | `Trapezoid.weightedEvaluation_injOn` | proved-weaker | For a map that sends any 2k points to linearly independent vectors, the combinations with nonzero weights of the images of points in k disjoint sets determine the points and the weights. Theorem 1 states an embedding of the product of the sets with a simplex. |
| Embedding theorem quoted for Theorem 4 | `TopComb.exists_independent_embedding` | proved | A compact metrizable space of dimension at most n embeds in ℝᴺ with any κ + 2 points in affinely independent position, if N ≥ (κ + 2)n + κ + 1. With k = κ + 1 this is the bound nk + n + k that the paper quotes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RegularMaps.not_isRegular_half` | [Lean file](../../lib/TopComb/RegularMaps/Corollaries.lean) | [Audit](../../lib/Audit/RegularMapsCorollaries.lean) |
| `Trapezoid.boltyansky_ryzhkov_shashkin` | [Lean file](../../papers/2109.05985/Trapezoid/WeightedEvaluation.lean) | [Audit](../../papers/2109.05985/Audit.lean) |
| `Trapezoid.IsKRegular.even_dim_bound` | [Lean file](../../papers/2109.05985/Trapezoid/WeightedEvaluation.lean) | [Audit](../../papers/2109.05985/Audit.lean) |
| `Trapezoid.weightedEvaluation_injOn` | [Lean file](../../papers/2109.05985/Trapezoid/WeightedEvaluation.lean) | [Audit](../../papers/2109.05985/Audit.lean) |
| `TopComb.exists_independent_embedding` | [Lean file](../../lib/TopComb/Embedding/IndependentEmbeddings.lean) | [Audit](../../lib/Audit/IndependentEmbeddings.lean) |

## Differences from the paper

In the paper a map is k-regular if any k + 1 points have affinely independent images. The Lean
statements on regular maps use linearly independent vectors; a constant coordinate translates
between the two and changes the number of points and the dimension by one.

Theorem 3 needs that Q has at least m + 1 points: for a finite Q with at most m points no linearly
independent system of m + 1 functions exists, while the condition on the embedding can hold, for
instance for a single point with m = 1 and r = 0.


## Not formalized

- Theorem 1: if a compact space Q embeds k-regularly in E and M₁, …, M_l are l = ⌊(k+1)/2⌋ disjoint
  subsets, which for even k do not cover Q, then the product of the sets M_i with a simplex of
  dimension ⌊k/2⌋ embeds in E.
- The Corollary for n-dimensional polyhedra.
- Theorem 2: for all n and k there is an n-dimensional polyhedron that has no k-regular embedding in
  dimension less than nk + n + 2⌊k/4⌋ for odd k and nk + 2⌊k/4⌋ for even k.
- Theorem 3: a compact space Q with at least m + 1 points carries a linearly independent system 1,
  f₁, …, f_m of Chebyshev rank at most r exactly if Q has an (m − r)-regular embedding in ℝᵐ.
- Theorem 4: bounds for the least Chebyshev rank of such systems on an n-dimensional polyhedron.

## Sources consulted

- Uspekhi Matematicheskikh Nauk 15, no. 6 (96) (1960), 125–132 (Russian original, complete)
