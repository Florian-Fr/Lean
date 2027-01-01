# Limit Computation Over Posets via Minimal Initial Functors

Tamal K. Dey, Michael Lesnick, *Limit Computation Over Posets via Minimal Initial Functors*,
preprint (2026).

Source: arXiv:2601.00209 — https://arxiv.org/abs/2601.00209

Formalized in this collection; the authors of the paper were not involved.

The limit of a diagram over a poset can be computed on a smaller diagram if the inclusion of the
smaller index category is an initial functor. The paper describes the smallest index categories with
this property, called initial scaffolds, bounds their size for intervals in the lattice of d-tuples
of natural numbers, and gives algorithms that compute them; it uses them for faster computations of
limits and generalized ranks. The formal part contains the structure theorem, the bounds on the size
and the three algorithms with their costs in a charged model. Theorems 3.5, 3.10, 3.13 and 3.16,
Corollary 3.11, Lemma 3.12, Proposition 2.17 and Proposition 4.4(i).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.5(i) | `TopComb.InitialScaffold.exists_scaffold` | proved | Every well-founded poset has an initial scaffold. |
| Theorem 3.5(ii) | `TopComb.InitialScaffold.IsScaffold.minimalInitial` | proved | The inclusion of an initial scaffold is an initial functor, and its source has at most as many objects and morphisms as the source of any other initial functor to the poset. |
| Theorem 3.5(ii), initiality | `TopComb.InitialScaffold.IsScaffold.initial` | proved | The inclusion of an initial scaffold of a well-founded poset is an initial functor. |
| Theorem 3.5(iii) | `TopComb.InitialScaffold.IsMinimalInitial.embedding_image` | proved | If the poset has a finite initial scaffold, every minimal initial functor is injective on objects and faithful, and its image is an initial scaffold. |
| Proposition 2.17 | `TopComb.InitialScaffold.Subposet.initial_iff` | proved | The inclusion of a subposet is an initial functor if and only if its part below each point of the poset is connected. |
| Proposition 4.4(i) | `TopComb.InitialScaffold.mem_range_of_disconnected` | proved | Every point whose set of strictly smaller points is empty or disconnected lies in the image of every initial functor. |
| Proposition 4.4(ii), first step | `TopComb.InitialScaffold.exists_arrow_from_component` | proved-weaker | For each component of the points strictly below an image point, an initial functor has a morphism from that component to the point. |
| Definition 3.2, sources of relations | `TopComb.InitialScaffold.IsScaffold.isMin_source` | proved | A strict relation in an initial scaffold starts at a minimal element of the poset. |
| Theorem 3.5(ii), count of relations | `TopComb.InitialScaffold.IsScaffold.arrowLabel_injective` | proved | A relation in an initial scaffold is determined by its target and the component of its source below the target. |
| Lemma 3.12 | `TopComb.InitialScaffold.Grid.finite_minima` | proved | Every subset of the lattice of d-tuples of natural numbers has finitely many minimal elements. |
| Corollary 3.11 | `TopComb.InitialScaffold.Grid.finite_scaffold` | proved | Every order-convex subset of the lattice has a finite initial scaffold. |
| Theorem 3.10, objects and relations | `TopComb.InitialScaffold.Grid.arrow_bound` | proved | An initial scaffold of an order-convex subset is finite, and its number of morphisms, identities included, is at most d + 1 times its number of objects. |
| Theorem 3.10, lower bound | `TopComb.InitialScaffold.Grid.minima_le_arrows` | proved | Every initial scaffold of an order-convex subset with n minima has at least n morphisms, in every dimension. |
| Theorem 3.10, d ≤ 3 | `TopComb.InitialScaffold.Grid.arrows_le_linear` | proved | For d ≤ 3 every initial scaffold has at most (n + nd)(d + 1) morphisms. |
| Theorem 3.10, upper bound for d > 3 | `TopComb.InitialScaffold.Grid.arrows_le_quadratic` | proved | In every dimension every initial scaffold has at most n²(d + 1) morphisms. |
| Theorem 3.10, lower bound for d > 3 | `TopComb.InitialScaffold.Grid.exists_quadratic` | proved | For d > 3 and all a, b ≥ 1 there is a connected order-convex subset with a + b minima such that every initial scaffold has at least ab morphisms. |
| Theorem 3.13 | `TopComb.InitialScaffold.Hasse.compute_spec` | proved | From the Hasse diagram (V, E) of a finite poset, a depth-first search computes the relations of an initial scaffold with at most \|V\|(1 + 10\|E\|) charged operations. |
| Theorem 3.13, depth-first search | `TopComb.InitialScaffold.Search.visit_spec` | proved | The depth-first search with a worklist visits every point reachable from the seeds, and its cost is at most the length of the worklist plus the lengths of the adjacency lists of the unvisited points. |
| Definition 3.14 | `TopComb.InitialScaffold.Grid.presents_upset` | proved | The minima of an order-convex subset and of the remaining part of its upper set present the subset. |
| Theorem 3.16, extrema | `TopComb.InitialScaffold.Grid.presents_extrema` | proved | A finite order-convex subset is also presented by its minima and maxima. |
| Theorem 3.16(i) | `TopComb.InitialScaffold.Grid.fast_spec` | proved | For d = 2 and d = 3 and an input of n records, an algorithm computes the relations of an initial scaffold with at most 256 n(1 + ⌈log₂(37n)⌉) charged operations. |
| Theorem 3.16(i), batched queries | `TopComb.InitialScaffold.Sweep.batch_spec` | proved | The sweep returns exactly the requested prefix minima for a batch of planar queries, with at most twice the number of records in logarithmic charges. |
| Theorem 3.16(ii) | `TopComb.InitialScaffold.Grid.general_spec` | proved | In every dimension an algorithm that tests the joins of all pairs of minima computes the relations of an initial scaffold with at most (4 + 2d + 2d²)(n + 1)⁴ charged operations. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.InitialScaffold.exists_scaffold` | [Lean file](../../lib/TopComb/InitialScaffold/Basic.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.IsScaffold.minimalInitial` | [Lean file](../../lib/TopComb/InitialScaffold/Minimal.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.IsScaffold.initial` | [Lean file](../../lib/TopComb/InitialScaffold/Connected.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.IsMinimalInitial.embedding_image` | [Lean file](../../lib/TopComb/InitialScaffold/Minimal.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.Subposet.initial_iff` | [Lean file](../../lib/TopComb/InitialScaffold/Connected.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.mem_range_of_disconnected` | [Lean file](../../lib/TopComb/InitialScaffold/Image.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.exists_arrow_from_component` | [Lean file](../../lib/TopComb/InitialScaffold/Image.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.IsScaffold.isMin_source` | [Lean file](../../lib/TopComb/InitialScaffold/Basic.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.IsScaffold.arrowLabel_injective` | [Lean file](../../lib/TopComb/InitialScaffold/Minimal.lean) | [Audit](../../lib/Audit/InitialScaffold.lean) |
| `TopComb.InitialScaffold.Grid.finite_minima` | [Lean file](../../lib/TopComb/ScaffoldBounds/Grid.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.finite_scaffold` | [Lean file](../../lib/TopComb/ScaffoldBounds/Size.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.arrow_bound` | [Lean file](../../lib/TopComb/ScaffoldBounds/Size.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.minima_le_arrows` | [Lean file](../../lib/TopComb/ScaffoldBounds/Size.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.arrows_le_linear` | [Lean file](../../lib/TopComb/ScaffoldBounds/Size.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.arrows_le_quadratic` | [Lean file](../../lib/TopComb/ScaffoldBounds/Size.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.exists_quadratic` | [Lean file](../../lib/TopComb/ScaffoldBounds/Lower.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Hasse.compute_spec` | [Lean file](../../lib/TopComb/ScaffoldBounds/Hasse.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Search.visit_spec` | [Lean file](../../lib/TopComb/ScaffoldBounds/Search.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.presents_upset` | [Lean file](../../lib/TopComb/ScaffoldBounds/Presentation.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.presents_extrema` | [Lean file](../../lib/TopComb/ScaffoldBounds/Presentation.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.fast_spec` | [Lean file](../../lib/TopComb/ScaffoldBounds/Algorithms.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Sweep.batch_spec` | [Lean file](../../lib/TopComb/ScaffoldBounds/Sweep.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |
| `TopComb.InitialScaffold.Grid.general_spec` | [Lean file](../../lib/TopComb/ScaffoldBounds/Algorithms.lean) | [Audit](../../lib/Audit/LimitCompletion.lean) |

## Differences from the paper

The structure theorem is new in the paper, which names a related result of Brüstle, Desrochers and
Leblanc for full subposets. The formal proof of initiality is the printed induction. For minimality
it assigns to each morphism its target and the component of its source, in place of the generated
subcategory and the thin category in Section 4.

Minimality is stated by injections of the sets of objects and of morphisms, which is the comparison
of cardinalities in the paper. Competing categories in part (ii) may be in any universe. In part
(iii) minimality is required only against small categories in the universe of the poset.

Proposition 4.4(i) is proved for all posets, also without the assumption that the poset is
well-founded.

The size bounds, Corollary 3.11 and the algorithms of Theorem 3.16 need only order-convexity; the
paper assumes intervals, which are also connected. The upper bounds are proved by counting the
morphisms into each object, with the objects among the minima and the joins of pairs of minima, and
for d ≤ 3 among points that lower a single coordinate of a minimum, in place of the bounds on Betti
numbers of monomial ideals in Section 5.

Theorem 3.10 is read in the worst case: Θ(n²) for d > 3 means at most quadratic for all intervals
and at least quadratic for some, as in Example 5.16. For all intervals the lower bound is linear;
for instance an upper set in ℕ⁴ of an antichain in which only two coordinates vary has a scaffold
with O(n) relations.

Theorem 3.13 is read with the bound |V|(1 + 10|E|), which includes a scan of the vertices; for a
Hasse diagram without edges the output alone has |V| points, more than |V||E| = 0.

The algorithms are proved in a charged model: unit cost for operations on records and indexed marks,
and logarithmic charges for sorting and for updates and prefix minima in an augmented balanced tree,
which is charged and not implemented. Enumeration and choices among ties are noncomputable. In both
algorithms of Theorem 3.16 a graph on the axes replaces the open downset of Section 6.


## Not formalized

- Proposition 3.21 and Corollaries 3.22, 3.23, 3.29 and 3.30 on the computation of limits, and
  Corollaries 3.36 and 3.37 on generalized ranks.
- The results on monomial ideals and their Betti numbers in Section 5, which the formal proofs of
  Theorem 3.10 do not use.
- The slice construction of Section 6.2 and the proofs in Sections 7 and 8, including the
  computations over intervals in ℕ² by zigzag persistence.

## Sources consulted

- arXiv:2601.00209v3 (full text)
