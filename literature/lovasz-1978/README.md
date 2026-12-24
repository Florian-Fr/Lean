# Kneser's conjecture, chromatic number, and homotopy

László Lovász, *Kneser's conjecture, chromatic number, and homotopy*, Journal of Combinatorial
Theory, Series A 25(3), 319–324 (1978).

Source: doi:10.1016/0097-3165(78)90022-5 — https://doi.org/10.1016/0097-3165(78)90022-5

Formalized in this collection; the authors of the paper were not involved.

A topological lower bound on graph chromatic number, applied to Kneser graphs. Neighborhood-complex
connectivity bound, connectivity of Kneser graph neighborhood complex, and Kneser's conjecture.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 (p. 320), in the (k − 2)-connected form of the abstract | `TopComb.NeighborhoodComplex.natCast_le_chromaticNumber` | proved | Set k = m + 1. Then (m − 1)-connectivity implies χ ≥ m + 2. This is the version used in the abstract and argument. |
| Theorem 3 (p. 321), connectivity of N(KG_{n,k}) | `TopComb.NeighborhoodComplex.connGE_kneser` | proved-weaker | For 1≤k, ConnGE of KG(n,k) is at least n−2k−1; with Lovász's old notation KG_{k,d} on 2k+d elements this is d−1. |
| Theorem 1 (p. 319), Kneser's conjecture (lower bound) | `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge` | proved | For k≥1 and n≥2k, χ(KG(n,k))≥n−2k+2. The evident upper bound gives equality. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.NeighborhoodComplex.natCast_le_chromaticNumber` | [Lean file](../../lib/TopComb/Nerve/NeighborhoodComplex.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.NeighborhoodComplex.connGE_kneser` | [Lean file](../../lib/TopComb/Nerve/NeighborhoodComplex.lean) | [Audit](../../lib/Audit/Nerve.lean) |
| `TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge` | [Lean file](../../lib/TopComb/Nerve/NeighborhoodComplex.lean) | [Audit](../../lib/Audit/Nerve.lean) |

## Differences from the paper

Uses Fin n and positive k; connectivity represented by integer-valued ConnGE; χ valued in extended
naturals.

Notation: the paper's KG_{n,k} is the Kneser graph of the n-subsets of a (2n+k)-element set, which
is SimpleGraph.kneserGraph (Fin (2n+k)) n in Lean. The neighbourhood complex N(G) has as faces the
nonempty sets of vertices with a common neighbour.

In the hypothesis of Theorem 2 “(k + 2)-connected” is read as “(k − 2)-connected”, the form used in
the abstract, the proof and the deduction of Theorem 1; that is the form formalized. The Lean proof
goes through the box complex B₀(G) and its coindex.

Theorem 3: for n < 2k the Lean statement is vacuous (connectivity index at most −2); for the paper's
KG_{n,k} it is (k − 1)-connectedness. Theorem 1 is derived from Theorems 2 and 3, as in the paper.

For Theorem 2 put m = k − 1 in the Lean result. Connectivity m − 1 then precludes a coloring with k
colors. For Theorem 3 only the ground set of size 2n + k is used, where the union bound n + k says
precisely that the vertices have a common neighbor.


## Not formalized

- The upper bound (the coloring with k + 2 colors) is vendored code
  (SimpleGraph.colorable_kneserGraph_fin) and is not listed.
- Theorem 3 for a ground set of arbitrary size, apart from the Kneser instance.
- Theorem 1′ is not mapped as a separate statement.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/0097316578900225 (publisher text, pp. 319–323,
  abstract, Theorems 1, 1′, 2 and 3, and proof of Theorem 2)
