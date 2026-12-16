module

public import TopBounds.Attr
public import TopComb.Nerve.NeighborhoodComplex

@[expose] public section

/-!
# Neighbourhood complexes of graphs

The neighbourhood complex `N(G)` of a finite simple graph `G` (`TopComb.neighborhoodPre G`, its
polyhedron `TopComb.Nerve.Poly (neighborhoodPre G)`): the nonempty sets of vertices with a common
neighbour (L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory
Ser. A 25 (1978); J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 130).

* `neighbourhood.conn`: Lovász's bound `χ(G) ≥ conn N(G) + 3`, the connectivity
  `conn N(KG(n, k)) ≥ n - 2k - 1` of the neighbourhood complex of the Kneser graph, and Kneser's
  conjecture `χ(KG(n, k)) ≥ n - 2k + 2` (the exact value is in `box-complex.kneser.z2`). The bound
  goes through the box complex `B₀(G)`: if `N(G)` is `(m - 1)`-connected, then `B₀(G)` is
  `m`-connected (the fiber lemma for posets, twice), so its coindex is at least `m + 1`. For the
  Kneser graph, the union of the sets of a face maps `N(KG(n, k))` onto the poset of subsets of
  `[n]` with `k` to `n - k` elements, whose order complex is shellable.
-/

namespace TopBounds.Neighbourhood

open TopComb NeighborhoodComplex

/-- **Lovász's bound**: if the neighbourhood complex `N(G)` is `(m - 1)`-connected, then
`χ(G) ≥ m + 2`; that is, `χ(G) ≥ conn N(G) + 3` (J. Matoušek, *Using the Borsuk–Ulam Theorem*,
Theorem 5.9.4). -/
@[topbounds "neighbourhood.conn"]
theorem le_chromaticNumber {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (h : ConnGE (Nerve.Poly (neighborhoodPre G)) ((m : ℤ) - 1)) :
    ((m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  natCast_le_chromaticNumber G h

/-- **If `N(G)` is `(m - 1)`-connected, then the box complex `B₀(G)` is `m`-connected.** -/
@[topbounds "neighbourhood.conn"]
theorem connGE_boxComplex {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (h : ConnGE (Nerve.Poly (neighborhoodPre G)) ((m : ℤ) - 1)) :
    ConnGE (FlagComplex.points (BoxComplex.graph G)) m :=
  connGE_points G h

/-- **The neighbourhood complex of the Kneser graph `KG(n, k)` is `(n - 2k - 1)`-connected**, for
`k ≥ 1`. -/
@[topbounds "neighbourhood.conn"]
theorem connGE_kneser {n k : ℕ} (hk : 1 ≤ k) :
    ConnGE (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)))
      ((n : ℤ) - 2 * k - 1) :=
  TopComb.NeighborhoodComplex.connGE_kneser hk

/-- **`conn N(KG(n, k)) ≥ n - 2k - 1`** for `k ≥ 1`. -/
@[topbounds "neighbourhood.conn"]
theorem le_conn_kneser {n k : ℕ} (hk : 1 ≤ k) :
    (((n : ℤ) - 2 * k - 1 : ℤ) : WithTop ℤ) ≤
      conn (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k))) :=
  le_conn_iff.mpr (connGE_kneser hk)

/-- **Kneser's conjecture** (Lovász): `χ(KG(n, k)) ≥ n - 2k + 2` for `n ≥ 2k ≥ 2`, by Lovász's
route through `N(KG(n, k))`. The exact value is `SimpleGraph.chromaticNumber_kneserGraph_fin`
(`TopBounds.BoxComplex.chromaticNumber_kneser`). -/
@[topbounds "neighbourhood.conn"]
theorem chromaticNumber_kneser_ge {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber :=
  TopComb.NeighborhoodComplex.chromaticNumber_kneser_ge hk h

end TopBounds.Neighbourhood
