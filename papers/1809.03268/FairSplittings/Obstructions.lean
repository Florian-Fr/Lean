module

public import FairSplittings.Path
public import TopComb.Tverberg.GraphTverberg

/-!
# The obstructions of Engström and Hell

Theorems 5.1 (Engström) and 6.4 (Hell) of arXiv:1809.03268, cited there, in the form used by the
package. Both come from the connectivity of the independence complex of `G □ K_q`
(`TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom`,
`TopComb.IndCx.isConnBelow_indCx_boxGraph_of_paths`) and the equivariant obstruction
`TopComb.not_exists_srMap_deletedJoin_avoidEdges`. For the graphs of Engström's and Hell's
theorems on `N + 1` vertices, `Ind(G □ K_q)` is `(N - 1)`-connected, so the obstruction holds for
`S(W_q^{⊕n})` whenever `(q - 1) * n + 1 ≤ N + 1`. A graph with more edges has a smaller deleted
join of its independence complex, so the obstruction passes to subgraphs.
-/

@[expose] public section

noncomputable section

open Finset TopComb TopologicalSpace

namespace FairSplittings

variable {V : Type} [Fintype V] [DecidableEq V] {q n N : ℕ}

/-- The vertices at distance two from `v`: not `v`, not adjacent to `v`, and with a common
neighbour with `v` (the set `N²(v)` of Theorem 5.1 of arXiv:1809.03268). -/
def distTwo (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u ∧ ∃ w, G.Adj v w ∧ G.Adj w u

/-- The library's form of Engström's local condition. -/
theorem engstrom_nbr_of_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ v, 2 * G.degree v + (distTwo G v).card < q) (v : V) :
    2 * (IndCx.nbr G univ v).card + (IndCx.nbr2 G univ v).card < q := by
  have hn2 : IndCx.nbr2 G univ v = distTwo G v := by
    ext u
    simp [IndCx.mem_nbr2, distTwo]
  rw [nbr_univ_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree, hn2]
  exact h v

/-- A subgraph has a larger deleted join of its independence complex. -/
theorem deletedJoin_indCx_subset {G H : SimpleGraph (Fin (N + 1))} (h : G ≤ H) :
    deletedJoin q (indCx H) ⊆ deletedJoin q (indCx G) := by
  intro z hz
  refine ⟨hz.1, fun i hi => ?_⟩
  obtain ⟨hne, hind⟩ := mem_indCx.mp (hz.2 i hi)
  exact mem_indCx.mpr ⟨hne, fun v hv w hw hadj => hind v hv w hw (h hadj)⟩

/-- Monotonicity in the graph: the obstruction for a graph passes to its subgraphs. -/
theorem not_exists_srMap_of_le {G H : SimpleGraph (Fin (N + 1))} (h : G ≤ H)
    (hH : ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx H)) (SW q n) F) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F :=
  fun ⟨F, hF⟩ => hH ⟨F, hF.mono (deletedJoin_indCx_subset h) subset_rfl⟩

/-- If `Ind(G □ K_q)` is `(N - 1)`-connected for a prime power `q` and a graph `G` on at least
`(q - 1) * n + 1` vertices, the deleted join of `Ind(G)` has no `𝔖_q`-map to `S(W_q^{⊕n})`. -/
theorem not_exists_srMap_of_isConnBelow (hpp : IsPrimePow q) (G : SimpleGraph (Fin (N + 1)))
    (hN : (q - 1) * n ≤ N) (hconn : IsConnBelow N (graphBoxCx G q).Realization) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F := by
  rintro ⟨F, hF⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x⟩ := hconn.1
    have hx := hF.mapsTo (graphBoxToJ_mem_SigmaK x)
    simp [SW] at hx
  · exact not_exists_srMap_deletedJoin_avoidEdges hpp hn G (hconn.mono hN)
      (exists_srMap_SW_iff.1 ⟨F, hF⟩)

/-- Engström's obstruction with the library's neighbourhood counts. -/
theorem not_exists_srMap_of_engstrom (hpp : IsPrimePow q) (G : SimpleGraph (Fin (N + 1)))
    [DecidableRel G.Adj] (hN : (q - 1) * n ≤ N)
    (h : ∀ v, 2 * (IndCx.nbr G univ v).card + (IndCx.nbr2 G univ v).card < q) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F :=
  not_exists_srMap_of_isConnBelow hpp G hN
    (by simpa using IndCx.isConnBelow_indCx_boxGraph_of_engstrom (q := q) h)

/-- **Theorem 5.1 of arXiv:1809.03268** (Engström, cited): for a prime power `q` and a graph `G`
on at least `(q - 1) * n + 1` vertices with `2 |N(v)| + |N²(v)| < q` for every vertex `v`, there
is no `𝔖_q`-map from the deleted join of `Ind(G)` to `S(W_q^{⊕n})`. -/
theorem theorem_5_1 (hpp : IsPrimePow q) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (hN : (q - 1) * n + 1 ≤ N + 1)
    (h : ∀ v, 2 * G.degree v + (distTwo G v).card < q) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F :=
  not_exists_srMap_of_engstrom hpp G (by omega) (engstrom_nbr_of_degree G h)

/-- Hell's obstruction for a graph with an injective rank in which every vertex has at most one
neighbour of larger and at most one of smaller rank (a disjoint union of paths). -/
theorem not_exists_srMap_of_rank (hpp : IsPrimePow q) (hq : 4 ≤ q)
    (G : SimpleGraph (Fin (N + 1))) (hN : (q - 1) * n ≤ N)
    (φ : Fin (N + 1) → ℕ) (hφ : Function.Injective φ)
    (hup : ∀ x y z, G.Adj x y → G.Adj x z → φ x < φ y → φ x < φ z → y = z)
    (hdown : ∀ x y z, G.Adj x y → G.Adj x z → φ y < φ x → φ z < φ x → y = z) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F := by
  classical
  have h := IndCx.pathConditions_of_rank (G := G) φ hφ hup hdown
  exact not_exists_srMap_of_isConnBelow hpp G hN
    (by simpa using IndCx.isConnBelow_indCx_boxGraph_of_paths (q := q) hq h.1 h.2)

/-- **Theorem 6.4 of arXiv:1809.03268** (Hell, cited): for a prime power `q ≥ 4` and a simple
path `P` on at least `(q - 1) * n + 1` vertices, there is no `𝔖_q`-map from the deleted join of
`Ind(P)` to `S(W_q^{⊕n})`. -/
theorem theorem_6_4 (hpp : IsPrimePow q) (hq : 4 ≤ q) (P : SimpleGraph (Fin (N + 1)))
    (hP : IsSimplePath P) (hN : (q - 1) * n + 1 ≤ N + 1) :
    ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx P)) (SW q n) F := by
  obtain ⟨e, he⟩ := hP.exists_order
  have hstep {x y z} (hy : P.Adj x y) (hz : P.Adj x z)
      (h : (e y).val = (e z).val) : y = z :=
    e.injective (Fin.ext h)
  refine not_exists_srMap_of_rank hpp hq P (by omega) (fun v => (e v).val)
    (fun v w h => e.injective (Fin.ext h)) (fun x y z hy hz hxy hxz => ?_)
    (fun x y z hy hz hxy hxz => ?_)
  · have h1 := he x y hy
    have h2 := he x z hz
    unfold Nat.dist at h1 h2
    exact hstep hy hz (by omega)
  · have h1 := he x y hy
    have h2 := he x z hz
    unfold Nat.dist at h1 h2
    exact hstep hy hz (by omega)

end FairSplittings
