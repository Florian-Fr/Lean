module

public import TopComb.Laplacian.VectorRepresentation
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Neighborhood packings and Betti numbers of independence complexes

A neighborhood packing of a graph `G` is a set `S` of vertices with pairwise distance at least `3`
(`IsNeighborhoodPacking`). Let `D` be the sum of the degrees of the vertices of `S`.

* `finrank_redHom_indep_le_of_isNeighborhoodPacking`: the `k`-th reduced Betti number of the
  independence complex of `G` is at most `∑_{m = |S|}^{k + 1} C(D, m) C(|V| - D, k + 1 - m)`.
* `IsNeighborhoodPacking.card_le_homologicalConnectivity`: in particular the homological
  connectivity of the independence complex is at least `|S|`.

This is Proposition 4.1 of A. Lew, *Laplacian eigenvalues of independence complexes via additive
compound matrices* (arXiv:2307.14496).
-/

@[expose] public section

open Module Finset

namespace TopComb.Laplacian

open SetChain AdditiveCompound

/-- A set of vertices of a graph is a **neighborhood packing** if the distance between any two of
its vertices is at least `3`. -/
def IsNeighborhoodPacking {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (S : Set V).Pairwise fun u v => 3 ≤ G.edist u v

/-- The number of sets with `n` elements that meet `N` in at least `q` elements. -/
theorem card_filter_le_card_inter {V : Type*} [Fintype V] [DecidableEq V] (N : Finset V)
    (n q : ℕ) : #{I ∈ (univ : Finset V).powersetCard n | q ≤ #(I ∩ N)} =
      ∑ m ∈ Icc q n, (#N).choose m * (Fintype.card V - #N).choose (n - m) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun I => #(I ∩ N)) (t := Icc q n)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [← Finset.card_compl, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
      ← Finset.card_product]
    refine Finset.card_nbij' (fun I => (I ∩ N, I ∩ Nᶜ)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_powersetCard]
        at hI
      have h1 := Finset.card_inter_add_card_sdiff I N
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hI.2⟩, Finset.inter_subset_right, ?_⟩
      dsimp only
      rw [← Finset.sdiff_eq_inter_compl]
      omega
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        at hp
      have h1 : Disjoint p.1 p.2 :=
        Disjoint.mono hp.1.1 hp.2.1 disjoint_compl_right
      have h2 : (p.1 ∪ p.2) ∩ N = p.1 := by
        ext x
        have h3 := @hp.1.1 x
        have h4 := @hp.2.1 x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at h4 ⊢
        tauto
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_powersetCard,
        h2, Finset.card_union_of_disjoint h1, hp.1.2, hp.2.2]
      exact ⟨⟨⟨Finset.subset_univ _, by omega⟩, hm.1⟩, trivial⟩
    · intro I _
      exact (Finset.inter_union_distrib_left I N Nᶜ).symm.trans (by simp)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        at hp
      refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_) <;>
      · have h3 := @hp.1.1 x
        have h4 := @hp.2.1 x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at h4 ⊢
        tauto
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hI
    exact Finset.mem_coe.2 (Finset.mem_Icc.2
      ⟨hI.2, (Finset.card_le_card Finset.inter_subset_left).trans hI.1.2.le⟩)

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

theorem IsNeighborhoodPacking.not_adj (hS : IsNeighborhoodPacking G S) {u v : V} (hu : u ∈ S)
    (hv : v ∈ S) : ¬ G.Adj u v := fun h => by
  have h1 : 3 ≤ G.edist u v := hS hu hv h.ne
  rw [SimpleGraph.edist_eq_one_iff_adj.2 h] at h1
  exact absurd h1 (by decide)

/-- Every vertex is adjacent to at most one vertex of a neighborhood packing. -/
theorem IsNeighborhoodPacking.eq_of_adj (hS : IsNeighborhoodPacking G S) {u v x : V} (hu : u ∈ S)
    (hv : v ∈ S) (hxu : G.Adj x u) (hxv : G.Adj x v) : u = v := by
  by_contra h
  have h2 : 3 ≤ G.edist u v := hS hu hv h
  have h1 := h2.trans
    (SimpleGraph.Walk.edist_le (.cons hxu.symm (.cons hxv .nil)))
  exact absurd h1 (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; decide)

variable [LinearOrder V] [Fintype V] [DecidableRel G.Adj]

/-- For the characteristic function of a neighborhood packing `S` as vertex weights, the symmetric
form of the weighted Laplacian matrix is diagonal, with the entry `1` at the neighbors of the
vertices of `S` and `0` elsewhere. -/
theorem IsNeighborhoodPacking.symWeightedLapMatrix_eq (hS : IsNeighborhoodPacking G S) :
    symWeightedLapMatrix G (fun v => if v ∈ S then 1 else 0) =
      Matrix.diagonal fun u => if u ∈ S.biUnion (fun x => G.neighborFinset x) then 1 else 0 := by
  classical
  ext u v
  rw [symWeightedLapMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left h, Finset.sum_filter]
    by_cases hu : u ∈ S.biUnion fun x => G.neighborFinset x
    · obtain ⟨x, hx, hxu⟩ := Finset.mem_biUnion.1 hu
      rw [SimpleGraph.mem_neighborFinset] at hxu
      rw [ite_eq_left hu, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
      · rw [ite_eq_left hxu.symm, ite_eq_left hx]
      · intro y _ hy
        by_cases h1 : G.Adj u y
        · rw [ite_eq_left h1, ite_eq_right fun h2 => hy (hS.eq_of_adj h2 hx h1 hxu.symm)]
        · rw [ite_eq_right h1]
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : G.Adj u y
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hu (Finset.mem_biUnion.2 ⟨y, h2, ?_⟩)]
        exact (G.mem_neighborFinset y u).2 h1.symm
      · rw [ite_eq_right h1]
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h1 : G.Adj u v
    · rw [ite_eq_left h1, neg_eq_zero, Real.sqrt_eq_zero']
      by_cases hu : u ∈ S
      · rw [ite_eq_right fun hv => hS.not_adj hu hv h1, mul_zero]
      · rw [ite_eq_right hu, zero_mul]
    · rw [ite_eq_right h1]

/-- **Neighborhood packings and Betti numbers of independence complexes**: let `S` be a neighborhood
packing of a graph `G` and let `D` be the sum of the degrees of the vertices of `S`. The dimension
of the `k`-th reduced homology of the independence complex of `G` is at most
`∑_{m = |S|}^{k + 1} C(D, m) C(|V| - D, k + 1 - m)`. Proposition 4.1 of arXiv:2307.14496. -/
theorem finrank_redHom_indep_le_of_isNeighborhoodPacking (hS : IsNeighborhoodPacking G S) (k : ℕ) :
    finrank ℝ (RedHom ℝ (cliqueFaces Gᶜ univ) k) ≤
      ∑ m ∈ Icc #S (k + 1), (∑ v ∈ S, G.degree v).choose m *
        (Fintype.card V - ∑ v ∈ S, G.degree v).choose (k + 1 - m) := by
  let w : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
  let N := S.biUnion fun x => G.neighborFinset x
  have hN : #N = ∑ v ∈ S, G.degree v := by
    refine Finset.card_biUnion fun u hu v hv huv => Finset.disjoint_left.2 fun x hx hx' => huv ?_
    rw [SimpleGraph.mem_neighborFinset] at hx hx'
    exact hS.eq_of_adj hu hv hx.symm hx'.symm
  have h1 := finrank_redHom_indep_le_of_nthLargest_le G hw
    (d := fun u => if u ∈ N then 1 else 0) (fun i => by
      rw [charpoly_weightedLapMatrix G hw, hS.symWeightedLapMatrix_eq, Matrix.charpoly_diagonal,
        roots_prod_X_sub_C]) k
  refine h1.trans (le_of_eq ?_)
  rw [← hN, ← card_filter_le_card_inter]
  refine congrArg Finset.card (Finset.filter_congr fun I _ => ?_)
  simp only [w, Finset.sum_boole, Nat.cast_le, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The homological connectivity of the independence complex of a graph is at least the size of
every neighborhood packing. -/
theorem IsNeighborhoodPacking.card_le_homologicalConnectivity (hS : IsNeighborhoodPacking G S) :
    (#S : ℕ∞) ≤ homologicalConnectivity (cliqueFaces Gᶜ univ) := by
  refine le_homologicalConnectivity_iff.2 fun j hj => ?_
  rcases j with _ | k
  · obtain ⟨v, -⟩ := Finset.card_pos.1 hj
    exact acyc_zero ℝ (singleton_mem_indep G v)
  · rw [← subsingleton_redHom_iff, ← finrank_zero_iff (R := ℝ)]
    have h1 := finrank_redHom_indep_le_of_isNeighborhoodPacking hS k
    rwa [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.le_zero] at h1

end TopComb.Laplacian
