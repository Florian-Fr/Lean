module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import TopComb.Graph.ConnectedSums

/-!
# The components of the induced subgraphs of trees and cycles

Let `b_k(G)` be the sum of `cc(G[W]) - 1` over the sets `W` of `k` vertices of a finite graph `G`,
where `cc(G[W])` is the number of connected components of the induced subgraph.

* `TopComb.GraphSums.exists_isIteratedConnectedSum_of_isTree`: a tree with `n + 1` vertices,
  `n ≥ 1`, is a `1`-connected sum of `n` complete graphs with two vertices.
* `TopComb.GraphSums.specialBetti_of_isTree`: **`b_k = (k - 1) C(n, k)` for every tree with `n + 1`
  vertices.**
* `TopComb.GraphSums.sum_specialBetti_compl_singleton`: the sum of the numbers `b_k` of the graphs
  `G - v` is `(n - k) b_k(G)`.
* `TopComb.GraphSums.specialBetti_of_iso_cycleGraph`: **`b_k = n (k - 1) / (n - k) · C(n - 2, k)`
  for the `n`-gon and `k ≠ n`, and `b_n = 0`.**

## References

* W. Bruns, T. Hibi, *Cohen–Macaulay partially ordered sets with pure resolutions*, European J.
  Combin. 19 (1998), 779–785.
* S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked polytope*,
  arXiv:0902.2444.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.InducedComponents

universe u

namespace TopComb.GraphSums

/-! ### Trees -/

section Trees

variable {V : Type u} {T : SimpleGraph V}

/-- A graph with a vertex `v` of degree one is a `1`-connected sum of the graph without `v` and the
graph of the edge at `v`. -/
theorem isConnectedSum_of_neighbor {u v : V} (huv : T.Adj v u) (h : ∀ w, T.Adj v w → w = u) :
    IsConnectedSum 1 (T.induce ({v}ᶜ : Set V)) (⊤ : SimpleGraph (ULift.{u} Bool)) T := by
  classical
  have hu : u ∈ ({v}ᶜ : Set V) := huv.ne'
  let e : ULift.{u} Bool ↪ V := ⟨fun b => if b.down then v else u, by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    · rfl
    · exact absurd h huv.ne'
    · exact absurd h huv.ne
    · rfl⟩
  have he : ∀ b, e b = if b.down then v else u := fun _ => rfl
  have hr : Set.range e = {v, u} := by
    ext x
    constructor
    · rintro ⟨⟨_ | _⟩, rfl⟩
      · exact .inr rfl
      · exact .inl rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨true⟩, rfl⟩
      · exact ⟨⟨false⟩, rfl⟩
  have hs : Set.range (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set V))) = {v}ᶜ := Subtype.range_coe
  refine ⟨{⟨u, hu⟩}, {⟨false⟩}, Function.Embedding.subtype _, e, card_singleton _, card_singleton _,
    ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩⟩
  · rw [hs, hr]
    ext x
    by_cases hx : x = v <;> simp [hx]
  · rw [hs, hr]
    ext x
    by_cases hx : x = v
    · subst hx
      simpa using huv.ne
    · simp [hx]
  · simp [he]
  · ext x y
    rw [sup_adj, map_adj, map_adj]
    constructor
    · intro hxy
      by_cases hx : x = v
      · subst hx
        obtain rfl := h y hxy
        exact .inr ⟨⟨true⟩, ⟨false⟩, by simp, rfl, rfl⟩
      by_cases hy : y = v
      · subst hy
        obtain rfl := h x hxy.symm
        exact .inr ⟨⟨false⟩, ⟨true⟩, by simp, rfl, rfl⟩
      exact .inl ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩
    · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨⟨a⟩, ⟨b⟩, hab, rfl, rfl⟩)
      · exact hab
      · cases a <;> cases b
        · exact absurd rfl hab
        · exact huv.symm
        · exact huv
        · exact absurd rfl hab

/-- **Every tree with `n + 1 ≥ 2` vertices is a `1`-connected sum of `n` complete graphs with two
vertices.** -/
theorem exists_isIteratedConnectedSum_of_isTree [Finite V] {n : ℕ} (hn : 1 ≤ n) (hT : T.IsTree)
    (hV : Nat.card V = n + 1) : ∃ (V₁ : Type u) (G₁ : SimpleGraph V₁)
      (l : List (Σ W : Type u, SimpleGraph W)), IsIteratedConnectedSum 1 G₁ l T ∧
        (G₁ = ⊤ ∧ Nat.card V₁ = 2) ∧ (∀ H ∈ l, H.2 = ⊤ ∧ Nat.card H.1 = 2) ∧ l.length + 1 = n := by
  classical
  induction n, hn using Nat.le_induction generalizing V with
  | base =>
    refine ⟨V, T, [], .refl 1 T, ⟨?_, hV⟩, by simp, rfl⟩
    ext x y
    refine ⟨fun h => h.ne, fun h => ?_⟩
    by_contra hxy
    have h1 : ∀ z, ¬ T.Adj x z := by
      intro z hz
      have h2 : ({x, y, z} : Set V).ncard ≤ 2 := by
        have := Set.ncard_le_ncard (Set.subset_univ ({x, y, z} : Set V)) (Set.toFinite _)
        rwa [Set.ncard_univ, hV] at this
      have h3 : y ≠ z := fun h' => hxy (h' ▸ hz)
      rw [Set.ncard_insert_of_notMem (by simp [hz.ne, show x ≠ y from h]), Set.ncard_pair h3] at h2
      omega
    obtain ⟨p⟩ := hT.connected.preconnected x y
    cases p with
    | nil => exact h rfl
    | cons h' _ => exact h1 _ h'
  | succ n hn ih =>
    have := Fintype.ofFinite V
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hu, hu'⟩ := degree_eq_one_iff_existsUnique_adj.1 hv
    have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
    have hc : Nat.card ({v}ᶜ : Set V) = n + 1 := by
      have := Set.ncard_add_ncard_compl ({v} : Set V)
      rw [Set.ncard_singleton, hV] at this
      rw [Nat.card_coe_set_eq]
      omega
    obtain ⟨V₁, G₁, l, h1, h2, h3, h4⟩ := ih hT' hc
    refine ⟨V₁, G₁, _, h1.append_singleton (isConnectedSum_of_neighbor hu hu'), h2, fun H hH => ?_,
      by rw [List.length_append, List.length_singleton, h4]⟩
    rcases List.mem_append.1 hH with hH | hH
    · exact h3 H hH
    · obtain rfl := List.mem_singleton.1 hH
      exact ⟨rfl, by simp⟩

/-- **The numbers `b_k` of a tree**: Corollary 3.6 of arXiv:0902.2444 (W. Bruns, T. Hibi, 1998). For
every tree `T` with `n + 1` vertices `b_k(T) = (k - 1) C(n, k)`. -/
theorem specialBetti_of_isTree [Fintype V] {n : ℕ} (hT : T.IsTree) (hV : Fintype.card V = n + 1)
    (k : ℕ) : specialBetti T k = ((k : ℤ) - 1) * n.choose k := by
  rcases n with - | n
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hV.le
    rcases k with - | k
    · simp
    · rw [specialBetti_top (Nat.succ_ne_zero k) (Subsingleton.elim _ _), Nat.choose_zero_succ,
        Nat.cast_zero, mul_zero]
  · obtain ⟨V₁, G₁, l, h1, h2, h3, h4⟩ := exists_isIteratedConnectedSum_of_isTree
      (Nat.succ_pos n) hT (Nat.card_eq_fintype_card.trans hV)
    exact specialBetti_of_complete h1 h2 h3 h4 k

end Trees

/-! ### Cycles -/

section Cycles

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Deleting a vertex**: the sum of the numbers `b_k` of the graphs `G - v` over the `n` vertices
`v` of `G` is `(n - k) b_k(G)`. -/
theorem sum_specialBetti_compl_singleton (G : SimpleGraph V) (k : ℕ)
    [∀ v, Fintype ↥({v}ᶜ : Set V)] :
    ∑ v, specialBetti (G.induce ({v}ᶜ : Set V)) k =
      ((Fintype.card V : ℤ) - k) * specialBetti G k := by
  classical
  have h1 : ∀ v, specialBetti (G.induce ({v}ᶜ : Set V)) k =
      ∑ W ∈ powersetCard k (univ : Finset V),
        if v ∉ W then (numComponents G W : ℤ) - 1 else 0 := fun v => by
    rw [specialBetti_eq_sum_map (Embedding.induce ({v}ᶜ : Set V)) k, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext W
    have h2 : (univ : Finset ↥({v}ᶜ : Set V)).map
        (Embedding.induce (G := G) ({v}ᶜ : Set V)).toEmbedding = {v}ᶜ := by
      ext x
      simp
    rw [h2, mem_filter, mem_powersetCard, mem_powersetCard, subset_compl_comm,
      singleton_subset_iff, mem_compl]
    exact ⟨fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [sum_congr rfl fun v _ => h1 v, sum_comm, specialBetti, mul_sum]
  refine sum_congr rfl fun W hW => ?_
  have h3 := (mem_powersetCard.1 hW).2
  have h4 : (univ.filter fun v => v ∉ W) = Wᶜ := by ext v; simp
  have h5 : W.card ≤ Fintype.card V := card_le_univ W
  rw [← sum_filter, sum_const, h4, card_compl, h3, nsmul_eq_mul, Nat.cast_sub (h3 ▸ h5)]

/-- A cycle without its last vertex is a path. -/
def cycleGraphDeleteLast (m : ℕ) :
    pathGraph (m + 2) ≃g (cycleGraph (m + 3)).induce ({Fin.last (m + 2)}ᶜ : Set (Fin (m + 3))) where
  toEquiv := Equiv.ofBijective (fun i => ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩)
    ⟨fun i j h => Fin.castSucc_injective _ (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hx
      exact ⟨i, rfl⟩⟩
  map_rel_iff' {i j} := by
    change (cycleGraph (m + 3)).Adj i.castSucc j.castSucc ↔ _
    rw [cycleGraph_adj', pathGraph_adj, Fin.val_sub, Fin.val_sub, Fin.val_castSucc,
      Fin.val_castSucc]
    have hi := i.2
    have hj := j.2
    rcases lt_trichotomy i.val j.val with h | h | h
    · rw [Nat.mod_eq_of_lt (by omega : m + 3 - j.val + i.val < m + 3),
        show m + 3 - i.val + j.val = j.val - i.val + (m + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [h, Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : m + 3 - i.val + j.val < m + 3),
        show m + 3 - j.val + i.val = i.val - j.val + (m + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- The rotations of a cycle. -/
def cycleGraphRotate (m : ℕ) (c : Fin (m + 2)) : cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.addRight c
  map_rel_iff' {i j} := by
    rw [cycleGraph_adj, cycleGraph_adj, Equiv.coe_addRight, add_sub_add_right_eq_sub,
      add_sub_add_right_eq_sub]

/-- A cycle without one of its vertices is a tree. -/
theorem isTree_cycleGraph_induce_compl (m : ℕ) (v : Fin (m + 3)) :
    ((cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3)))).IsTree := by
  let e := cycleGraphRotate (m + 1) (v - Fin.last (m + 2))
  have he : e (Fin.last (m + 2)) = v := by
    change Fin.last (m + 2) + (v - Fin.last (m + 2)) = v
    exact add_sub_cancel _ _
  let f : (cycleGraph (m + 3)).induce ({Fin.last (m + 2)}ᶜ : Set (Fin (m + 3))) ≃g
      (cycleGraph (m + 3)).induce ({v}ᶜ : Set (Fin (m + 3))) :=
    { toEquiv := e.toEquiv.subtypeEquiv fun x => by
        change x ≠ _ ↔ e x ≠ v
        rw [← he, e.injective.ne_iff]
      map_rel_iff' := e.map_adj_iff }
  exact (Iso.isTree_iff ((cycleGraphDeleteLast m).trans f)).1 (isTree_pathGraph_add_one (m + 1))

/-- **The numbers `b_k` of an `n`-gon**: Corollary 3.7 of arXiv:0902.2444 (W. Bruns, T. Hibi, 1998).
If `G` is a cycle with `n` vertices, then `b_n(G) = 0`, and
`b_k(G) = n (k - 1) / (n - k) · C(n - 2, k)` for `k ≠ n`. -/
theorem specialBetti_of_iso_cycleGraph {n : ℕ} (hn : 3 ≤ n) (e : cycleGraph n ≃g G) (k : ℕ) :
    (specialBetti G k : ℚ) =
      if k = n then 0 else n * ((k : ℚ) - 1) / (n - k) * (n - 2).choose k := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [← specialBetti_congr e]
  split_ifs with hk
  · subst hk
    have h1 := specialBetti_card (G := cycleGraph (m + 3))
    rw [Fintype.card_fin, numComponents_of_connected] at h1
    · rw [h1]
      norm_num
    · rw [coe_univ, (induceUnivIso _).connected_iff]
      exact connected_cycleGraph_add_one
  · have h1 := sum_specialBetti_compl_singleton (cycleGraph (m + 3)) k
    rw [sum_congr rfl fun v _ => specialBetti_of_isTree (n := m + 1)
      (isTree_cycleGraph_induce_compl m v) (by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,
          Nat.card_eq_fintype_card, Fintype.card_fin]
        rfl) k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : ((m + 3 : ℕ) : ℚ) - k ≠ 0 := sub_ne_zero.2 fun h => hk (Nat.cast_injective h).symm
    have h3 : ((m + 3 : ℕ) : ℚ) * (((k : ℚ) - 1) * (m + 1).choose k) =
        (((m + 3 : ℕ) : ℚ) - k) * specialBetti (cycleGraph (m + 3)) k := by
      exact_mod_cast h1
    rw [show m + 3 - 2 = m + 1 by omega, div_mul_eq_mul_div, eq_div_iff h2, mul_comm, ← h3]
    ring

end Cycles

end TopComb.GraphSums
