module

public import TopComb.Planar.Minors

@[expose] public section

/-!
# Graphs without `K₅` as a minor have few edges

* `TopComb.ncard_edgeSet_add_six_le_of_not_isMinorOf`: a simple graph with `v ≥ 3` vertices of
  which the complete graph `K₅` is not a minor has at most `3 v - 6` edges.

The proof is by induction on `v`. If there were more edges, a subgraph has exactly `3 v - 5` edges,
hence a vertex `x` with at most five neighbours. A vertex with at most three neighbours is deleted;
an edge whose ends have at most two common neighbours is contracted, which removes at most three
edges (`TopComb.ncard_edgeSet_le_contractEdge`). If neither is possible, then `x` has four or five
neighbours, and each of them is adjacent to at least three of the others. For four neighbours these
form `K₅` with `x`; for five, the contraction of one edge between them gives `K₅`
(`TopComb.isMinorOf_top_five_of_neighbors`).

## References

* K. Wagner, *Über eine Eigenschaft der ebenen Komplexe*, Math. Ann. 114 (1937), 570–590.
* W. Mader, *Homomorphiesätze für Graphen*, Math. Ann. 178 (1968), 154–168, for the bounds
  `(p - 2) v - C(p - 1, 2)` for graphs without `K_p` as a minor, `p ≤ 7`.
-/

noncomputable section

open Set

namespace TopComb

variable {V : Type*} {G : SimpleGraph V}

/-- **The number of edges after the contraction of an edge.** The contraction of the edge `u v`
removes at most one edge and one more for every common neighbour of `u` and `v`. -/
theorem ncard_edgeSet_le_contractEdge [Finite V] {u v : V} (h : G.Adj u v) :
    G.edgeSet.ncard ≤
      (contractEdge G u v).edgeSet.ncard + (G.commonNeighbors u v).ncard + 1 := by
  classical
  let φ : V → {x // x ≠ v} := fun x => if hx : x = v then ⟨u, h.ne⟩ else ⟨x, hx⟩
  have hφv : φ v = ⟨u, h.ne⟩ := dite_eq_left rfl
  have hφ {x : V} (hx : x ≠ v) : φ x = ⟨x, hx⟩ := dite_eq_right hx
  -- the edges that are removed
  let B : Set (Sym2 V) := insert s(u, v) ((fun y => s(v, y)) '' G.commonNeighbors u v)
  have hB : B.ncard ≤ (G.commonNeighbors u v).ncard + 1 :=
    (ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_image_le (toFinite _)) 1)
  have h1 : (G.edgeSet \ B).ncard ≤ (contractEdge G u v).edgeSet.ncard := by
    refine ncard_le_ncard_of_injOn (Sym2.map φ) (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
      (toFinite _)
    · induction z using Sym2.ind with | _ x y => ?_
      obtain ⟨hxy, hz⟩ := hz
      have hxy : G.Adj x y := hxy
      change (contractEdge G u v).Adj (φ x) (φ y)
      have hne : s(x, y) ≠ s(u, v) := fun h => hz (Or.inl h)
      by_cases hx : x = v
      · subst hx
        rw [hφv, hφ hxy.ne']
        exact ⟨fun h => hne (by rw [show u = y from congrArg Subtype.val h, Sym2.eq_swap]),
          Or.inr (Or.inl ⟨rfl, hxy⟩)⟩
      · by_cases hy : y = v
        · subst hy
          rw [hφv, hφ hx]
          exact ⟨fun h => hne (by rw [show x = u from congrArg Subtype.val h]),
            Or.inr (Or.inr ⟨rfl, hxy⟩)⟩
        · rw [hφ hx, hφ hy]
          exact ⟨fun h => hxy.ne (congrArg Subtype.val h), Or.inl hxy⟩
    · -- an edge without `v` or at `v`
      have key {x y : V} (hxy : G.Adj x y) (hz : s(x, y) ∉ B) :
          (x ≠ v ∧ y ≠ v) ∨ ∃ y', s(x, y) = s(v, y') ∧ G.Adj v y' ∧ ¬ G.Adj u y' ∧ y' ≠ v := by
        have hc {y : V} (h1 : G.Adj v y) (hz : s(v, y) ∉ B) : ¬ G.Adj u y := fun h2 =>
          hz (Or.inr ⟨y, ⟨h2, h1⟩, rfl⟩)
        by_cases hx : x = v
        · subst hx
          exact Or.inr ⟨y, rfl, hxy, hc hxy hz, hxy.ne'⟩
        · by_cases hy : y = v
          · subst hy
            exact Or.inr ⟨x, Sym2.eq_swap, hxy.symm, hc hxy.symm (Sym2.eq_swap ▸ hz), hxy.ne⟩
          · exact Or.inl ⟨hx, hy⟩
      have hval (z : Sym2 V) (x y : V) (hz : z = s(x, y)) (hx : x ≠ v) (hy : y ≠ v) :
          (Sym2.map φ z).map Subtype.val = s(x, y) := by
        rw [hz, Sym2.map_mk, hφ hx, hφ hy]
        rfl
      have hval' (z : Sym2 V) (y : V) (hz : z = s(v, y)) (hy : y ≠ v) :
          (Sym2.map φ z).map Subtype.val = s(u, y) := by
        rw [hz, Sym2.map_mk, hφv, hφ hy]
        rfl
      induction z using Sym2.ind with | _ x y => ?_
      induction z' using Sym2.ind with | _ x' y' => ?_
      have hxy : G.Adj x y := hz.1
      have hxy' : G.Adj x' y' := hz'.1
      have hzz := congrArg (Sym2.map Subtype.val) hzz
      rcases key hz.1 hz.2 with ⟨h1, h2⟩ | ⟨w, h1, h2, h3, h4⟩ <;>
        rcases key hz'.1 hz'.2 with ⟨h1', h2'⟩ | ⟨w', h1', h2', h3', h4'⟩
      · rwa [hval _ _ _ rfl h1 h2, hval _ _ _ rfl h1' h2'] at hzz
      · rw [hval _ _ _ rfl h1 h2, hval' _ _ h1' h4'] at hzz
        exact (h3' (by rw [← SimpleGraph.mem_edgeSet, ← hzz]; exact hxy)).elim
      · rw [hval' _ _ h1 h4, hval _ _ _ rfl h1' h2'] at hzz
        exact (h3 (by rw [← SimpleGraph.mem_edgeSet, hzz]; exact hxy')).elim
      · rw [hval' _ _ h1 h4, hval' _ _ h1' h4', Sym2.congr_right] at hzz
        rw [h1, h1', hzz]
  have h2 := ncard_le_ncard_sdiff_add_ncard G.edgeSet B
  omega

theorem disjoint_pair_singleton {a c b : V} (h : b ≠ a) (h' : b ≠ c) :
    Disjoint ({a, c} : Set V) {b} :=
  disjoint_singleton_right.2 fun hb => hb.elim h h'

/-- A graph with six vertices that contains `K₆` without the edges `a b` and `c d` has the minor
`K₅`; it is obtained by the contraction of the edge `a c`. -/
theorem isMinorOf_top_five_of_adj {a b c d e x : V} (hac : G.Adj a c) (had : G.Adj a d)
    (hae : G.Adj a e) (hbc : G.Adj b c) (hbd : G.Adj b d) (hbe : G.Adj b e) (hce : G.Adj c e)
    (hde : G.Adj d e) (hxa : G.Adj x a) (hxb : G.Adj x b) (hxd : G.Adj x d)
    (hxe : G.Adj x e) (hab : a ≠ b) (hcd : c ≠ d) (hxc : x ≠ c) :
    IsMinorOf (⊤ : SimpleGraph (Fin 5)) G := by
  let B : Fin 5 → Set V := ![{a, c}, {b}, {d}, {e}, {x}]
  have hd (i j : Fin 5) (h : i < j) : Disjoint (B i) (B j) := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact disjoint_pair_singleton hab.symm hbc.ne
      | exact disjoint_pair_singleton had.ne' hcd.symm
      | exact disjoint_pair_singleton hae.ne' hce.ne'
      | exact disjoint_pair_singleton hxa.ne hxc
      | exact disjoint_singleton.2 hbd.ne
      | exact disjoint_singleton.2 hbe.ne
      | exact disjoint_singleton.2 hxb.ne'
      | exact disjoint_singleton.2 hde.ne
      | exact disjoint_singleton.2 hxd.ne'
      | exact disjoint_singleton.2 hxe.ne'
  have he (i j : Fin 5) (h : i < j) : ∃ v ∈ B i, ∃ v' ∈ B j, G.Adj v v' := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact ⟨c, Or.inr rfl, b, rfl, hbc.symm⟩
      | exact ⟨a, Or.inl rfl, d, rfl, had⟩
      | exact ⟨a, Or.inl rfl, e, rfl, hae⟩
      | exact ⟨a, Or.inl rfl, x, rfl, hxa.symm⟩
      | exact ⟨b, rfl, d, rfl, hbd⟩
      | exact ⟨b, rfl, e, rfl, hbe⟩
      | exact ⟨b, rfl, x, rfl, hxb.symm⟩
      | exact ⟨d, rfl, e, rfl, hde⟩
      | exact ⟨d, rfl, x, rfl, hxd.symm⟩
      | exact ⟨e, rfl, x, rfl, hxe.symm⟩
  refine ⟨B, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact SimpleGraph.induce_pair_connected_of_adj hac
    all_goals exact connected_induce_singleton _
  · exact (lt_or_gt_of_ne hij).elim (hd i j) fun h => (hd j i h).symm
  · rcases lt_or_gt_of_ne hij.ne with h | h
    · exact he i j h
    · obtain ⟨v, hv, v', hv', h⟩ := he j i h
      exact ⟨v', hv', v, hv, h.symm⟩

/-- If a vertex `x` has one to five neighbours, and each of them is adjacent to at least three other
neighbours of `x`, then `K₅` is a minor. -/
theorem isMinorOf_top_five_of_neighbors [Finite V] {x : V} (hx0 : (G.neighborSet x).Nonempty)
    (hx5 : (G.neighborSet x).ncard ≤ 5)
    (h : ∀ y, G.Adj x y → 3 ≤ (G.commonNeighbors x y).ncard) :
    IsMinorOf (⊤ : SimpleGraph (Fin 5)) G := by
  classical
  have := Fintype.ofFinite V
  set N : Finset V := G.neighborFinset x with hN
  have hNc : (G.neighborSet x).ncard = N.card := by
    rw [← SimpleGraph.coe_neighborFinset, ncard_coe_finset]
  have hmem {y : V} : y ∈ N ↔ G.Adj x y := SimpleGraph.mem_neighborFinset _ _ _
  rw [hNc] at hx5
  -- the nonneighbours of a neighbour among the others
  have h1 (y : V) (hy : y ∈ N) :
      (N.filter fun z => G.Adj y z).card + ((N.erase y).filter fun z => ¬ G.Adj y z).card + 1 =
        N.card ∧ 3 ≤ (N.filter fun z => G.Adj y z).card := by
    constructor
    · have h2 := Finset.card_filter_add_card_filter_not (s := N.erase y) (fun z => G.Adj y z)
      rw [Finset.card_erase_of_mem hy] at h2
      have h3 : (N.erase y).filter (fun z => G.Adj y z) = N.filter fun z => G.Adj y z := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
      rw [h3] at h2
      have := Finset.card_pos.2 ⟨y, hy⟩
      omega
    · refine (h y (hmem.1 hy)).trans_eq ?_
      rw [← ncard_coe_finset]
      congr 1
      ext z
      simp [SimpleGraph.mem_commonNeighbors, hmem]
  obtain ⟨y₀, hy₀⟩ := hx0
  have hN4 : 4 ≤ N.card := by
    have := h1 y₀ (hmem.2 hy₀)
    omega
  by_cases hcl : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → G.Adj y z
  · -- the neighbours are pairwise adjacent
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hN4
    have hxS : x ∉ S := fun hx => G.loopless.irrefl x (hmem.1 (hS hx))
    have hc : G.IsNClique 5 (insert x S) := by
      refine SimpleGraph.IsNClique.insert ⟨fun y hy z hz hyz => hcl y (hS hy) z (hS hz) hyz, hSc⟩
        fun y hy => hmem.1 (hS hy)
    exact isMinorOf_of_hom (SimpleGraph.topEmbeddingOfNotCliqueFree hc.not_cliqueFree).toHom
      (SimpleGraph.topEmbeddingOfNotCliqueFree hc.not_cliqueFree).injective
  · push Not at hcl
    obtain ⟨a, ha, b, hb, hab, hnab⟩ := hcl
    -- a neighbour has at most one nonneighbour among the others
    have h2 {y z w : V} (hy : y ∈ N) (hz : z ∈ N) (hw : w ∈ N) (hyz : y ≠ z) (hyw : y ≠ w)
        (h3 : ¬ G.Adj y z) (hzw : z ≠ w) : G.Adj y w := by
      by_contra h4
      have h5 : ({z, w} : Finset V) ⊆ (N.erase y).filter fun z => ¬ G.Adj y z := by
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyz.symm, hz⟩, h3⟩
        · obtain rfl := Finset.mem_singleton.1 hv
          exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyw.symm, hw⟩, h4⟩
      have h6 := Finset.card_le_card h5
      rw [Finset.card_pair hzw] at h6
      have := h1 y hy
      omega
    have hc5 : N.card = 5 := by
      have h3 : 0 < ((N.erase a).filter fun z => ¬ G.Adj a z).card :=
        Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hab.symm, hb⟩, hnab⟩⟩
      have := h1 a ha
      omega
    -- the other three neighbours
    have h3 : ((N.erase a).erase b).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hc5]
    obtain ⟨c, d, e, hcd, hce, hde, hE⟩ := Finset.card_eq_three.1 h3
    have h4 {y : V} (hy : y ∈ ({c, d, e} : Finset V)) : y ∈ N ∧ G.Adj a y ∧ G.Adj b y := by
      rw [← hE, Finset.mem_erase, Finset.mem_erase] at hy
      exact ⟨hy.2.2, h2 ha hb hy.2.2 hab hy.2.1.symm hnab hy.1.symm,
        h2 hb ha hy.2.2 hab.symm hy.1.symm (fun h => hnab h.symm) hy.2.1.symm⟩
    -- one of them is adjacent to both others
    have key {c d e : V} (hc : c ∈ N ∧ G.Adj a c ∧ G.Adj b c) (hd : d ∈ N ∧ G.Adj a d ∧ G.Adj b d)
        (he : e ∈ N ∧ G.Adj a e ∧ G.Adj b e) (hcd : c ≠ d) (h5 : G.Adj c e) (h6 : G.Adj d e) :
        IsMinorOf (⊤ : SimpleGraph (Fin 5)) G :=
      isMinorOf_top_five_of_adj hc.2.1 hd.2.1 he.2.1 hc.2.2 hd.2.2 he.2.2 h5 h6 (hmem.1 ha)
        (hmem.1 hb) (hmem.1 hd.1) (hmem.1 he.1) hab hcd (hmem.1 hc.1).ne
    have hc := h4 (y := c) (by simp)
    have hd := h4 (y := d) (by simp)
    have he := h4 (y := e) (by simp)
    by_cases h5 : G.Adj c e
    · by_cases h6 : G.Adj d e
      · exact key hc hd he hcd h5 h6
      · exact key hd he hc hde (h2 hd.1 he.1 hc.1 hde hcd.symm h6 hce.symm) h5.symm
    · exact key hc he hd hce (h2 hc.1 he.1 hd.1 hce hcd h5 hde.symm)
        (h2 he.1 hc.1 hd.1 hce.symm hde.symm (fun h => h5 h.symm) hcd)

/-- **A simple graph with `v ≥ 3` vertices without the minor `K₅` has at most `3 v - 6` edges.** -/
theorem ncard_edgeSet_add_six_le_of_not_isMinorOf [Finite V]
    (h : ¬ IsMinorOf (⊤ : SimpleGraph (Fin 5)) G) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_contra! hG
    rw [hn] at hV
    -- a subgraph with exactly `3 n - 5` edges
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := G.edgeSet) (n := 3 * n - 5) (by omega)
    obtain ⟨H, hHG, hHe⟩ : ∃ H ≤ G, H.edgeSet = S := by
      refine ⟨SimpleGraph.fromEdgeSet S, fun a b hab =>
        hS ((SimpleGraph.fromEdgeSet_adj _).1 hab).1, ?_⟩
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine sdiff_eq_left.2 (disjoint_left.2 fun z hz hd => ?_)
      exact G.not_isDiag_of_mem_edgeSet (hS hz) hd
    have hHm : ¬ IsMinorOf (⊤ : SimpleGraph (Fin 5)) H := fun h' =>
      h (h'.trans (isMinorOf_of_le hHG))
    have := Fintype.ofFinite V
    have hcard : Fintype.card V = n := by rw [← Nat.card_eq_fintype_card, hn]
    have hHc : H.edgeFinset.card = 3 * n - 5 := by
      rw [← ncard_coe_finset, SimpleGraph.coe_edgeFinset, hHe, hSc]
    have hsub (v : V) : Nat.card {x // x ≠ v} = n - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    have hn4 : 5 ≤ n := by
      have h1 := H.card_edgeFinset_le_card_choose_two
      rw [hHc, hcard] at h1
      by_contra! hn
      interval_cases n <;> simp [Nat.choose] at h1
    -- a vertex with at most five neighbours
    obtain ⟨x, hx⟩ : ∃ x, H.degree x ≤ 5 := by
      by_contra! h1
      have h2 := Finset.sum_le_sum fun (v : V) (_ : v ∈ Finset.univ) => Nat.succ_le_of_lt (h1 v)
      rw [H.sum_degrees_eq_twice_card_edges, hHc, Finset.sum_const, Finset.card_univ, hcard,
        smul_eq_mul] at h2
      omega
    have hdeg (v : V) : (H.neighborSet v).ncard = H.degree v := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    by_cases hx3 : H.degree x ≤ 3
    · -- deletion of a vertex
      have h1 := ih (n - 1) (by omega) (V := ({x}ᶜ : Set V)) (G := H.induce {x}ᶜ)
        (fun h' => hHm (h'.trans (isMinorOf_induce _)))
        (by rw [show Nat.card ({x}ᶜ : Set V) = n - 1 from hsub x]; omega) (hsub x)
      have h2 := H.card_edgeFinset_induce_compl_singleton x
      rw [H.card_edgeFinset_deleteIncidenceSet, hHc] at h2
      rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset] at h1
      omega
    · refine hHm (isMinorOf_top_five_of_neighbors (x := x) ?_ (by rwa [hdeg]) fun y hy => ?_)
      · exact (ncard_pos).1 (by rw [hdeg]; omega)
      · -- otherwise the edge `x y` is contracted
        by_contra! h1
        have h2 := ih (n - 1) (by omega) (V := {z // z ≠ y}) (G := contractEdge H x y)
          (fun h' => hHm (h'.trans (isMinorOf_contractEdge hy))) (by rw [hsub]; omega) (hsub y)
        have h3 := ncard_edgeSet_le_contractEdge hy
        rw [hHe, hSc] at h3
        omega

end TopComb
