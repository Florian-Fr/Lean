module

public import TopComb.Planar.CompleteMinorFree
public import Mathlib.Basic.Real.Basic

/-! # Edges of graphs without a complete minor

A finite simple graph with `n` vertices of which the complete graph `K_{t+1}` is not a minor has at
most `2^(t - 1) n` edges (`two_mul_ncard_edgeSet_le`). The proof contracts edges until every edge
is contained in many triangles and then passes to the neighbourhood of a vertex. The bounds of
order `t √(log t) n` of A. V. Kostochka and A. Thomason are not proved here; the results that
depend on such a bound are stated for any number `r` with the property `HasEdgeBound t r`, that at
most `r n` edges are possible.

The second result is about a set `A` of pairwise nonadjacent vertices with at least `t` neighbours
each (`ncard_edgeSet_induce_compl_add_ncard_le`): if `K_{t+1}` is not a minor, then the number of
edges outside of `A` plus the number of elements of `A` is at most `r` times the number of vertices
outside of `A`.

## References

* K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour, *A relative of Hadwiger's conjecture*,
  SIAM J. Discrete Math. 29 (2015), 2385–2388, arXiv:1407.5236.
-/

@[expose] public section

open Set

universe u

namespace TopComb

namespace DefectiveColoring

variable {V : Type u} {G : SimpleGraph V} {t : ℕ}

/-- **An additional vertex.** Suppose that there are `t` branch sets of a minor `K_t` that do not
contain the vertex `v`, and that `v` has a neighbour in each of them. Then `K_{t+1}` is a minor. -/
theorem isMinorOf_top_succ {v : V} {C : Fin t → Set V} (hC : ∀ i, (G.induce (C i)).Connected)
    (hd : Pairwise (Function.onFun Disjoint C))
    (he : ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) (hv : ∀ i, v ∉ C i)
    (hvC : ∀ i, ∃ x ∈ C i, G.Adj v x) : IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G := by
  refine ⟨Fin.cons {v} C, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact connected_induce_singleton v
    · exact hC i
  · change Disjoint _ _
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact disjoint_singleton_left.mpr (hv j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact disjoint_singleton_right.mpr (hv i)
      | succ j => exact hd fun h => hij (congrArg Fin.succ h)
  · have hij : i ≠ j := hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        obtain ⟨x, hx, h⟩ := hvC j
        exact ⟨v, rfl, x, hx, h⟩
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        obtain ⟨x, hx, h⟩ := hvC i
        exact ⟨x, hx, v, rfl, h.symm⟩
      | succ j => exact he i j fun h => hij (congrArg Fin.succ h)

/-- If `K_t` is a minor of the graph induced on the neighbours of `v`, then `K_{t+1}` is a minor of
the graph. -/
theorem isMinorOf_top_succ_of_neighborSet {v : V}
    (h : IsMinorOf (⊤ : SimpleGraph (Fin t)) (G.induce (G.neighborSet v))) :
    IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G := by
  obtain ⟨B, hB, hd, he⟩ := h
  have hmem {i : Fin t} {x : V} : x ∈ ⋃ y ∈ B i, ({y.1} : Set V) ↔
      ∃ y ∈ B i, y.1 = x := by
    simp only [mem_iUnion, mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, h2.symm⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, h2.symm⟩⟩
  refine isMinorOf_top_succ (v := v) (C := fun i => ⋃ y ∈ B i, {y.1}) (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_) (fun i hv => ?_) fun i => ?_
  · exact connected_induce_biUnion (hB i) (fun y _ => connected_induce_singleton y.1)
      fun y _ z _ hyz => ⟨y, rfl, z, rfl, hyz⟩
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := hmem.mp hx
    obtain ⟨z, hz, hzy⟩ := hmem.mp hx'
    exact disjoint_left.mp (hd hij) hy (Subtype.ext hzy ▸ hz)
  · obtain ⟨y, hy, z, hz, hyz⟩ := he i j hij
    exact ⟨y, hmem.mpr ⟨y, hy, rfl⟩, z, hmem.mpr ⟨z, hz, rfl⟩, hyz⟩
  · obtain ⟨y, -, h1⟩ := hmem.mp hv
    exact (G.ne_of_adj y.2) h1.symm
  · obtain ⟨y, hy⟩ := (connected_induce_iff.mp (hB i)).1
    exact ⟨y, hmem.mpr ⟨y, hy, rfl⟩, y.2⟩

/-- If every vertex of a finite graph has at least `k` neighbours, then twice the number of edges is
at least `k` times the number of vertices. -/
theorem mul_card_le_two_mul_ncard_edgeSet [Finite V] {k : ℕ}
    (h : ∀ v, k ≤ (G.neighborSet v).ncard) : k * Nat.card V ≤ 2 * G.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ _v : V, k ≤ ∑ v, G.degree v :=
    Finset.sum_le_sum fun v _ => (h v).trans_eq (G.ncard_neighborSet v)
  rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset, Nat.card_eq_fintype_card, mul_comm]
  exact h2

/-- If a finite nonempty graph with `n` vertices has at least `2^(t - 1) n` edges, then `K_{t+1}` is
a minor. -/
theorem isMinorOf_top_of_le_ncard_edgeSet (t : ℕ) : ∀ {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V), 2 ^ t * Nat.card V ≤ 2 * G.edgeSet.ncard →
      IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G := by
  induction t with
  | zero =>
    intro V _ hV G _
    obtain ⟨v⟩ := hV
    exact isMinorOf_top_succ (v := v) (C := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  | succ t iht =>
    intro V _ _ G hG
    induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
    | _ n ihn =>
    subst hn
    by_cases hc : ∃ u v, G.Adj u v ∧ (G.commonNeighbors u v).ncard < 2 ^ t
    · -- contract an edge that is contained in few triangles
      obtain ⟨u, v, huv, hc⟩ := hc
      have h1 := ncard_edgeSet_le_contractEdge huv
      have h2 : Nat.card {x // x ≠ v} + 1 = Nat.card V := by
        classical
        have := Fintype.ofFinite V
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]
        have : 0 < Fintype.card V := Fintype.card_pos
        lia
      have : Nonempty {x // x ≠ v} := ⟨⟨u, huv.ne⟩⟩
      refine (ihn _ (by lia) (contractEdge G u v) ?_ rfl).trans (isMinorOf_contractEdge huv)
      rw [← h2] at hG
      rw [pow_succ] at hG ⊢
      lia
    · -- otherwise the neighbours of a vertex have many edges
      push Not at hc
      obtain ⟨u, v, huv⟩ : ∃ u v, G.Adj u v := by
        by_contra! h
        have h1 : G.edgeSet = ∅ := by
          ext e
          induction e using Sym2.ind with | _ x y => simpa using h x y
        rw [h1, ncard_empty, mul_zero, Nat.le_zero, mul_eq_zero] at hG
        rcases hG with h2 | h2
        · exact absurd h2 (by positivity)
        · exact absurd h2 Nat.card_pos.ne'
      have : Nonempty (G.neighborSet u) := ⟨⟨v, huv⟩⟩
      refine isMinorOf_top_succ_of_neighborSet (v := u) (iht _ ?_)
      refine mul_card_le_two_mul_ncard_edgeSet fun x => (hc u x x.2).trans ?_
      refine (ncard_le_ncard (s := G.commonNeighbors u x)
        (t := Subtype.val '' (G.induce (G.neighborSet u)).neighborSet x)
        fun y hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩).trans ncard_image_le

/-- **The number of edges of a graph without a complete minor.** If `K_{t+1}` is not a minor of a
finite simple graph with `n` vertices, then the graph has at most `2^(t - 1) n` edges. -/
theorem two_mul_ncard_edgeSet_le [Finite V]
    (hG : ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G) :
    2 * G.edgeSet.ncard ≤ 2 ^ t * Nat.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : G.edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with | _ x y => exact hV.elim x
    simp [this]
  · by_contra! h
    exact hG (isMinorOf_top_of_le_ncard_edgeSet t G h.le)

/-- The number `r` is a bound for the ratio of the numbers of edges and vertices of the finite
simple graphs of which `K_{t+1}` is not a minor. -/
def HasEdgeBound (t : ℕ) (r : ℝ) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) H →
    (H.edgeSet.ncard : ℝ) ≤ r * Nat.card W

theorem hasEdgeBound_two_pow (t : ℕ) : HasEdgeBound.{u} t (2 ^ t / 2) := by
  intro W _ H hH
  have h : ((2 * H.edgeSet.ncard : ℕ) : ℝ) ≤ (2 ^ t * Nat.card W : ℕ) := by
    exact_mod_cast two_mul_ncard_edgeSet_le hH
  push_cast at h
  linarith

/-- A vertex and some of its neighbours induce a connected subgraph. -/
theorem connected_induce_star {x : V} {L : Set V} (h : ∀ a ∈ L, G.Adj a x) :
    (G.induce (insert x L)).Connected := by
  refine connected_induce_iff.mpr ⟨⟨x, mem_insert x L⟩, fun y hy S hyS hS => ?_⟩
  have hx : x ∈ S := by
    rcases hy with rfl | hy
    · exact hyS
    · exact hS y (Or.inr hy) hyS x (Or.inl rfl) (h y hy)
  rintro z (rfl | hz)
  · exact hx
  · exact hS x (Or.inl rfl) hx z (Or.inr hz) (h z hz).symm

section Contraction

variable {A : Set V} {S : Finset V} {H : SimpleGraph (Aᶜ : Set V)} {f : V → V}

/-- The elements of `S` that are contracted to the vertex `x`, together with `x`. -/
def fiberStar (S : Finset V) (f : V → V) (x : V) : Set V :=
  insert x {a | a ∈ S ∧ f a = x}

theorem disjoint_fiberStar (hS : (S : Set V) ⊆ A) {x y : (Aᶜ : Set V)} (hxy : x ≠ y) :
    Disjoint (fiberStar S f x) (fiberStar S f y) := by
  refine disjoint_left.mpr ?_
  rintro a (rfl | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
  · exact hxy (Subtype.ext h3)
  · exact x.2 (hS h3)
  · exact y.2 (h3 ▸ hS h1)
  · exact hxy (Subtype.ext (h2.symm.trans h4))

theorem exists_adj_fiberStar
    (hH : ∀ x y, H.Adj x y → G.Adj x y ∨
      ∃ a ∈ S, (f a = x ∧ G.Adj a y) ∨ (f a = y ∧ G.Adj a x)) {x y : (Aᶜ : Set V)}
    (h : H.Adj x y) : ∃ v ∈ fiberStar S f x, ∃ w ∈ fiberStar S f y, G.Adj v w := by
  rcases hH x y h with h | ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨x, Or.inl rfl, y, Or.inl rfl, h⟩
  · exact ⟨a, Or.inr ⟨ha, h1⟩, y, Or.inl rfl, h2⟩
  · exact ⟨x, Or.inl rfl, a, Or.inr ⟨ha, h1⟩, h2.symm⟩

end Contraction

/-- **Stable sets of vertices with many neighbours.** Suppose that `K_{t+1}` is not a minor of the
finite simple graph `G`, and let `A` be a set of pairwise nonadjacent vertices each of which has at
least `t` neighbours. If `r` is a bound for the ratio of the numbers of edges and vertices in graphs
without the minor `K_{t+1}`, then the number of edges of `G` outside of `A` plus the number of
elements of `A` is at most `r` times the number of vertices outside of `A`. Theorem 2.2 of
arXiv:1407.5236 (K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour). -/
theorem ncard_edgeSet_induce_compl_add_ncard_le [Finite V] {r : ℝ} (hr : HasEdgeBound.{u} t r)
    (hG : ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G) {A : Set V} (hA : G.IsIndepSet A)
    (hdeg : ∀ v ∈ A, t ≤ (G.neighborSet v).ncard) :
    ((G.induce Aᶜ).edgeSet.ncard + A.ncard : ℝ) ≤ r * Aᶜ.ncard := by
  classical
  -- the elements of a subset `S` of `A` are contracted to neighbours, one after the other
  have key (S : Finset V) (hS : (S : Set V) ⊆ A) : ∃ (H : SimpleGraph (Aᶜ : Set V)) (f : V → V),
      (∀ a ∈ S, G.Adj a (f a)) ∧
      (∀ x y, H.Adj x y → G.Adj x y ∨ ∃ a ∈ S, (f a = x ∧ G.Adj a y) ∨ (f a = y ∧ G.Adj a x)) ∧
      (G.induce Aᶜ).edgeSet.ncard + S.card ≤ H.edgeSet.ncard := by
    induction S using Finset.induction_on with
    | empty => exact ⟨G.induce Aᶜ, id, by simp, fun x y h => Or.inl h, by simp⟩
    | insert a S haS ih =>
      rw [Finset.coe_insert, insert_subset_iff] at hS
      obtain ⟨H, f, hf, hH, hcard⟩ := ih hS.2
      -- two neighbours of `a` are not adjacent
      have hN {x : V} (hx : G.Adj a x) : x ∈ Aᶜ := fun h => hA hS.1 h hx.ne hx
      obtain ⟨x, y, hx, hy, hxy, hnot⟩ : ∃ x y : (Aᶜ : Set V), G.Adj a x ∧ G.Adj a y ∧ x ≠ y ∧
          ¬ H.Adj x y := by
        by_contra! hcon
        obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hdeg a hS.1)
        have hTf : T.Finite := toFinite T
        have : Fintype T := hTf.fintype
        have e : Fin t ≃ T := (Fintype.equivFinOfCardEq (by
          rw [← hTc, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card])).symm
        let g : Fin t → (Aᶜ : Set V) := fun i => ⟨e i, hN (hT (e i).2)⟩
        have hg {i j : Fin t} (hij : i ≠ j) : g i ≠ g j := fun h =>
          hij (e.injective (Subtype.ext
            (show (e i).1 = (e j).1 from congrArg (fun z : (Aᶜ : Set V) => z.1) h)))
        refine hG (isMinorOf_top_succ (v := a) (C := fun i => fiberStar S f (g i))
          (fun i => connected_induce_star fun b hb => hb.2 ▸ hf b hb.1)
          (fun i j hij => disjoint_fiberStar hS.2 (hg hij))
          (fun i j hij => exists_adj_fiberStar hH
            (hcon (g i) (g j) (hT (e i).2) (hT (e j).2) (hg hij)))
          (fun i => ?_) fun i => ⟨g i, Or.inl rfl, hT (e i).2⟩)
        rintro (h | h)
        · exact (g i).2 (h ▸ hS.1)
        · exact haS h.1
      have hne {b : V} (hb : b ∈ S) : b ≠ a := fun h => haS (h ▸ hb)
      refine ⟨H ⊔ SimpleGraph.edge x y, Function.update f a x, fun b hb => ?_, fun p q h => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne hb)]
          exact hf b hb
      · rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
        rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · refine (hH p q h).imp_right ?_
          rintro ⟨b, hb, h1⟩
          refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
          rwa [Function.update_of_ne (hne hb)]
        · exact Or.inr ⟨a, Finset.mem_insert_self a S, Or.inl ⟨Function.update_self .., hy⟩⟩
        · exact Or.inr ⟨a, Finset.mem_insert_self a S, Or.inr ⟨Function.update_self .., hy⟩⟩
      · have he : (SimpleGraph.edge x y).edgeSet = {s(x, y)} := by
          ext e
          induction e using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj, mem_singleton_iff, Sym2.eq_iff]
            refine and_iff_left_of_imp ?_
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hxy
            · exact hxy.symm
        rw [SimpleGraph.edgeSet_sup, he, union_singleton,
          ncard_insert_of_notMem (by exact hnot) (toFinite _), Finset.card_insert_of_notMem haS]
        lia
  have hAf : A.Finite := toFinite A
  obtain ⟨H, f, hf, hH, hcard⟩ := key hAf.toFinset (by simp)
  have h1 : IsMinorOf H G := by
    refine ⟨fun x => fiberStar hAf.toFinset f x, fun x => connected_induce_star fun b hb => ?_,
      fun x y hxy => disjoint_fiberStar (A := A) (by simp) hxy, fun x y h =>
        exists_adj_fiberStar hH h⟩
    exact hb.2 ▸ hf b hb.1
  have h2 := hr _ H fun h => hG (h.trans h1)
  rw [← ncard_eq_toFinset_card A hAf] at hcard
  rw [Nat.card_coe_set_eq] at h2
  exact le_trans (by exact_mod_cast hcard) h2

end DefectiveColoring

end TopComb
