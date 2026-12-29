module

public import TopComb.Graph.InducedComponents

/-!
# Connected sums of graphs along cliques

A *`t`-connected sum* of two graphs `G₁` and `G₂` arises from them by identifying a clique `F₁` of
`G₁` with a clique `F₂` of `G₂`, both with `t` vertices. The edges of the cliques are not removed.
The number `b_k` of a `t`-connected sum, the sum of `cc(G[W]) - 1` over the sets `W` of `k`
vertices, depends only on the numbers of vertices of the two graphs and on their numbers `b_i`.

* `TopComb.GraphSums.IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G`: the graph `G` is the connected sum
  for the cliques `F₁`, `F₂` and the embeddings `e₁`, `e₂` of the two vertex sets;
  `TopComb.GraphSums.IsConnectedSum t G₁ G₂ G`: `G` is a `t`-connected sum of `G₁` and `G₂`.
* `TopComb.GraphSums.IsIteratedConnectedSum t G₁ l G`: `G` is a `t`-connected sum of `G₁` and the
  graphs of the list `l`, which are added in this order.
* `TopComb.GraphSums.IsConnectedSum.componentSum_eq`,
  `TopComb.GraphSums.IsConnectedSum.specialBetti_eq`:
  **the numbers `c_k` and `b_k` of a connected sum**.
* `TopComb.GraphSums.IsIteratedConnectedSum.specialBetti_eq`: the numbers `b_k` of two `t`-connected
  sums of the same graphs agree.
* `TopComb.GraphSums.specialBetti_of_complete`: **`b_k = (k - 1) C(n, k)` for a `t`-connected sum of
  `n` complete graphs with `t + 1` vertices**.

## References

* S. Choi, J. S. Kim, *A combinatorial proof of a formula for Betti numbers of a stacked polytope*,
  arXiv:0902.2444.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.InducedComponents

universe u

namespace TopComb.GraphSums

variable {V V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G : SimpleGraph V}
  {t k : ℕ}

/-- **The connected sum of two graphs** for the cliques `F₁` and `F₂`. The vertex sets of `G₁` and
`G₂` are embedded by `e₁` and `e₂` into the vertex set `V` of `G`, they cover `V`, their
intersection is the image of `F₁` and the image of `F₂`, and the edges of `G` are the edges of the
two graphs. For `V₁ ⊆ V` and the inclusion `e₁` this is the graph `G₁ # G₂` for the relabeling
`e₂`. -/
structure IsConnectedSumAlong (F₁ : Finset V₁) (F₂ : Finset V₂) (e₁ : V₁ ↪ V) (e₂ : V₂ ↪ V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G : SimpleGraph V) : Prop where
  /-- `F₁` is a clique. -/
  isClique_left : G₁.IsClique (F₁ : Set V₁)
  /-- `F₂` is a clique. -/
  isClique_right : G₂.IsClique (F₂ : Set V₂)
  /-- Every vertex belongs to one of the graphs. -/
  range_union : Set.range e₁ ∪ Set.range e₂ = Set.univ
  /-- The common vertices are those of `F₁`. -/
  range_inter : Set.range e₁ ∩ Set.range e₂ = e₁ '' F₁
  /-- The cliques are identified. -/
  image_eq : e₂ '' F₂ = e₁ '' F₁
  /-- The edges are those of the two graphs. -/
  eq_sup : G = G₁.map e₁ ⊔ G₂.map e₂

/-- `G` is a **`t`-connected sum** of the graphs `G₁` and `G₂`. -/
def IsConnectedSum (t : ℕ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G : SimpleGraph V) : Prop :=
  ∃ (F₁ : Finset V₁) (F₂ : Finset V₂) (e₁ : V₁ ↪ V) (e₂ : V₂ ↪ V),
    F₁.card = t ∧ F₂.card = t ∧ IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G

/-- `G` is a **`t`-connected sum** of `G₁` and the graphs `H₁, …, H_m` of the list `l`: there is a
sequence of graphs that starts with `G₁` and ends with `G`, up to isomorphism, such that the `i`-th
step is a `t`-connected sum with `H_i`. -/
def IsIteratedConnectedSum (t : ℕ) : ∀ {V₁ : Type u}, SimpleGraph V₁ →
    List (Σ W : Type u, SimpleGraph W) → ∀ {V : Type u}, SimpleGraph V → Prop
  | _, G₁, [], _, G => Nonempty (G₁ ≃g G)
  | _, G₁, H :: l, _, G => ∃ (V' : Type u) (G' : SimpleGraph V'), IsConnectedSum t G₁ H.2 G' ∧
      IsIteratedConnectedSum t G' l G

/-! ### Two graphs -/

namespace IsConnectedSumAlong

variable {F₁ : Finset V₁} {F₂ : Finset V₂} {e₁ : V₁ ↪ V} {e₂ : V₂ ↪ V}

theorem symm (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) :
    IsConnectedSumAlong F₂ F₁ e₂ e₁ G₂ G₁ G where
  isClique_left := h.isClique_right
  isClique_right := h.isClique_left
  range_union := by rw [Set.union_comm, h.range_union]
  range_inter := by rw [Set.inter_comm, h.range_inter, h.image_eq]
  image_eq := h.image_eq.symm
  eq_sup := by rw [sup_comm, h.eq_sup]

theorem adj_iff (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) {v w : V} :
    G.Adj v w ↔ (∃ a b, G₁.Adj a b ∧ e₁ a = v ∧ e₁ b = w) ∨
      ∃ a b, G₂.Adj a b ∧ e₂ a = v ∧ e₂ b = w := by
  rw [h.eq_sup, sup_adj, map_adj, map_adj]

theorem mem_of_eq (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) {a : V₁} {b : V₂}
    (hab : e₂ b = e₁ a) : a ∈ F₁ := by
  have h1 : e₁ a ∈ e₁ '' (F₁ : Set V₁) := h.range_inter ▸ ⟨⟨a, rfl⟩, ⟨b, hab⟩⟩
  obtain ⟨a', ha', h2⟩ := h1
  exact e₁.injective h2 ▸ ha'

/-- The first graph is an induced subgraph of the connected sum. -/
def inl (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) : G₁ ↪g G where
  toEmbedding := e₁
  map_rel_iff' {a b} := by
    change G.Adj (e₁ a) (e₁ b) ↔ _
    rw [h.adj_iff]
    constructor
    · rintro (⟨a', b', hab, ha, hb⟩ | ⟨a', b', hab, ha, hb⟩)
      · rwa [← e₁.injective ha, ← e₁.injective hb]
      · refine h.isClique_left (h.mem_of_eq ha) (h.mem_of_eq hb) fun h' => hab.ne ?_
        exact e₂.injective (by rw [ha, hb, h'])
    · exact fun hab => .inl ⟨a, b, hab, rfl, rfl⟩

/-- The second graph is an induced subgraph of the connected sum. -/
def inr (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) : G₂ ↪g G := h.symm.inl

theorem univ_map_union [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V]
    (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) : univ.map e₁ ∪ univ.map e₂ = univ := by
  refine coe_injective ?_
  rw [coe_union, coe_map, coe_map, coe_univ, coe_univ, Set.image_univ, Set.image_univ,
    h.range_union, coe_univ]

theorem univ_map_inter [Fintype V₁] [Fintype V₂] [DecidableEq V]
    (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) : univ.map e₁ ∩ univ.map e₂ = F₁.map e₁ := by
  refine coe_injective ?_
  rw [coe_inter, coe_map, coe_map, coe_univ, coe_univ, Set.image_univ, Set.image_univ,
    h.range_inter, coe_map]

theorem card_add_card [Fintype V] [Fintype V₁] [Fintype V₂]
    (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) :
    Fintype.card V + F₁.card = Fintype.card V₁ + Fintype.card V₂ := by
  classical
  have h1 := card_union_add_card_inter (univ.map e₁) (univ.map e₂)
  rwa [h.univ_map_union, h.univ_map_inter, card_map, card_map, card_map, card_univ, card_univ,
    card_univ] at h1

/-- The components of an induced subgraph of a connected sum. -/
theorem numComponents_add [Fintype V] [Fintype V₁] [Fintype V₂] [DecidableEq V]
    (h : IsConnectedSumAlong F₁ F₂ e₁ e₂ G₁ G₂ G) (W : Finset V) :
    numComponents G W + (if (W ∩ F₁.map e₁).Nonempty then 1 else 0) =
      numComponents G (W ∩ univ.map e₁) + numComponents G (W ∩ univ.map e₂) := by
  have h1 : W ∩ univ.map e₁ ∪ W ∩ univ.map e₂ = W := by
    rw [← inter_union_distrib_left, h.univ_map_union, inter_univ]
  have h2 : W ∩ univ.map e₁ ∩ (W ∩ univ.map e₂) = W ∩ F₁.map e₁ := by
    rw [← h.univ_map_inter, ← inter_inter_distrib_left]
  rw [← numComponents_union_add, h1, h2]
  · rw [h2]
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_inter.1 hx).2
    obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_inter.1 hy).2
    exact h.inl.map_adj_iff.2 (h.isClique_left ha hb fun h' => hxy (h' ▸ rfl))
  · intro a ha haB b hb hbA hab
    have ha' : a ∉ univ.map e₂ := fun h' => haB (mem_inter.2 ⟨(mem_inter.1 ha).1, h'⟩)
    have hb' : b ∉ univ.map e₁ := fun h' => hbA (mem_inter.2 ⟨(mem_inter.1 hb).1, h'⟩)
    rcases h.adj_iff.1 hab with ⟨x, y, -, rfl, rfl⟩ | ⟨x, y, -, rfl, rfl⟩
    · exact hb' (mem_map_of_mem _ (mem_univ _))
    · exact ha' (mem_map_of_mem _ (mem_univ _))

end IsConnectedSumAlong

/-- The number of the sets of `k` vertices that meet `F`. -/
theorem sum_ite_inter_nonempty [Fintype V] [DecidableEq V] (F : Finset V) (k : ℕ) :
    ∑ W ∈ powersetCard k (univ : Finset V), (if (W ∩ F).Nonempty then (1 : ℤ) else 0) =
      (Fintype.card V).choose k - (Fintype.card V - F.card).choose k := by
  have h1 : (powersetCard k (univ : Finset V)).filter (fun W => ¬(W ∩ F).Nonempty) =
      powersetCard k Fᶜ := by
    ext W
    rw [mem_filter, mem_powersetCard, mem_powersetCard, not_nonempty_iff_eq_empty,
      ← disjoint_iff_inter_eq_empty, subset_compl_iff_disjoint_right]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩⟩
  have h2 := card_filter_add_card_filter_not (s := powersetCard k (univ : Finset V))
    (fun W => (W ∩ F).Nonempty)
  rw [h1, card_powersetCard, card_powersetCard, card_compl, card_univ] at h2
  rw [sum_boole, ← h2]
  push_cast
  ring

namespace IsConnectedSum

theorem symm (h : IsConnectedSum t G₁ G₂ G) : IsConnectedSum t G₂ G₁ G := by
  obtain ⟨F₁, F₂, e₁, e₂, h₁, h₂, h⟩ := h
  exact ⟨F₂, F₁, e₂, e₁, h₂, h₁, h.symm⟩

theorem finite [Finite V₁] [Finite V₂] (h : IsConnectedSum t G₁ G₂ G) : Finite V := by
  obtain ⟨F₁, F₂, e₁, e₂, -, -, h⟩ := h
  exact Set.finite_univ_iff.1
    (h.range_union ▸ (Set.finite_range e₁).union (Set.finite_range e₂))

/-- The first graph can be replaced by an isomorphic graph. -/
theorem of_iso {V₁' : Type*} {G₁' : SimpleGraph V₁'} (h : IsConnectedSum t G₁ G₂ G)
    (e : G₁' ≃g G₁) : IsConnectedSum t G₁' G₂ G := by
  obtain ⟨F₁, F₂, e₁, e₂, h₁, h₂, h⟩ := h
  have h1 : (e.toEquiv.toEmbedding.trans e₁) '' (F₁.map e.symm.toEquiv.toEmbedding : Finset V₁') =
      e₁ '' (F₁ : Set V₁) := by
    rw [coe_map, ← Set.image_comp]
    refine Set.image_congr' fun x => ?_
    exact congrArg e₁ (e.apply_symm_apply x)
  have h2 : Set.range (e.toEquiv.toEmbedding.trans e₁) = Set.range e₁ :=
    e.toEquiv.surjective.range_comp e₁
  refine ⟨F₁.map e.symm.toEquiv.toEmbedding, F₂, e.toEquiv.toEmbedding.trans e₁, e₂, by
    rw [card_map, h₁], h₂, ?_, h.isClique_right, by rw [h2, h.range_union],
      by rw [h2, h1, h.range_inter], by rw [h1, h.image_eq], ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact e.symm.map_adj_iff.2 (h.isClique_left ha hb fun h' => hxy (h' ▸ rfl))
  · ext v w
    rw [h.adj_iff, sup_adj, map_adj, map_adj]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨e.symm a, e.symm b, e.symm.map_adj_iff.2 hab, congrArg e₁ (e.apply_symm_apply a),
        congrArg e₁ (e.apply_symm_apply b)⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨e a, e b, e.map_adj_iff.2 hab, rfl, rfl⟩

variable [Fintype V] [Fintype V₁] [Fintype V₂]

theorem card_add (h : IsConnectedSum t G₁ G₂ G) :
    Fintype.card V + t = Fintype.card V₁ + Fintype.card V₂ ∧ t ≤ Fintype.card V₁ ∧
      t ≤ Fintype.card V₂ := by
  obtain ⟨F₁, F₂, e₁, e₂, h₁, h₂, h⟩ := h
  exact ⟨h₁ ▸ h.card_add_card, h₁ ▸ card_le_univ F₁, h₂ ▸ card_le_univ F₂⟩

/-- **The numbers of components of a connected sum**: Lemma 3.1 of arXiv:0902.2444. For a
`t`-connected sum `G` of graphs with `n₁` and `n₂` vertices
`c_k(G) = ∑ i ≤ k, (c_i(G₁) C(n₂ - t, k - i) + c_i(G₂) C(n₁ - t, k - i)) - C(n₁ + n₂ - t, k)
+ C(n₁ + n₂ - 2 t, k)`. The case `t = 0` of a disjoint union is included. -/
theorem componentSum_eq (h : IsConnectedSum t G₁ G₂ G) (k : ℕ) :
    componentSum G k = ∑ i ∈ range (k + 1),
        (componentSum G₁ i * (Fintype.card V₂ - t).choose (k - i) +
          componentSum G₂ i * (Fintype.card V₁ - t).choose (k - i)) -
      (Fintype.card V₁ + Fintype.card V₂ - t).choose k +
      (Fintype.card V₁ + Fintype.card V₂ - 2 * t).choose k := by
  classical
  obtain ⟨hc, hc₁, hc₂⟩ := h.card_add
  obtain ⟨F₁, F₂, e₁, e₂, h₁, h₂, h⟩ := h
  have key : ∀ W : Finset V, (numComponents G W : ℤ) =
      numComponents G (W ∩ univ.map e₁) + numComponents G (W ∩ univ.map e₂) -
        if (W ∩ F₁.map e₁).Nonempty then 1 else 0 := fun W => by
    have h3 : ((numComponents G W + (if (W ∩ F₁.map e₁).Nonempty then 1 else 0) : ℕ) : ℤ) =
        (numComponents G (W ∩ univ.map e₁) + numComponents G (W ∩ univ.map e₂) : ℕ) :=
      congrArg Nat.cast (h.numComponents_add W)
    push_cast at h3
    linarith
  rw [componentSum, sum_congr rfl fun W _ => key W, sum_sub_distrib, sum_add_distrib,
    sum_powersetCard_inter _ fun W => (numComponents G W : ℤ),
    sum_powersetCard_inter _ fun W => (numComponents G W : ℤ), sum_ite_inter_nonempty,
    ← sum_add_distrib, card_map, card_map, card_map, card_univ, card_univ, h₁,
    show Fintype.card V - Fintype.card V₁ = Fintype.card V₂ - t by omega,
    show Fintype.card V - Fintype.card V₂ = Fintype.card V₁ - t by omega,
    show Fintype.card V = Fintype.card V₁ + Fintype.card V₂ - t by omega,
    show Fintype.card V₁ + Fintype.card V₂ - t - t = Fintype.card V₁ + Fintype.card V₂ - 2 * t by
      omega, sub_sub_eq_add_sub, add_sub_right_comm]
  congr 2
  exact sum_congr rfl fun i _ => by
    rw [componentSum_eq_sum_map h.inl, componentSum_eq_sum_map h.inr]
    rfl

/-- **The numbers `b_k` of a connected sum**: Theorem 3.2 of arXiv:0902.2444. For a `t`-connected
sum `G` of graphs with `n₁` and `n₂` vertices `b_k(G) = ∑ i ≤ k, (b_i(G₁) C(n₂ - t, k - i) +
b_i(G₂) C(n₁ - t, k - i)) + C(n₁ + n₂ - 2 t, k)`. The case `t = 0` of a disjoint union is
included. -/
theorem specialBetti_eq (h : IsConnectedSum t G₁ G₂ G) (k : ℕ) :
    specialBetti G k = ∑ i ∈ range (k + 1),
        (specialBetti G₁ i * (Fintype.card V₂ - t).choose (k - i) +
          specialBetti G₂ i * (Fintype.card V₁ - t).choose (k - i)) +
      (Fintype.card V₁ + Fintype.card V₂ - 2 * t).choose k := by
  obtain ⟨hc, hc₁, hc₂⟩ := h.card_add
  have hV : ∀ a b : ℕ, ∑ i ∈ range (k + 1), ((a.choose i : ℤ) * b.choose (k - i)) =
      (a + b).choose k := fun a b => by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j => a.choose i * b.choose j)]
    push_cast
    rfl
  have h1 := h.componentSum_eq k
  have h2 := hV (Fintype.card V₁) (Fintype.card V₂ - t)
  have h3 := hV (Fintype.card V₂) (Fintype.card V₁ - t)
  rw [show Fintype.card V₁ + (Fintype.card V₂ - t) = Fintype.card V by omega] at h2
  rw [show Fintype.card V₂ + (Fintype.card V₁ - t) = Fintype.card V by omega] at h3
  rw [show Fintype.card V₁ + Fintype.card V₂ - t = Fintype.card V by omega,
    InducedComponents.componentSum_eq] at h1
  simp only [InducedComponents.componentSum_eq, add_mul, sum_add_distrib] at h1 ⊢
  linarith

end IsConnectedSum

/-! ### Several graphs -/

namespace IsIteratedConnectedSum

variable {V V' V₁ : Type u} {G₁ : SimpleGraph V₁} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {l : List (Σ W : Type u, SimpleGraph W)}

theorem refl (t : ℕ) (G₁ : SimpleGraph V₁) : IsIteratedConnectedSum t G₁ [] G₁ := ⟨Iso.refl⟩

/-- One more summand at the end of the list. -/
theorem append_singleton (h : IsIteratedConnectedSum t G₁ l G) {W : Type u} {H : SimpleGraph W}
    (h' : IsConnectedSum t G H G') : IsIteratedConnectedSum t G₁ (l ++ [⟨W, H⟩]) G' := by
  induction l generalizing V₁ with
  | nil =>
    obtain ⟨e⟩ := h
    exact ⟨V', G', h'.of_iso e, ⟨Iso.refl⟩⟩
  | cons H' l ih =>
    obtain ⟨U, K, h1, h2⟩ := h
    exact ⟨U, K, h1, ih h2⟩

/-- **The number of vertices of a `t`-connected sum.** -/
theorem card_add [Fintype V₁] [Fintype V] (h : IsIteratedConnectedSum t G₁ l G)
    (hl : ∀ H ∈ l, Finite H.1) :
    Fintype.card V + l.length * t = Fintype.card V₁ + (l.map fun H => Nat.card H.1).sum := by
  induction l generalizing V₁ with
  | nil =>
    obtain ⟨e⟩ := h
    simpa using (Fintype.card_congr e.toEquiv).symm
  | cons H l ih =>
    obtain ⟨U, K, h1, h2⟩ := h
    have := hl H List.mem_cons_self
    have := Fintype.ofFinite H.1
    have := h1.finite
    have := Fintype.ofFinite U
    have h3 := ih h2 fun H' hH' => hl H' (List.mem_cons_of_mem _ hH')
    have h4 := h1.card_add.1
    rw [← Nat.card_eq_fintype_card (α := H.1)] at h4
    rw [List.length_cons, List.map_cons, List.sum_cons]
    linarith

/-- **The numbers `b_k` do not depend on the choices**: Corollary 3.3 of arXiv:0902.2444. If `G` and
`G'` are `t`-connected sums of the same finite graphs, then `b_k(G) = b_k(G')` for all `k`. -/
theorem specialBetti_eq [Finite V₁] [Fintype V] [Fintype V'] (h : IsIteratedConnectedSum t G₁ l G)
    (h' : IsIteratedConnectedSum t G₁ l G') (hl : ∀ H ∈ l, Finite H.1) (k : ℕ) :
    specialBetti G k = specialBetti G' k := by
  -- the first summands may differ if their numbers agree
  suffices key : ∀ {U U' : Type u} [Fintype U] [Fintype U'] (K : SimpleGraph U)
      (K' : SimpleGraph U'), Fintype.card U = Fintype.card U' →
      (∀ i, specialBetti K i = specialBetti K' i) → IsIteratedConnectedSum t K l G →
        IsIteratedConnectedSum t K' l G' → specialBetti G k = specialBetti G' k by
    have := Fintype.ofFinite V₁
    exact key G₁ G₁ rfl (fun _ => rfl) h h'
  clear h h'
  induction l with
  | nil =>
    rintro U U' _ _ K K' - hb ⟨e⟩ ⟨e'⟩
    rw [← specialBetti_congr e, hb, specialBetti_congr e']
  | cons H l ih =>
    rintro U U' _ _ K K' hc hb ⟨T, L, h1, h2⟩ ⟨T', L', h1', h2'⟩
    have := hl H List.mem_cons_self
    have := Fintype.ofFinite H.1
    have := h1.finite
    have := h1'.finite
    have := Fintype.ofFinite T
    have := Fintype.ofFinite T'
    have h3 := h1.card_add.1
    have h4 := h1'.card_add.1
    refine ih (fun H' hH' => hl H' (List.mem_cons_of_mem _ hH')) L L' (by omega)
      (fun i => ?_) h2 h2'
    rw [h1.specialBetti_eq, h1'.specialBetti_eq, hc]
    simp only [hb]

end IsIteratedConnectedSum

/-! ### Complete graphs -/

/-- One more complete graph with `t + 1` vertices. -/
theorem IsConnectedSum.specialBetti_of_complete [Fintype V] [Fintype V₁] [Fintype V₂] {m : ℕ}
    (h : IsConnectedSum t G₁ G₂ G) (h₁ : Fintype.card V₁ = t + m)
    (hb : ∀ k : ℕ, specialBetti G₁ k = ((k : ℤ) - 1) * m.choose k) (h₂ : G₂ = ⊤)
    (hc : Fintype.card V₂ = t + 1) (k : ℕ) :
    specialBetti G k = ((k : ℤ) - 1) * (m + 1).choose k := by
  have h3 : ∑ i ∈ range (k + 1), specialBetti G₂ i * ((Fintype.card V₁ - t).choose (k - i) : ℤ) =
      -(m.choose k) := by
    rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos k)) fun i _ hi => by
      rw [specialBetti_top hi h₂, zero_mul], specialBetti_zero, h₁, Nat.add_sub_cancel_left,
      Nat.sub_zero, neg_one_mul]
  rw [h.specialBetti_eq, sum_add_distrib, h3, hc, h₁, Nat.add_sub_cancel_left,
    show t + m + (t + 1) - 2 * t = m + 1 by omega]
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ, sum_range_succ, sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hi; omega), Nat.cast_zero, mul_zero],
      hb, hb, Nat.sub_self, show k + 1 - k = 1 by omega, Nat.choose_one_right,
      Nat.choose_zero_right, Nat.choose_succ_succ' m k]
    push_cast
    ring

/-- **Connected sums of complete graphs**: Theorem 3.5 of arXiv:0902.2444. For a `t`-connected sum
`G` of `n` complete graphs with `t + 1` vertices `b_k(G) = (k - 1) C(n, k)`. The `n` graphs are `G₁`
and the graphs of the list `l`. The case `t = 0` of a graph without edges is included. -/
theorem specialBetti_of_complete {V V₁ : Type u} {G₁ : SimpleGraph V₁} {G : SimpleGraph V}
    {l : List (Σ W : Type u, SimpleGraph W)} [Fintype V] {n : ℕ}
    (h : IsIteratedConnectedSum t G₁ l G) (h₁ : G₁ = ⊤ ∧ Nat.card V₁ = t + 1)
    (hl : ∀ H ∈ l, H.2 = ⊤ ∧ Nat.card H.1 = t + 1) (hn : l.length + 1 = n) (k : ℕ) :
    specialBetti G k = ((k : ℤ) - 1) * n.choose k := by
  suffices key : ∀ {U : Type u} [Fintype U] (K : SimpleGraph U) (m : ℕ), Fintype.card U = t + m →
      (∀ k : ℕ, specialBetti K k = ((k : ℤ) - 1) * m.choose k) → IsIteratedConnectedSum t K l G →
        specialBetti G k = ((k : ℤ) - 1) * (m + l.length).choose k by
    have : Finite V₁ := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite V₁
    rw [key G₁ 1 (Nat.card_eq_fintype_card.symm.trans h₁.2) (fun i => ?_) h, add_comm 1, hn]
    rcases i with - | i
    · simp
    · rw [specialBetti_top (Nat.succ_ne_zero i) h₁.1]
      rcases i with - | i
      · simp
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  clear h hn h₁
  induction l with
  | nil =>
    rintro U _ K m - hb ⟨e⟩
    rw [← specialBetti_congr e, hb]
    rfl
  | cons H l ih =>
    rintro U _ K m hm hb ⟨T, L, h1, h2⟩
    obtain ⟨hH, hHc⟩ := hl H List.mem_cons_self
    have : Finite H.1 := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite H.1
    have := h1.finite
    have := Fintype.ofFinite T
    rw [Nat.card_eq_fintype_card] at hHc
    have h3 := h1.card_add.1
    rw [ih (fun H' hH' => hl H' (List.mem_cons_of_mem _ hH')) L (m + 1) (by omega)
      (h1.specialBetti_of_complete hm hb hH hHc) h2, List.length_cons, add_right_comm, ← add_assoc]

end TopComb.GraphSums
