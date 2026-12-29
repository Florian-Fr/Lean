module

public import TopComb.GraphBraid.ExplodeCount

/-!
# Inequalities for the numbers of components of exploded graphs

Let `Δ^i` and `Λ^i` be the maximal number of components, and the maximal number of components
without a vertex of degree at least three, of the graphs exploded at `i` vertices of degree at least
three. If a graph is exploded at a set `T` of vertices of degree at least three and then at `S`, the
result has the same components as the graph exploded at `T ∪ S`. This gives the first inequality
`Λ^i(Γ_T) ≤ Λ^{i + |T|}(Γ)`.

If the graph is connected, then the numbers increase strictly with `i` for `1 ≤ i ≤ N`, where `N` is
the number of vertices of degree at least three: there is an edge between a vertex `w` of `S` and
another vertex `v` of degree at least three (after the removal of the vertices of degree two), and
this edge is a component of its own if `v` is exploded as well.

## Main results

* `TopComb.Multigraph.maxInessential_explode_le`, `TopComb.Multigraph.maxComponents_explode_le`:
  **Lemma 3.4 of arXiv:2510.00201**, for sets of vertices.
* `TopComb.Multigraph.maxInessential_lt`, `TopComb.Multigraph.maxComponents_lt`: **Lemma 3.5 of
  arXiv:2510.00201**: the numbers `Λ^i` and `Δ^i` of a connected graph increase strictly.
* `TopComb.Multigraph.maxInessential_explode_lt`, `TopComb.Multigraph.maxComponents_explode_lt`: the
  same for the graph exploded at a nonempty set of vertices.
* `TopComb.Multigraph.maxInessential_zero`, `TopComb.Multigraph.maxComponents_zero`: the values for
  `i = 0`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.Multigraph

universe u v u'

variable {V : Type u} {E : Type v} {V' : Type u'} {Γ : Multigraph V E}

/-! ### Explosion in two steps -/

/-- The numbers of components of an exploded graph depend only on the graph of the edges and on the
essential edges. -/
theorem num_eq_of_edges {Γ' : Multigraph V' E} {S : Set V} {S' : Set V'}
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) (hV' : ∀ v, ∃ e b, Γ'.ends e b = v)
    (h : (Γ.explode S).edgeGraph = (Γ'.explode S').edgeGraph)
    (h' : ∀ e, Γ.IsEssentialEdge S e ↔ Γ'.IsEssentialEdge S' e) :
    Γ.numComponents S = Γ'.numComponents S' ∧ Γ.numEssential S = Γ'.numEssential S' ∧
      Γ.numInessential S = Γ'.numInessential S' := by
  rw [numComponents_eq hV, numComponents_eq hV', numEssential_eq hV, numEssential_eq hV',
    numInessential_eq hV, numInessential_eq hV']
  unfold IsEssentialClass
  rw [funext fun e => propext (h' e)]
  generalize (Γ.explode S).edgeGraph = G at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- **Explosion in two steps.** The graph exploded at `T` and then at a set `S` of the remaining
vertices has the same numbers of components as the graph exploded at `T ∪ S`. -/
theorem num_explode_eq (hV : ∀ v, ∃ e b, Γ.ends e b = v) (T : Set V) (S : Set {v // v ∉ T}) :
    (Γ.explode T).numComponents (Sum.inl '' S) = Γ.numComponents (T ∪ Subtype.val '' S) ∧
      (Γ.explode T).numEssential (Sum.inl '' S) = Γ.numEssential (T ∪ Subtype.val '' S) ∧
      (Γ.explode T).numInessential (Sum.inl '' S) = Γ.numInessential (T ∪ Subtype.val '' S) := by
  have key : ∀ e b, Γ.ends e b ∉ T → ((Γ.explode T).ends e b ∉ Sum.inl '' S ↔
      Γ.ends e b ∉ T ∪ Subtype.val '' S) := fun e b h => by
    rw [explode_ends_of_notMem h, Sum.inl_injective.mem_set_image, mem_union, not_or]
    refine ⟨fun h1 => ⟨h, ?_⟩, fun h1 h2 => h1.2 ⟨_, h2, rfl⟩⟩
    rintro ⟨v, hv, h2⟩
    exact h1 (by rwa [← show v = ⟨Γ.ends e b, h⟩ from Subtype.ext h2])
  refine num_eq_of_edges (exists_explode_ends hV T) hV ?_ fun e => exists_congr fun b => ?_
  · refine SimpleGraph.ext (funext₂ fun e e' => propext ?_)
    rw [edgeGraph_explode_adj, edgeGraph_explode_adj]
    refine and_congr_right fun he => exists_congr fun b => exists_congr fun b' => ?_
    by_cases h : Γ.ends e' b' ∈ T
    · rw [explode_ends_of_mem h, explode_ends_eq_inr_iff]
      exact ⟨fun h1 => absurd (congrArg Prod.fst h1.1) he,
        fun h1 => absurd (Or.inl (h1.1 ▸ h)) h1.2⟩
    · rw [explode_ends_of_notMem h, explode_ends_eq_inl_iff]
      exact and_congr_right fun h1 => key e b (h1 ▸ h)
  · by_cases h : Γ.ends e b ∈ T
    · rw [explode_ends_of_mem h, degree_explode_inr]
      exact ⟨fun h1 => by omega, fun h1 => absurd (Or.inl h) h1.1⟩
    · rw [key e b h, explode_ends_of_notMem h, degree_explode_inl]

section Finset

variable [Fintype V] {T : Finset V} [Fintype (Γ.ExplodeVertex T)] {i : ℕ}

/-- The sets of `i` vertices of degree at least three of the graph exploded at `T` correspond to the
sets of `i + |T|` vertices of degree at least three of the graph that contain `T`. -/
theorem exists_mem_essentialSets_of_explode (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) {S : Finset (Γ.ExplodeVertex T)}
    (hS : S ∈ (Γ.explode T).essentialSets i) :
    ∃ S' ∈ Γ.essentialSets (i + T.card), T ⊆ S' ∧
      (Γ.explode T).numComponents S = Γ.numComponents S' ∧
      (Γ.explode T).numInessential S = Γ.numInessential S' := by
  classical
  obtain ⟨h1, h2⟩ := mem_essentialSets.1 hS
  have h3 : S.toRight = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    have := h1 _ (Finset.mem_toRight.1 hx)
    rw [degree_explode_inr] at this
    omega
  have h4 : (S : Set (Γ.ExplodeVertex T)) = Sum.inl '' (S.toLeft : Set {v // v ∉ (T : Set V)}) := by
    ext (v | x)
    · simp
    · have : x ∉ S.toRight := by simp [h3]
      simpa using this
  have h5 := num_explode_eq hV T (S.toLeft : Set {v // v ∉ (T : Set V)})
  rw [← h4] at h5
  have h6 : ((T ∪ S.toLeft.map (.subtype _) : Finset V) : Set V) =
      (T : Set V) ∪ Subtype.val '' (S.toLeft : Set {v // v ∉ (T : Set V)}) := by
    rw [Finset.coe_union, Finset.coe_map]
    rfl
  refine ⟨T ∪ S.toLeft.map (.subtype _), mem_essentialSets.2 ⟨fun v hv => ?_, ?_⟩,
    Finset.subset_union_left, ?_, ?_⟩
  · rcases Finset.mem_union.1 hv with hv | hv
    · exact hT v hv
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hv
      have h7 := h1 (.inl x) (Finset.mem_toLeft.1 hx)
      rwa [degree_explode_inl] at h7
  · rw [Finset.card_union_of_disjoint, Finset.card_map, ← h2,
      ← Finset.card_toLeft_add_card_toRight (u := S), h3, Finset.card_empty, add_zero, add_comm]
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hv'
    exact v.2 hv
  · rw [h6, h5.1]
  · rw [h6, h5.2.2]

theorem exists_mem_essentialSets_explode (hV : ∀ v, ∃ e b, Γ.ends e b = v) {S : Finset V}
    (hS : S ∈ Γ.essentialSets (i + T.card)) (hTS : T ⊆ S) :
    ∃ S' ∈ (Γ.explode T).essentialSets i,
      (Γ.explode T).numComponents S' = Γ.numComponents S ∧
      (Γ.explode T).numInessential S' = Γ.numInessential S := by
  classical
  obtain ⟨h1, h2⟩ := mem_essentialSets.1 hS
  let R : Finset {v // v ∉ (T : Set V)} := S.subtype _
  have h3 : ((R.map .inl : Finset (Γ.ExplodeVertex T)) : Set (Γ.ExplodeVertex T)) =
      Sum.inl '' (R : Set {v // v ∉ (T : Set V)}) := Finset.coe_map _ _
  have h4 : (T : Set V) ∪ Subtype.val '' (R : Set {v // v ∉ (T : Set V)}) = S := by
    ext v
    by_cases hv : v ∈ T
    · simp [hv, hTS hv]
    · simp [R, hv]
  have h5 := num_explode_eq hV T (R : Set {v // v ∉ (T : Set V)})
  rw [← h3, h4] at h5
  refine ⟨R.map .inl, mem_essentialSets.2 ⟨fun x hx => ?_, ?_⟩, h5.1, h5.2.2⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    rw [Function.Embedding.inl_apply, degree_explode_inl]
    exact h1 _ (Finset.mem_subtype.1 hv)
  · rw [Finset.card_map, Finset.card_subtype]
    have h6 : S.filter (fun v => v ∉ (T : Set V)) = S \ T := by
      ext v
      simp
    rw [h6, Finset.card_sdiff_of_subset hTS]
    omega

/-- **Lemma 3.4 of arXiv:2510.00201** for `Λ`: explosion at a set `T` of vertices of degree at least
three gives `Λ^i(Γ_T) ≤ Λ^{i + |T|}(Γ)`. The printed statement is the case of one vertex. -/
theorem maxInessential_explode_le (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) (i : ℕ) :
    (Γ.explode T).maxInessential i ≤ Γ.maxInessential (i + T.card) := by
  refine Finset.sup_le fun S hS => ?_
  obtain ⟨S', hS', -, -, h⟩ := exists_mem_essentialSets_of_explode hV hT hS
  exact h.trans_le (numInessential_le_maxInessential hS')

/-- **Lemma 3.4 of arXiv:2510.00201** for `Δ`: explosion at a set `T` of vertices of degree at least
three gives `Δ^i(Γ_T) ≤ Δ^{i + |T|}(Γ)`. The printed statement is the case of one vertex. -/
theorem maxComponents_explode_le (hV : ∀ v, ∃ e b, Γ.ends e b = v)
    (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) (i : ℕ) :
    (Γ.explode T).maxComponents i ≤ Γ.maxComponents (i + T.card) := by
  refine Finset.sup_le fun S hS => ?_
  obtain ⟨S', hS', -, h, -⟩ := exists_mem_essentialSets_of_explode hV hT hS
  exact h.trans_le (numComponents_le_maxComponents hS')

end Finset

/-! ### Explosion of one more vertex -/

section Increase

variable {S : Set V}

/-- In a connected graph without vertices of degree two, some edge leads from a given nonempty set
of vertices to a vertex of degree at least three outside the set, unless the set contains all
vertices of degree at least three. -/
theorem exists_edge_of_nonempty [Finite E] [ConnectedSpace Γ.Realization]
    (h2 : ∀ v, Γ.degree v ≠ 2) (hS : S.Nonempty) {u : V} (hu : u ∉ S) (hu' : 3 ≤ Γ.degree u) :
    ∃ e b, Γ.ends e b ∈ S ∧ Γ.ends e (!b) ∉ S ∧ 3 ≤ Γ.degree (Γ.ends e (!b)) := by
  by_contra! H
  have h3 : ∀ e, Γ.IsEssentialEdge S e → ∀ b, Γ.ends e b ∉ S := by
    rintro e ⟨c, hc, hc'⟩ b hb
    by_cases hbc : b = c
    · exact hc (hbc ▸ hb)
    · obtain rfl : c = !b := Bool.eq_not_of_ne (Ne.symm hbc)
      exact (H e b hb hc).not_ge hc'
  have h4 : ∀ e e', Γ.edgeGraph.Reachable e e' → Γ.IsEssentialEdge S e →
      Γ.IsEssentialEdge S e' := by
    rintro e e' ⟨w⟩
    induction w with
    | nil => exact id
    | @cons a _ _ h _ ih =>
      intro he
      obtain ⟨hne, b, b', hb⟩ := h
      have h5 := two_le_degree hne hb
      have h6 := h2 (Γ.ends a b)
      exact ih ⟨b', hb ▸ h3 _ he b, hb ▸ (by omega)⟩
  have : Nonempty E := nonempty_edges_of_degree (Γ := Γ) (v := u) (by omega)
  obtain ⟨e, b, rfl⟩ := exists_ends_eq (Γ := Γ) u
  obtain ⟨w, hw⟩ := hS
  obtain ⟨e', b', rfl⟩ := exists_ends_eq (Γ := Γ) w
  exact h3 e' (h4 e e' ((exists_reachable_edgeGraph e').2 e) ⟨b, hu, hu'⟩) b' hw

variable {e : E} {b : Bool} (h1 : Γ.ends e b ∈ S) (h2 : Γ.ends e (!b) ∉ S)
  (h3 : 3 ≤ Γ.degree (Γ.ends e (!b)))

include h1 in
/-- An edge whose vertices belong to the set is a component of its own of the exploded graph. -/
theorem eq_of_reachable_insert {a : E}
    (h : (Γ.explode (insert (Γ.ends e (!b)) S)).edgeGraph.Reachable e a) : a = e := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons h _ =>
    obtain ⟨-, c, -, -, hc⟩ := edgeGraph_explode_adj.1 h
    refine absurd ?_ hc
    by_cases hbc : c = b
    · exact Or.inr (hbc ▸ h1)
    · exact Or.inl (by rw [Bool.eq_not_of_ne hbc])

include h1 h2 h3 in
theorem numInessential_lt_insert [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    Γ.numInessential S < Γ.numInessential (insert (Γ.ends e (!b)) S) := by
  have h4 : S ⊆ insert (Γ.ends e (!b)) S := subset_insert _ _
  rw [numInessential_eq hV, numInessential_eq hV]
  have := Fintype.ofFinite {c // ¬Γ.IsEssentialClass S c}
  have := Fintype.ofFinite {c // ¬Γ.IsEssentialClass (insert (Γ.ends e (!b)) S) c}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h5 : ∀ c : {c // ¬Γ.IsEssentialClass S c},
      (Γ.explode S).edgeGraph.connectedComponentMk c.1.out = c.1 := fun c => Quot.out_eq _
  refine Fintype.card_lt_of_injective_of_notMem (fun c =>
    (⟨(Γ.explode (insert (Γ.ends e (!b)) S)).edgeGraph.connectedComponentMk c.1.out,
      not_isEssentialClass_of_subset h4 (by rw [h5]; exact c.2)⟩ :
        {c // ¬Γ.IsEssentialClass (insert (Γ.ends e (!b)) S) c})) (fun c c' hc => ?_)
    (b := ⟨(Γ.explode (insert (Γ.ends e (!b)) S)).edgeGraph.connectedComponentMk e, ?_⟩) ?_
  · have h6 := (SimpleGraph.ConnectedComponent.eq.1 (congrArg Subtype.val hc)).mono
      (Γ.edgeGraph_explode_anti h4)
    rw [Subtype.ext_iff, ← h5 c, ← h5 c']
    exact SimpleGraph.ConnectedComponent.eq.2 h6
  · rintro ⟨a, ⟨c, hc, -⟩, ha⟩
    obtain rfl := eq_of_reachable_insert h1 (SimpleGraph.ConnectedComponent.eq.1 ha).symm
    refine hc ?_
    by_cases hbc : c = b
    · exact Or.inr (hbc ▸ h1)
    · exact Or.inl (by rw [Bool.eq_not_of_ne hbc])
  · rintro ⟨c, hc⟩
    have h6 := eq_of_reachable_insert h1
      (SimpleGraph.ConnectedComponent.eq.1 (congrArg Subtype.val hc)).symm
    exact c.2 ⟨e, ⟨!b, h2, h3⟩, by rw [← h5 c, h6]⟩

include h1 h2 h3 in
theorem numComponents_lt_insert [Finite E] (hV : ∀ v, ∃ e b, Γ.ends e b = v) :
    Γ.numComponents S < Γ.numComponents (insert (Γ.ends e (!b)) S) := by
  have h4 : S ⊆ insert (Γ.ends e (!b)) S := subset_insert _ _
  rw [numComponents_eq hV, numComponents_eq hV]
  have := Fintype.ofFinite (Γ.explode S).edgeGraph.ConnectedComponent
  have := Fintype.ofFinite
    (Γ.explode (insert (Γ.ends e (!b)) S)).edgeGraph.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective _
    (SimpleGraph.ConnectedComponent.surjective_map_ofLE (Γ.edgeGraph_explode_anti h4)) fun hi => ?_
  -- a second edge at the vertex
  obtain ⟨a, c, ha, hac⟩ : ∃ a c, a ≠ e ∧ Γ.ends a c = Γ.ends e (!b) := by
    by_contra! H
    have h5 : Γ.degree (Γ.ends e (!b)) ≤ Nat.card Unit :=
      Nat.card_le_card_of_injective (fun _ => ()) fun ⟨⟨a, c⟩, hx⟩ ⟨⟨a', c'⟩, hx'⟩ _ => by
        have key : ∀ a c, Γ.ends a c = Γ.ends e (!b) → a = e ∧ c = !b := fun a c h => by
          obtain rfl : a = e := by
            by_contra h'
            exact H a c h' h
          exact ⟨rfl, Bool.eq_not_of_ne fun h' => h2 (h ▸ h' ▸ h1)⟩
        exact Subtype.ext (Prod.ext ((key _ _ hx).1.trans (key _ _ hx').1.symm)
          ((key _ _ hx).2.trans (key _ _ hx').2.symm))
    rw [Nat.card_unique] at h5
    omega
  refine ha (eq_of_reachable_insert h1 (SimpleGraph.ConnectedComponent.eq.1 (hi ?_)))
  exact SimpleGraph.ConnectedComponent.eq.2 (reachable_explode hac.symm h2)

end Increase

/-- **Explosion of one more vertex.** Let `S` be a nonempty set of vertices of degree different from
two of a connected graph that does not contain all vertices of degree at least three. Then there is
a vertex `v` of degree at least three outside `S` such that the numbers `Λ` and `Δ` for the set
`S ∪ {v}` are larger than those for `S`. -/
theorem exists_insert_lt [Finite V] [Finite E] [ConnectedSpace Γ.Realization] {S : Set V}
    (hS : S.Nonempty) (hS2 : ∀ v ∈ S, Γ.degree v ≠ 2) {u : V} (hu : u ∉ S)
    (hu' : 3 ≤ Γ.degree u) : ∃ v ∉ S, 3 ≤ Γ.degree v ∧
      Γ.numInessential S < Γ.numInessential (insert v S) ∧
      Γ.numComponents S < Γ.numComponents (insert v S) := by
  obtain ⟨V', E', _, _, Γ', φ, h, F, -⟩ := exists_isSmoothing Γ ⟨u, hu'⟩
  have : ConnectedSpace Γ'.Realization := F.surjective.connectedSpace F.continuous
  obtain ⟨S, rfl⟩ : ∃ S', φ '' S' = S :=
    ⟨φ ⁻¹' S, image_preimage_eq_of_subset fun v hv => h.range_eq ▸ hS2 v hv⟩
  obtain ⟨u, rfl⟩ : u ∈ range φ := h.range_eq ▸ (show Γ.degree u ≠ 2 by omega)
  rw [φ.injective.mem_set_image] at hu
  rw [h.degree_eq] at hu'
  obtain ⟨e, b, h1, h2, h3⟩ := exists_edge_of_nonempty h.degree_ne_two hS.of_image hu hu'
  have : Nonempty E' := ⟨e⟩
  refine ⟨φ (Γ'.ends e (!b)), by rwa [φ.injective.mem_set_image], by rwa [h.degree_eq], ?_, ?_⟩
  · rw [← image_insert_eq, h.numInessential_image, h.numInessential_image]
    exact numInessential_lt_insert h1 h2 h3 exists_ends_eq
  · rw [← image_insert_eq, h.numComponents_image, h.numComponents_image]
    exact numComponents_lt_insert h1 h2 h3 exists_ends_eq

/-- **The values for `i = 0`.** A connected graph with a vertex of degree at least three is one
essential component, so `Λ^∅ = 0` and `Δ^∅ = 1`. -/
theorem num_empty [ConnectedSpace Γ.Realization] {v : V} (hv : 3 ≤ Γ.degree v) :
    Γ.numInessential ∅ = 0 ∧ Γ.numComponents ∅ = 1 := by
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le hv)
  obtain ⟨e, b, rfl⟩ := exists_ends_eq (Γ := Γ) v
  have h1 : (Γ.explode ∅).edgeGraph = Γ.edgeGraph := by
    refine SimpleGraph.ext (funext₂ fun a a' => propext (edgeGraph_explode_adj.trans ?_))
    exact and_congr_right fun _ => exists_congr fun c => exists_congr fun c' =>
      and_iff_left (notMem_empty _)
  have h2 : ∀ c, c = (Γ.explode ∅).edgeGraph.connectedComponentMk e := by
    rintro ⟨a⟩
    exact SimpleGraph.ConnectedComponent.eq.2 (h1 ▸ (exists_reachable_edgeGraph e).2 a)
  constructor
  · rw [numInessential_eq exists_ends_eq]
    have : IsEmpty {c // ¬Γ.IsEssentialClass ∅ c} :=
      ⟨fun c => c.2 ⟨e, ⟨b, notMem_empty _, hv⟩, (h2 _).symm⟩⟩
    exact Nat.card_of_isEmpty
  · rw [numComponents_eq exists_ends_eq, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun c c' => (h2 c).trans (h2 c').symm⟩,
      ⟨(Γ.explode ∅).edgeGraph.connectedComponentMk e⟩⟩

section Finset

variable [Fintype V]

/-- For a connected graph with a vertex of degree at least three, `Λ^0 = 0`. -/
theorem maxInessential_zero [ConnectedSpace Γ.Realization] {v : V} (hv : 3 ≤ Γ.degree v) :
    Γ.maxInessential 0 = 0 := by
  rw [maxInessential, essentialSets, Finset.powersetCard_zero, Finset.sup_singleton,
    Finset.coe_empty, (num_empty hv).1]

/-- For a connected graph with a vertex of degree at least three, `Δ^0 = 1`. -/
theorem maxComponents_zero [ConnectedSpace Γ.Realization] {v : V} (hv : 3 ≤ Γ.degree v) :
    Γ.maxComponents 0 = 1 := by
  rw [maxComponents, essentialSets, Finset.powersetCard_zero, Finset.sup_singleton,
    Finset.coe_empty, (num_empty hv).2]

variable [Finite E] [ConnectedSpace Γ.Realization] {i : ℕ}

theorem exists_mem_essentialSets_lt {S : Finset V} (hS : S ∈ Γ.essentialSets i) (hi : 1 ≤ i)
    (hN : i < Γ.essentialVertices.card) : ∃ S' ∈ Γ.essentialSets (i + 1), S ⊆ S' ∧
      Γ.numInessential S < Γ.numInessential S' ∧ Γ.numComponents S < Γ.numComponents S' := by
  classical
  obtain ⟨h1, rfl⟩ := mem_essentialSets.1 hS
  obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card hN
  obtain ⟨v, hv, hv3, h2, h3⟩ := exists_insert_lt (S := (S : Set V))
    (Finset.coe_nonempty.2 (Finset.card_pos.1 hi)) (fun v hv => by have := h1 v hv; omega) hu'
    (mem_essentialVertices.1 hu)
  rw [← Finset.coe_insert] at h2 h3
  refine ⟨insert v S, mem_essentialSets.2 ⟨fun w hw => ?_, Finset.card_insert_of_notMem hv⟩,
    Finset.subset_insert _ _, h2, h3⟩
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact hv3
  · exact h1 w hw

/-- **Lemma 3.5 of arXiv:2510.00201** for `Λ`: if a connected graph has more than `i ≥ 1` vertices
of degree at least three, then `Λ^i < Λ^{i + 1}`. -/
theorem maxInessential_lt (hi : 1 ≤ i) (hN : i < Γ.essentialVertices.card) :
    Γ.maxInessential i < Γ.maxInessential (i + 1) := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ (essentialSets_nonempty hN.le)
    fun S : Finset V => Γ.numInessential S
  obtain ⟨S', hS', -, h1, -⟩ := exists_mem_essentialSets_lt hS hi hN
  exact h.trans_lt (h1.trans_le (numInessential_le_maxInessential hS'))

/-- **Lemma 3.5 of arXiv:2510.00201** for `Δ`: if a connected graph has more than `i ≥ 1` vertices
of degree at least three, then `Δ^i < Δ^{i + 1}`. -/
theorem maxComponents_lt (hi : 1 ≤ i) (hN : i < Γ.essentialVertices.card) :
    Γ.maxComponents i < Γ.maxComponents (i + 1) := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ (essentialSets_nonempty hN.le)
    fun S : Finset V => Γ.numComponents S
  obtain ⟨S', hS', -, -, h1⟩ := exists_mem_essentialSets_lt hS hi hN
  exact h.trans_lt (h1.trans_le (numComponents_le_maxComponents hS'))

variable {T : Finset V} [Fintype (Γ.ExplodeVertex T)]

omit [Finite E] in
theorem essentialSets_explode_nonempty (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) (hT' : T.Nonempty)
    (hN : i + T.card ≤ Γ.essentialVertices.card) : ((Γ.explode T).essentialSets i).Nonempty := by
  obtain ⟨v, hv⟩ := hT'
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le (hT v hv))
  obtain ⟨S, hTS, hS, hc⟩ := Finset.exists_subsuperset_card_eq
    (fun v hv => mem_essentialVertices.2 (hT v hv)) (Nat.le_add_left _ i) hN
  obtain ⟨S', hS', -⟩ := exists_mem_essentialSets_explode (i := i) exists_ends_eq
    (Finset.mem_powersetCard.2 ⟨hS, hc⟩) hTS
  exact ⟨S', hS'⟩

theorem exists_mem_essentialSets_explode_lt (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) (hT' : T.Nonempty)
    (hN : i + T.card < Γ.essentialVertices.card) {S : Finset (Γ.ExplodeVertex T)}
    (hS : S ∈ (Γ.explode T).essentialSets i) : ∃ S' ∈ (Γ.explode T).essentialSets (i + 1),
      (Γ.explode T).numInessential S < (Γ.explode T).numInessential S' ∧
      (Γ.explode T).numComponents S < (Γ.explode T).numComponents S' := by
  obtain ⟨v, hv⟩ := id hT'
  have : Nonempty E := nonempty_edges_of_degree ((Nat.zero_lt_succ 2).trans_le (hT v hv))
  have hc := Finset.card_pos.2 hT'
  obtain ⟨R, hR, hTR, h1, h2⟩ := exists_mem_essentialSets_of_explode exists_ends_eq hT hS
  obtain ⟨R', hR', hRR, h3, h4⟩ := exists_mem_essentialSets_lt hR (by omega) hN
  rw [add_right_comm] at hR'
  obtain ⟨S', hS', h5, h6⟩ := exists_mem_essentialSets_explode exists_ends_eq hR' (hTR.trans hRR)
  exact ⟨S', hS', by rwa [h2, h6], by rwa [h1, h5]⟩

/-- **Lemma 3.5 of arXiv:2510.00201 for exploded graphs**, for `Λ`: let `T` be a nonempty set of
vertices of degree at least three of a connected graph. Then `Λ^i(Γ_T) < Λ^{i + 1}(Γ_T)` as long as
`Γ_T` has more than `i` vertices of degree at least three. The graph `Γ_T` need not be connected,
and `i = 0` is included. -/
theorem maxInessential_explode_lt (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) (hT' : T.Nonempty)
    (hN : i + T.card < Γ.essentialVertices.card) :
    (Γ.explode T).maxInessential i < (Γ.explode T).maxInessential (i + 1) := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ (essentialSets_explode_nonempty hT hT' hN.le)
    fun S : Finset (Γ.ExplodeVertex T) => (Γ.explode T).numInessential S
  obtain ⟨S', hS', h2, -⟩ := exists_mem_essentialSets_explode_lt hT hT' hN hS
  exact h.trans_lt (h2.trans_le (numInessential_le_maxInessential hS'))

/-- **Lemma 3.5 of arXiv:2510.00201 for exploded graphs**, for `Δ`: let `T` be a nonempty set of
vertices of degree at least three of a connected graph. Then `Δ^i(Γ_T) < Δ^{i + 1}(Γ_T)` as long as
`Γ_T` has more than `i` vertices of degree at least three. The graph `Γ_T` need not be connected,
and `i = 0` is included. -/
theorem maxComponents_explode_lt (hT : ∀ v ∈ T, 3 ≤ Γ.degree v) (hT' : T.Nonempty)
    (hN : i + T.card < Γ.essentialVertices.card) :
    (Γ.explode T).maxComponents i < (Γ.explode T).maxComponents (i + 1) := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup _ (essentialSets_explode_nonempty hT hT' hN.le)
    fun S : Finset (Γ.ExplodeVertex T) => (Γ.explode T).numComponents S
  obtain ⟨S', hS', -, h2⟩ := exists_mem_essentialSets_explode_lt hT hT' hN hS
  exact h.trans_lt (h2.trans_le (numComponents_le_maxComponents hS'))

end Finset

end TopComb.Multigraph
