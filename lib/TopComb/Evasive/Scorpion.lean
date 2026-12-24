module

public import TopComb.Evasive.GraphProperty

/-!
# Scorpion graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.1, pp. 226–228.

A graph with `n` vertices is a scorpion graph if it has three different vertices `s`, `t`, `b`, the
sting, the tail and the body, such that `s` is adjacent only to `t`, `t` is adjacent only to `s` and
`b`, and `b` is adjacent to all vertices except `s` (and `b`). To be a scorpion graph is a graph
property that is not closed under the removal of edges, and it can be recognized with a number of
questions that is linear in `n`.

* `TopComb.IsScorpionWith G s t b`, `TopComb.IsScorpion G`: the definition. For `n ≥ 5` the special
  vertices are determined by the graph (`TopComb.IsScorpionWith.unique`).
* `TopComb.scorpionTree x`: the strategy. It begins with all questions about the vertex `x`. If `x`
  has at most two neighbours, then `x` is the sting, or the body is a neighbour of `x`; if `x` has
  `n - 2` neighbours, it can only be the body. In all other cases `x` is not special, the body is
  one of the neighbours, and the sting and the tail are not. Then `TopComb.stingSearch` compares
  neighbours with vertices that are not neighbours: each question excludes a possible body or a
  possible sting, until one possible sting is left.
* `TopComb.run_scorpionTree`: the strategy is correct for `n ≥ 5`;
  `TopComb.queries_scorpionTree_le`: it asks at most `7 (n - 1)` questions.
* `TopComb.decidedWithin_isScorpion` and `TopComb.not_isEvasiveGraphProperty_isScorpion`: the
  resulting bound for all `n`, and the property is not evasive for `n ≥ 15`.
-/

@[expose] public section

open Finset

namespace TopComb

open DecisionTree

variable {V : Type*}

/-! ### Scorpion graphs -/

/-- `G` is a scorpion graph with **sting** `s`, **tail** `t` and **body** `b`: these are different
vertices, `s` is adjacent only to `t`, `t` only to `s` and `b`, and `b` to all vertices except `s`
and itself. -/
structure IsScorpionWith (G : SimpleGraph V) (s t b : V) : Prop where
  /-- The sting and the body are different. -/
  sting_ne_body : s ≠ b
  /-- The sting is adjacent only to the tail. -/
  sting_adj : ∀ v, G.Adj s v ↔ v = t
  /-- The tail is adjacent only to the sting and the body. -/
  tail_adj : ∀ v, G.Adj t v ↔ v = s ∨ v = b
  /-- The body is adjacent to all other vertices except the sting. -/
  body_adj : ∀ v, G.Adj b v ↔ v ≠ s ∧ v ≠ b

/-- **Scorpion graphs.** -/
def IsScorpion (G : SimpleGraph V) : Prop :=
  ∃ s t b, IsScorpionWith G s t b

namespace IsScorpionWith

variable {G : SimpleGraph V} {s t b : V}

theorem sting_ne_tail (h : IsScorpionWith G s t b) : s ≠ t :=
  G.ne_of_adj ((h.sting_adj t).2 rfl)

theorem tail_ne_body (h : IsScorpionWith G s t b) : t ≠ b :=
  G.ne_of_adj ((h.tail_adj b).2 (Or.inr rfl))

/-- Isomorphisms carry scorpion graphs to scorpion graphs. -/
theorem map {W : Type*} {H : SimpleGraph W} (h : IsScorpionWith G s t b) (e : G ≃g H) :
    IsScorpionWith H (e s) (e t) (e b) := by
  have key : ∀ x w, H.Adj (e x) w ↔ G.Adj x (e.symm w) := fun x w => by
    rw [← e.map_adj_iff, e.apply_symm_apply]
  have eq : ∀ w x, w = e x ↔ e.symm w = x := fun w x =>
    ⟨fun h => h ▸ e.symm_apply_apply x, fun h => h ▸ (e.apply_symm_apply w).symm⟩
  refine ⟨e.injective.ne h.sting_ne_body, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [key, h.sting_adj, eq]
  · rw [key, h.tail_adj, eq, eq]
  · rw [key, h.body_adj, ne_eq, ne_eq, ne_eq, ne_eq, eq, eq]

end IsScorpionWith

/-- To be a scorpion graph is a graph property. -/
theorem isGraphProperty_isScorpion : IsGraphProperty {G : SimpleGraph V | IsScorpion G} :=
  fun _ _ ⟨e⟩ ⟨s, t, b, h⟩ => ⟨e s, e t, e b, h.map e⟩

/-- A graph without edges is not a scorpion graph. -/
theorem not_isScorpion_bot : ¬ IsScorpion (⊥ : SimpleGraph V) := fun ⟨_, t, _, h⟩ =>
  (h.sting_adj t).2 rfl

/-- The property of being a scorpion graph is not closed under the removal of edges, as soon as
there is a scorpion graph with vertex set `V`. -/
theorem not_isLowerSet_isScorpion (h : ∃ G : SimpleGraph V, IsScorpion G) :
    ¬ IsLowerSet {G : SimpleGraph V | IsScorpion G} := fun hl =>
  let ⟨_, hG⟩ := h
  not_isScorpion_bot (hl bot_le hG)

/-- If there are at least three vertices, some graph is a scorpion graph. -/
theorem exists_isScorpion {s t b : V} (hst : s ≠ t) (hsb : s ≠ b) (htb : t ≠ b) :
    ∃ G : SimpleGraph V, IsScorpionWith G s t b := by
  refine ⟨SimpleGraph.fromRel fun x y => x = s ∧ y = t ∨ x = b ∧ y ≠ s, hsb, ?_, ?_, ?_⟩ <;>
  · intro v
    rw [SimpleGraph.fromRel_adj]
    grind

/-! ### The strategy -/

variable [Fintype V]

open Classical in
/-- The set of the neighbours of `x`. -/
noncomputable def neighbors (G : SimpleGraph V) (x : V) : Finset V :=
  {y | G.Adj x y}

@[simp]
theorem mem_neighbors {G : SimpleGraph V} {x y : V} : y ∈ neighbors G x ↔ G.Adj x y := by
  simp [neighbors]

open Classical in
/-- Ask all questions about `x`; the answer is the set of the neighbours of `x`. -/
noncomputable def askNeighbors (x : V) : DecisionTree (PotentialEdge V) (Finset V) :=
  (askList (fun y : {y // x ≠ y} => potentialEdge y.2) univ.toList).bind fun l =>
    answer (l.map Subtype.val).toFinset

theorem run_askNeighbors (G : SimpleGraph V) (x : V) :
    (askNeighbors x).run (edgeOracle G) = neighbors G x := by
  classical
  ext y
  simp only [askNeighbors, run_bind, run_askList, run_answer, List.mem_toFinset, List.mem_map,
    List.mem_filter, mem_toList, mem_univ, true_and, decide_eq_true_eq, mem_neighbors,
    potentialEdge_mem_edgeOracle, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.ne_of_adj h, h⟩⟩

theorem queries_askNeighbors (G : SimpleGraph V) (x : V) :
    (askNeighbors x).queries (edgeOracle G) = Fintype.card V - 1 := by
  classical
  rw [askNeighbors, queries_bind, queries_answer, queries_askList, add_zero, length_toList,
    card_univ, Fintype.card_subtype, filter_ne, card_erase_of_mem (mem_univ x), card_univ]

open Classical in
/-- Decide whether `s` is the sting of a scorpion graph, when the set `N` of its neighbours is
known: `s` has one neighbour `t`, the vertex `t` has one further neighbour `b`, and `b` is adjacent
to all other vertices except `s`. -/
noncomputable def checkSting (s : V) (N : Finset V) : DecisionTree (PotentialEdge V) Bool :=
  if ht : ∃ t, N = {t} then
    (askNeighbors ht.choose).bind fun M =>
      if hb : ∃ b, s ≠ b ∧ M = {s, b} then
        (askNeighbors hb.choose).bind fun L => answer (decide (L = {s, hb.choose}ᶜ))
      else answer false
  else answer false

open Classical in
/-- Decide whether `b` is the body of a scorpion graph, when the set `N` of its neighbours is known:
there is one other vertex `s` that is not adjacent to `b`, the vertex `s` has one neighbour `t`, and
`t` is adjacent only to `s` and `b`. -/
noncomputable def checkBody (b : V) (N : Finset V) : DecisionTree (PotentialEdge V) Bool :=
  if hs : ∃ s, s ≠ b ∧ N = {s, b}ᶜ then
    (askNeighbors hs.choose).bind fun M =>
      if ht : ∃ t, M = {t} then
        (askNeighbors ht.choose).bind fun L => answer (decide (L = {hs.choose, b}))
      else answer false
  else answer false

section Check

variable {G : SimpleGraph V} {s t b : V}

open Classical in
theorem isScorpionWith_iff_neighbors : IsScorpionWith G s t b ↔
    s ≠ b ∧ neighbors G s = {t} ∧ neighbors G t = {s, b} ∧ neighbors G b = {s, b}ᶜ := by
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨h₀, ?_, ?_, ?_⟩ <;> ext v <;> simp [h₁, h₂, h₃]
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨h₀, fun v => ?_, fun v => ?_, fun v => ?_⟩
    · rw [← mem_neighbors, h₁, mem_singleton]
    · rw [← mem_neighbors, h₂, mem_insert, mem_singleton]
    · rw [← mem_neighbors, h₃, mem_compl, mem_insert, mem_singleton, not_or]

/-- The test for the sting is correct. -/
theorem run_checkSting (G : SimpleGraph V) (s : V) :
    (checkSting s (neighbors G s)).run (edgeOracle G) = true ↔ ∃ t b, IsScorpionWith G s t b := by
  classical
  simp only [isScorpionWith_iff_neighbors]
  unfold checkSting
  split_ifs with ht
  · rw [run_bind, run_askNeighbors]
    have ht' := ht.choose_spec
    generalize ht.choose = t at ht'
    split_ifs with hb
    · rw [run_bind, run_askNeighbors, run_answer, decide_eq_true_eq]
      have hb' := hb.choose_spec
      generalize hb.choose = b at hb'
      refine ⟨fun h => ⟨t, b, hb'.1, ht', hb'.2, h⟩, ?_⟩
      rintro ⟨t', b', h₀, h₁, h₂, h₃⟩
      obtain rfl : t = t' := singleton_injective (ht'.symm.trans h₁)
      obtain rfl : b = b' := by
        have h := hb'.2.symm.trans h₂
        have : b ∈ ({s, b'} : Finset V) := h ▸ by simp
        simpa [hb'.1.symm] using this
      exact h₃
    · refine iff_of_false (by simp) ?_
      rintro ⟨t', b', h₀, h₁, h₂, -⟩
      obtain rfl : t = t' := singleton_injective (ht'.symm.trans h₁)
      exact hb ⟨b', h₀, h₂⟩
  · refine iff_of_false (by simp) ?_
    rintro ⟨t, b, -, h₁, -⟩
    exact ht ⟨t, h₁⟩

/-- The test for the body is correct. -/
theorem run_checkBody (G : SimpleGraph V) (b : V) :
    (checkBody b (neighbors G b)).run (edgeOracle G) = true ↔ ∃ s t, IsScorpionWith G s t b := by
  classical
  simp only [isScorpionWith_iff_neighbors]
  unfold checkBody
  split_ifs with hs
  · rw [run_bind, run_askNeighbors]
    have hs' := hs.choose_spec
    generalize hs.choose = s at hs'
    have key : ∀ s', s' ≠ b → neighbors G b = {s', b}ᶜ → s = s' := fun s' h₀ h₃ => by
      have h := compl_injective (hs'.2.symm.trans h₃)
      have : s ∈ ({s', b} : Finset V) := h ▸ by simp
      simpa [hs'.1] using this
    split_ifs with ht
    · rw [run_bind, run_askNeighbors, run_answer, decide_eq_true_eq]
      have ht' := ht.choose_spec
      generalize ht.choose = t at ht'
      refine ⟨fun h => ⟨s, t, hs'.1, ht', h, hs'.2⟩, ?_⟩
      rintro ⟨s', t', h₀, h₁, h₂, h₃⟩
      obtain rfl := key s' h₀ h₃
      obtain rfl : t = t' := singleton_injective (ht'.symm.trans h₁)
      exact h₂
    · refine iff_of_false (by simp) ?_
      rintro ⟨s', t', h₀, h₁, h₂, h₃⟩
      obtain rfl := key s' h₀ h₃
      exact ht ⟨t', h₁⟩
  · refine iff_of_false (by simp) ?_
    rintro ⟨s, t, h₀, -, -, h₃⟩
    exact hs ⟨s, h₀, h₃⟩

theorem queries_checkSting_le (G : SimpleGraph V) (s : V) (N : Finset V) :
    (checkSting s N).queries (edgeOracle G) ≤
      if N.card = 1 then 2 * (Fintype.card V - 1) else 0 := by
  classical
  unfold checkSting
  split_ifs with ht hN hN
  · rw [queries_bind, queries_askNeighbors]
    split_ifs with hb
    · rw [queries_bind, queries_askNeighbors, queries_answer]
      omega
    · rw [queries_answer]
      omega
  · exact absurd (card_eq_one.2 ht) hN
  · exact Nat.zero_le _
  · exact le_rfl

theorem queries_checkBody_le (G : SimpleGraph V) (b : V) (N : Finset V) :
    (checkBody b N).queries (edgeOracle G) ≤ 2 * (Fintype.card V - 1) := by
  classical
  unfold checkBody
  split_ifs with hs
  · rw [queries_bind, queries_askNeighbors]
    split_ifs with ht
    · rw [queries_bind, queries_askNeighbors, queries_answer]
      omega
    · rw [queries_answer]
      omega
  · exact Nat.zero_le _

end Check

open Classical in
/-- The search for a possible sting. `B` is a list of possible bodies and `S` is a list of possible
stings. If the first element of `B` is adjacent to the first element `z` of `S`, then `z` is not the
sting; otherwise the first element of `B` is not the body, unless `z` is the sting. The search ends
with a possible sting when `B` is empty, and without one when `S` is empty. -/
noncomputable def stingSearch : List V → List V → DecisionTree (PotentialEdge V) (Option V)
  | [], S => answer S.head?
  | _ :: _, [] => answer none
  | y :: B, z :: S =>
    if h : y ≠ z then query (potentialEdge h) (stingSearch B (z :: S)) (stingSearch (y :: B) S)
    else answer none
  termination_by B S => B.length + S.length

omit [Fintype V] in
/-- The search asks at most `|B| + |S|` questions. -/
theorem queries_stingSearch_le (G : SimpleGraph V) (B S : List V) :
    (stingSearch B S).queries (edgeOracle G) ≤ B.length + S.length := by
  induction B, S using stingSearch.induct with
  | case1 S => rw [stingSearch, queries_answer]; exact Nat.zero_le _
  | case2 y B => rw [stingSearch, queries_answer]; exact Nat.zero_le _
  | case3 y B z S h ih₀ ih₁ =>
    rw [stingSearch, dite_eq_left h]
    simp only [List.length_cons] at ih₀ ih₁ ⊢
    by_cases hyz : potentialEdge h ∈ edgeOracle G
    · rw [queries_query_of_mem hyz]
      omega
    · rw [queries_query_of_notMem hyz]
      omega
  | case4 y B z S h =>
    rw [stingSearch, dite_eq_right h, queries_answer]
    exact Nat.zero_le _

omit [Fintype V] in
/-- If the body belongs to `B`, or the sting is the first element of `S`, and the tail does not
belong to `B`, then the search finds the sting. -/
theorem run_stingSearch {G : SimpleGraph V} {s t b : V} (h : IsScorpionWith G s t b) (B S : List V)
    (hBS : ∀ y ∈ B, y ∉ S) (htB : t ∉ B) (hs : s ∈ S) (hb : b ∈ B ∨ S.head? = some s) :
    (stingSearch B S).run (edgeOracle G) = some s := by
  induction B, S using stingSearch.induct with
  | case1 S =>
    rw [stingSearch, run_answer]
    exact hb.resolve_left List.not_mem_nil
  | case2 y B => exact absurd hs List.not_mem_nil
  | case3 y B z S hyz ih₀ ih₁ =>
    rw [stingSearch, dite_eq_left hyz]
    by_cases hadj : G.Adj y z
    · rw [run_query_of_mem ((potentialEdge_mem_edgeOracle hyz).2 hadj)]
      have hzs : z ≠ s := by
        rintro rfl
        exact htB (((h.sting_adj y).1 hadj.symm) ▸ List.mem_cons_self)
      refine ih₁ (fun x hx hxS => hBS x hx (List.mem_cons_of_mem _ hxS)) htB
        ((List.mem_cons.1 hs).resolve_left hzs.symm) (Or.inl (hb.resolve_right ?_))
      simpa using hzs
    · rw [run_query_of_notMem (mt (potentialEdge_mem_edgeOracle hyz).1 hadj)]
      refine ih₀ (fun x hx => hBS x (List.mem_cons_of_mem _ hx))
        (fun ht => htB (List.mem_cons_of_mem _ ht)) hs ?_
      rcases hb with hb | hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · refine Or.inr ?_
          rw [h.body_adj, not_and_or, not_not, not_not] at hadj
          rcases hadj with rfl | rfl
          · rfl
          · exact absurd rfl hyz
        · exact Or.inl hb
      · exact Or.inr hb
  | case4 y B z S hyz =>
    exact absurd (not_not.1 hyz ▸ List.mem_cons_self) (hBS y List.mem_cons_self)

open Classical in
/-- **The strategy that recognizes scorpion graphs**, beginning with the vertex `x`. -/
noncomputable def scorpionTree (x : V) : DecisionTree (PotentialEdge V) Bool :=
  (askNeighbors x).bind fun N =>
    if N.card ≤ 2 then
      anyOf (checkSting x N :: N.toList.map fun y => (askNeighbors y).bind (checkBody y))
    else if N.card + 2 = Fintype.card V then checkBody x N
    else (stingSearch N.toList (insert x N)ᶜ.toList).bind fun o =>
      o.elim (answer false) fun z => (askNeighbors z).bind (checkSting z)

/-- The strategy is correct for graphs with at least five vertices. -/
theorem run_scorpionTree (hV : 5 ≤ Fintype.card V) (x : V) (G : SimpleGraph V) :
    (scorpionTree x).run (edgeOracle G) = true ↔ IsScorpion G := by
  classical
  have hsting : ∀ z, ((askNeighbors z).bind (checkSting z)).run (edgeOracle G) = true ↔
      ∃ t b, IsScorpionWith G z t b := fun z => by
    rw [run_bind, run_askNeighbors, run_checkSting]
  have hbody : ∀ z, ((askNeighbors z).bind (checkBody z)).run (edgeOracle G) = true ↔
      ∃ s t, IsScorpionWith G s t z := fun z => by
    rw [run_bind, run_askNeighbors, run_checkBody]
  rw [scorpionTree, run_bind, run_askNeighbors]
  constructor
  · intro h
    split_ifs at h with h₁ h₂
    · rw [run_anyOf] at h
      obtain ⟨T, hT, h⟩ := h
      rcases List.mem_cons.1 hT with rfl | hT
      · exact ⟨x, (run_checkSting G x).1 h⟩
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hT
        obtain ⟨s, t, h⟩ := (hbody y).1 h
        exact ⟨s, t, y, h⟩
    · obtain ⟨s, t, h⟩ := (run_checkBody G x).1 h
      exact ⟨s, t, x, h⟩
    · rw [run_bind] at h
      cases ho : (stingSearch (neighbors G x).toList (insert x (neighbors G x))ᶜ.toList).run
          (edgeOracle G) with
      | none =>
        rw [ho] at h
        simp at h
      | some z =>
        rw [ho] at h
        exact ⟨z, (hsting z).1 h⟩
  · rintro ⟨s, t, b, h⟩
    obtain ⟨h₀, h₁, h₂, h₃⟩ := isScorpionWith_iff_neighbors.1 h
    have hst := h.sting_ne_tail
    have htb := h.tail_ne_body
    have hcs : (neighbors G s).card = 1 := by rw [h₁, card_singleton]
    have hct : (neighbors G t).card = 2 := by rw [h₂, card_pair h₀]
    have hcb : (neighbors G b).card = Fintype.card V - 2 := by rw [h₃, card_compl, card_pair h₀]
    by_cases hxs : x = s
    · subst hxs
      rw [ite_eq_left (by omega), run_anyOf]
      exact ⟨_, List.mem_cons_self, (run_checkSting G x).2 ⟨t, b, h⟩⟩
    by_cases hxb : x = b
    · subst hxb
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact (run_checkBody G x).2 ⟨s, t, h⟩
    have hbx : b ∈ neighbors G x := mem_neighbors.2 ((h.body_adj x).2 ⟨hxs, hxb⟩).symm
    by_cases hc : (neighbors G x).card ≤ 2
    · rw [ite_eq_left hc, run_anyOf]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨b, mem_toList.2 hbx, rfl⟩),
        (hbody b).2 ⟨s, t, h⟩⟩
    have hxt : x ≠ t := by
      rintro rfl
      exact hc hct.le
    have hsx : s ∉ neighbors G x := fun hs =>
      hxt ((h.sting_adj x).1 (mem_neighbors.1 hs).symm)
    have htx : t ∉ neighbors G x := fun ht =>
      ((h.tail_adj x).1 (mem_neighbors.1 ht).symm).elim hxs hxb
    have hxx : x ∉ neighbors G x := fun hx => G.loopless.irrefl x (mem_neighbors.1 hx)
    have hc' : (neighbors G x).card + 2 ≠ Fintype.card V := by
      have hsub : neighbors G x ⊆ ({x, s, t} : Finset V)ᶜ := fun y hy => by
        rw [mem_compl, mem_insert, mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl)
        exacts [hxx hy, hsx hy, htx hy]
      have := card_le_card hsub
      rw [card_compl, card_eq_three.2 ⟨x, s, t, hxs, hxt, hst, rfl⟩] at this
      omega
    rw [ite_eq_right hc, ite_eq_right hc', run_bind,
      run_stingSearch h _ _ (fun y hy hy' => ?_) (by rwa [mem_toList]) ?_
        (Or.inl (mem_toList.2 hbx))]
    · exact (hsting s).2 ⟨t, b, h⟩
    · rw [mem_toList, mem_compl, mem_insert, not_or]
      exact ⟨Ne.symm hxs, hsx⟩
    · rw [mem_toList] at hy hy'
      exact mem_compl.1 hy' (mem_insert_of_mem hy)

/-- The strategy asks at most `7 (n - 1)` questions about a graph with `n` vertices. -/
theorem queries_scorpionTree_le (x : V) (G : SimpleGraph V) :
    (scorpionTree x).queries (edgeOracle G) ≤ 7 * (Fintype.card V - 1) := by
  classical
  rw [scorpionTree, queries_bind, queries_askNeighbors, run_askNeighbors]
  have hxx : x ∉ neighbors G x := fun hx => G.loopless.irrefl x (mem_neighbors.1 hx)
  generalize neighbors G x = N at hxx
  split_ifs with h₁ h₂
  · have hle := queries_anyOf_le (checkSting x N ::
      N.toList.map fun y => (askNeighbors y).bind (checkBody y)) (edgeOracle G)
    rw [List.map_cons, List.sum_cons, List.map_map] at hle
    have h₃ : (N.toList.map ((fun T => T.queries (edgeOracle G)) ∘
        fun y => (askNeighbors y).bind (checkBody y))).sum ≤
          N.card * (3 * (Fintype.card V - 1)) := by
      rw [← length_toList, ← smul_eq_mul]
      refine (List.sum_le_length_nsmul _ _ fun k hk => ?_).trans (by rw [List.length_map])
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hk
      have := queries_checkBody_le G y (neighbors G y)
      rw [Function.comp_apply, queries_bind, queries_askNeighbors, run_askNeighbors]
      omega
    have h₄ := queries_checkSting_le G x N
    split_ifs at h₄ with hN
    · rw [hN] at h₃
      omega
    · have : N.card * (3 * (Fintype.card V - 1)) ≤ 2 * (3 * (Fintype.card V - 1)) :=
        Nat.mul_le_mul_right _ h₁
      omega
  · have := queries_checkBody_le G x N
    omega
  · have h₃ := queries_stingSearch_le G N.toList (insert x N)ᶜ.toList
    have hle := card_le_univ (insert x N)
    rw [length_toList, length_toList, card_compl] at h₃
    rw [card_insert_of_notMem hxx] at h₃ hle
    rw [queries_bind]
    cases (stingSearch N.toList (insert x N)ᶜ.toList).run (edgeOracle G) with
    | none =>
      rw [Option.elim_none, queries_answer]
      omega
    | some z =>
      have h₄ := queries_checkSting_le G z (neighbors G z)
      rw [Option.elim_some, queries_bind, queries_askNeighbors, run_askNeighbors]
      split_ifs at h₄ <;> omega

omit [Fintype V] in
/-- **Scorpion graphs are recognized with a linear number of questions.** For graphs with `n`
vertices at most `7 (n - 1)` questions are sufficient. -/
theorem decidedWithin_isScorpion [Finite V] :
    DecidedWithin edgeOracle {G : SimpleGraph V | IsScorpion G} (7 * (Nat.card V - 1)) := by
  have := Fintype.ofFinite V
  by_cases hV : 5 ≤ Fintype.card V
  · obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    rw [Nat.card_eq_fintype_card]
    exact ⟨scorpionTree x, run_scorpionTree hV x, queries_scorpionTree_le x⟩
  · refine (decidedWithin_edgeOracle_choose _).mono ?_
    rw [Nat.card_eq_fintype_card]
    have : Fintype.card V ≤ 4 := by omega
    interval_cases Fintype.card V <;> decide

omit [Fintype V] in
/-- **To be a scorpion graph is not an evasive property** for graphs with at least 15 vertices. -/
theorem not_isEvasiveGraphProperty_isScorpion [Finite V] (hV : 15 ≤ Nat.card V) :
    ¬ IsEvasiveGraphProperty {G : SimpleGraph V | IsScorpion G} := by
  refine decidedWithin_isScorpion.not_isEvasiveProblem ?_
  rw [natCard_potentialEdge, Nat.choose_two_right, Nat.lt_div_iff_mul_lt two_pos]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hV
  rw [hm, show 15 + m - 1 = 14 + m by omega]
  have : 7 * (14 + m) * 2 + 1 < (15 + m) * (14 + m) := by nlinarith
  omega

/-! ### Uniqueness of the special vertices -/

/-- In a scorpion graph with at least five vertices, the sting, the tail and the body are determined
by the graph. -/
theorem IsScorpionWith.unique (hV : 5 ≤ Fintype.card V) {G : SimpleGraph V} {s t b s' t' b' : V}
    (h : IsScorpionWith G s t b) (h' : IsScorpionWith G s' t' b') : s = s' ∧ t = t' ∧ b = b' := by
  classical
  have key : ∀ {s t b x : V}, IsScorpionWith G s t b →
      (neighbors G x).card + 2 = Fintype.card V → x = b := by
    intro s t b x h hx
    obtain ⟨h₀, h₁, h₂, -⟩ := isScorpionWith_iff_neighbors.1 h
    by_contra hxb
    have hxs : x ≠ s := by
      rintro rfl
      rw [h₁, card_singleton] at hx
      omega
    have hxt : x ≠ t := by
      rintro rfl
      rw [h₂, card_pair h₀] at hx
      omega
    have hsub : neighbors G x ⊆ ({x, s, t} : Finset V)ᶜ := fun y hy => by
      rw [mem_neighbors] at hy
      rw [mem_compl, mem_insert, mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact G.loopless.irrefl _ hy
      · exact hxt ((h.sting_adj x).1 hy.symm)
      · exact ((h.tail_adj x).1 hy.symm).elim hxs hxb
    have := card_le_card hsub
    rw [card_compl, card_eq_three.2 ⟨x, s, t, hxs, hxt, h.sting_ne_tail, rfl⟩] at this
    omega
  obtain ⟨h₀, -, -, h₃⟩ := isScorpionWith_iff_neighbors.1 h
  have hb : b = b' := key h' (by rw [h₃, card_compl, card_pair h₀]; omega)
  subst hb
  have hs : s = s' := by
    by_contra hne
    exact absurd ((h'.body_adj s).2 ⟨hne, h.sting_ne_body⟩) fun hadj =>
      ((h.body_adj s).1 hadj).1 rfl
  subst hs
  exact ⟨rfl, (h'.sting_adj t).1 ((h.sting_adj t).2 rfl), rfl⟩

end TopComb
