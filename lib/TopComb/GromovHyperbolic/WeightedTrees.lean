module

public import TopComb.GromovHyperbolic.Segments
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Trees with edge lengths

Let `G` be a tree in the sense of graph theory, and let `w e ≥ 0` be a length for every edge `e`.
The distance of two vertices is the sum of the lengths of the edges of the path between them. The
predicate `IsTreeDist G w L` says that `G` is a tree, `w` is nonnegative and `L u v` is this
distance. Edges of length zero are allowed.

## Main results

* `SimpleGraph.IsTree.exists_median`: any three vertices `u`, `v`, `z` have a median, a vertex `m`
  that lies on the three paths between them.
* `IsTreeDist.isGromovHyperbolicWith_zero`: **trees are `0`-hyperbolic**.
* `IsTreeDist.addLeaf`: a new edge with a new endpoint is attached to a vertex.
-/

@[expose] public section

open Set Metric
open SimpleGraph hiding dist

namespace TopComb.GromovHyperbolic

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {L : V → V → ℝ}

/-- `L` is the **path distance of the tree `G` with the edge lengths `w`**: `G` is a tree, the
lengths are nonnegative, and `L u v` is the sum of the lengths of the edges of the path from `u` to
`v`. Edges of length zero are allowed. -/
structure IsTreeDist (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) : Prop where
  /-- The graph is a tree. -/
  isTree : G.IsTree
  /-- The lengths of the edges are nonnegative. -/
  nonneg : ∀ e, 0 ≤ w e
  /-- The distance of two vertices is the length of the path. -/
  sum_eq : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → (p.edges.map w).sum = L u v

/-- A vertex is a **leaf** if it has exactly one neighbour. -/
def IsLeaf (G : SimpleGraph V) (v : V) : Prop := ∃! u, G.Adj v u

namespace IsTreeDist

/-- It is sufficient to know the length of one path for every pair of vertices. -/
theorem of_exists (hG : G.IsTree) (hw : ∀ e, 0 ≤ w e)
    (h : ∀ u v, ∃ p : G.Walk u v, p.IsPath ∧ (p.edges.map w).sum = L u v) : IsTreeDist G w L := by
  refine ⟨hG, hw, fun u v p hp ↦ ?_⟩
  obtain ⟨q, hq, hqL⟩ := h u v
  rw [(hG.existsUnique_path u v).unique hp hq, hqL]

theorem exists_path (h : IsTreeDist G w L) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ (p.edges.map w).sum = L u v :=
  let ⟨p, hp, _⟩ := h.isTree.existsUnique_path u v
  ⟨p, hp, h.sum_eq p hp⟩

theorem dist_nonneg (h : IsTreeDist G w L) (u v : V) : 0 ≤ L u v := by
  obtain ⟨p, -, hp⟩ := h.exists_path u v
  rw [← hp]
  exact List.sum_nonneg (by simpa using fun e _ ↦ h.nonneg e)

theorem dist_self (h : IsTreeDist G w L) (u : V) : L u u = 0 := by
  rw [← h.sum_eq (Walk.nil : G.Walk u u) .nil]
  simp

theorem dist_comm (h : IsTreeDist G w L) (u v : V) : L u v = L v u := by
  obtain ⟨p, hp, hL⟩ := h.exists_path u v
  rw [← hL, ← h.sum_eq p.reverse hp.reverse, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- The distance is additive along a path. -/
theorem dist_add_dist (h : IsTreeDist G w L) {u v m : V} {p : G.Walk u v} (hp : p.IsPath)
    (hm : m ∈ p.support) : L u m + L m v = L u v := by
  classical
  rw [← h.sum_eq p hp, ← h.sum_eq _ (hp.takeUntil hm), ← h.sum_eq _ (hp.dropUntil hm),
    ← List.sum_append, ← List.map_append, ← Walk.edges_append, Walk.take_spec]

private theorem isPath_append {u v m : V} {p : G.Walk u m} {q : G.Walk m v} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ a ∈ p.support, a ∈ q.support → a = m) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  have h1 := hq.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at h1
  refine ⟨hp.support_nodup, h1.2, fun a ha ha' ↦ ?_⟩
  obtain rfl := h a ha (List.mem_of_mem_tail ha')
  exact h1.1 ha'

/-- A walk whose end lies in the set `A` has a part that meets `A` only in its end. -/
private theorem exists_walk_inter {A : Set V} {z u : V} (q : G.Walk z u) (hu : u ∈ A) :
    ∃ m ∈ A, ∃ p : G.Walk z m, ∀ a ∈ p.support, a ∈ A → a = m := by
  induction q with
  | nil => exact ⟨_, hu, .nil, by simp⟩
  | @cons z y u hzy q ih =>
    by_cases hz : z ∈ A
    · exact ⟨z, hz, .nil, by simp⟩
    · obtain ⟨m, hm, p, hp⟩ := ih hu
      refine ⟨m, hm, .cons hzy p, fun a ha haA ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      exacts [absurd haA hz, hp a ha haA]

/-- **Medians**: for three vertices `u`, `v`, `z` of a tree there is a vertex `m` on the three paths
between them. -/
theorem _root_.SimpleGraph.IsTree.exists_median (hG : G.IsTree) (u v z : V) :
    ∃ m, (∀ p : G.Walk u v, p.IsPath → m ∈ p.support) ∧
      (∀ p : G.Walk z u, p.IsPath → m ∈ p.support) ∧
        ∀ p : G.Walk z v, p.IsPath → m ∈ p.support := by
  classical
  obtain ⟨p, hp, hpu⟩ := hG.existsUnique_path u v
  obtain ⟨q⟩ := hG.connected.preconnected z u
  obtain ⟨m, hm, r, hr⟩ := exists_walk_inter (A := {a | a ∈ p.support}) q p.start_mem_support
  have hr' : ∀ a ∈ r.bypass.support, a ∈ p.support → a = m := fun a ha ↦
    hr a (r.support_bypass_subset_support ha)
  have h1 : (r.bypass.append (p.takeUntil m hm).reverse).IsPath :=
    isPath_append r.bypass_isPath (hp.takeUntil hm).reverse fun a ha ha' ↦ hr' a ha (by
      rw [Walk.support_reverse, List.mem_reverse] at ha'
      exact p.support_takeUntil_subset_support hm ha')
  have h2 : (r.bypass.append (p.dropUntil m hm)).IsPath :=
    isPath_append r.bypass_isPath (hp.dropUntil hm) fun a ha ha' ↦
      hr' a ha (p.support_dropUntil_subset_support hm ha')
  have hmem {a : V} (s : G.Walk m a) : m ∈ (r.bypass.append s).support := by
    rw [Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)
  refine ⟨m, fun s hs ↦ hpu s hs ▸ hm, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [(hG.existsUnique_path z u).unique hs h1]
    exact hmem _
  · rw [(hG.existsUnique_path z v).unique hs h2]
    exact hmem _

theorem dist_triangle (h : IsTreeDist G w L) (u v z : V) : L u v ≤ L u z + L z v := by
  obtain ⟨m, h1, h2, h3⟩ := h.isTree.exists_median u v z
  obtain ⟨p, hp, -⟩ := h.exists_path u v
  obtain ⟨q, hq, -⟩ := h.exists_path z u
  obtain ⟨r, hr, -⟩ := h.exists_path z v
  linarith [h.dist_nonneg z m, h.dist_comm u z, h.dist_comm u m, h.dist_add_dist hp (h1 p hp),
    h.dist_add_dist hq (h2 q hq), h.dist_add_dist hr (h3 r hr)]

/-- **Trees are `0`-hyperbolic**: the condition on four points holds for the vertices of a tree with
edge lengths. -/
theorem isGromovHyperbolicWith_zero {X : Type*} [PseudoMetricSpace X] (h : IsTreeDist G w L)
    {f : X → V} (hf : ∀ x y, dist x y = L (f x) (f y)) : IsGromovHyperbolicWith 0 X := by
  classical
  refine ⟨le_rfl, fun o x y z ↦ ?_⟩
  simp only [gromovProduct_eq, hf, sub_zero]
  generalize f o = o
  generalize f x = x
  generalize f y = y
  generalize f z = z
  -- The medians `m` of `x`, `y` and `n` of `y`, `z` with `o` lie on the path `p` from `o` to `y`.
  obtain ⟨m, m1, m2, m3⟩ := h.isTree.exists_median x y o
  obtain ⟨n, n1, n2, n3⟩ := h.isTree.exists_median y z o
  obtain ⟨p, hp, -⟩ := h.exists_path o y
  obtain ⟨q, hq, -⟩ := h.exists_path o x
  obtain ⟨r, hr, -⟩ := h.exists_path o z
  obtain ⟨s, hs, -⟩ := h.exists_path x y
  obtain ⟨t, ht, -⟩ := h.exists_path y z
  have e1 := h.dist_add_dist hp (m3 p hp)
  have e2 := h.dist_add_dist hq (m2 q hq)
  have e3 := h.dist_add_dist hs (m1 s hs)
  have e4 := h.dist_add_dist hp (n2 p hp)
  have e5 := h.dist_add_dist hr (n3 r hr)
  have e6 := h.dist_add_dist ht (n1 t ht)
  have hm : m ∈ ((p.takeUntil n (n2 p hp)).append (p.dropUntil n (n2 p hp))).support := by
    rw [p.take_spec]
    exact m3 p hp
  rcases (Walk.mem_support_append_iff _ _).1 hm with hm | hm
  · refine min_le_of_left_le ?_
    have e7 := h.dist_add_dist (hp.takeUntil (n2 p hp)) hm
    linarith [h.dist_triangle x z m, h.dist_triangle m z n, h.dist_comm x m]
  · refine min_le_of_right_le ?_
    have e7 := h.dist_add_dist (hp.dropUntil (n2 p hp)) hm
    linarith [h.dist_triangle x z n, h.dist_triangle x n m, h.dist_comm x m, h.dist_comm y n,
      h.dist_comm m n]

end IsTreeDist

/-! ### Attaching an edge -/

section AddLeaf

/-- The graph `G` with a new vertex `none`, joined to `v`. -/
def addLeaf (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some u => u = v
    | some u, none => u = v
    | some u, some u' => G.Adj u u'
  symm := ⟨by rintro (_ | _) (_ | _) h <;> first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by rintro (_ | _) h <;> first | exact h | exact G.loopless.irrefl _ h⟩

variable {v : V}

@[simp] theorem addLeaf_adj_none_some {u : V} : (addLeaf G v).Adj none (some u) ↔ u = v := .rfl

@[simp] theorem addLeaf_adj_some_none {u : V} : (addLeaf G v).Adj (some u) none ↔ u = v := .rfl

@[simp] theorem addLeaf_adj_some_some {u u' : V} :
    (addLeaf G v).Adj (some u) (some u') ↔ G.Adj u u' := .rfl

/-- The inclusion of `G` in the graph with a new vertex. -/
def addLeafHom (G : SimpleGraph V) (v : V) : G →g addLeaf G v := ⟨some, id⟩

/-- The new vertex is a leaf. -/
theorem isLeaf_addLeaf_none : IsLeaf (addLeaf G v) none :=
  ⟨some v, rfl, by rintro (_ | u) h; exacts [h.elim, congrArg some h]⟩

/-- The other leaves are the leaves of `G` different from `v`, if `v` has a neighbour in `G`. -/
theorem isLeaf_addLeaf_some_iff (hv : ∃ u, G.Adj v u) {u : V} :
    IsLeaf (addLeaf G v) (some u) ↔ u ≠ v ∧ IsLeaf G u := by
  constructor
  · rintro ⟨a, ha, hu⟩
    have hne : u ≠ v := by
      rintro rfl
      obtain ⟨b, hb⟩ := hv
      have h1 := hu none rfl
      have h2 := hu (some b) hb
      simp [← h1] at h2
    refine ⟨hne, ?_⟩
    rcases a with _ | a
    · exact absurd ha hne
    · exact ⟨a, ha, fun b hb ↦ Option.some_injective _ (hu (some b) hb)⟩
  · rintro ⟨hne, a, ha, hu⟩
    refine ⟨some a, ha, ?_⟩
    rintro (_ | b) hb
    exacts [absurd hb hne, congrArg some (hu b hb)]

theorem isTree_addLeaf [Finite V] (hG : G.IsTree) (v : V) : (addLeaf G v).IsTree := by
  have hmap (u u' : V) : (addLeaf G v).Reachable (some u) (some u') :=
    (hG.connected.preconnected u u').map (addLeafHom G v)
  have hnone : (addLeaf G v).Adj none (some v) := rfl
  refine isTree_iff_connected_and_card.2 ⟨⟨?_⟩, ?_⟩
  · rintro (_ | u) (_ | u')
    exacts [.refl _, hnone.reachable.trans (hmap _ _), (hmap _ _).trans hnone.symm.reachable,
      hmap _ _]
  · have h1 : (addLeaf G v).edgeSet = insert s(none, some v) (Sym2.map some '' G.edgeSet) := by
      ext e
      induction e with
      | _ a b =>
      rcases a with _ | a <;> rcases b with _ | b
      · simp [Sym2.exists]
      · simp [Sym2.exists]
      · simp [Sym2.exists]
      · suffices G.Adj a b ↔ ∃ x y, G.Adj x y ∧ (x = a ∧ y = b ∨ x = b ∧ y = a) by
          simpa [Sym2.exists]
        refine ⟨fun h ↦ ⟨a, b, h, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨x, y, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [h, h.symm]
    have h2 : s(none, some v) ∉ Sym2.map some '' G.edgeSet := by
      rintro ⟨e, -, he⟩
      have : none ∈ Sym2.map some e := by rw [he]; exact Sym2.mem_mk_left _ _
      simp [Sym2.mem_map] at this
    have h3 := (isTree_iff_connected_and_card.1 hG).2
    rw [Nat.card_coe_set_eq] at h3 ⊢
    rw [h1, ncard_insert_of_notMem h2 (toFinite _),
      ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective V)), h3,
      Finite.card_option]

/-- The edge lengths after attaching an edge of length `r`. -/
noncomputable def addLeafWeight (w : Sym2 V → ℝ) (v : V) (r : ℝ) (e : Sym2 (Option V)) : ℝ :=
  open scoped Classical in if none ∈ e then r else w (e.map fun a ↦ a.getD v)

/-- The distances after attaching an edge of length `r` to `v`. -/
def addLeafDist (L : V → V → ℝ) (v : V) (r : ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | none, some u => r + L v u
  | some u, none => r + L u v
  | some u, some u' => L u u'

/-- **Attaching an edge of length `r ≥ 0`** at the vertex `v` of a finite tree. -/
theorem IsTreeDist.addLeaf [Finite V] (h : IsTreeDist G w L) (v : V) {r : ℝ} (hr : 0 ≤ r) :
    IsTreeDist (addLeaf G v) (addLeafWeight w v r) (addLeafDist L v r) := by
  have hw (e : Sym2 V) : addLeafWeight w v r (e.map some) = w e := by
    rw [addLeafWeight, ite_eq_right (by simp [Sym2.mem_map]), Sym2.map_map]
    simp
  have hsome (u u' : V) : ∃ p : (GromovHyperbolic.addLeaf G v).Walk (some u) (some u'), p.IsPath ∧
      none ∉ p.support ∧ (p.edges.map (addLeafWeight w v r)).sum = L u u' := by
    obtain ⟨p, hp, hL⟩ := h.exists_path u u'
    refine ⟨p.map (addLeafHom G v), hp.map (Option.some_injective V), fun h0 ↦ ?_, ?_⟩
    · obtain ⟨a, -, ha⟩ := List.mem_map.1 ((p.support_map (addLeafHom G v)) ▸ h0)
      exact Option.some_ne_none a ha
    · refine (congrArg (fun l ↦ (List.map (addLeafWeight w v r) l).sum)
        (p.edges_map (addLeafHom G v))).trans ?_
      rw [List.map_map, ← hL]
      exact congrArg List.sum (List.map_congr_left fun e _ ↦ hw e)
  have hnone (u : V) : ∃ p : (GromovHyperbolic.addLeaf G v).Walk none (some u), p.IsPath ∧
      (p.edges.map (addLeafWeight w v r)).sum = r + L v u := by
    obtain ⟨p, hp, hp0, hL⟩ := hsome v u
    refine ⟨.cons (show (GromovHyperbolic.addLeaf G v).Adj none (some v) from rfl) p,
      hp.cons hp0, ?_⟩
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, hL, addLeafWeight,
      ite_eq_left (Sym2.mem_mk_left _ _)]
  refine .of_exists (isTree_addLeaf h.isTree v) (fun e ↦ ?_) ?_
  · rw [addLeafWeight]
    split_ifs
    exacts [hr, h.nonneg _]
  · rintro (_ | u) (_ | u')
    · exact ⟨.nil, .nil, by simp [addLeafDist]⟩
    · exact hnone u'
    · obtain ⟨p, hp, hL⟩ := hnone u
      refine ⟨p.reverse, hp.reverse, ?_⟩
      rw [Walk.edges_reverse, List.map_reverse, List.sum_reverse, hL, h.dist_comm]
      rfl
    · obtain ⟨p, hp, -, hL⟩ := hsome u u'
      exact ⟨p, hp, hL⟩

end AddLeaf

end TopComb.GromovHyperbolic
