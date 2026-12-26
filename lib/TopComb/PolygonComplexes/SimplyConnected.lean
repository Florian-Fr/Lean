module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import TopComb.Connectivity.Glue
public import TopComb.PolygonComplexes.Cells

/-!
# Simply connected complexes of cycles in graphs

Let `𝒞` be a family of cycles in a graph `G`. The regular cell complex that arises from `G` by
attaching a 2-cell along every member of `𝒞` is the realization of the order complex of the poset
`Cell 𝒞` of its closed cells.

* `TopComb.PolygonComplexes.isConnBelow_two_cell_iff`: **the complex is simply connected if and
  only if the graph is connected and any two walks with the same ends are homotopic**, where the
  elementary homotopies are the insertions of closed walks `B C B` along an edge and of cycles
  around a member of `𝒞`.

Both implications compare walks in the graph with edge paths in the order complex of `Cell 𝒞`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorems 6.6 and 6.7.
-/

@[expose] public section

noncomputable section

open SimpleGraph Set AbstractSimplicialComplex TauCeti TopologicalSpace CategoryTheory
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff')

namespace TopComb.PolygonComplexes

/-! ### Edge paths in order complexes -/

section OrderComplex

variable {P : Type*} [PartialOrder P] {a b c d : P}

theorem isEdge_orderComplex_iff : (orderComplex P).IsEdge a b ↔ a ≤ b ∨ b ≤ a := by
  classical
  rw [isEdge_iff]
  constructor
  · rintro ⟨σ, hσ, ha, hb⟩
    exact (mem_orderComplex_iff'.1 hσ).2 a ha b hb
  · intro h
    refine ⟨{a, b}, mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, ?_⟩, by simp, by simp⟩
    intro p hp q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [.inl le_rfl, h, h.symm, .inl le_rfl]

theorem isTriangle_orderComplex_iff : (orderComplex P).IsTriangle a b c ↔
    (a ≤ b ∨ b ≤ a) ∧ (b ≤ c ∨ c ≤ b) ∧ (a ≤ c ∨ c ≤ a) := by
  classical
  rw [isTriangle_iff]
  constructor
  · rintro ⟨σ, hσ, ha, hb, hc⟩
    have h := (mem_orderComplex_iff'.1 hσ).2
    exact ⟨h a ha b hb, h b hb c hc, h a ha c hc⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{a, b, c}, mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, ?_⟩, by simp, by simp,
      by simp⟩
    intro p hp q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    exacts [.inl le_rfl, h1, h3, h1.symm, .inl le_rfl, h2, h3.symm, h2.symm, .inl le_rfl]

/-- The vertices of a triangle have an upper bound among them. -/
theorem exists_max_of_isTriangle (h : (orderComplex P).IsTriangle a b c) :
    ∃ d, a ≤ d ∧ b ≤ d ∧ c ≤ d := by
  obtain ⟨h1, h2, h3⟩ := isTriangle_orderComplex_iff.1 h
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact ⟨c, h1.trans h2, h2, le_rfl⟩
    · exact ⟨b, h1, le_rfl, h2⟩
  · rcases h3 with h3 | h3
    · exact ⟨c, h3, h1.trans h3, le_rfl⟩
    · exact ⟨a, le_rfl, h1, h3⟩

/-- The class of the edge from `a` to a larger element `b`. -/
abbrev upClass (h : a ≤ b) : (orderComplex P).EdgePathClass a b :=
  .ofEdge (isEdge_orderComplex_iff.2 (.inl h))

/-- The class of the edge from `b` to a smaller element `a`. -/
abbrev downClass (h : a ≤ b) : (orderComplex P).EdgePathClass b a :=
  .ofEdge (isEdge_orderComplex_iff.2 (.inr h))

theorem upClass_comp_upClass (h : a ≤ b) (h' : b ≤ c) :
    (upClass h).comp (upClass h') = upClass (h.trans h') :=
  EdgePathClass.ofEdge_comp_ofEdge _ _ _
    (isTriangle_orderComplex_iff.2 ⟨.inl h, .inl h', .inl (h.trans h')⟩)

theorem downClass_comp_downClass (h : a ≤ b) (h' : b ≤ c) :
    (downClass h').comp (downClass h) = downClass (h.trans h') :=
  EdgePathClass.ofEdge_comp_ofEdge _ _ _
    (isTriangle_orderComplex_iff.2 ⟨.inr h', .inr h, .inr (h.trans h')⟩)

theorem downClass_comp_upClass (h : a ≤ b) : (downClass h).comp (upClass h) = .id b :=
  EdgePathClass.ofEdge_comp_symm _

theorem upClass_comp_downClass (h : a ≤ b) : (upClass h).comp (downClass h) = .id a :=
  EdgePathClass.ofEdge_comp_symm _

/-- An edge below `d` is homotopic to the path through `d`. -/
theorem ofEdge_eq_of_le (h : (orderComplex P).IsEdge a b) (ha : a ≤ d) (hb : b ≤ d) :
    EdgePathClass.ofEdge h = (upClass ha).comp (downClass hb) :=
  (EdgePathClass.ofEdge_comp_ofEdge _ _ _
    (isTriangle_orderComplex_iff.2 ⟨.inl ha, .inr hb, isEdge_orderComplex_iff.1 h⟩)).symm

end OrderComplex

variable {V : Type*} {G : SimpleGraph V} {𝒞 : Set G.Subgraph}

/-! ### From walks to edge paths -/

variable (𝒞) in
/-- The edge path of a walk: every edge is replaced by the path through its midpoint. -/
def walkClass : ∀ {u v : V}, G.Walk u v →
    (orderComplex (Cell 𝒞)).EdgePathClass (vertexCell 𝒞 u) (vertexCell 𝒞 v)
  | _, _, .nil => .id _
  | _, _, .cons h p => ((upClass (vertexCell_le_iff.2 (.inl rfl) : _ ≤ edgeCell 𝒞 h)).comp
      (downClass (vertexCell_le_iff.2 (.inr rfl)))).comp (walkClass p)

theorem walkClass_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkClass 𝒞 (p.append q) = (walkClass 𝒞 p).comp (walkClass 𝒞 q) := by
  induction p with
  | nil => rw [Walk.nil_append, walkClass, EdgePathClass.id_comp]
  | cons h p ih =>
    rw [Walk.cons_append, walkClass, ih, walkClass, EdgePathClass.comp_assoc _ (walkClass 𝒞 p)]

/-- The edge path of a walk in a closed cell is homotopic to the path through the cell. -/
theorem walkClass_eq_of_le (d : Cell 𝒞) {u v : V} (p : G.Walk u v) (hp : p.toSubgraph ≤ d.1) :
    walkClass 𝒞 p = (upClass (vertexCell_le_iff.2 (start_mem_of_toSubgraph_le hp))).comp
      (downClass (vertexCell_le_iff.2 (end_mem_of_toSubgraph_le hp))) := by
  induction p with
  | nil => exact (upClass_comp_downClass _).symm
  | @cons u v w h p ih =>
    have h1 := (cons_toSubgraph_le h p).1 hp
    have h2 : edgeCell 𝒞 h ≤ d := (edgeCell_le_iff h).2 h1.1
    have h3 : vertexCell 𝒞 u ≤ edgeCell 𝒞 h := vertexCell_le_iff.2 (.inl rfl)
    have h4 : vertexCell 𝒞 v ≤ edgeCell 𝒞 h := vertexCell_le_iff.2 (.inr rfl)
    have h5 : (upClass h3).comp (downClass h4) =
        (upClass (h3.trans h2)).comp (downClass (h4.trans h2)) := by
      rw [← upClass_comp_upClass h3 h2, ← downClass_comp_downClass h4 h2, EdgePathClass.comp_assoc,
        ← EdgePathClass.comp_assoc (upClass h2), upClass_comp_downClass, EdgePathClass.id_comp]
    rw [walkClass, ih h1.2, h5, EdgePathClass.comp_assoc,
      ← EdgePathClass.comp_assoc (downClass (h4.trans h2)),
      downClass_comp_upClass, EdgePathClass.id_comp]

/-- Homotopic walks have homotopic edge paths. -/
theorem WalkHomotopic.walkClass_eq {u v : V} {p q : G.Walk u v}
    (h : WalkHomotopic (CellLoop 𝒞) p q) : walkClass 𝒞 p = walkClass 𝒞 q := by
  induction h with
  | rel _ _ h =>
    obtain ⟨p, r, q, hr⟩ := h
    have h1 : walkClass 𝒞 r = .id _ := by
      cases hr with
      | backtrack h =>
        have h2 : (Walk.cons h (.cons h.symm .nil)).toSubgraph ≤ (edgeCell 𝒞 h).1 := by
          rw [cons_toSubgraph_le, cons_toSubgraph_le, nil_toSubgraph_le]
          exact ⟨rfl, Sym2.eq_swap, .inl rfl⟩
        rw [walkClass_eq_of_le _ _ h2, upClass_comp_downClass]
      | cycle _ hw h =>
        rw [walkClass_eq_of_le (cycleCell ⟨_, h⟩) r le_rfl, upClass_comp_downClass]
    rw [walkClass_append, walkClass_append, walkClass_append, h1, EdgePathClass.id_comp]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### From edge paths to walks -/

section EdgePaths

variable (h𝒞 : IsCycleFamily 𝒞)

/-- A vertex of a cell. -/
def cellVertex (c : Cell 𝒞) : V := (c.connected h𝒞).nonempty.some

theorem cellVertex_mem (c : Cell 𝒞) : cellVertex h𝒞 c ∈ c.1.verts :=
  (c.connected h𝒞).nonempty.some_mem

theorem exists_edgeWalk {a b : Cell 𝒞} (h : (orderComplex (Cell 𝒞)).IsEdge a b) :
    ∃ p : G.Walk (cellVertex h𝒞 a) (cellVertex h𝒞 b), ∀ d : Cell 𝒞, a ≤ d → b ≤ d →
      p.toSubgraph ≤ d.1 := by
  rcases isEdge_orderComplex_iff.1 h with h | h
  · obtain ⟨p, hp⟩ := exists_walk_toSubgraph_le (b.connected h𝒞).preconnected
      (h.1 (cellVertex_mem h𝒞 a)) (cellVertex_mem h𝒞 b)
    exact ⟨p, fun d _ hd => hp.trans hd⟩
  · obtain ⟨p, hp⟩ := exists_walk_toSubgraph_le (a.connected h𝒞).preconnected
      (cellVertex_mem h𝒞 a) (h.1 (cellVertex_mem h𝒞 b))
    exact ⟨p, fun d hd _ => hp.trans hd⟩

/-- A walk between the chosen vertices of two comparable cells, inside of the larger cell. -/
def edgeWalk {a b : Cell 𝒞} (h : (orderComplex (Cell 𝒞)).IsEdge a b) :
    G.Walk (cellVertex h𝒞 a) (cellVertex h𝒞 b) := (exists_edgeWalk h𝒞 h).choose

theorem edgeWalk_le {a b d : Cell 𝒞} (h : (orderComplex (Cell 𝒞)).IsEdge a b) (ha : a ≤ d)
    (hb : b ≤ d) : (edgeWalk h𝒞 h).toSubgraph ≤ d.1 := (exists_edgeWalk h𝒞 h).choose_spec d ha hb

/-- The walk in the graph of an edge path in the order complex. -/
def pathWalk : ∀ {a b : Cell 𝒞}, (orderComplex (Cell 𝒞)).EdgePath a b →
    G.Walk (cellVertex h𝒞 a) (cellVertex h𝒞 b)
  | _, _, .nil => .nil
  | _, _, .cons h p => (edgeWalk h𝒞 h).append (pathWalk p)

theorem pathWalk_append {a b c : Cell 𝒞} (p : (orderComplex (Cell 𝒞)).EdgePath a b)
    (q : (orderComplex (Cell 𝒞)).EdgePath b c) :
    pathWalk h𝒞 (p.append q) = (pathWalk h𝒞 p).append (pathWalk h𝒞 q) := by
  induction p with
  | nil => rw [EdgePath.nil_append, pathWalk, Walk.nil_append]
  | cons h p ih =>
    rw [EdgePath.cons_append, pathWalk, ih, pathWalk, Walk.append_assoc]

/-- Homotopic edge paths have homotopic walks. -/
theorem pathWalk_homotopic {a b : Cell 𝒞} {p q : (orderComplex (Cell 𝒞)).EdgePath a b}
    (h : (orderComplex (Cell 𝒞)).EdgePathHomotopic p q) :
    WalkHomotopic (CellLoop 𝒞) (pathWalk h𝒞 p) (pathWalk h𝒞 q) := by
  have hloop : ∀ {a : Cell 𝒞} (ha : (orderComplex (Cell 𝒞)).IsEdge a a),
      WalkHomotopic (CellLoop 𝒞) (edgeWalk h𝒞 ha) .nil := fun {a} ha =>
    homotopic_of_le h𝒞 a (edgeWalk_le h𝒞 ha le_rfl le_rfl)
      (nil_toSubgraph_le.2 (cellVertex_mem h𝒞 a))
  have htri : ∀ {a b c : Cell 𝒞} (hab : (orderComplex (Cell 𝒞)).IsEdge a b)
      (hbc : (orderComplex (Cell 𝒞)).IsEdge b c) (hac : (orderComplex (Cell 𝒞)).IsEdge a c),
      (orderComplex (Cell 𝒞)).IsTriangle a b c → WalkHomotopic (CellLoop 𝒞)
        ((edgeWalk h𝒞 hab).append (edgeWalk h𝒞 hbc)) (edgeWalk h𝒞 hac) := by
    intro a b c hab hbc hac ht
    obtain ⟨d, ha, hb, hc⟩ := exists_max_of_isTriangle ht
    exact homotopic_of_le h𝒞 d ((append_toSubgraph_le _ _).2
      ⟨edgeWalk_le h𝒞 hab ha hb, edgeWalk_le h𝒞 hbc hb hc⟩) (edgeWalk_le h𝒞 hac ha hc)
  have hstep : ∀ {p q : (orderComplex (Cell 𝒞)).EdgePath a b},
      (orderComplex (Cell 𝒞)).EdgePathStep p q →
        WalkHomotopic (CellLoop 𝒞) (pathWalk h𝒞 p) (pathWalk h𝒞 q) := by
    intro p q h
    cases h with
    | loop_del p ha q =>
      rw [pathWalk_append, pathWalk_append, pathWalk]
      exact ((hloop ha).append_right _).append_left _
    | loop_ins p ha q =>
      rw [pathWalk_append, pathWalk_append, pathWalk]
      exact (((hloop ha).append_right _).append_left _).symm
    | triangle_contract p hab hbc hac ht q =>
      rw [pathWalk_append, pathWalk_append, pathWalk, pathWalk, pathWalk,
        Walk.append_assoc (edgeWalk h𝒞 hab)]
      exact ((htri hab hbc hac ht).append_right _).append_left _
    | triangle_expand p hab hbc hac ht q =>
      rw [pathWalk_append, pathWalk_append, pathWalk, pathWalk, pathWalk,
        Walk.append_assoc (edgeWalk h𝒞 hab)]
      exact (((htri hab hbc hac ht).append_right _).append_left _).symm
  rw [edgePathHomotopic_def] at h
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hstep h)

/-- The walk of an edge path that is homotopic to the edge path of a walk `p` is homotopic to `p`,
up to walks inside of the first and the last vertex. -/
theorem exists_pathWalk {u v : V} (p : G.Walk u v) :
    ∃ q : (orderComplex (Cell 𝒞)).EdgePath (vertexCell 𝒞 u) (vertexCell 𝒞 v),
      EdgePathClass.mk q = walkClass 𝒞 p ∧
      ∀ (α : G.Walk (cellVertex h𝒞 (vertexCell 𝒞 u)) u)
        (β : G.Walk (cellVertex h𝒞 (vertexCell 𝒞 v)) v),
        α.toSubgraph ≤ (vertexCell 𝒞 u).1 → β.toSubgraph ≤ (vertexCell 𝒞 v).1 →
          WalkHomotopic (CellLoop 𝒞) ((pathWalk h𝒞 q).append β) (α.append p) := by
  induction p with
  | @nil u =>
    refine ⟨.nil, (EdgePathClass.id_def _).symm, fun α β hα hβ => ?_⟩
    rw [pathWalk, Walk.nil_append, Walk.append_nil]
    exact homotopic_of_le h𝒞 _ hβ hα
  | @cons u v w h p ih =>
    obtain ⟨q, hq, hq'⟩ := ih
    have h1 : vertexCell 𝒞 u ≤ edgeCell 𝒞 h := vertexCell_le_iff.2 (.inl rfl)
    have h2 : vertexCell 𝒞 v ≤ edgeCell 𝒞 h := vertexCell_le_iff.2 (.inr rfl)
    refine ⟨.cons (isEdge_orderComplex_iff.2 (.inl h1))
      (.cons (isEdge_orderComplex_iff.2 (.inr h2)) q), ?_, fun α β hα hβ => ?_⟩
    · rw [EdgePathClass.mk_cons, EdgePathClass.mk_cons, hq, walkClass, EdgePathClass.comp_assoc]
    · obtain ⟨γ, hγ⟩ := exists_walk_toSubgraph_le
        ((vertexCell 𝒞 v).connected h𝒞).preconnected (cellVertex_mem h𝒞 (vertexCell 𝒞 v)) rfl
      rw [pathWalk, pathWalk, ← Walk.append_assoc, ← Walk.append_assoc]
      refine (((hq' γ β hγ hβ).append_left _).append_left _).trans ?_
      rw [Walk.append_assoc, Walk.append_assoc]
      have h3 : α.append (.cons h p) = (α.append (.cons h .nil)).append p := by
        rw [← Walk.append_assoc]
        rfl
      rw [h3]
      refine WalkHomotopic.append_right (homotopic_of_le h𝒞 (edgeCell 𝒞 h) ?_ ?_) p
      · rw [append_toSubgraph_le, append_toSubgraph_le]
        exact ⟨⟨edgeWalk_le h𝒞 _ h1 le_rfl, edgeWalk_le h𝒞 _ le_rfl h2⟩, hγ.trans h2⟩
      · rw [append_toSubgraph_le, cons_toSubgraph_le, nil_toSubgraph_le]
        exact ⟨hα.trans h1, rfl, .inr rfl⟩

include h𝒞

/-- **Walks in a simply connected complex are homotopic.** -/
theorem homotopic_of_simplyConnectedSpace
    [SimplyConnectedSpace (orderComplex (Cell 𝒞)).Realization] {u v : V} (p q : G.Walk u v) :
    WalkHomotopic (CellLoop 𝒞) p q := by
  obtain ⟨p', -, hp⟩ := exists_pathWalk h𝒞 p
  obtain ⟨q', -, hq⟩ := exists_pathWalk h𝒞 q
  have h1 : EdgePathClass.mk p' = EdgePathClass.mk q' := by
    have := (simply_connected_iff_paths_homotopic.1 ‹_›).2 ((orderComplex (Cell 𝒞)).vertex
      (vertexCell 𝒞 u)) ((orderComplex (Cell 𝒞)).vertex (vertexCell 𝒞 v))
    exact ((orderComplex (Cell 𝒞)).edgePathClassEquivHomotopicQuotient _ _).injective
      (Subsingleton.elim _ _)
  obtain ⟨α, hα⟩ := exists_walk_toSubgraph_le ((vertexCell 𝒞 u).connected h𝒞).preconnected
    (cellVertex_mem h𝒞 (vertexCell 𝒞 u)) rfl
  obtain ⟨β, hβ⟩ := exists_walk_toSubgraph_le ((vertexCell 𝒞 v).connected h𝒞).preconnected
    (cellVertex_mem h𝒞 (vertexCell 𝒞 v)) rfl
  exact .of_append_left (cellLoop_backtrack 𝒞) α ((hp α β hα hβ).symm.trans
    (((pathWalk_homotopic h𝒞 (EdgePathClass.exact h1)).append_right β).trans (hq α β hα hβ)))

/-- Every edge path is homotopic to the edge path of a walk. -/
theorem exists_walkClass_eq {a b : Cell 𝒞} (p : (orderComplex (Cell 𝒞)).EdgePath a b) {x y : V}
    (hx : x ∈ a.1.verts) (hy : y ∈ b.1.verts) : ∃ q : G.Walk x y, EdgePathClass.mk p =
      (downClass (vertexCell_le_iff.2 hx)).comp
        ((walkClass 𝒞 q).comp (upClass (vertexCell_le_iff.2 hy))) := by
  induction p generalizing x with
  | @nil a =>
    obtain ⟨q, hq⟩ := exists_walk_toSubgraph_le (a.connected h𝒞).preconnected hx hy
    refine ⟨q, ?_⟩
    rw [walkClass_eq_of_le a q hq, EdgePathClass.comp_assoc, downClass_comp_upClass,
      EdgePathClass.comp_id, downClass_comp_upClass]
    exact (EdgePathClass.id_def a).symm
  | @cons a b c h p ih =>
    obtain ⟨d, ha, hb, -⟩ := exists_max_of_isTriangle h.isTriangle_right
    have hz := cellVertex_mem h𝒞 b
    obtain ⟨q, hq⟩ := ih hz hy
    obtain ⟨r, hr⟩ := exists_walk_toSubgraph_le (d.connected h𝒞).preconnected (ha.1 hx) (hb.1 hz)
    refine ⟨r.append q, ?_⟩
    have h1 : (downClass (vertexCell_le_iff.2 hx)).comp
        (upClass (vertexCell_le_iff.2 (ha.1 hx))) = upClass ha := by
      rw [← upClass_comp_upClass (vertexCell_le_iff.2 hx) ha, ← EdgePathClass.comp_assoc,
        downClass_comp_upClass, EdgePathClass.id_comp]
    have h2 : (downClass (vertexCell_le_iff.2 (hb.1 hz))).comp
        ((walkClass 𝒞 q).comp (upClass (vertexCell_le_iff.2 hy))) =
          (downClass hb).comp (EdgePathClass.mk p) := by
      rw [hq, ← downClass_comp_downClass (vertexCell_le_iff.2 hz) hb, EdgePathClass.comp_assoc]
    rw [EdgePathClass.mk_cons, walkClass_append, walkClass_eq_of_le d r hr,
      EdgePathClass.comp_assoc, EdgePathClass.comp_assoc, ← EdgePathClass.comp_assoc, h1, h2,
      ofEdge_eq_of_le h ha hb, EdgePathClass.comp_assoc]

/-- If the graph is connected and all walks with the same ends are homotopic, the complex is simply
connected. -/
theorem simplyConnectedSpace_of_homotopic (hG : G.Connected)
    (h : ∀ {u v : V} (p q : G.Walk u v), WalkHomotopic (CellLoop 𝒞) p q) :
    SimplyConnectedSpace (orderComplex (Cell 𝒞)).Realization := by
  have := hG.nonempty
  let a : Cell 𝒞 := vertexCell 𝒞 (Classical.arbitrary V)
  have hpc : PathConnectedSpace (orderComplex (Cell 𝒞)).Realization := by
    refine pathConnectedSpace_realization_of_edgePath _ a fun c => ?_
    obtain ⟨p⟩ := hG.preconnected (Classical.arbitrary V) (cellVertex h𝒞 c)
    obtain ⟨q, -⟩ := Quotient.exists_rep ((walkClass 𝒞 p).comp
      (upClass (vertexCell_le_iff.2 (cellVertex_mem h𝒞 c))))
    exact ⟨q⟩
  have hsub : Subsingleton (Path.Homotopic.Quotient ((orderComplex (Cell 𝒞)).vertex a)
      ((orderComplex (Cell 𝒞)).vertex a)) := by
    refine @Equiv.subsingleton _ _
      ((orderComplex (Cell 𝒞)).edgePathClassEquivHomotopicQuotient a a).symm ⟨fun x y => ?_⟩
    induction x using EdgePathClass.ind with | hmk p => ?_
    induction y using EdgePathClass.ind with | hmk q => ?_
    obtain ⟨p', hp⟩ := exists_walkClass_eq h𝒞 p (x := Classical.arbitrary V)
      (y := Classical.arbitrary V) rfl rfl
    obtain ⟨q', hq⟩ := exists_walkClass_eq h𝒞 q (x := Classical.arbitrary V)
      (y := Classical.arbitrary V) rfl rfl
    rw [hp, hq, (h p' q').walkClass_eq]
  refine simply_connected_iff_paths_homotopic.2 ⟨hpc, fun x y => ⟨fun p q => ?_⟩⟩
  let e := (orderComplex (Cell 𝒞)).vertex a
  let γ : Path.Homotopic.Quotient e x := ⟦PathConnectedSpace.somePath e x⟧
  let δ : Path.Homotopic.Quotient y e := ⟦PathConnectedSpace.somePath y e⟧
  let X : FundamentalGroupoid (orderComplex (Cell 𝒞)).Realization := ⟨x⟩
  let Y : FundamentalGroupoid (orderComplex (Cell 𝒞)).Realization := ⟨y⟩
  let E : FundamentalGroupoid (orderComplex (Cell 𝒞)).Realization := ⟨e⟩
  let p' : X ⟶ Y := p
  let q' : X ⟶ Y := q
  let γ' : E ⟶ X := γ
  let δ' : Y ⟶ E := δ
  have h1 : γ' ≫ p' ≫ δ' = γ' ≫ q' ≫ δ' := hsub.elim _ _
  exact (cancel_mono δ').1 ((cancel_epi γ').1 h1)

/-- **Simply connected complexes of cycles.** The complex obtained from a graph by attaching 2-cells
along a family of cycles is simply connected if and only if the graph is connected and any two walks
with the same ends are homotopic. -/
theorem isConnBelow_two_cell_iff : IsConnBelow 2 (orderComplex (Cell 𝒞)).Realization ↔
    G.Connected ∧ ∀ {u v : V} (p q : G.Walk u v), WalkHomotopic (CellLoop 𝒞) p q := by
  rw [isConnBelow_two_iff_simplyConnectedSpace]
  refine ⟨fun h => ⟨?_, fun p q => homotopic_of_simplyConnectedSpace h𝒞 p q⟩,
    fun h => simplyConnectedSpace_of_homotopic h𝒞 h.1 h.2⟩
  obtain ⟨c⟩ : Nonempty (Cell 𝒞) := by
    obtain ⟨x⟩ : Nonempty (orderComplex (Cell 𝒞)).Realization := inferInstance
    obtain ⟨c, -⟩ := (mem_orderComplex_iff'.1 ((orderComplex (Cell 𝒞)).support_mem x)).1
    exact ⟨c⟩
  have : Nonempty V := ⟨cellVertex h𝒞 c⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := nonempty_edgePath_of_pathConnectedSpace_realization (orderComplex (Cell 𝒞))
    (vertexCell 𝒞 u) (vertexCell 𝒞 v)
  exact ⟨(exists_walkClass_eq h𝒞 p rfl rfl).choose⟩

end EdgePaths

end TopComb.PolygonComplexes
