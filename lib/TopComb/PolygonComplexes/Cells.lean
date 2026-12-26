module

public import TopComb.CellPosets.SphericalIntervals
public import TopComb.CellPosets.CWPosets
public import TopComb.CW.FacePosetExamples
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.PolygonComplexes.Walks
public import TopComb.TriangulatedSurfaces.Realization

/-!
# Two-dimensional complexes from graphs and cycles

Let `𝒞` be a family of cycles in a graph `G`, given as subgraphs. Attaching a 2-cell to the graph
along every member of `𝒞` gives a regular cell complex of dimension at most two. Its closed cells
are the vertices, the edges, and the members of `𝒞`, ordered by inclusion of subgraphs.

* `TopComb.PolygonComplexes.IsCycleFamily 𝒞`: the members of `𝒞` are cycles.
* `TopComb.PolygonComplexes.Cell 𝒞`: the poset of closed cells. The complex is the realization of
  its order complex.
* `TopComb.PolygonComplexes.hasSphericalLowerIntervals_cell`: the cells in the boundary of a cell
  form a sphere: no points, two points, or a circle.
* `TopComb.PolygonComplexes.exists_isRegularCW_cell`: **if the graph is finite, the realization of
  the order complex of `Cell 𝒞` is a finite regular CW complex with face poset `Cell 𝒞`.**
* `TopComb.PolygonComplexes.homotopic_of_le`: two walks in a cell with the same ends are homotopic.
* `TopComb.PolygonComplexes.nonempty_cellEmbeddingIso`: the cells of an induced subgraph.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
-/

@[expose] public section

open SimpleGraph Set Metric Topology TauCeti
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)

namespace TopComb.PolygonComplexes

variable {V : Type*} {G : SimpleGraph V} {𝒞 : Set G.Subgraph}

/-! ### Families of cycles and cells -/

/-- The members of the family are cycles of the graph. -/
def IsCycleFamily (𝒞 : Set G.Subgraph) : Prop :=
  ∀ C ∈ 𝒞, ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.toSubgraph = C

/-- **The closed cells** of the complex obtained from a graph by attaching 2-cells along a family of
cycles: the vertices, the edges and the members of the family, as subgraphs. -/
abbrev Cell (𝒞 : Set G.Subgraph) : Type _ :=
  {S : G.Subgraph // (∃ v, S = G.singletonSubgraph v) ∨
    (∃ (u v : V) (h : G.Adj u v), S = G.subgraphOfAdj h) ∨ S ∈ 𝒞}

variable (𝒞) in
/-- The vertex `v` as a cell. -/
def vertexCell (v : V) : Cell 𝒞 := ⟨G.singletonSubgraph v, .inl ⟨v, rfl⟩⟩

variable (𝒞) in
/-- An edge as a cell. -/
def edgeCell {u v : V} (h : G.Adj u v) : Cell 𝒞 := ⟨G.subgraphOfAdj h, .inr (.inl ⟨u, v, h, rfl⟩)⟩

/-- A member of the family as a cell. -/
def cycleCell (C : 𝒞) : Cell 𝒞 := ⟨C.1, .inr (.inr C.2)⟩

theorem vertexCell_le_iff {v : V} {c : Cell 𝒞} : vertexCell 𝒞 v ≤ c ↔ v ∈ c.1.verts :=
  singletonSubgraph_le_iff v c.1

theorem edgeCell_le_iff {u v : V} (h : G.Adj u v) {c : Cell 𝒞} :
    edgeCell 𝒞 h ≤ c ↔ c.1.Adj u v := subgraphOfAdj_le_iff h c.1

/-- Cells are connected. -/
theorem Cell.connected (h𝒞 : IsCycleFamily 𝒞) (c : Cell 𝒞) : c.1.Connected := by
  obtain ⟨S, ⟨v, rfl⟩ | ⟨u, v, h, rfl⟩ | hS⟩ := c
  · exact Subgraph.singletonSubgraph_connected
  · exact Subgraph.subgraphOfAdj_connected h
  · obtain ⟨v, w, -, rfl⟩ := h𝒞 S hS
    exact w.toSubgraph_connected

/-- **Walks in a cell.** Two walks with the same ends in a closed cell are homotopic. -/
theorem homotopic_of_le (h𝒞 : IsCycleFamily 𝒞) (c : Cell 𝒞) {x y : V} {p q : G.Walk x y}
    (hp : p.toSubgraph ≤ c.1) (hq : q.toSubgraph ≤ c.1) : WalkHomotopic (CellLoop 𝒞) p q := by
  obtain ⟨S, ⟨v, rfl⟩ | ⟨u, v, h, rfl⟩ | hS⟩ := c
  · have key : ∀ {x y : V} (p : G.Walk x y), p.toSubgraph ≤ G.singletonSubgraph v → p.Nil := by
      intro x y p hp
      cases p with
      | nil => exact .nil
      | cons h p => exact ((cons_toSubgraph_le h p).1 hp).1.elim
    obtain rfl := (key p hp).eq
    rw [(key p hp).eq_nil, (key q hq).eq_nil]
  · have hback := cellLoop_backtrack 𝒞
    -- the preferred walks from `u`
    let T (x : V) (r : G.Walk u x) : Prop := (∃ hx : u = x, WalkHomotopic (CellLoop 𝒞) r
      (Walk.nil.copy rfl hx)) ∨ ∃ hx : v = x, WalkHomotopic (CellLoop 𝒞) r
        ((Walk.cons h .nil).copy rfl hx)
    have hT : ∀ {x : V} {r s : G.Walk u x}, T x r → T x s → WalkHomotopic (CellLoop 𝒞) r s := by
      rintro x r s (⟨rfl, h1⟩ | ⟨rfl, h1⟩) (⟨hx, h2⟩ | ⟨hx, h2⟩)
      · exact h1.trans h2.symm
      · exact absurd hx h.ne'
      · exact absurd hx h.ne
      · exact h1.trans h2.symm
    have hwalk : ∀ {x y : V} (s : G.Walk x y) (r : G.Walk u x), T x r →
        s.toSubgraph ≤ G.subgraphOfAdj h → T y (r.append s) := by
      intro x y s
      induction s with
      | nil => intro r hr _; rwa [Walk.append_nil]
      | @cons a b _ hab s ih =>
        intro r hr hs
        rw [cons_toSubgraph_le] at hs
        have h1 : T b (r.append (.cons hab .nil)) := by
          rcases hr with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
          · rcases Sym2.eq_iff.1 hs.1 with ⟨-, rfl⟩ | ⟨rfl, h2⟩
            · exact .inr ⟨rfl, h1.append_right _⟩
            · exact absurd h2 h.ne'
          · rcases Sym2.eq_iff.1 hs.1 with ⟨h2, -⟩ | ⟨rfl, -⟩
            · exact absurd h2 h.ne
            · refine .inl ⟨rfl, (h1.append_right _).trans (homotopic_nil_of_mem (hback h))⟩
        have := ih _ h1 hs.2
        rwa [← Walk.append_assoc] at this
    obtain ⟨r, hr⟩ := exists_walk_toSubgraph_le
      (Subgraph.subgraphOfAdj_connected h).preconnected (.inl rfl) (start_mem_of_toSubgraph_le hp)
    have hr' := hwalk r .nil (.inl ⟨rfl, .refl _⟩) hr
    rw [Walk.nil_append] at hr'
    exact .of_append_left hback r (hT (hwalk p r hr' hp) (hwalk q r hr' hq))
  · obtain ⟨v, w, hw, rfl⟩ := h𝒞 S hS
    exact homotopic_of_le_cycle hw hS hp hq

/-! ### Boundaries of cells -/

/-- A cycle that is contained in another cycle is equal to it. -/
theorem eq_of_isCycle_of_le {u v : V} {p : G.Walk u u} {q : G.Walk v v} (hp : p.IsCycle)
    (hq : q.IsCycle) (h : p.toSubgraph ≤ q.toSubgraph) : p.toSubgraph = q.toSubgraph := by
  have hadj : ∀ {x y : V}, x ∈ p.toSubgraph.verts → q.toSubgraph.Adj x y →
      p.toSubgraph.Adj x y := by
    intro x y hx hxy
    have h1 : p.toSubgraph.neighborSet x = q.toSubgraph.neighborSet x := by
      refine eq_of_subset_of_ncard_le (Subgraph.neighborSet_subset_of_subgraph h x) ?_
        (q.finite_neighborSet_toSubgraph)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two ((p.mem_verts_toSubgraph).1 hx),
        hq.ncard_neighborSet_toSubgraph_eq_two ((q.mem_verts_toSubgraph).1 (h.1 hx))]
    exact (h1.symm ▸ hxy : y ∈ p.toSubgraph.neighborSet x)
  have hverts : ∀ {x y : V} (r : G.Walk x y), r.toSubgraph ≤ q.toSubgraph →
      x ∈ p.toSubgraph.verts → y ∈ p.toSubgraph.verts := by
    intro x y r
    induction r with
    | nil => exact fun _ h => h
    | cons h' r ih =>
      intro hr hx
      rw [cons_toSubgraph_le] at hr
      exact ih hr.2 (hadj hx hr.1).snd_mem
  refine le_antisymm h ⟨fun y hy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨r, hr⟩ := exists_walk_toSubgraph_le q.toSubgraph_connected.preconnected
      (h.1 p.start_mem_verts_toSubgraph) hy
    exact hverts r hr p.start_mem_verts_toSubgraph
  · obtain ⟨r, hr⟩ := exists_walk_toSubgraph_le q.toSubgraph_connected.preconnected
      (h.1 p.start_mem_verts_toSubgraph) hxy.fst_mem
    exact hadj (hverts r hr p.start_mem_verts_toSubgraph) hxy

/-- The edges of a subgraph without isolated vertices as a simplicial complex. -/
def edgeComplex (C : G.Subgraph) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∃ u v, C.Adj u v ∧ (σ : Set V) ⊆ {u, v}}
  isRelLowerSet_faces := fun _ ⟨h, u, v, huv, hσ⟩ => ⟨h, fun _ hτ hne =>
    ⟨hne, u, v, huv, (Finset.coe_subset.2 hτ).trans hσ⟩⟩

theorem mem_edgeComplex {C : G.Subgraph} {σ : Finset V} : σ ∈ edgeComplex C ↔
    σ.Nonempty ∧ ∃ u v, C.Adj u v ∧ (σ : Set V) ⊆ {u, v} := Iff.rfl

/-- The edge complex of a cycle is a triangulated circle. -/
theorem isCycleComplex_edgeComplex [DecidableEq V] {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    TriangulatedSurfaces.IsCycleComplex (edgeComplex w.toSubgraph) := by
  obtain ⟨m, hm⟩ : ∃ m, w.length = m + 3 := ⟨w.length - 3, by have := hw.three_le_length; omega⟩
  have hsucc : ∀ j : Fin (m + 3), w.getVert (j + 1 : Fin (m + 3)) = w.getVert (j.1 + 1) := by
    intro j
    rw [Fin.val_add_one]
    split_ifs with h
    · rw [h, Fin.val_last, Walk.getVert_zero, show m + 2 + 1 = w.length by omega,
        Walk.getVert_length]
    · rfl
  refine ⟨m, fun j => w.getVert j, fun i j hij => Fin.ext ?_, fun σ => ?_⟩
  · exact hw.getVert_injOn' (by simp only [mem_ofPred_eq]; omega)
      (by simp only [mem_ofPred_eq]; omega) hij
  · rw [mem_edgeComplex]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, y, hxy, hσ⟩
      obtain ⟨i, hi, hil⟩ := (Walk.toSubgraph_adj_iff w).1 hxy
      refine ⟨⟨i, by omega⟩, ?_⟩
      beta_reduce
      rw [hsucc, ← Finset.coe_subset, Finset.coe_pair]
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hσ
      · rwa [Set.pair_comm] at hσ
    · rintro ⟨j, hj⟩
      beta_reduce at hj
      rw [hsucc, ← Finset.coe_subset, Finset.coe_pair] at hj
      exact ⟨_, _, w.toSubgraph_adj_getVert (by omega), hj⟩

theorem induce_singleton_eq (C : G.Subgraph) (v : V) : C.induce {v} = G.singletonSubgraph v := by
  refine Subgraph.ext rfl (funext₂ fun x y => propext ⟨?_, fun h => h.elim⟩)
  rintro ⟨rfl, rfl, h⟩
  exact (C.loopless.irrefl _ h).elim

theorem induce_pair_eq {C : G.Subgraph} {u v : V} (h : C.Adj u v) :
    C.induce {u, v} = G.subgraphOfAdj h.adj_sub := by
  refine Subgraph.ext rfl (funext₂ fun x y => propext ⟨?_, fun h' => ?_⟩)
  · rintro ⟨rfl | rfl, rfl | rfl, h'⟩
    · exact (C.loopless.irrefl _ h').elim
    · exact rfl
    · exact Sym2.eq_swap
    · exact (C.loopless.irrefl _ h').elim
  · rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inl rfl, .inr rfl, h⟩
    · exact ⟨.inr rfl, .inl rfl, h.symm⟩

/-- The cells in the boundary of a cycle are the faces of a triangulated circle. -/
theorem nonempty_iio_orderIso (h𝒞 : IsCycleFamily 𝒞) {v : V} {w : G.Walk v v} (hw : w.IsCycle)
    (hmem : w.toSubgraph ∈ 𝒞) :
    Nonempty (TauCeti.SetLike.Face (edgeComplex w.toSubgraph) ≃o Iio (cycleCell ⟨_, hmem⟩)) := by
  classical
  have hnb : ∀ x ∈ w.toSubgraph.verts, ∀ y, ∃ z, z ≠ y ∧ w.toSubgraph.Adj x z := by
    intro x hx y
    have h1 := hw.ncard_neighborSet_toSubgraph_eq_two ((w.mem_verts_toSubgraph).1 hx)
    obtain ⟨z, hz, hzy⟩ := exists_ne_of_one_lt_ncard (h1 ▸ one_lt_two) y
    exact ⟨z, hzy, hz⟩
  have hcell : ∀ σ ∈ edgeComplex w.toSubgraph,
      (∃ v, w.toSubgraph.induce (σ : Set V) = G.singletonSubgraph v) ∨
        (∃ (u v : V) (h : G.Adj u v), w.toSubgraph.induce (σ : Set V) = G.subgraphOfAdj h) ∨
          w.toSubgraph.induce (σ : Set V) ∈ 𝒞 := by
    rintro σ ⟨hne, x, y, hxy, hσ⟩
    rcases Set.subset_pair_iff_eq.1 hσ with h | h | h | h
    · exact (hne.ne_empty (Finset.coe_eq_empty.1 h)).elim
    · exact .inl ⟨x, h ▸ induce_singleton_eq _ x⟩
    · exact .inl ⟨y, h ▸ induce_singleton_eq _ y⟩
    · exact .inr (.inl ⟨x, y, hxy.adj_sub, h ▸ induce_pair_eq hxy⟩)
  have hsub : ∀ σ ∈ edgeComplex w.toSubgraph, (σ : Set V) ⊆ w.toSubgraph.verts := by
    rintro σ ⟨-, x, y, hxy, hσ⟩
    exact hσ.trans (Set.pair_subset hxy.fst_mem hxy.snd_mem)
  have hlt : ∀ (σ) (hσ : σ ∈ edgeComplex w.toSubgraph),
      (⟨w.toSubgraph.induce (σ : Set V), hcell σ hσ⟩ : Cell 𝒞) < cycleCell ⟨_, hmem⟩ := by
    intro σ hσ
    refine lt_of_le_not_ge ?_ fun h => ?_
    · change w.toSubgraph.induce (σ : Set V) ≤ w.toSubgraph
      exact (Subgraph.induce_mono_right (hsub σ hσ)).trans Subgraph.induce_self_verts.le
    · have h2 : w.toSubgraph ≤ w.toSubgraph.induce (σ : Set V) := h
      obtain ⟨-, x, y, hxy, hσ'⟩ := hσ
      obtain ⟨z, hz, hxz⟩ := hnb x hxy.fst_mem y
      rcases hσ' (h2.1 hxz.snd_mem) with h1 | h1
      · exact hxz.adj_sub.ne h1.symm
      · exact hz h1
  let f : TauCeti.SetLike.Face (edgeComplex w.toSubgraph) ↪o Iio (cycleCell ⟨_, hmem⟩ : Cell 𝒞) :=
    OrderEmbedding.ofMapLEIff (fun σ => ⟨⟨w.toSubgraph.induce (σ.1 : Set V), hcell σ.1 σ.2⟩,
      hlt σ.1 σ.2⟩) fun σ τ => ⟨fun h => Finset.coe_subset.1 h.1, fun h =>
        Subgraph.induce_mono_right (Finset.coe_subset.2 h)⟩
  refine ⟨RelIso.ofSurjective f ?_⟩
  rintro ⟨⟨S, hS⟩, hlt'⟩
  have hle : S ≤ w.toSubgraph := hlt'.le
  rcases hS with ⟨x, rfl⟩ | ⟨x, y, h, rfl⟩ | hS
  · obtain ⟨z, -, hz⟩ := hnb x (hle.1 rfl) x
    refine ⟨⟨{x}, Finset.singleton_nonempty x, x, z, hz, by simp⟩, Subtype.ext (Subtype.ext ?_)⟩
    change w.toSubgraph.induce _ = _
    rw [Finset.coe_singleton, induce_singleton_eq]
  · have hxy : w.toSubgraph.Adj x y := hle.2 rfl
    refine ⟨⟨{x, y}, Finset.insert_nonempty _ _, x, y, hxy, by simp⟩,
      Subtype.ext (Subtype.ext ?_)⟩
    change w.toSubgraph.induce _ = _
    rw [Finset.coe_pair, induce_pair_eq hxy]
  · obtain ⟨u, p, hp, rfl⟩ := h𝒞 _ hS
    exact absurd (Subtype.ext (eq_of_isCycle_of_le hp hw hle)) (ne_of_lt (mem_Iio.1 hlt'))

/-- **The boundary of a cell is a sphere**: the cells in the boundary of a vertex, of an edge or of
a cycle form a sphere of dimension `-1`, `0` or `1`. -/
theorem hasSphericalLowerIntervals_cell (h𝒞 : IsCycleFamily 𝒞) :
    CellPosets.HasSphericalLowerIntervals (Cell 𝒞) := by
  classical
  rintro ⟨S, hS⟩
  rcases hS with ⟨x, rfl⟩ | ⟨x, y, h, rfl⟩ | hS
  · have : IsEmpty (Iio (⟨G.singletonSubgraph x, .inl ⟨x, rfl⟩⟩ : Cell 𝒞)) := by
      refine ⟨fun c => (show c.1 < _ from c.2).not_ge ?_⟩
      obtain ⟨z, hz⟩ := (Cell.connected h𝒞 c.1).nonempty
      obtain rfl : z = x := (show c.1 < _ from c.2).le.1 hz
      exact vertexCell_le_iff.2 hz
    exact ⟨0, CellPosets.nonempty_homeomorph_sphere_of_isEmpty _⟩
  · let q : Cell 𝒞 := edgeCell 𝒞 h
    have hx : vertexCell 𝒞 x < q := lt_of_le_not_ge (vertexCell_le_iff.2 (.inl rfl))
      fun h' => ((edgeCell_le_iff h).1 h').elim
    have hy : vertexCell 𝒞 y < q := lt_of_le_not_ge (vertexCell_le_iff.2 (.inr rfl))
      fun h' => ((edgeCell_le_iff h).1 h').elim
    let e : Fin (0 + 1) × Bool → Iio q := fun p => bif p.2 then ⟨_, hx⟩ else ⟨_, hy⟩
    have hne : (⟨_, hx⟩ : Iio q) ≠ ⟨_, hy⟩ := by
      intro h'
      have h1 : vertexCell 𝒞 x ≤ vertexCell 𝒞 y := (congrArg Subtype.val h').le
      exact h.ne (vertexCell_le_iff.1 h1)
    have hle : ∀ p p', e p ≤ e p' → p = p' := by
      rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h'
      · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      · exact (h.ne' (vertexCell_le_iff.1 h')).elim
      · exact (h.ne (vertexCell_le_iff.1 h')).elim
      · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    have hsurj : Function.Surjective e := by
      rintro ⟨⟨S, hS⟩, hlt⟩
      have hadj : ¬ S.Adj x y := fun h' => hlt.not_ge ((edgeCell_le_iff h).2 h')
      have hc := Cell.connected h𝒞 ⟨S, hS⟩
      have hSle : S ≤ G.subgraphOfAdj h := hlt.le
      have hno : ∀ a b, ¬ S.Adj a b := by
        intro a b hab
        rcases Sym2.eq_iff.1 (hSle.2 hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj hab
        · exact hadj hab.symm
      obtain ⟨z, hz⟩ := hc.nonempty
      have h1 : S = G.singletonSubgraph z := by
        refine le_antisymm ?_ ((singletonSubgraph_le_iff z S).2 hz)
        refine ⟨fun a ha => ?_, fun a b hab => (hno a b hab).elim⟩
        obtain ⟨p, hp⟩ := exists_walk_toSubgraph_le hc.preconnected hz ha
        cases p with
        | nil => rfl
        | cons h' p => exact (hno _ _ ((cons_toSubgraph_le h' p).1 hp).1).elim
      subst h1
      rcases hSle.1 hz with rfl | h2
      · exact ⟨(0, true), rfl⟩
      · obtain rfl : z = y := h2
        exact ⟨(0, false), rfl⟩
    let e' : Fin (0 + 1) × Bool ≃ Iio q :=
      Equiv.ofBijective e ⟨fun p p' h' => hle _ _ h'.le, hsurj⟩
    refine ⟨1, ⟨CW.orderComplexTwoPointLevelsHomeomorphSphere e' fun p p' => ⟨fun h' =>
      .inr (hle _ _ h'), ?_⟩⟩⟩
    rintro (h' | rfl)
    · exact absurd h' (by rw [Fin.fin_one_eq_zero p.1, Fin.fin_one_eq_zero p'.1]; exact lt_irrefl _)
    · exact le_rfl
  · obtain ⟨v, w, hw, rfl⟩ := h𝒞 S hS
    obtain ⟨φ⟩ := nonempty_iio_orderIso h𝒞 hw hS
    obtain ⟨e⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
      (isCycleComplex_edgeComplex hw).isCombinatorialSphere
    exact ⟨2, ⟨(Nerve.orderComplexHomeomorphOfOrderIso φ).symm.trans
      ((Nerve.orderComplexFaceHomeomorph _).trans e)⟩⟩

/-- **The complex of a graph with 2-cells attached along cycles.** For a finite graph and a family
of cycles, the realization of the order complex of the poset of cells is a finite regular CW complex
whose face poset is the poset of cells. -/
theorem exists_isRegularCW_cell [Finite V] (h𝒞 : IsCycleFamily 𝒞) :
    ∃ _ : CWComplex (univ : Set (orderComplex (Cell 𝒞)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Cell 𝒞)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Cell 𝒞)).Realization) ∧
      Nonempty (Cell 𝒞 ≃o CW.FacePoset (orderComplex (Cell 𝒞)).Realization) := by
  have := Fintype.ofFinite (Cell 𝒞)
  obtain ⟨C, h1, h2, φ, -⟩ :=
    CellPosets.exists_isRegularCW (hasSphericalLowerIntervals_cell h𝒞)
  exact ⟨C, h1, h2, ⟨φ⟩⟩

/-! ### Induced subgraphs -/

section Embedding

variable {V' : Type*} {G' : SimpleGraph V'} (φ : G' ↪g G)

theorem map_singletonSubgraph (v : V') :
    (G'.singletonSubgraph v).map φ.toHom = G.singletonSubgraph (φ v) := by
  refine Subgraph.ext (Set.image_singleton) (funext₂ fun x y => propext ⟨?_, fun h => h.elim⟩)
  rintro ⟨a, b, h, -, -⟩
  exact h.elim

theorem map_subgraphOfAdj {u v : V'} (h : G'.Adj u v) :
    (G'.subgraphOfAdj h).map φ.toHom = G.subgraphOfAdj (φ.map_adj_iff.2 h) := by
  refine Subgraph.ext (Set.image_pair _ _ _) (funext₂ fun x y => propext ⟨?_, fun h' => ?_⟩)
  · rintro ⟨a, b, h', rfl, rfl⟩
    exact congrArg (Sym2.map φ) h'
  · rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, v, rfl, rfl, rfl⟩
    · exact ⟨v, u, Sym2.eq_swap, rfl, rfl⟩

theorem map_le_map_iff {S T : G'.Subgraph} : S.map φ.toHom ≤ T.map φ.toHom ↔ S ≤ T := by
  refine ⟨fun h => ⟨fun x hx => ?_, fun x y hxy => ?_⟩, fun h => Subgraph.map_mono h⟩
  · obtain ⟨y, hy, hyx⟩ := h.1 ⟨x, hx, rfl⟩
    exact φ.injective hyx ▸ hy
  · obtain ⟨a, b, hab, ha, hb⟩ := h.2 ⟨x, y, hxy, rfl, rfl⟩
    obtain rfl := φ.injective ha
    obtain rfl := φ.injective hb
    exact hab

/-- **The cells of an induced subgraph.** Let `φ` be an embedding of a graph `G'` as an induced
subgraph of `G`, and let `𝒞'` consist of the subgraphs of `G'` whose images belong to `𝒞`. Then the
cells of `𝒞'` are the cells of `𝒞` whose vertices are in the image of `φ`. -/
theorem nonempty_cellEmbeddingIso {𝒞' : Set G'.Subgraph}
    (h𝒞' : ∀ S : G'.Subgraph, S ∈ 𝒞' ↔ S.map φ.toHom ∈ 𝒞) :
    Nonempty (Cell 𝒞' ≃o {c : Cell 𝒞 // c.1.verts ⊆ range φ}) := by
  have hcell : ∀ c : Cell 𝒞', (∃ v, c.1.map φ.toHom = G.singletonSubgraph v) ∨
      (∃ (u v : V) (h : G.Adj u v), c.1.map φ.toHom = G.subgraphOfAdj h) ∨
        c.1.map φ.toHom ∈ 𝒞 := by
    rintro ⟨S, ⟨v, rfl⟩ | ⟨u, v, h, rfl⟩ | hS⟩
    · exact .inl ⟨φ v, map_singletonSubgraph φ v⟩
    · exact .inr (.inl ⟨φ u, φ v, _, map_subgraphOfAdj φ h⟩)
    · exact .inr (.inr ((h𝒞' S).1 hS))
  let f : Cell 𝒞' ↪o {c : Cell 𝒞 // c.1.verts ⊆ range φ} :=
    OrderEmbedding.ofMapLEIff (fun c => ⟨⟨c.1.map φ.toHom, hcell c⟩, by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩⟩) fun c d => map_le_map_iff φ
  refine ⟨RelIso.ofSurjective f ?_⟩
  rintro ⟨⟨S, hS⟩, hr⟩
  rcases hS with ⟨x, rfl⟩ | ⟨x, y, h, rfl⟩ | hS
  · obtain ⟨a, rfl⟩ := hr rfl
    exact ⟨vertexCell 𝒞' a, Subtype.ext (Subtype.ext (map_singletonSubgraph φ a))⟩
  · obtain ⟨a, rfl⟩ := hr (.inl rfl)
    obtain ⟨b, rfl⟩ := hr (.inr rfl)
    exact ⟨edgeCell 𝒞' (φ.map_adj_iff.1 h), Subtype.ext (Subtype.ext (map_subgraphOfAdj φ
      (φ.map_adj_iff.1 h)))⟩
  · have h1 : (S.comap φ.toHom).map φ.toHom = S := by
      refine Subgraph.ext (Set.image_preimage_eq_of_subset hr) (funext₂ fun x y => propext ⟨?_, ?_⟩)
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact h.2
      · intro h
        obtain ⟨a, rfl⟩ := hr h.fst_mem
        obtain ⟨b, rfl⟩ := hr h.snd_mem
        exact ⟨a, b, ⟨φ.map_adj_iff.1 h.adj_sub, h⟩, rfl, rfl⟩
    exact ⟨⟨S.comap φ.toHom, .inr (.inr ((h𝒞' _).2 (h1.symm ▸ hS)))⟩,
      Subtype.ext (Subtype.ext h1)⟩

end Embedding

end TopComb.PolygonComplexes
