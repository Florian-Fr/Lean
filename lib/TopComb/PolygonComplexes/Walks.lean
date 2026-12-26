module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Elementary homotopies of walks in a graph

Let `R` be a family of closed walks in a graph `G`. Two walks `p q` and `p r q` with the same ends,
where `r` is a closed walk in the family, differ by an *elementary homotopy*. Two walks are
*homotopic* if they are connected by a sequence of elementary homotopies.

* `TopComb.PolygonComplexes.ElementaryHomotopy R`, `TopComb.PolygonComplexes.WalkHomotopic R`: the
  relations on the walks with given ends.
* `TopComb.PolygonComplexes.CellLoop 𝒞`: the closed walks `B C B` along an edge and the cycles that
  run once around a member of a family `𝒞` of subgraphs.
* `TopComb.PolygonComplexes.homotopic_of_forall_adj`: walks with the same ends are homotopic if
  every vertex has a preferred walk from a base vertex that is compatible with the edges.
* `TopComb.PolygonComplexes.homotopic_of_le_cycle`: two walks with the same ends in a member of `𝒞`
  are homotopic.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872, p. 1832.
* S. B. Maurer, *Matroid basis graphs. I*, J. Combin. Theory Ser. B 14 (1973), 216–240.
-/

@[expose] public section

open SimpleGraph

namespace TopComb.PolygonComplexes

variable {V : Type*} {G : SimpleGraph V}

/-! ### Homotopic walks -/

section Homotopic

variable (R : ∀ ⦃v : V⦄, G.Walk v v → Prop)

/-- **Elementary homotopies**: the walk `p r q` is obtained from `p q` by the insertion of a closed
walk `r` of the family `R`. -/
inductive ElementaryHomotopy {u v : V} : G.Walk u v → G.Walk u v → Prop
  /-- The insertion of a closed walk. -/
  | insert {w : V} (p : G.Walk u w) (r : G.Walk w w) (q : G.Walk w v) (hr : R r) :
      ElementaryHomotopy (p.append q) (p.append (r.append q))

/-- **Homotopic walks**: one walk can be transformed into the other by a sequence of insertions and
deletions of closed walks of the family `R`. -/
def WalkHomotopic {u v : V} (p q : G.Walk u v) : Prop := Relation.EqvGen (ElementaryHomotopy R) p q

variable {R} {u v w : V}

@[refl]
theorem WalkHomotopic.refl (p : G.Walk u v) : WalkHomotopic R p p :=
  Relation.EqvGen.refl _

@[symm]
theorem WalkHomotopic.symm {p q : G.Walk u v} (h : WalkHomotopic R p q) : WalkHomotopic R q p :=
  Relation.EqvGen.symm _ _ h

@[trans]
theorem WalkHomotopic.trans {p q r : G.Walk u v} (h : WalkHomotopic R p q)
    (h' : WalkHomotopic R q r) : WalkHomotopic R p r := Relation.EqvGen.trans _ _ _ h h'

/-- A larger family of closed walks gives a coarser relation. -/
theorem WalkHomotopic.mono {R' : ∀ ⦃v : V⦄, G.Walk v v → Prop}
    (hR : ∀ ⦃v : V⦄ (r : G.Walk v v), R r → R' r) {p q : G.Walk u v} (h : WalkHomotopic R p q) :
    WalkHomotopic R' p q :=
  Relation.EqvGen.mono (fun _ _ h => by
    obtain ⟨p, r, q, hr⟩ := h
    exact ⟨p, r, q, hR r hr⟩) _ _ h

theorem WalkHomotopic.append_left (r : G.Walk u v) {p q : G.Walk v w} (h : WalkHomotopic R p q) :
    WalkHomotopic R (r.append p) (r.append q) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨p, s, q, hs⟩ := h
    rw [Walk.append_assoc, Walk.append_assoc]
    exact .rel _ _ ⟨r.append p, s, q, hs⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem WalkHomotopic.append_right {p q : G.Walk u v} (h : WalkHomotopic R p q) (r : G.Walk v w) :
    WalkHomotopic R (p.append r) (q.append r) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨p, s, q, hs⟩ := h
    rw [← Walk.append_assoc, ← Walk.append_assoc, ← Walk.append_assoc]
    exact .rel _ _ ⟨p, s, q.append r, hs⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem WalkHomotopic.append {p p' : G.Walk u v} {q q' : G.Walk v w} (h : WalkHomotopic R p p')
    (h' : WalkHomotopic R q q') : WalkHomotopic R (p.append q) (p'.append q') :=
  (h.append_right q).trans (h'.append_left p')

/-- A closed walk of the family is homotopic to the trivial walk. -/
theorem homotopic_nil_of_mem {r : G.Walk v v} (hr : R r) : WalkHomotopic R r .nil := by
  have h : ElementaryHomotopy R (Walk.nil.append Walk.nil) (Walk.nil.append (r.append Walk.nil)) :=
    ⟨_, r, _, hr⟩
  rw [Walk.append_nil, Walk.append_nil, Walk.nil_append] at h
  exact (Relation.EqvGen.rel _ _ h).symm

/-- A walk followed by its reverse is homotopic to the trivial walk, if this holds for edges. -/
theorem append_reverse_homotopic
    (hR : ∀ ⦃u v : V⦄ (h : G.Adj u v), R (.cons h (.cons h.symm .nil))) (p : G.Walk u v) :
    WalkHomotopic R (p.append p.reverse) .nil := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    have h1 := (ih.append_right (Walk.cons h.symm .nil)).append_left (Walk.cons h .nil)
    rw [Walk.reverse_cons, Walk.cons_append, Walk.append_assoc]
    exact h1.trans (homotopic_nil_of_mem (hR h))

/-- Homotopic walks can be cancelled on the left. -/
theorem WalkHomotopic.of_append_left
    (hR : ∀ ⦃u v : V⦄ (h : G.Adj u v), R (.cons h (.cons h.symm .nil))) (r : G.Walk u v)
    {p q : G.Walk v w} (h : WalkHomotopic R (r.append p) (r.append q)) : WalkHomotopic R p q := by
  have h1 := append_reverse_homotopic hR r.reverse
  rw [Walk.reverse_reverse] at h1
  have h2 := h.append_left r.reverse
  rw [Walk.append_assoc, Walk.append_assoc] at h2
  exact (h1.append_right p).symm.trans (h2.trans (h1.append_right q))

/-- Homotopic walks can be cancelled on the right. -/
theorem WalkHomotopic.of_append_right
    (hR : ∀ ⦃u v : V⦄ (h : G.Adj u v), R (.cons h (.cons h.symm .nil))) (r : G.Walk v w)
    {p q : G.Walk u v} (h : WalkHomotopic R (p.append r) (q.append r)) : WalkHomotopic R p q := by
  have h1 := append_reverse_homotopic hR r
  have h2 := h.append_right r.reverse
  rw [← Walk.append_assoc, ← Walk.append_assoc] at h2
  have h3 := (h1.append_left p).symm.trans (h2.trans (h1.append_left q))
  rwa [Walk.append_nil, Walk.append_nil] at h3

/-- **A criterion for homotopic walks.** Let `c v` be walks from a base vertex to the vertices `v`
such that `c u` followed by an edge `u v` is homotopic to `c v`. Then all walks with the same ends
are homotopic. -/
theorem homotopic_of_forall_adj
    (hR : ∀ ⦃u v : V⦄ (h : G.Adj u v), R (.cons h (.cons h.symm .nil))) {v₀ : V}
    (c : ∀ v, G.Walk v₀ v)
    (hc : ∀ ⦃u v : V⦄ (h : G.Adj u v), WalkHomotopic R ((c u).append (.cons h .nil)) (c v))
    (p q : G.Walk u v) : WalkHomotopic R p q := by
  have key : ∀ {u v : V} (p : G.Walk u v), WalkHomotopic R ((c u).append p) (c v) := by
    intro u v p
    induction p with
    | nil => rw [Walk.append_nil]
    | cons h p ih =>
      have h1 := (hc h).append_right p
      rw [← Walk.append_assoc] at h1
      exact h1.trans ih
  exact .of_append_left hR (c u) ((key p).trans (key q).symm)

end Homotopic

/-! ### Closed walks around cycles -/

section Cells

/-- The closed walks that bound a cell: the walks `u v u` along an edge, and the cycles that run
once around a member of the family `𝒞` of subgraphs. -/
inductive CellLoop (𝒞 : Set G.Subgraph) : ∀ ⦃v : V⦄, G.Walk v v → Prop
  /-- An edge and its reverse. -/
  | backtrack {u v : V} (h : G.Adj u v) : CellLoop 𝒞 (.cons h (.cons h.symm .nil))
  /-- A cycle around a member of the family. -/
  | cycle {v : V} (w : G.Walk v v) (hw : w.IsCycle) (h : w.toSubgraph ∈ 𝒞) : CellLoop 𝒞 w

variable {𝒞 : Set G.Subgraph} {u v w : V}

theorem cellLoop_backtrack (𝒞 : Set G.Subgraph) ⦃u v : V⦄ (h : G.Adj u v) :
    CellLoop 𝒞 (.cons h (.cons h.symm .nil)) := .backtrack h

/-- A walk in a subgraph that starts with the edge `u v`. -/
theorem cons_toSubgraph_le {S : G.Subgraph} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).toSubgraph ≤ S ↔ S.Adj u v ∧ p.toSubgraph ≤ S := by
  rw [Walk.toSubgraph, sup_le_iff, subgraphOfAdj_le_iff]

theorem append_toSubgraph_le {S : G.Subgraph} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toSubgraph ≤ S ↔ p.toSubgraph ≤ S ∧ q.toSubgraph ≤ S := by
  rw [Walk.toSubgraph_append, sup_le_iff]

theorem nil_toSubgraph_le {S : G.Subgraph} : (Walk.nil : G.Walk u u).toSubgraph ≤ S ↔
    u ∈ S.verts := by
  rw [Walk.toSubgraph, singletonSubgraph_le_iff]

theorem start_mem_of_toSubgraph_le {S : G.Subgraph} {p : G.Walk u v} (h : p.toSubgraph ≤ S) :
    u ∈ S.verts := h.1 p.start_mem_verts_toSubgraph

theorem end_mem_of_toSubgraph_le {S : G.Subgraph} {p : G.Walk u v} (h : p.toSubgraph ≤ S) :
    v ∈ S.verts := h.1 p.end_mem_verts_toSubgraph

/-- In a connected subgraph two vertices are joined by a walk. -/
theorem exists_walk_toSubgraph_le {S : G.Subgraph} (hS : S.Preconnected) (hu : u ∈ S.verts)
    (hv : v ∈ S.verts) : ∃ p : G.Walk u v, p.toSubgraph ≤ S := by
  exact (Subgraph.preconnected_iff_forall_exists_walk_subgraph S).1 hS hu hv

/-- One more step along a walk. -/
theorem take_succ_eq (p : G.Walk u v) {i : ℕ} (hi : i < p.length) :
    p.take (i + 1) = (p.take i).append (.cons (p.adj_getVert_succ hi) .nil) := by
  refine Walk.ext_support ?_
  rw [Walk.support_take, Walk.support_append, Walk.support_take, Walk.support_cons, List.tail_cons,
    Walk.support_nil, List.take_add_one, ← Walk.getVert_eq_support_getElem?]
  · rfl
  · omega

/-- **Walks in a cycle.** Two walks with the same ends on a cycle that belongs to the family `𝒞` are
homotopic. -/
theorem homotopic_of_le_cycle {c : V} {w : G.Walk c c} (hw : w.IsCycle) (h𝒞 : w.toSubgraph ∈ 𝒞)
    {p q : G.Walk u v} (hp : p.toSubgraph ≤ w.toSubgraph) (hq : q.toSubgraph ≤ w.toSubgraph) :
    WalkHomotopic (CellLoop 𝒞) p q := by
  have hback := cellLoop_backtrack 𝒞
  -- the walks from `c` that are homotopic to an initial part of the cycle
  let T (x : V) (r : G.Walk c x) : Prop := ∃ i, i ≤ w.length ∧ ∃ h : w.getVert i = x,
    WalkHomotopic (CellLoop 𝒞) r ((w.take i).copy rfl h)
  have hfull : WalkHomotopic (CellLoop 𝒞) ((w.take 0).copy rfl (Walk.getVert_zero w))
      ((w.take w.length).copy rfl (Walk.getVert_length w)) := by
    rw [Walk.take_of_length_le le_rfl, Walk.take_zero]
    simpa using (homotopic_nil_of_mem (CellLoop.cycle w hw h𝒞)).symm
  have huniq : ∀ (i j : ℕ) (hi : i ≤ w.length) (hj : j ≤ w.length) (x : V)
      (h : w.getVert i = x) (h' : w.getVert j = x), WalkHomotopic (CellLoop 𝒞)
        ((w.take i).copy rfl h) ((w.take j).copy rfl h') := by
    intro i j hi hj x h h'
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have h0 : (i = 0 ∧ j = w.length) ∨ (i = w.length ∧ j = 0) := by
      have h1 := h.trans h'.symm
      by_cases hi0 : i = 0
      · subst hi0
        rw [Walk.getVert_zero] at h1
        exact Or.inl ⟨rfl, ((hw.getVert_endpoint_iff hj).1 h1.symm).resolve_left (Ne.symm hij)⟩
      by_cases hj0 : j = 0
      · subst hj0
        rw [Walk.getVert_zero] at h1
        exact Or.inr ⟨((hw.getVert_endpoint_iff hi).1 h1).resolve_left hi0, rfl⟩
      exact absurd (hw.getVert_injOn ⟨Nat.one_le_iff_ne_zero.2 hi0, hi⟩
        ⟨Nat.one_le_iff_ne_zero.2 hj0, hj⟩ h1) hij
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : c = x := by simpa using h
      exact hfull
    · obtain rfl : c = x := by simpa using h
      exact hfull.symm
  have hstep : ∀ {x y : V} (r : G.Walk c x), T x r → ∀ (h : G.Adj x y), w.toSubgraph.Adj x y →
      T y (r.append (.cons h .nil)) := by
    rintro x y r ⟨i, hi, hx, hr⟩ h hxy
    obtain ⟨j, hj, hjl⟩ := (Walk.toSubgraph_adj_iff w).1 hxy
    rcases Sym2.eq_iff.1 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨j + 1, hjl, rfl, ?_⟩
      have h1 := (hr.trans (huniq i j hi hjl.le _ hx rfl)).append_right (.cons h .nil)
      rw [Walk.copy_rfl_rfl, take_succ_eq w hjl]
      exact h1
    · refine ⟨j, hjl.le, rfl, ?_⟩
      have h1 := (hr.trans (huniq i (j + 1) hi hjl _ hx rfl)).append_right (.cons h .nil)
      rw [Walk.copy_rfl_rfl, take_succ_eq w hjl, ← Walk.append_assoc] at h1
      refine h1.trans ?_
      have h2 := (homotopic_nil_of_mem (hback (w.adj_getVert_succ hjl))).append_left (w.take j)
      rw [Walk.append_nil] at h2
      exact h2
  have hwalk : ∀ {x y : V} (r : G.Walk c x) (s : G.Walk x y), T x r →
      s.toSubgraph ≤ w.toSubgraph → T y (r.append s) := by
    intro x y r s hr hs
    induction s with
    | nil => rwa [Walk.append_nil]
    | cons h s ih =>
      rw [cons_toSubgraph_le] at hs
      have := ih _ (hstep r hr h hs.1) hs.2
      rwa [← Walk.append_assoc] at this
  have hc : T c .nil := ⟨0, Nat.zero_le _, Walk.getVert_zero w, by simp; rfl⟩
  obtain ⟨r, hr⟩ := exists_walk_toSubgraph_le w.toSubgraph_connected.preconnected
    w.start_mem_verts_toSubgraph (start_mem_of_toSubgraph_le hp)
  have hr' := hwalk .nil r hc hr
  rw [Walk.nil_append] at hr'
  obtain ⟨i, hi, hiv, h1⟩ := hwalk r p hr' hp
  obtain ⟨j, hj, hjv, h2⟩ := hwalk r q hr' hq
  exact .of_append_left hback r (h1.trans ((huniq i j hi hj _ hiv hjv).trans h2.symm))

end Cells

end TopComb.PolygonComplexes
