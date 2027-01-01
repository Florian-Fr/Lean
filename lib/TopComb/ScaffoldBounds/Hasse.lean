module

public import TopComb.ScaffoldBounds.Rows
public import Mathlib.Order.Atoms.Finite

/-!
# Computing an initial scaffold from a Hasse diagram

For each target, a downward stack traversal from its immediate predecessors finds
the open downset. A second traversal uses edges in both directions and starts at
the minima. It selects one minimum per component. The search domain omits isolated
vertices, so one target takes linear time in the number of edges plus one.
-/

@[expose] public section

open CategoryTheory Finset

namespace TopComb.InitialScaffold.Hasse

variable {Q : Type*} [DecidableEq Q]

/-- Hasse diagram with both adjacency lists. The order of neighbors is arbitrary. -/
structure Diagram (Q : Type*) where
  /-- Ordered pairs of adjacent vertices. -/
  edges : Finset (Q × Q)
  /-- List of incoming neighbors. -/
  pred : Q → List Q
  /-- List of outgoing neighbors. -/
  succ : Q → List Q
  mem_pred : ∀ x y, y ∈ pred x ↔ (y, x) ∈ edges
  mem_succ : ∀ x y, y ∈ succ x ↔ (x, y) ∈ edges
  nodup_pred : ∀ x, (pred x).Nodup
  nodup_succ : ∀ x, (succ x).Nodup

variable (G : Diagram Q)

/-- The unvisited set needs only vertices that have an edge above them. -/
def active : Finset Q := G.edges.image Prod.fst

/-- Neighbors after forgetting the orientation. -/
def neighbors (x : Q) := G.pred x ++ G.succ x

/-- Downward traversal from the strict predecessors. -/
def descend (q : Q) : Finset Q × ℕ :=
  Search.visit G.pred (active G) (G.pred q)

/-- Vertices reached in the downward traversal. -/
def down (q : Q) := active G \ (descend G q).1

/-- Seeds for the undirected search. -/
noncomputable def seeds (q : Q) :=
  ((down G q).filter fun x => G.pred x = []).toList

/-- The representatives and the number of search operations in a row. -/
noncomputable def row (q : Q) : Finset Q × ℕ :=
  Search.scan (neighbors G) (down G q) (seeds G q)

variable [PartialOrder Q] [Fintype Q]

/-- The diagram presents the given partial order. -/
def Presents : Prop := ∀ x y, (x, y) ∈ G.edges ↔ x ⋖ y

variable {G}

omit [DecidableEq Q] [Fintype Q] in
theorem Presents.pred_iff (h : Presents G) (x y : Q) : y ∈ G.pred x ↔ y ⋖ x :=
  (G.mem_pred x y).trans (h _ _)

omit [DecidableEq Q] in
theorem Presents.seed_iff (h : Presents G) (x : Q) : G.pred x = [] ↔ IsMin x := by
  rw [isMin_iff_forall_not_lt]
  constructor
  · intro he y hy
    obtain ⟨z, -, hz⟩ := exists_le_covBy_of_lt hy
    have ht := (h.pred_iff x z).mpr hz
    simp [he] at ht
  · intro hn
    exact List.eq_nil_iff_forall_not_mem.mpr fun y hy => hn y ((h.pred_iff _ _).mp hy).lt

theorem Presents.down_iff (h : Presents G) (x q : Q) : x ∈ down G q ↔ x < q := by
  have T : Search.Visited G.pred (active G) (G.pred q) (descend G q) :=
    Search.visit_spec _ _ _ _ le_rfl
  rw [down, mem_sdiff]
  constructor
  · rintro ⟨hx, hx'⟩
    exact T.least (· < q) (fun y hy _ => ((h.pred_iff _ _).mp hy).lt)
      (fun _ _ hl _ hy _ => lt_trans ((h.pred_iff _ _).mp hy).lt hl) x hx hx'
  · intro hx
    obtain ⟨b, hb, -⟩ := exists_covBy_le_of_lt hx
    have hactive : x ∈ active G := mem_image.mpr ⟨(x, b), (h _ _).mpr hb, rfl⟩
    refine ⟨hactive, ?_⟩
    clear hb b hactive
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      obtain ⟨z, hz, hzq⟩ := exists_covBy_le_of_lt hx
      have he := (h.pred_iff z x).mpr hz
      rcases hzq.eq_or_lt with rfl | hl
      · exact T.seeds _ he
      obtain ⟨b, hb, -⟩ := exists_covBy_le_of_lt hl
      have hz' : z ∈ active G := mem_image.mpr ⟨(z, b), (h _ _).mpr hb, rfl⟩
      exact T.closed z hz' (ih z hz.lt hl) x he

open scoped Classical in
theorem Presents.labels (h : Presents G) (q : Q) :
    Search.Labels (neighbors G) (down G q) (fun x =>
      if hx : x < q then some (component ⟨x, hx⟩) else none) := by
  classical
  constructor
  · intro x hx y hy hy'
    have hxq := (h.down_iff x q).mp hx
    have hyq := (h.down_iff y q).mp hy'
    rw [dite_eq_left hxq, dite_eq_left hyq]
    apply congrArg some
    rcases List.mem_append.mp hy with hy | hy
    · exact (component_eq_of_le ((h.pred_iff _ _).mp hy).lt.le).symm
    · exact component_eq_of_le ((h _ _).mp ((G.mem_succ _ _).mp hy)).lt.le
  · intro p hp x hx y hy he hpx
    have hxq := (h.down_iff x q).mp hx
    have hyq := (h.down_iff y q).mp hy
    rw [dite_eq_left hxq, dite_eq_left hyq] at he
    have step (a b : Q) (hbq : b < q) (hab : a ⋖ b) : p a = p b := by
      have ha := (h.down_iff a q).mpr (hab.lt.trans hbq)
      have hb := (h.down_iff b q).mpr hbq
      refine propext ⟨fun hpa => hp a ha hpa b ?_ hb, fun hpb => hp b hb hpb a ?_ ha⟩
      · exact List.mem_append_right _ ((G.mem_succ _ _).mpr ((h _ _).mpr hab))
      · exact List.mem_append_left _ ((h.pred_iff _ _).mpr hab)
    have asc (a b : Q) (hbq : b < q) (hab : a ≤ b) : p a = p b := by
      induction b using WellFoundedLT.induction with
      | ind b ih =>
        rcases hab.eq_or_lt with rfl | hl
        · rfl
        obtain ⟨c, hac, hcb⟩ := exists_le_covBy_of_lt hl
        exact (ih c hcb.lt (hcb.lt.trans hbq) hac).trans (step c b hbq hcb)
    exact (eq_of_component_eq (fun z : Set.Iio q => p z.val)
      (fun {a b} hl => asc a.val b.val b.property hl) (Option.some.inj he)).mp hpx

theorem Presents.sources (h : Presents G) (q : Q) :
    Sources id q (row G q).1 := by
  classical
  have H := (h.labels q).selected (seeds G q)
  have he : (row G q).1 = (row G q).1.image id := image_id.symm
  rw [he]
  refine Sources.of_selected Function.injective_id H ?_ ?_
  · intro i hi hs
    have hl := (h.down_iff _ _).mp hi
    have hm := (h.seed_iff i).mp (mem_filter.mp (mem_toList.mp hs)).2
    exact ⟨⟨i, hl⟩, rfl, hm, dite_eq_left hl⟩
  · intro A
    obtain ⟨x, hm, hx⟩ := exists_min_in_component A
    have hd := (h.down_iff x.val q).mpr x.property
    refine ⟨x.val, hd, mem_toList.mpr (mem_filter.mpr ⟨hd, (h.seed_iff _).mpr hm⟩), ?_⟩
    rw [dite_eq_left (show x.val < q from x.property), hx]

variable (G)

omit [PartialOrder Q] [Fintype Q] in
theorem weight_pred (S : Finset Q) : Search.weight G.pred S ≤ #G.edges := by
  have hl (x) : (G.pred x).length ≤ #(G.edges.filter fun e => e.2 = x) := by
    rw [← List.toFinset_card_of_nodup (G.nodup_pred x)]
    refine card_le_card_of_injOn (fun y => (y, x)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).1)
    exact fun y hy => mem_filter.mpr ⟨(G.mem_pred _ _).mp (List.mem_toFinset.mp hy), rfl⟩
  refine (sum_le_sum (s := S) (fun x _ => hl x)).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

omit [PartialOrder Q] [Fintype Q] in
theorem weight_succ (S : Finset Q) : Search.weight G.succ S ≤ #G.edges := by
  have hl (x) : (G.succ x).length ≤ #(G.edges.filter fun e => e.1 = x) := by
    rw [← List.toFinset_card_of_nodup (G.nodup_succ x)]
    refine card_le_card_of_injOn (fun y => (x, y)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).2)
    exact fun y hy => mem_filter.mpr ⟨(G.mem_succ _ _).mp (List.mem_toFinset.mp hy), rfl⟩
  refine (sum_le_sum (s := S) (fun x _ => hl x)).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

/-- One unit per target, edge scanned to form the active set, mask entry processed,
seed tested and stack pop. Each pop accounts for a constant number of array operations. -/
noncomputable def rowCost (q : Q) : ℕ :=
  1 + #G.edges + 2 * #(active G) + #(down G q) + (descend G q).2 + (row G q).2

omit [PartialOrder Q] [Fintype Q] in
theorem rowCost_le (q : Q) : rowCost G q ≤ 1 + 10 * #G.edges := by
  have ha : #(active G) ≤ #G.edges := card_image_le
  have hd : #(down G q) ≤ #(active G) := card_le_card sdiff_subset
  have ht : (seeds G q).length ≤ #(down G q) := by
    rw [seeds, length_toList]
    exact card_filter_le _ _
  have hn : Search.weight (neighbors G) (down G q) =
      Search.weight G.pred (down G q) + Search.weight G.succ (down G q) := by
    simp only [Search.weight, neighbors, List.length_append, sum_add_distrib]
  have hq : (G.pred q).length ≤ #G.edges := by
    simpa only [Search.weight, sum_singleton] using weight_pred G {q}
  have T : Search.Visited G.pred (active G) (G.pred q) (descend G q) :=
    Search.visit_spec _ _ _ _ le_rfl
  have h₁ := T.cost
  have h₂ : (row G q).2 ≤ 2 * (seeds G q).length + Search.weight (neighbors G) (down G q) :=
    Search.scan_cost _ _ _
  have := weight_pred G (active G)
  have := weight_pred G (down G q)
  have := weight_succ G (down G q)
  unfold rowCost
  omega

/-- Compute all rows from the diagram and record their total cost. -/
noncomputable def compute : Rows Q × ℕ :=
  (assemble univ (fun q => (row G q).1), ∑ q, rowCost G q)

/-- Theorem 3.13 of arXiv:2601.00209. The additive term covers the isolated
vertices, including the case of a diagram with no edges. -/
theorem compute_spec (h : Presents G) : Reports id (compute G).1 ∧
    (compute G).2 ≤ Fintype.card Q * (1 + 10 * #G.edges) := by
  constructor
  · exact assemble_correct Function.injective_id univ (fun q => (row G q).1)
      (fun q _ => ⟨q, rfl⟩) (fun _ _ => mem_univ _) (fun q _ => h.sources q)
  · simpa only [compute, card_univ, Nat.nsmul_eq_mul] using
      sum_le_card_nsmul univ (rowCost G) _ (fun q _ => rowCost_le G q)

end TopComb.InitialScaffold.Hasse
