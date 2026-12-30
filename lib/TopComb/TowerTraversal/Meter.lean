module

public import TopComb.TowerTraversal.Run

/-!
# Accounting for the traversal tables

The expansion log has no repeated vertices and its entries are
precisely the new vertices in the marked table. Charging the lengths
of the scanned buckets therefore counts each directed incidence once.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {V E : Type u}

namespace State

variable (B : Buckets V E) (q : State V E)

/-- Log the expansion precisely when processing an unmarked vertex. -/
def hit (x : V) : List V := if x ∈ q.seen then [] else [x]

/-- Expansion log for one pop. -/
def opened :=
  match q.stack with
  | (_,x) :: _ => q.hit x
  | [] => match q.seeds with
    | x :: _ => q.hit x
    | [] => []

theorem hit_spec (x r : V) (K : Set E) :
    (q.hit x).Nodup ∧ (∀ y ∈ q.hit x, y ∉ q.seen) ∧
    ∀ y, y ∈ (q.offer B x r K).seen ↔ y ∈ q.seen ∨ y ∈ q.hit x := by
  by_cases hx : x ∈ q.seen
  · simp [hit,offer,hx]
  simp [hit,offer,hx,visit,or_comm]

theorem opened_spec : q.opened.Nodup ∧ (∀ y ∈ q.opened, y ∉ q.seen) ∧
    ∀ y, y ∈ (q.step B).seen ↔ y ∈ q.seen ∨ y ∈ q.opened := by
  unfold step opened
  cases q.stack with
  | cons z t =>
    obtain ⟨e,x⟩ := z
    exact hit_spec B (q.rest q.seeds t) x q.root (insert e q.kept)
  | nil =>
    cases q.seeds with
    | nil => simp
    | cons x s => exact hit_spec B (q.rest s []) x x q.kept

/-- The log of all vertex expansions in a run. -/
def log : ℕ → State V E → List V
  | 0, _ => []
  | i+1, s => s.opened ++ log i (s.step B)

theorem log_spec (n : ℕ) :
    (log B n q).Nodup ∧ (∀ y ∈ log B n q, y ∉ q.seen) ∧
    ∀ y, y ∈ (run B n q).seen ↔ y ∈ q.seen ∨ y ∈ log B n q := by
  induction n generalizing q with
  | zero => simp [log,run]
  | succ n ih =>
    obtain ⟨hd,hn,he⟩ := opened_spec B q
    obtain ⟨hd',hn',he'⟩ := ih (q.step B)
    rw [log,run]
    refine ⟨List.nodup_append.mpr ⟨hd,hd',?_⟩,?_,?_⟩
    · rintro x hx _ hy rfl
      exact hn' x hy ((he x).mpr (.inr hx))
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hn x hx
      exact fun hh => hn' x hx ((he x).mpr (.inl hh))
    intro x
    rw [he',he,List.mem_append,or_assoc]

end State

variable [Fintype V] (a b : E → V) (l : List E) (v : V)

/-- Vertex sequence in expansion order. -/
def order := State.log (buckets a b l) (Fintype.card V + 2*l.length) (State.start V E v)

theorem order_spec : (order a b l v).Nodup ∧ ∀ x, x ∈ order a b l v := by
  obtain ⟨hd,_,h⟩ := State.log_spec (buckets a b l) (State.start V E v)
    (Fintype.card V + 2*l.length)
  refine ⟨hd,fun x => ?_⟩
  have hx : x ∈ (search a b l v).seen := by
    rw [(search_done _ _ _ _).2.2.2]
    exact Set.mem_univ _
  exact ((h x).mp hx).resolve_left (by simp [State.start])

theorem order_sum (w : V → ℕ) :
    ((order a b l v).map w).sum = ∑ x, w x := by
  obtain ⟨hd,h⟩ := order_spec a b l v
  have eq : (order a b l v).toFinset = Finset.univ := by ext x; simp [h]
  rw [← eq,List.sum_toFinset _ hd]

/-- Exact lengths of the vertex and bucket scans. -/
theorem table_totals :
    (order a b l v).length = Fintype.card V ∧
      ((order a b l v).map (fun x => (buckets a b l x).length)).sum = 2*l.length := by
  refine ⟨?_,(order_sum a b l v _).trans (volume_buckets a b l)⟩
  simpa using order_sum a b l v (fun _ => 1)

end TopComb.TowerTraversal
