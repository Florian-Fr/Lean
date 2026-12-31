module

public import TopComb.TowerOrder.Prepare

/-!
# Queue operations in the linear extension pass

Kahn's worklist uses the most recently inserted source first. New
sources cost one insertion each. The difference between the lengths
before and after a scan counts these insertions exactly.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerOrder

/-- Pending grades, remaining indegrees and the operation counter. -/
structure Frontier (P : Type u) where
  /-- List of sources in the current subgraph. -/
  ready : List P
  /-- Remaining indegree, indexed by target. -/
  count : P → ℕ
  /-- Accumulated cost. -/
  work : ℕ

variable {P : Type u}

/-- Charge two initial table slots per vertex and then one vertex read,
one counter read, one comparison and any resulting insertion. -/
def seed (T : Table P) : List P → Frontier P
  | [] => ⟨[], T.count, T.work⟩
  | y :: L =>
    let q := seed T L
    if T.count y = 0 then ⟨y :: q.ready, T.count, q.work + 6⟩
    else ⟨q.ready, T.count, q.work + 5⟩

theorem seed_count (T : Table P) (L : List P) : (seed T L).count = T.count := by
  cases L with
  | nil => rfl
  | cons y L => simp [seed]; split <;> rfl

theorem seed_ready (T : Table P) (L : List P) :
    (seed T L).ready = L.filter (fun y => T.count y = 0) := by
  induction L with
  | nil => rfl
  | cons y L ih => by_cases h : T.count y = 0 <;> simp [seed, h, ih]

theorem seed_work (T : Table P) (L : List P) :
    (seed T L).work = T.work + 5 * L.length + (seed T L).ready.length := by
  induction L with
  | nil => simp [seed]
  | cons y L ih =>
    by_cases h : T.count y = 0 <;> simp [seed, h] <;> omega

/-- Visit an adjacency entry, read the counter, test for the last edge,
decrement and write. On the last edge insert the target into the queue. -/
def visit (q : Frontier P) : List P → Frontier P
  | [] => q
  | y :: L =>
    let r := visit q L
    let n := r.count y
    let c := Function.update r.count y (n - 1)
    if n = 1 then ⟨y :: r.ready, c, r.work + 6⟩ else ⟨r.ready, c, r.work + 5⟩

theorem visit_work (q : Frontier P) (L : List P) :
    (visit q L).work + q.ready.length =
      q.work + 5 * L.length + (visit q L).ready.length := by
  induction L with
  | nil => simp [visit]
  | cons y L ih =>
    by_cases h : (visit q L).count y = 1 <;> simp [visit, h] <;> omega

theorem visit_count (q : Frontier P) {L : List P} (hn : L.Nodup) (z : P) :
    (visit q L).count z = if z ∈ L then q.count z - 1 else q.count z := by
  induction L with
  | nil => simp [visit]
  | cons y L ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    by_cases hz : z = y
    · subst z
      simp [visit, ih hn, hy]
      split <;> simp
    simp [visit, hz]
    split <;> simp [hz, ih hn]

theorem visit_ready (q : Frontier P) {L : List P} (hn : L.Nodup) (z : P) :
    z ∈ (visit q L).ready ↔ z ∈ q.ready ∨ z ∈ L ∧ q.count z = 1 := by
  induction L with
  | nil => simp [visit]
  | cons y L ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    by_cases hz : z = y
    · subst z
      by_cases he : q.count y = 1 <;> simp [visit, visit_count q hn, hy, he, ih hn]
    by_cases he : q.count y = 1 <;> simp [visit, visit_count q hn, hy, he, ih hn, hz]

theorem visit_unique (q : Frontier P) {L : List P} (hn : L.Nodup)
    (hq : q.ready.Nodup) (hd : ∀ z ∈ L, z ∉ q.ready) : (visit q L).ready.Nodup := by
  induction L with
  | nil => exact hq
  | cons y L ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    have h₁ := ih hn fun z hz => hd z (List.mem_cons_of_mem _ hz)
    have h₂ : y ∉ (visit q L).ready := by
      simp [visit_ready q hn, hy, hd y (by simp)]
    by_cases he : (visit q L).count y = 1 <;> simp [visit, he, h₁, h₂]

end TopComb.TowerOrder
