module

public import TopComb.TowerOrder.Queue

/-!
# The remaining subgraph

The set of emitted grades is used only in the invariant. A counter
counts precisely those parents which have yet to be emitted. The
queue contains all and only the sources of the remaining subgraph.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerOrder

variable {P : Type u} [PartialOrder P]

theorem closed {s : Finset P} {L : List P} (h : Events.Order s L)
    {x y : P} (hy : y ∈ s) (hxy : x ⋖ y) : x ∈ s := by
  induction h with
  | nil => simp at hy
  | step z _ _ prev ih =>
    rcases mem_insert.mp hy with h | h
    · subst z
      exact mem_insert_of_mem (prev x hxy)
    exact mem_insert_of_mem (ih h)

variable [Fintype P]

/-- Remaining incoming arcs of a vertex, indexed by source. -/
def pending (s : Finset P) (y : P) : Finset P := univ.filter fun x => x ⋖ y ∧ x ∉ s

theorem pending_zero (s : Finset P) (y : P) :
    (pending s y).card = 0 ↔ ∀ x, x ⋖ y → x ∈ s := by
  simp [pending, Finset.filter_eq_empty_iff]

theorem pending_insert {s : Finset P} {x : P} (hx : x ∉ s) (y : P) :
    (pending (insert x s) y).card =
      if x ⋖ y then (pending s y).card - 1 else (pending s y).card := by
  have he : pending (insert x s) y = (pending s y).erase x := by
    ext
    simp [pending]
    tauto
  rw [he]
  split
  · exact card_erase_of_mem (by simp_all [pending])
  · rw [erase_eq_of_notMem (by simp_all [pending])]

/-- The immutable adjacency lists and initial counters from the arc scan. -/
abbrev Hasse.table (D : Hasse P) : Table P := build D.arcs

omit [Fintype P] in
theorem Hasse.out (D : Hasse P) (x y : P) : y ∈ D.table.out x ↔ x ⋖ y :=
  (mem_out D.arcs x y).trans (D.covers x y)

/-- Queue invariant and accumulated operation count.
Each emitted grade cost a pop, an indexed list read, an output cell
and one earlier push. The remaining pushes are counted by queue length. -/
structure Valid (D : Hasse P) (s : Finset P) (L : List P) (q : Frontier P) : Prop where
  /-- Previously emitted grades in reverse order. -/
  order : Events.Order s L
  /-- A grade occurs at most once. -/
  unique : q.ready.Nodup
  /-- The current sources. -/
  sources : ∀ y, y ∈ q.ready ↔ y ∉ s ∧ q.count y = 0
  /-- Remaining counters. -/
  count : ∀ y, q.count y = (pending s y).card
  /-- Cost with an explicit term for pushes that have yet to be popped. -/
  work : q.work = D.table.work + 5 * Fintype.card P + 4 * s.card +
    5 * (∑ x ∈ s, (D.table.out x).length) + q.ready.length

theorem initial (D : Hasse P) : Valid D ∅ [] (seed D.table univ.toList) where
  order := .nil
  unique := by
    rw [seed_ready]
    exact (nodup_toList _).filter _
  sources y := by simp [seed_ready, seed_count]
  count y := by
    rw [seed_count, build_count D.unique]
    congr 1
    ext x
    simp [pending, D.covers]
  work := by simp [seed_work]

variable {D : Hasse P} {s : Finset P} {L : List P} {q : Frontier P}

theorem Valid.progress (h : Valid D s L q) (hs : s.card < Fintype.card P) :
    ∃ x R, q.ready = x :: R := by
  obtain ⟨y,hy⟩ := exists_minimal (s := sᶜ) (by
    rw [← card_pos, card_compl]
    omega)
  have hready : y ∈ q.ready := by
    rw [h.sources, h.count, pending_zero]
    refine ⟨mem_compl.mp hy.1, ?_⟩
    intro x hx
    by_contra hn
    exact hx.lt.not_ge (hy.2 (mem_compl.mpr hn) hx.le)
  cases he : q.ready with
  | nil => simp [he] at hready
  | cons x R => exact ⟨x,R,rfl⟩

theorem Valid.available (h : Valid D s L q) {x : P} (hx : x ∈ q.ready) :
    x ∉ s ∧ ∀ z, z ⋖ x → z ∈ s := by
  rwa [h.sources, h.count, pending_zero] at hx

theorem Valid.blocked (h : Valid D s L q) {x y : P} (hx : x ∉ s) (hy : x ⋖ y) :
    y ∉ s ∧ q.count y ≠ 0 ∧ y ∉ q.ready := by
  have hz : q.count y ≠ 0 := by
    rw [h.count, Ne, pending_zero]
    exact fun hp => hx (hp x hy)
  exact ⟨fun he => hx (closed h.order he hy), hz, fun he => hz ((h.sources y).mp he).2⟩

end TopComb.TowerOrder
