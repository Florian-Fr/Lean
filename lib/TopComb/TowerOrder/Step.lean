module

public import TopComb.TowerOrder.Invariant

/-!
# One Kahn step

A source is popped and emitted. Exactly its successors lose an
incoming arc. Their indegrees were positive before this step, so
each new source is inserted once and no old source is reinserted.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerOrder

variable {P : Type u}

/-- Pop a source, write one output cell and read its adjacency list.
The argument `R` is the tail of the queue. -/
def advance (adj : P → List P) (q : Frontier P) (x : P) (R : List P) : Frontier P :=
  visit ⟨R, q.count, q.work + 3⟩ (adj x)

variable [PartialOrder P] {D : Hasse P} {q : Frontier P} {x : P} {R : List P}

theorem advance_count (D : Hasse P) (q : Frontier P) (x : P) (R : List P) (y : P) :
    (advance D.table.out q x R).count y =
      if x ⋖ y then q.count y - 1 else q.count y := by
  unfold advance
  rw [visit_count _ (out_unique D.unique x)]
  simp [D.out]

theorem advance_ready (D : Hasse P) (q : Frontier P) (x : P) (R : List P) (y : P) :
    y ∈ (advance D.table.out q x R).ready ↔ y ∈ R ∨ x ⋖ y ∧ q.count y = 1 := by
  unfold advance
  rw [visit_ready _ (out_unique D.unique x)]
  simp [D.out]

variable [Fintype P] {s : Finset P} {L : List P}

theorem Valid.step (h : Valid D s L q) (he : q.ready = x :: R) :
    Valid D (insert x s) (x :: L) (advance D.table.out q x R) := by
  obtain ⟨hx,hp⟩ := h.available (show x ∈ q.ready by simp [he])
  have hn := h.unique
  rw [he, List.nodup_cons] at hn
  have ht (y : P) : y ∈ R → y ∈ q.ready := by
    rw [he]
    exact List.mem_cons_of_mem x
  refine ⟨.step x h.order hx hp, ?_, ?_, ?_, ?_⟩
  · refine visit_unique _ (out_unique D.unique x) hn.2 ?_
    intro y hy hr
    exact (h.blocked hx ((D.out x y).mp hy)).2.2 (ht y hr)
  · intro y
    rw [advance_ready, advance_count]
    by_cases hy : x ⋖ y
    · obtain ⟨hys,hz,hq⟩ := h.blocked hx hy
      have hr : y ∉ R := fun hr => hq (ht y hr)
      simp [hy, hr, hys, hy.lt.ne']
      omega
    by_cases heq : y = x
    · subst y
      simp [hn.1]
    have hs := h.sources y
    rw [he, List.mem_cons] at hs
    simp [hy, heq]
    simpa [heq] using hs
  · intro y
    rw [advance_count, h.count, pending_insert hx]
    by_cases hxy : x ⋖ y <;> simp [hxy]
  · rw [card_insert_of_notMem hx, sum_insert hx]
    have hw := visit_work (⟨R, q.count, q.work + 3⟩ : Frontier P) (D.table.out x)
    change (advance D.table.out q x R).work + R.length =
      q.work + 3 + 5 * (D.table.out x).length + (advance D.table.out q x R).ready.length at hw
    rw [h.work, he, List.length_cons] at hw
    omega

end TopComb.TowerOrder
