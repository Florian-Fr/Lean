module

public import TopComb.TowerOrder.Step

/-!
# A linear-time order for Dey and Russold's PiRep

The diagram is supplied as directed arc records and a table of grades.
Kahn's algorithm returns a reverse linear extension in the exact format
of `TowerScatter.Events.run`. Its operation count includes the arc scan,
the vertex initialization and every insertion into the worklist.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerOrder

variable {P : Type u}

/-- Emit up to the given number of grades, from the head of the queue.
The empty branch with positive fuel is unreachable on a Hasse diagram. -/
def scan (adj : P → List P) : ℕ → List P → Frontier P → List P × Frontier P
  | 0, L, q => (L, q)
  | n + 1, L, q =>
    match q.ready with
    | [] => (L, q)
    | x :: R => scan adj n (x :: L) (advance adj q x R)

variable [PartialOrder P] [Fintype P]

theorem scan_valid {D : Hasse P} {s : Finset P} {L : List P} {q : Frontier P}
    (h : Valid D s L q) (n : ℕ) (hn : s.card + n = Fintype.card P) :
    Valid D univ (scan D.table.out n L q).1 (scan D.table.out n L q).2 := by
  induction n generalizing s L q with
  | zero =>
    have he : s = univ := eq_univ_of_card s (by omega)
    subst s
    exact h
  | succ n ih =>
    obtain ⟨x,R,he⟩ := h.progress (by omega)
    have hx := (h.available (show x ∈ q.ready by simp [he])).1
    rw [scan, he]
    apply ih (h.step he)
    rw [card_insert_of_notMem hx]
    omega

theorem final_work {D : Hasse P} {L : List P} {q : Frontier P}
    (h : Valid D univ L q) : q.work = 9 * Nat.card P + 12 * TowerSize.edges P := by
  have he : q.ready = [] := by
    cases hr : q.ready with
    | nil => rfl
    | cons y R => exact absurd (mem_univ y) ((h.sources y).mp (by simp [hr])).1
  rw [h.work, he, List.length_nil, card_univ, Hasse.table, build_work,
    (build_total D.arcs).1, D.length, Nat.card_eq_fintype_card]
  omega

/-- Compute the reverse linear extension and its operation count. -/
def sort (D : Hasse P) : List P × ℕ :=
  let T := D.table
  let q := seed T univ.toList
  let r := scan T.out (Fintype.card P) [] q
  (r.1, r.2.work)

/-- The first line of PiRep. Every grade has been emitted once, after all
of its parents, in a pass costing nine operations per grade and twelve
per edge in the indexed table model. -/
theorem sort_spec (D : Hasse P) :
    Events.Order univ (sort D).1 ∧ (sort D).2 = 9 * Nat.card P + 12 * TowerSize.edges P := by
  have h := scan_valid (initial D) (Fintype.card P) (by simp)
  exact ⟨h.order, final_work h⟩

theorem sort_order (D : Hasse P) : Events.Order univ (sort D).1 := (sort_spec D).1

theorem sort_bound (D : Hasse P) : (sort D).2 ≤ 12 * TowerWork.size P := by
  rw [(sort_spec D).2, TowerWork.size]
  omega

theorem order_sequence {s : Finset P} {L : List P} (h : Events.Order s L) :
    (∀ x, x ∈ L ↔ x ∈ s) ∧ (∀ y ∈ s, ∀ x, x ≤ y → x ∈ s) ∧
      L.Pairwise (fun x y => ¬x ≤ y) := by
  induction h with
  | nil => simp
  | @step s L y _ hy prev ih =>
    obtain ⟨hm,hl,hp⟩ := ih
    refine ⟨fun x => by simp [hm], ?_, List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · intro z hz x hx
      rcases mem_insert.mp hz with he | he
      · subst z
        rcases hx.eq_or_lt with hx | hx
        · exact mem_insert.mpr (.inl hx)
        obtain ⟨w,hw,hwy⟩ := exists_le_covBy_of_lt hx
        exact mem_insert_of_mem (hl w (prev w hwy) x hw)
      exact mem_insert_of_mem (hl z he x hx)
    · exact fun z hz he => hy (hl z ((hm z).mp hz) y he)

/-- In visit order every grade occurs, and no later grade is at or below
an earlier one. In particular there are no repetitions. -/
theorem linear_extension (D : Hasse P) :
    (∀ x, x ∈ (sort D).1.reverse) ∧
      (sort D).1.reverse.Pairwise (fun x y => ¬y ≤ x) := by
  obtain ⟨hm,_,hp⟩ := order_sequence (sort_order D)
  exact ⟨fun x => List.mem_reverse.mpr ((hm x).mpr (mem_univ x)), List.pairwise_reverse.mpr hp⟩

end TopComb.TowerOrder
