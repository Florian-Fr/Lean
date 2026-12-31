module

public import TopComb.TowerScatter.Pass
public import TopComb.TowerWork.Totals

/-!
# Adjacency lists and indegrees for PiRep

The Hasse diagram in Dey and Russold, §4, is given as a list of directed
edges and a table of vertices. One scan builds both tables for Kahn's
algorithm. An arc costs one input read, a read, cons and write on the
adjacency list and a read, increment and write on the indegree counter.
The allocation of empty entries is charged in the vertex pass.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerOrder

/-- The supplied list of Hasse edges, with source first. -/
structure Hasse (P : Type u) [PartialOrder P] where
  /-- Arc records, in arbitrary order. -/
  arcs : List (P × P)
  /-- No parallel arcs. -/
  unique : arcs.Nodup
  /-- Exactly the covering pairs. -/
  covers : ∀ x y, (x, y) ∈ arcs ↔ x ⋖ y

/-- Tables populated in the edge scan. -/
structure Table (P : Type u) where
  /-- Successor lists indexed by source. -/
  out : P → List P
  /-- Counters indexed by target. -/
  count : P → ℕ
  /-- Arc operations. -/
  work : ℕ

variable {P : Type u}

/-- Process each arc once, by indexed writes at the source and target. -/
def build : List (P × P) → Table P
  | [] => ⟨fun _ => [], fun _ => 0, 0⟩
  | (a, b) :: E =>
    let T := build E
    ⟨Function.update T.out a (b :: T.out a), Function.update T.count b (T.count b + 1),
      T.work + 7⟩

theorem build_work (E : List (P × P)) : (build E).work = 7 * E.length := by
  induction E with
  | nil => rfl
  | cons a E ih => simp [build, ih, Nat.mul_add]

theorem mem_out (E : List (P × P)) (x y : P) : y ∈ (build E).out x ↔ (x, y) ∈ E := by
  induction E with
  | nil => simp [build]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    by_cases hx : x = a
    · subst x
      simp [build, ih]
    simp [build, hx, ih]

theorem out_unique {E : List (P × P)} (h : E.Nodup) (x : P) : ((build E).out x).Nodup := by
  induction E with
  | nil => simp [build]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp h
    by_cases hx : x = a
    · subst x
      simp [build, mem_out, h₁, ih h₂]
    simp [build, Function.update_of_ne hx, ih h₂]

variable [Fintype P]

theorem build_count {E : List (P × P)} (h : E.Nodup) (y : P) :
    (build E).count y = #{x | (x, y) ∈ E} := by
  induction E with
  | nil => simp [build]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp h
    by_cases hy : y = b
    · subst y
      have hs : ({x | (x, b) ∈ (a, b) :: E} : Finset P) =
          insert a ({x | (x, b) ∈ E} : Finset P) := by
        ext x
        simp
      rw [hs, card_insert_of_notMem (by simpa using h₁)]
      simp [build, ih h₂]
    simp [build, hy, ih h₂]

theorem build_total (E : List (P × P)) :
    (∑ x, ((build E).out x).length) = E.length ∧ (∑ y, (build E).count y) = E.length := by
  induction E with
  | nil => simp [build]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    have ha (x : P) : ((build ((a, b) :: E)).out x).length =
        ((build E).out x).length + if a = x then 1 else 0 := by
      by_cases hx : x = a
      · subst x
        simp [build]
      simp [build, Function.update_of_ne hx, Ne.symm hx]
    have hb (y : P) : (build ((a, b) :: E)).count y =
        (build E).count y + if b = y then 1 else 0 := by
      by_cases hy : y = b
      · subst y
        simp [build]
      simp [build, Function.update_of_ne hy, Ne.symm hy]
    simp_rw [ha, hb, sum_add_distrib, ih.1, ih.2]
    simp

variable [PartialOrder P]

/-- One presentation of the supplied diagram. The sorting bound holds for
every presentation, independently of the order chosen for the arc records. -/
def diagram (P : Type u) [PartialOrder P] [Fintype P] : Hasse P where
  arcs := (univ.filter fun e : P × P => e.1 ⋖ e.2).toList
  unique := nodup_toList _
  covers x y := by simp

theorem Hasse.length (D : Hasse P) : D.arcs.length = TowerSize.edges P := by
  rw [← (build_total D.arcs).2, ← TowerSize.sum_incoming]
  apply sum_congr rfl
  intro y _
  rw [build_count D.unique, TowerSize.incoming, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp [D.covers]

end TopComb.TowerOrder
