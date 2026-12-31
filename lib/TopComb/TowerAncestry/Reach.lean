module

public import TopComb.TowerOrder.Main

/-!
# Recovering order queries from Hasse arcs

For each source initialize a bit at the source. Visit grades in the
linear extension computed from the input. At each arc propagate the
current source bit to the target by disjunction. The resulting table
answers every order query for the principal matrices in Reduce.
-/

@[expose] public section

noncomputable section

open Finset TopComb.TowerScatter TopComb.TowerWork TopComb.TowerOrder
open scoped Classical

universe u

namespace TopComb.TowerAncestry

variable {P : Type u}

/-- Send the bit `b` to all the indicated neighbors. Charge an arc read,
a bit read, a disjunction and a bit write for every adjacency entry. -/
def send (b : Bool) : List P → (P → Bool) → (P → Bool) × ℕ
  | [], q => (q, 0)
  | y :: L, q =>
    let r := send b L q
    (Function.update r.1 y (r.1 y || b), r.2 + 4)

theorem send_spec (b : Bool) (L : List P) (q : P → Bool) (z : P) :
    (send b L q).1 z ↔ q z ∨ b ∧ z ∈ L := by
  induction L with
  | nil => simp [send]
  | cons y L ih =>
    by_cases h : z = y
    · subst z
      simp [send, ih]
      tauto
    simp [send, h, ih]

theorem send_cost (b : Bool) (L : List P) (q : P → Bool) : (send b L q).2 = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons y L ih => simp [send, ih, Nat.mul_add]

/-- Propagate marks in topological order. The three per-grade reads are
the grade, the adjacency pointer and the mark. -/
def flood (adj : P → List P) (a : P) : List P → (P → Bool) × ℕ
  | [] => (Function.update (fun _ => false) a true, 1)
  | x :: L =>
    let r := flood adj a L
    let u := send (r.1 x) (adj x) r.1
    (u.1, r.2 + 3 + u.2)

variable [PartialOrder P] [Fintype P]

theorem flood_spec (D : Hasse P) (a : P) {s : Finset P} {L : List P} (h : Events.Order s L) :
    let q := (flood D.table.out a L).1
    (∀ y, q y → a ≤ y) ∧ q a ∧ (∀ x ∈ s, a ≤ x → ∀ y, x ⋖ y → q y) := by
  induction h with
  | nil =>
    simp only [flood]
    refine ⟨fun y hy => ?_, by simp, by simp⟩
    by_cases h : y = a
    · exact le_of_eq h.symm
    simp [h] at hy
  | @step s L x _ _ prev ih =>
    obtain ⟨sound,ha,prop⟩ := ih
    have hit (hx : a ≤ x) : (flood D.table.out a L).1 x := by
      rcases hx.eq_or_lt with rfl | hlt
      · exact ha
      obtain ⟨z,hz,hzx⟩ := exists_le_covBy_of_lt hlt
      exact prop z (prev z hzx) hz x hzx
    simp only [flood, send_spec, D.out]
    refine ⟨?_, .inl ha, ?_⟩
    · rintro y (hy | ⟨hx,hxy⟩)
      · exact sound y hy
      exact (sound x hx).trans hxy.le
    intro z hz haz y hzy
    rcases mem_insert.mp hz with rfl | hm
    · exact .inr ⟨hit haz,hzy⟩
    exact .inl (prop z hm haz y hzy)

omit [Fintype P] in
theorem flood_cost (D : Hasse P) (a : P) {s : Finset P} {L : List P} (h : Events.Order s L) :
    (flood D.table.out a L).2 = 1 + 3 * s.card + 4 * ∑ x ∈ s, (D.table.out x).length := by
  induction h with
  | nil => simp [flood]
  | step x _ hx _ ih =>
    simp only [flood, send_cost, card_insert_of_notMem hx, sum_insert hx]
    omega

/-- Indexed bit table of the reflexive transitive closure. -/
def reach (D : Hasse P) (a : P) := (flood D.table.out a (TowerOrder.sort D).1).1

theorem reach_iff (D : Hasse P) (a y : P) : reach D a y ↔ a ≤ y := by
  obtain ⟨sound,ha,prop⟩ := flood_spec D a (sort_order D)
  refine ⟨sound y, fun hy => ?_⟩
  rcases hy.eq_or_lt with rfl | hlt
  · exact ha
  obtain ⟨x,hx,hxy⟩ := exists_le_covBy_of_lt hlt
  exact prop x (mem_univ _) hx y hxy

/-- Read the source grade, initialize a row of zeros, propagate and
store the row pointer. The order and adjacency table are shared. -/
def prep (D : Hasse P) :=
  ∑ a : P, (2 + Fintype.card P + (flood D.table.out a (TowerOrder.sort D).1).2)

theorem prep_eq (D : Hasse P) : prep D = Nat.card P * (3 + 4 * size P) := by
  unfold prep size
  simp_rw [flood_cost D _ (sort_order D), card_univ, Hasse.table,
    (build_total D.arcs).1, D.length]
  rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

end TopComb.TowerAncestry
