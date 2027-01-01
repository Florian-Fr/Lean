module

public import TopComb.PuzzleStability.Lattice
public import Mathlib.Data.Fintype.Card

/-!
# Four sites for a winding pair

In a board with two vacancies the other labels fit outside the two
by two corner used for the circular motion.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

open Finset

variable {n w h : ℕ}

/-- A pair of labels in increasing order. -/
abbrev Pair (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}

/-- The tiles which remain stationary. -/
abbrev Others (a : Pair n) := {i : Fin n // i ≠ a.val.1 ∧ i ≠ a.val.2}

/-- Sites outside the two by two corner. -/
abbrev Outside (w h : ℕ) := {v : Site w h // 2 ≤ v.1.val ∨ 2 ≤ v.2.val}

theorem count_others (a : Pair n) : Fintype.card (Others a) + 2 = n := by
  have hc := Fintype.card_subtype_compl (fun i => i ∈ ({a.val.1,a.val.2} : Finset (Fin n)))
  have ht : 2 ≤ n := by have := a.property; omega
  simp only [mem_insert,mem_singleton,not_or] at hc
  have hp : Fintype.card {i // i = a.val.1 ∨ i = a.val.2} = 2 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (Fintype.card_coe ({a.val.1,a.val.2} : Finset (Fin n))).trans (card_pair a.property.ne)
  rw [hp,Fintype.card_fin] at hc
  exact hc ▸ Nat.sub_add_cancel ht

theorem count_sites (w h : ℕ) : w*h ≤ Fintype.card (Outside w h) + 4 := by
  let T := fun v : Site w h => 2 ≤ v.1.val ∨ 2 ≤ v.2.val
  let f : {v : Site w h // ¬ T v} → Fin 2 × Fin 2 := fun v =>
    (⟨v.val.1.val,lt_of_not_ge (fun k => v.property (Or.inl k))⟩,
     ⟨v.val.2.val,lt_of_not_ge (fun k => v.property (Or.inr k))⟩)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext
    (Prod.ext (Fin.ext (congrArg (fun z => z.1.val) he)) (Fin.ext (congrArg (fun z => z.2.val) he)))
  have he := Fintype.card_subtype_compl T
  have hu := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  rw [Fintype.card_prod,Fintype.card_fin] at hu
  change w*h ≤ Fintype.card {v // T v} + 4
  omega

theorem room (a : Pair n) (hn : n+2 ≤ w*h) : Nonempty (Others a ↪ Outside w h) := by
  apply Function.Embedding.nonempty_of_card_le
  have := count_others a
  have := count_sites w h
  omega

end TopComb.PairWinding
