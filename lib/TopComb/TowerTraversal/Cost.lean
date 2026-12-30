module

public import TopComb.TowerTraversal.Labels
public import TopComb.TowerTraversal.Meter
public import TopComb.TowerWork.Assembly

/-!
# Measured component and forest traversals

The accounting uses table records. It includes initial vertex slots,
seed records, edge inputs, adjacency pushes, every pop, each expansion
and every incidence copied to the stack. The edge list lengths include
all occurrences of repeated labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

open TopComb.TowerWork

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable (A : Presentation X)

section Traversal

variable {V E : Type u} [Fintype V] (a b : E → V) (l : List E) (v : V)

/-- Measured record count of one search. -/
def measure :=
  let B := buckets a b l
  let start := State.start V E v
  let expanded := order a b l v
  Fintype.card V + start.seeds.length + l.length + volume B +
    start.budget B + expanded.length +
    (expanded.map (fun x => (B x).length)).sum

theorem measure_eq : measure a b l v = 4 * Fintype.card V + 7 * l.length := by
  obtain ⟨hv,he⟩ := table_totals a b l v
  have hs : (State.start V E v).seeds.length = Fintype.card V := by simp [State.start]
  unfold measure
  dsimp only
  rw [hs,State.budget_start,volume_buckets,hv,he]
  omega

end Traversal

/-- Per-grade cost for a specified list of relation records. -/
def charge (s : P) (l : List A.R.rel.Labels) :=
  have := A.R.graded.finite
  let _ := Fintype.ofFinite (Node A s)
  measure (fun e => (pairAt A s e).1) (fun e => (pairAt A s e).2) l none

theorem charge_eq (s : P) (l : List A.R.rel.Labels) :
    charge A s l = 4 * Nat.card (Node A s) + 7 * l.length := by
  have := A.R.graded.finite
  let _ := Fintype.ofFinite (Node A s)
  rw [charge,measure_eq,Nat.card_eq_fintype_card]

theorem vertices [Finite P] (s : P) :
    Nat.card (Node A s) ≤ generators A.basis + 1 := by
  have := A.R.graded.finite
  let _ := Fintype.ofFinite (Available A.R.toGenerators s)
  rw [Node,Nat.card_eq_fintype_card,Fintype.card_option,
    ← Nat.card_eq_fintype_card,generators_eq A.graphic]
  exact Nat.add_le_add_right (Nat.card_le_card_of_injective _ Subtype.val_injective) _

variable [Finite P]

/-- Inherited-component labeling followed by active-forest selection. -/
def traversals (s : P) :=
  charge A s (incomingList A s) + charge A s (activeList A s)

theorem traversals_eq (s : P) :
    traversals A s = 8 * Nat.card (Node A s) + 14 * Nat.card (Sent A s) +
      7 * TowerSize.born A.R.rel s := by
  rw [traversals,charge_eq,charge_eq,incomingList,activeList,full,List.length_append,
    length_old,length_fresh]
  change 4 * _ + 7 * Nat.card (Sent A s) +
    (4 * _ + 7 * (Nat.card (Sent A s) + _)) = _
  ring

variable {n : ℕ}

theorem traversals_bound (s : P) (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    traversals A s ≤ 23 * n * (1 + TowerSize.incoming s) := by
  rw [traversals_eq]
  have h₁ := (vertices A s).trans (Nat.add_le_add hg hn)
  have h₂ := (sent_bound A s).trans (Nat.mul_le_mul_left _ hg)
  have h₃ := TowerSize.first_at A.R A.graphic.1 s
  rw [← generators_eq A.graphic] at h₃
  nlinarith only [h₁,h₂,h₃,hg,Nat.zero_le (n * TowerSize.incoming s)]

end TopComb.TowerTraversal
