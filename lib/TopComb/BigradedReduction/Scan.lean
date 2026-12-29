module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange

/-!
# Matching the grades in a presentation

The two lists of grades supplied by a solver need not come in a prescribed
order. A scan of the list for each requested grade takes at most the product
of the two list lengths in grade comparisons.
-/

@[expose] public section

namespace TopComb.BigradedReduction

namespace Scan

variable {m : ℕ} {I : Type}

/-- Position of the first matching grade, paired with the number of comparisons. -/
def find (a : Fin m → ℕ × ℕ) (g : ℕ × ℕ) : List (Fin m) → Option (Fin m) × ℕ
  | [] => (none,0)
  | x :: xs =>
    if a x = g then (some x,1)
    else let t := find a g xs
         (t.1,t.2 + 1)

theorem find_spec (a : Fin m → ℕ × ℕ) (g : ℕ × ℕ) (xs : List (Fin m))
    (h : ∃ j ∈ xs, a j = g) : ∃ i, (find a g xs).1 = some i ∧ a i = g := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [find]
    split
    · exact ⟨_,rfl,by assumption⟩
    · apply ih
      obtain ⟨i,hi,he⟩ := h
      rcases List.mem_cons.mp hi with rfl|hi
      · contradiction
      · exact ⟨i,hi,he⟩

theorem find_le (a : Fin m → ℕ × ℕ) (g : ℕ × ℕ) (xs : List (Fin m)) :
    (find a g xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [find, List.length_cons]
    split
    · simp
    · exact Nat.add_le_add_right ih 1

/-- Materialized table of positions in solver order. -/
def positions (a : Fin m → ℕ × ℕ) (b : I → ℕ × ℕ) (i : I) : Option (Fin m) :=
  (find a (b i) (List.finRange m)).1

/-- Comparisons to fill a table of positions. -/
def cost [Fintype I] (a : Fin m → ℕ × ℕ) (b : I → ℕ × ℕ) : ℕ :=
  ∑ i, (find a (b i) (List.finRange m)).2

theorem positions_spec (a : Fin m → ℕ × ℕ) (b : I → ℕ × ℕ) (r : I → Fin m)
    (hr : ∀ i, a (r i) = b i) :
    ∃ f : I → Fin m, (∀ i, positions a b i = some (f i)) ∧ ∀ i, a (f i) = b i := by
  choose f hf he using fun i =>
    find_spec a (b i) (List.finRange m) ⟨r i,by simp,hr i⟩
  exact ⟨f,hf,he⟩

theorem cost_le [Fintype I] (a : Fin m → ℕ × ℕ) (b : I → ℕ × ℕ) :
    cost a b ≤ Fintype.card I * m := by
  unfold cost
  calc
    _ ≤ ∑ _i : I, m := Finset.sum_le_sum fun i _ => by
      simpa using find_le a (b i) (List.finRange m)
    _ = _ := by simp

end Scan

end TopComb.BigradedReduction
