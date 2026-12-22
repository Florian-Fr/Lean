module

public import NeuralCodes.ChainLists
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite tables of maps on integral chains

A table specifies the images of basis elements by signed lists of faces.
The lookup compares the underlying sets, so vertex order and repetitions have
no effect on the resulting linear map.
-/

@[expose] public section

namespace NeuralCodes.Cells

/-- Each entry stores a basis face and its image as a signed list. -/
abbrev Table := List (List ℕ × Terms)

/-- Compare faces as sets, choosing the first matching entry and defaulting to zero. -/
def column (t : Table) (s : Finset ℕ) : Terms :=
  t.foldr (fun e v => if e.1.toFinset = s then e.2 else v) []

/-- Reverse every sign in a list of terms. -/
def opposite (l : Terms) : Terms := l.map fun p => (p.1, !p.2)

/-- Apply a table by substituting the signed image of each term. -/
def applyTable (t : Table) (l : Terms) : Terms :=
  l.flatMap fun p =>
    let v := column t p.1.toFinset
    bif p.2 then v else opposite v

/-- The linear map with the given columns, extended by zero. -/
noncomputable def linear (t : Table) : (Finset ℕ →₀ ℤ) →ₗ[ℤ] (Finset ℕ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s => value (column t s)

open Primrec

theorem column_prim : Primrec₂ (fun t (s : List ℕ) => column t s.toFinset) := by
  have h : Primrec₂ (fun x : Table × List ℕ => fun e : (List ℕ × Terms) × Terms =>
      if e.1.1.toFinset = x.2.toFinset then e.1.2 else e.2) :=
    Primrec.ite (primrec_same.comp (fst.comp (fst.comp snd)) (snd.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp snd)
  exact list_foldr fst (const []) h

theorem opposite_prim : Primrec opposite :=
  list_map .id (((fst.pair (Primrec.not.comp snd)).comp snd).to₂)

theorem applyTable_prim : Primrec₂ applyTable := by
  have h : Primrec (fun x : (Table × Terms) × (List ℕ × Bool) =>
      column x.1.1 x.2.1.toFinset) :=
    column_prim.comp (fst.comp fst) (fst.comp snd)
  exact list_flatMap snd (Primrec.cond (snd.comp snd) h (opposite_prim.comp h)).to₂

theorem value_opposite (l : Terms) : value (opposite l) = -value l := by
  induction l with
  | nil => simp [opposite, value_nil]
  | cons p l ih =>
    simp only [opposite, List.map_cons, value_cons] at ih ⊢
    cases p.2 <;> simp [sign, ih, add_comm]

theorem value_apply (t : Table) (l : Terms) :
    value (applyTable t l) = linear t (value l) := by
  induction l with
  | nil => simp [applyTable, value_nil]
  | cons p l ih =>
    unfold applyTable at *
    rw [List.flatMap_cons, value_append, ih, value_cons, map_add]
    cases p.2 <;> simp [linear, sign, value_opposite]

theorem linear_single (t : Table) (s : Finset ℕ) :
    linear t (Finsupp.single s 1) = value (column t s) := by
  simp [linear]

/-- A finite table can match any linear map on a prescribed finite set of basis faces. -/
theorem linear_exists (S : Finset (Finset ℕ))
    (f : (Finset ℕ →₀ ℤ) →ₗ[ℤ] (Finset ℕ →₀ ℤ)) :
    ∃ t, ∀ s ∈ S, linear t (Finsupp.single s 1) = f (Finsupp.single s 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert a S ha ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨v, hv⟩ := value_surjective (f (Finsupp.single a 1))
    refine ⟨(a.toList, v) :: t, fun s hs => ?_⟩
    rw [linear_single]
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simpa [column] using hv
    · have h : a ≠ s := fun e => ha (e ▸ hs)
      simpa [linear_single, column, h] using ht s hs

end NeuralCodes.Cells
