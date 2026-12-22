module

public import NeuralCodes.Cursor
public import NeuralCodes.WriterLoop
public import NeuralCodes.PrintDriver

/-!
# Printing over input positions

The positions of a word index its suffixes in order. Reserving one fresh cursor for a
loop over positions therefore lets a polynomial output program print a block for every
position, including the position after the last letter.
-/

@[expose] public section

namespace NeuralCodes.Cook

open NeuralCodes.Stack

private theorem suffixes (w : List Bool) :
    (w.map some).tails =
      (List.finRange (w.length + 1)).map (fun j => (w.drop j.val).map some) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_tails, List.getElem_map, List.getElem_finRange, List.map_drop]
  rfl

/-- Enumerate all positions of the input word, printing one block for each. -/
theorem Write.positions {X : Type} {C : Ctx X} {f : (x : X) → Pos (C.word x) → Tape}
    (h : Write (push C) (fun y => f y.1 y.2)) :
    Write C (fun x => (List.finRange ((C.word x).length + 1)).flatMap (f x)) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨max k (C.used + 1), fun n hn => ?_⟩
  obtain ⟨g, hg, he⟩ := hk n ((le_max_left _ _).trans hn)
  let i : Fin n := ⟨C.used, (le_max_right _ _).trans hn⟩
  have hi : ¬ (push C).used ≤ i.val := Nat.not_succ_le_self _
  refine ⟨_, (hg.forSuffix i hi).mono ?_, ?_⟩
  · rintro j (rfl | hj)
    · exact le_rfl
    · exact (Nat.le_succ C.used).trans hj
  intro x
  dsimp only
  rw [C.fresh i.val le_rfl, suffixes, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  refine Eq.trans ?_ (he ⟨x, j⟩)
  apply congrArg g
  funext a
  by_cases ha : a = i
  · subst a
    rw [Function.update_self]
    simp [push, i]
  · rw [Function.update_of_ne ha]
    simp [push, show a.val ≠ C.used from Fin.val_ne_of_ne ha]

/-- At the outermost level all cursors carry the entire binary input. -/
def root : Ctx (List Bool) where
  word := id
  track _ w := w.map some
  used := 0
  fresh _ _ _ := rfl

/-- A program at the root computes a polynomial time function with finite stack alphabets. -/
theorem Write.machine {f : List Bool → Tape} (h : Write root f) :
    ∃ T : Turing.TM2ComputableInPolyTime id id f, ∀ k, Finite (T.tm.Γ k) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨g, hg, he⟩ := hk k le_rfl
  rw [← funext he]
  exact hg.machine

end NeuralCodes.Cook
