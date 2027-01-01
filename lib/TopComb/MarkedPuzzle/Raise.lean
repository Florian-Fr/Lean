module

public import TopComb.MarkedPuzzle.Marked
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-!
# Closing a gap in the rightmost column

At the first marked tile with a nonminimal height index, the
preceding site is unmarked. Clearing that site allows a vertical
slide without changing any of the other marked positions.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {n m w h : ℕ}

variable {l : Fin m ↪ Fin n} {f g : Fin n ↪ Site w h}

/-- The marked positions occupy the first m sites of the right face. -/
def Packed (l : Fin m ↪ Fin n) (f : Fin n ↪ Site w h) :=
  Ready l f ∧ ∀ i, row l f i = i.val

theorem Ready.lower (hf : Ready l f) (i : Fin m) : i.val ≤ row l f i := by
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hh := hf.2 (show (⟨k,by omega⟩ : Fin m) < ⟨k+1,hk⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hh)

theorem gap_exists (hf : Ready l f) (hp : ¬Packed l f) :
    ∃ i : Fin m, i.val < row l f i ∧ ∀ j, j < i → row l f j = j.val := by
  let S := Finset.univ.filter (fun i : Fin m => i.val ≠ row l f i)
  have hs : S.Nonempty := by
    by_contra h
    apply hp
    refine ⟨hf,fun i => ?_⟩
    exact Eq.symm (by_contra fun he => h ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  let i := S.min' hs
  refine ⟨i,lt_of_le_of_ne (hf.lower i) (mem_filter.mp (S.min'_mem hs)).2,?_⟩
  intro j hj
  by_contra he
  exact hj.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _,Ne.symm he⟩))

/-- A free vertical step for label i. -/
theorem raise (hf : Ready l f) (i : Fin m) (hi : i.val < row l f i)
    (hprev : ∀ j, j < i → row l f j = j.val)
    (z : Site w h) (hz : z.1.val = 0) (he : z.2.val+1 = row l f i)
    (hv : Free f z) :
    ∃ g, Route l f g ∧ Ready l g ∧ (∑ j, row l g j) < ∑ j, row l f j := by
  let g := flipAt (f (l i)) z f
  have hg : g (l i) = z := swap_apply_left _ _
  have ho (j) (hj : j ≠ i) : g (l j) = f (l j) :=
    swap_apply_of_ne_of_ne (f.injective.ne (l.injective.ne hj)) (hv _)
  have heq (j) (hj : j ≠ i) : row l g j = row l f j := by rw [row,row,ho j hj]
  have hd : row l g i + 1 = row l f i := by rw [row,hg]; exact he
  have hu (j) : row l g j ≤ row l f j := by
    by_cases hj : j = i
    · subst j; omega
    exact (heq _ hj).le
  have hr : Ready l g := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst j; rw [hg]; exact hz
      rw [ho _ hj,hf.1]
    intro j k hjk
    by_cases hk : k = i
    · subst k
      rw [heq _ hjk.ne,hprev _ hjk]
      omega
    rw [heq _ hk]
    exact (hu j).trans_lt (hf.2 hjk)
  have ha : Adj (f (l i)) z := .inr ⟨Fin.ext ((hf.1 _).trans hz.symm),.inr he⟩
  exact ⟨g,.step ha (.inr hv) hf hr,hr,
    sum_lt_sum (fun j _ => hu j) ⟨i,mem_univ _,by omega⟩⟩

end TopComb.MarkedPuzzle
