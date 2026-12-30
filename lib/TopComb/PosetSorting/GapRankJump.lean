module

public import TopComb.PosetSorting.GapRankWord
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Sums of consecutive jumps

Merging a pair of adjacent ranks decreases exactly one of three lengths.
For each length the sum of potential jumps telescopes, even for the
exterior length, which is the union of the two outer segments.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E Q : Type*} {P : GapModel V E} {π : V → Q} {F : Finset E} {n : ℕ}
    {R : V → Fin (n+1)} {g : V → ℝ}

/-- The two specified rank differences. -/
def Gaps (P : GapModel V E) (J : V → Fin n) (k l : ℕ) : Prop :=
  (J P.y).val = (J P.x).val + (k+1) ∧ (J P.z).val = (J P.y).val + (l+1)

/-- The cut between `i` and `i+1` lies between `a` and `b`. -/
def Crosses (R : V → Fin (n+1)) (a b : V) (i : Fin n) : Prop :=
  (R a).val ≤ i.val ∧ i.val < (R b).val

theorem gaps_merge_iff (P : GapModel V E) (R : V → Fin (n+1)) (i : Fin n) (k l : ℕ) :
    P.Gaps (mergeRank i ∘ R) k l ↔
      (P.Gaps R (k+1) l ∧ Crosses R P.x P.y i) ∨
      (P.Gaps R k (l+1) ∧ Crosses R P.y P.z i) ∨
      (P.Gaps R k l ∧ ¬ Crosses R P.x P.z i) := by
  simp only [Gaps,Crosses,comp_apply,mergeRank_val]
  split_ifs <;> omega

variable [Fintype Q]

theorem sum_jump_between (hr : P.Base F R) (hp : Projection P F π)
    (hc : Fintype.card Q = n+1) (hg : P.G.Free (F \ P.B) g) (a b : V) (hab : R a ≤ R b) :
    (∑ i, if Crosses R a b i then P.jump g R i else 0) = g b - g a := by
  let f (j : ℕ) := if hj : j < n+1 then P.rankValue g R ⟨j,hj⟩ else 0
  have hf (v : V) : f (R v).val = g v := by
    unfold f
    rw [dite_eq_left (R v).isLt]
    exact hr.rankValue_eq hp hc hg v
  rw [← hf b, ← hf a, ← sum_Ico_sub f (Fin.le_def.mp hab), ← sum_filter]
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Ico.2 (mem_filter.1 hi).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_Ico.1 hj
    exact ⟨⟨j,by omega⟩,mem_filter.2 ⟨mem_univ _,ha,hb⟩,rfl⟩
  · intro i _
    unfold f
    rw [dite_eq_left (show i.val + 1 < n+1 by omega), dite_eq_left (show i.val < n+1 by omega)]
    rfl

theorem sum_jump_outside (hr : P.Base F R) (hp : Projection P F π)
    (hc : Fintype.card Q = n+1) (hg : P.G.Free (F \ P.B) g) (a b : V) (hab : R a ≤ R b) :
    (∑ i, if ¬ Crosses R a b i then P.jump g R i else 0) =
      (g P.t - g P.o) - (g b - g a) := by
  have ho := hr.first
  have ht := hr.last
  have ht' : (R P.t).val = n := by omega
  rw [← sum_jump_between hr hp hc hg P.o P.t (by omega), ← sum_jump_between hr hp hc hg a b hab,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : Crosses R P.o P.t i := by unfold Crosses; omega
  rw [ite_eq_left h]
  by_cases he : Crosses R a b i <;> simp [he]

/-- Sum over all cuts giving the specified gaps. -/
theorem sum_jump_gaps (hr : P.Base F R) (hp : Projection P F π) (hc : Fintype.card Q = n+1)
    (hg : P.G.Free (F \ P.B) g) (k l : ℕ) :
    (∑ i, if P.Gaps (mergeRank i ∘ R) k l then P.jump g R i else 0) =
      (if P.Gaps R (k+1) l then g P.y - g P.x else 0) +
      (if P.Gaps R k (l+1) then g P.z - g P.y else 0) +
      (if P.Gaps R k l then (g P.t - g P.o) - (g P.z - g P.x) else 0) := by
  simp_rw [gaps_merge_iff]
  by_cases h₁ : P.Gaps R (k+1) l
  · have h₂ : ¬ P.Gaps R k (l+1) := by unfold Gaps at *; omega
    have h₃ : ¬ P.Gaps R k l := by unfold Gaps at *; omega
    simp only [h₁,h₂,h₃,true_and,false_and,or_false,ite_true,ite_false,add_zero]
    exact sum_jump_between hr hp hc hg _ _ (by unfold Gaps at h₁; omega)
  by_cases h₂ : P.Gaps R k (l+1)
  · have h₃ : ¬ P.Gaps R k l := by unfold Gaps at *; omega
    simp only [h₁,h₂,h₃,true_and,false_and,false_or,or_false,ite_true,ite_false,zero_add,add_zero]
    exact sum_jump_between hr hp hc hg _ _ (by unfold Gaps at h₂; omega)
  by_cases h₃ : P.Gaps R k l
  · simp only [h₁,h₂,h₃,true_and,false_and,false_or,ite_true,ite_false,zero_add]
    exact sum_jump_outside hr hp hc hg _ _ (by unfold Gaps at h₃; omega)
  simp [h₁,h₂,h₃]

end TopComb.PosetSorting.GapModel
